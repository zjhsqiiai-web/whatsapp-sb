import makeWASocket, {
  initAuthCreds,
  BufferJSON,
  proto,
  makeCacheableSignalKeyStore,
  DisconnectReason,
  fetchLatestBaileysVersion,
} from '@whiskeysockets/baileys';
import pg from 'pg';
import pino from 'pino';

// Filter noisy libsignal ratchet cleanup spam so Railway logs stay readable
const _origLog = console.log.bind(console);
const _origInfo = console.info.bind(console);
const isSignalNoise = (args) =>
  typeof args[0] === 'string' &&
  (args[0].startsWith('Closing session') || args[0].startsWith('Removing old closed session'));
console.log = (...args) => { if (!isSignalNoise(args)) _origLog(...args); };
console.info = (...args) => { if (!isSignalNoise(args)) _origInfo(...args); };

const PREFIX = '^';
const PHONE_NUMBER = (process.env.PHONE_NUMBER || '').replace(/\D/g, '');
const DB_URL = process.env.DATABASE_URL || '';
const GRANTED_COOLDOWN_MS = 2000;
const CS_STACK_LINES = 20;
const RS_STACK_LINES = 16;

const logger = pino({ level: 'silent' });
const startTime = Date.now();

// Bounded, TTL-swept runtime stores (zero per-message setTimeout leaks)
const botSentIds = new Map();        // id -> expiresAt
const recentBotPayloads = new Map(); // fingerprint -> expiresAt
const processedIds = new Map();      // id -> expiresAt
const userCooldowns = new Map();     // actorKey -> lastAt
const msgCache = new Map();          // id -> { msg, ts }
const groupCache = new Map();        // jid -> { meta, ts }
const retryMap = new Map();          // key -> { val, ts }

const grantedUsers = new Set();
const activeUserTimers = new Set();
const gcncLoops = new Map();         // jid -> loop state
const csLoops = new Map();           // jid -> loop state
const rsLoops = new Map();           // jid -> loop state

const msgRetryCounterCache = {
  get: (key) => retryMap.get(key)?.val,
  set: (key, val) => {
    retryMap.set(key, { val, ts: Date.now() });
    if (retryMap.size > 500) retryMap.delete(retryMap.keys().next().value);
  },
  del: (key) => retryMap.delete(key),
  flushAll: () => retryMap.clear(),
};

let activeSock = null;
let socketGeneration = 0;
let isConnected = false;
let isStarting = false;
let isShuttingDown = false;
let isLoggedOut = false;
let reconnectAttempts = 0;
let totalReconnects = 0;
let reconnectReadyAt = 0;
let lastDisconnectAt = 0;
let activeCommandCount = 0;
let loopYieldUntil = 0;
let reconnectTimer = null;

let authStore = null;       // Single-init RAM+Postgres auth store
let grantsLoaded = false;
let loopsRestored = false;
let flushAuthNow = async () => {};

if (!DB_URL) {
  console.error('Missing DATABASE_URL. Link Postgres in Railway Variables first.');
  process.exit(1);
}

const useSsl = !DB_URL.includes('.railway.internal') && !DB_URL.includes('localhost');
const pool = new pg.Pool({
  connectionString: DB_URL,
  ssl: useSsl ? { rejectUnauthorized: false } : false,
  max: 10,
  idleTimeoutMillis: 30_000,
  connectionTimeoutMillis: 10_000,
});

pool.on('error', (err) => {
  console.error('Postgres pool warning:', err.message);
});

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const randInt = (min, max) => Math.floor(Math.random() * (max - min + 1)) + min;

function withTimeout(promise, ms = 8000) {
  let timer;
  return Promise.race([
    promise.finally(() => clearTimeout(timer)),
    new Promise((_, reject) => {
      timer = setTimeout(() => reject(new Error(`Timed out after ${ms}ms`)), ms);
    }),
  ]);
}

function shuffleArray(list, avoidFirst = null) {
  const arr = [...list];
  for (let i = arr.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [arr[i], arr[j]] = [arr[j], arr[i]];
  }
  if (avoidFirst && arr.length > 1 && arr[0] === avoidFirst) {
    [arr[0], arr[arr.length - 1]] = [arr[arr.length - 1], arr[0]];
  }
  return arr;
}

function hasActiveLoops() {
  return csLoops.size > 0 || rsLoops.size > 0 || gcncLoops.size > 0;
}

function pruneMapByTtl(map, now, maxSize, getTs, ttlMs) {
  for (const [k, v] of map) {
    if (now - getTs(v) > ttlMs) map.delete(k);
  }
  while (map.size > maxSize) {
    map.delete(map.keys().next().value);
  }
}

// Single 60s sweeper keeps RAM completely flat over 24/7 runs
const sweeperInterval = setInterval(() => {
  const now = Date.now();
  for (const [k, exp] of botSentIds) { if (now >= exp) botSentIds.delete(k); }
  for (const [k, exp] of recentBotPayloads) { if (now >= exp) recentBotPayloads.delete(k); }
  for (const [k, exp] of processedIds) { if (now >= exp) processedIds.delete(k); }

  pruneMapByTtl(userCooldowns, now, 400, (ts) => ts, 60_000);
  pruneMapByTtl(msgCache, now, 500, (e) => e.ts, 30 * 60_000);
  pruneMapByTtl(groupCache, now, 200, (e) => e.ts, 5 * 60_000);
  pruneMapByTtl(retryMap, now, 500, (e) => e.ts, 10 * 60_000);
}, 60_000);

// Watchdog: recovers automatically if a socket ever stalls silently
const watchdogInterval = setInterval(() => {
  if (isShuttingDown || isLoggedOut || isConnected || isStarting || reconnectTimer) return;
  if (lastDisconnectAt && Date.now() - lastDisconnectAt > 45_000) {
    console.log('Watchdog: socket stalled offline — forcing clean reconnect...');
    void startBot();
  }
}, 30_000);

// ---------------- WHATSAPP HUD OVERLAY ENGINE ----------------
function bar(pct, size = 10) {
  const clamped = Math.max(0, Math.min(100, pct));
  const filled = Math.round((clamped / 100) * size);
  return `${'█'.repeat(filled)}${'░'.repeat(size - filled)} ${clamped}%`;
}

function hud(tag, title, lines, opts = {}) {
  const {
    icon = '⚡',
    sub = 'SYSTEM OVERLAY',
    footer = '',
    badge = 'FORB1D SYSTEM',
    strike = false,
  } = opts;

  const heading = strike ? `~*${title}*~` : `*${title}*`;
  const out = [
    `╬═❖ ${icon} *𝗙𝗢𝗥𝗕𝟭𝗗* // \`${tag}\` ❖═╬`,
    `> ${heading}  _${sub}_`,
    '```',
    ...lines,
    '```',
  ];
  if (footer) out.push(`▸ ${footer}`);
  out.push(`_█▓▒░ 👑 ${badge} ░▒▓█_`);
  return out.join('\n');
}

function buildCommandShowcase(chatType, roleLabel) {
  return [
    `╬═❖ 👑 *𝗙𝗢𝗥𝗕𝟭𝗗 // 𝗦𝗬𝗦𝗧𝗘𝗠 𝗣𝗔𝗡𝗘𝗟* 👑 ❖═╬`,
    `> \`v5.0 ZERO-LEAK\` • \`${chatType}\` • \`${roleLabel}\``,
    `━━━━━━━━━━━━━━━`,
    `⚡ *CORE TELEMETRY*`,
    `> \`^panel\`  \`^ping\`  \`^alive\`  \`^uptime\``,
    ``,
    `🔐 *ACCESS CONTROL* _(Owner)_`,
    `> \`^grant @u\`  \`^revoke @u\`  \`^grants\``,
    ``,
    `🔥 *AUTO-RESUME LOOPS* _(DM + GC)_`,
    `> \`^cs <msg> [sec]\` ➔ \`^uncs\``,
    `> \`^rs <msg> [sec]\` ➔ \`^unrs\``,
    `> \`^gcnc <txt> [sec]\` ➔ \`^ungcnc\``,
    `> \`^stopall\` _(0ms master kill)_`,
    ``,
    `🎭 *FUN SUITE* _(DM + GC)_`,
    `> \`^vibe\`  \`^judge\`  \`^rate\`  \`^hack\``,
    `> \`^type\`  \`^8ball\`  \`^coin\`  \`^roll\``,
    `> \`^mock\`  \`^react\``,
    ``,
    `🛡️ *GROUP OPS & UTILS*`,
    `> \`^gcinfo\`  \`^admins\`  \`^who\`  \`^ship\``,
    `> \`^poll q | a | b\`  \`^calc\`  \`^info\``,
    `> \`^timer <sec>\`  \`^del\``,
    `━━━━━━━━━━━━━━━`,
    `_█▓▒░ ☠️ 𝗙𝗢𝗥𝗕𝟭𝗗 𝗢𝗡 𝗧𝗢𝗣 ░▒▓█_`,
  ].join('\n');
}

// ---------------- DB QUERY WITH RETRY FALLBACK ----------------
async function dbQuery(sql, params = [], retries = 3) {
  let lastErr;
  for (let i = 0; i < retries; i++) {
    try {
      return await pool.query(sql, params);
    } catch (err) {
      lastErr = err;
      if (i < retries - 1) await sleep(400 * (i + 1));
    }
  }
  throw lastErr;
}

// ---------------- JID & GRANT SYSTEM (POSTGRES PERSISTED) ----------------
function normalizeId(jid) {
  if (!jid || typeof jid !== 'string') return '';
  const cleaned = jid.trim().toLowerCase();
  const [userPart, serverPart] = cleaned.split('@');
  if (!userPart || !serverPart) return cleaned;
  return `${userPart.split(':')[0]}@${serverPart}`;
}

function jidTag(jid) {
  return `@${normalizeId(jid).split('@')[0]}`;
}

async function initGrantsTable() {
  if (grantsLoaded) return;
  await dbQuery(`
    CREATE TABLE IF NOT EXISTS wa_grants (
      user_id TEXT PRIMARY KEY,
      granted_at BIGINT NOT NULL
    )
  `);
  const { rows } = await dbQuery('SELECT user_id FROM wa_grants');
  grantedUsers.clear();
  for (const row of rows) {
    grantedUsers.add(normalizeId(row.user_id));
  }
  grantsLoaded = true;
  console.log(`Loaded ${grantedUsers.size} granted user ID(s) from Postgres.`);
}

async function addGrantIds(ids) {
  const unique = [...new Set(ids.map(normalizeId).filter(Boolean))];
  if (!unique.length) return [];
  const now = Date.now();
  for (const id of unique) {
    grantedUsers.add(id);
    await dbQuery(
      `INSERT INTO wa_grants (user_id, granted_at) VALUES ($1, $2)
       ON CONFLICT (user_id) DO UPDATE SET granted_at = EXCLUDED.granted_at`,
      [id, now]
    );
  }
  return unique;
}

async function removeGrantIds(ids) {
  const unique = [...new Set(ids.map(normalizeId).filter(Boolean))];
  if (!unique.length) return 0;
  let removed = 0;
  for (const id of unique) {
    if (grantedUsers.delete(id)) removed++;
  }
  await dbQuery('DELETE FROM wa_grants WHERE user_id = ANY($1::text[])', [unique]);
  return removed;
}

async function clearAllGrants() {
  const count = grantedUsers.size;
  grantedUsers.clear();
  await dbQuery('DELETE FROM wa_grants');
  return count;
}

function getSenderIds(msg, jid, isGroup) {
  const raw = isGroup
    ? [msg.key.participant, msg.key.participantAlt, msg.participant]
    : [jid, msg.key.remoteJidAlt];
  return [...new Set(raw.map(normalizeId).filter(Boolean))];
}

function isGrantedSender(msg, jid, isGroup) {
  return getSenderIds(msg, jid, isGroup).some((id) => grantedUsers.has(id));
}

async function resolveAllIdsForTarget(sock, jid, isGroup, targetJid) {
  const norm = normalizeId(targetJid);
  const found = new Set(norm ? [norm] : []);
  if (!isGroup || !norm) return [...found];

  try {
    const meta = await getGroupMeta(sock, jid);
    const bare = norm.split('@')[0];
    for (const p of meta.participants || []) {
      const candidates = [p.id, p.lid, p.phoneNumber].map(normalizeId).filter(Boolean);
      if (candidates.some((c) => c === norm || c.split('@')[0] === bare)) {
        for (const c of candidates) found.add(c);
      }
    }
  } catch {}

  return [...found];
}

// ---------------- PERSISTENT LOOP STORE (SURVIVES RECONNECTS & RESTARTS) ----------------
async function initLoopsTable() {
  await dbQuery(`
    CREATE TABLE IF NOT EXISTS wa_loops (
      loop_key TEXT PRIMARY KEY,
      loop_type TEXT NOT NULL,
      jid TEXT NOT NULL,
      text_arg TEXT NOT NULL,
      delay_ms INTEGER NOT NULL,
      updated_at BIGINT NOT NULL
    )
  `);
}

function saveLoopToDb(type, jid, textArg, delayMs) {
  const key = `${type}:${jid}`;
  void dbQuery(
    `INSERT INTO wa_loops (loop_key, loop_type, jid, text_arg, delay_ms, updated_at)
     VALUES ($1, $2, $3, $4, $5, $6)
     ON CONFLICT (loop_key) DO UPDATE SET
       text_arg = EXCLUDED.text_arg,
       delay_ms = EXCLUDED.delay_ms,
       updated_at = EXCLUDED.updated_at`,
    [key, type, jid, textArg, delayMs, Date.now()]
  ).catch((err) => console.error('saveLoopToDb warning:', err.message));
}

function deleteLoopFromDb(type, jid) {
  const key = `${type}:${jid}`;
  void dbQuery('DELETE FROM wa_loops WHERE loop_key = $1', [key]).catch(() => {});
}

function clearAllLoopsFromDb() {
  void dbQuery('DELETE FROM wa_loops').catch(() => {});
}

// ---------------- BULLETPROOF AUTO-RESUME LOOP ENGINE ----------------
const CS_EMOJIS = [
  '⚡', '🔥', '👑', '☠️', '💀', '😈', '⚔️', '🩸', '🖤', '💎',
  '🚀', '🎯', '💥', '⭐', '🌟', '✨', '🔱', '🛡️', '🕶️', '🎭',
  '🃏', '💣', '🧨', '⚠️', '🚨', '☢️', '☣️', '🧬', '🔮', '👁️',
  '🦇', '🐉', '🦅', '🦁', '🐺', '🐍', '🦂', '🕷️', '🧊', '☄️',
];

function buildGcncTemplates(baseName) {
  return [
    `⚡ 𝗙𝗢𝗥𝗕𝟭𝗗 𝗞𝗜𝗡𝗚 【 ${baseName} 】 ﷽﷽﷽`,
    `👑 ＦＯＲＢ１Ｄ ＫＩ𝗡Ｇ ꧅ ${baseName} ꧅ 𒐫𒐫𒐫`,
    `☠️ 𝐅𝐎𝐑𝐁𝟏𝐃 𝐊𝐈𝐍𝐆 ╳ ${baseName} ╳ 𒈙𒈙𒈙`,
  ].map((s) => s.slice(0, 100));
}

function buildRsTemplates(textMsg) {
  const clean = textMsg.replace(/\*/g, '');
  return [
    `╬═❖ 👑 *𝗙𝗢𝗥𝗕𝟭𝗗* 👑 ❖═╬ ➔ ☠️ 【 *${clean}* 】`,
    `█▓▒░ 👑 *𝗙𝗢𝗥𝗕𝟭𝗗 𝗞𝗜𝗡𝗚* ║ ➔ 🪓 *${clean}* ░▒▓█`,
    `⚡ ═❖ *𝗙𝗢𝗥𝗕𝟭𝗗 // 𝗥𝗦* ❖═ ⚡ ➔ 🔥 「 *${clean}* 」`,
    `☠️ ══╬ *𝗙𝗢𝗥𝗕𝟭𝗗 𝗘𝗠𝗣𝗜𝗥𝗘* ╬══ ➔ ⚔️ *${clean}* ⚔️`,
    `▓▓▓ 🔱 *𝗙𝗢𝗥𝗕𝟭𝗗 𝗢𝗡 𝗧𝗢𝗣* 🔱 ➔ 💀 ⟪ *${clean}* ⟫`,
  ];
}

function formatBigStackedCs(textMsg, emoji, targetLines = CS_STACK_LINES) {
  const row = `${textMsg} - ${emoji}`;
  const maxSafeLines = Math.max(8, Math.floor(3400 / (row.length + 2)));
  const count = Math.min(targetLines, maxSafeLines);
  return Array.from({ length: count }, () => row).join('\n\n');
}

function formatBigRs(templateLine, targetLines = RS_STACK_LINES) {
  const maxSafeLines = Math.max(6, Math.floor(3400 / (templateLine.length + 2)));
  const count = Math.min(targetLines, maxSafeLines);
  return Array.from({ length: count }, () => templateLine).join('\n\n');
}

function parseTextAndDelay(args, defaultMs, minMs, maxMs = 300_000) {
  let text = args.trim();
  let delayMs = defaultMs;

  const match = args.match(/^([\s\S]*?)\s+(\d+(?:\.\d+)?)(ms|s|m)?$/i);
  if (match) {
    const [, rawText, numStr, unit] = match;
    const u = (unit || 's').toLowerCase();
    const mult = u === 'm' ? 60_000 : u === 'ms' ? 1 : 1000;
    const rawMs = Math.round(parseFloat(numStr) * mult);
    delayMs = Math.max(minMs, Math.min(maxMs, rawMs));
    text = rawText.trim();
  }

  return { text, delayMs };
}

function stopLoopFromMap(map, type, jid, persistDelete = true) {
  const entry = map.get(jid);
  if (persistDelete) deleteLoopFromDb(type, jid);
  if (!entry) return false;
  entry.stopped = true;
  clearTimeout(entry.timer);
  map.delete(jid);
  return true;
}

const stopGcncLoop = (jid, persistDelete = true) => stopLoopFromMap(gcncLoops, 'gcnc', jid, persistDelete);
const stopCsLoop = (jid, persistDelete = true) => stopLoopFromMap(csLoops, 'cs', jid, persistDelete);
const stopRsLoop = (jid, persistDelete = true) => stopLoopFromMap(rsLoops, 'rs', jid, persistDelete);

function stopAllLoops(persistDelete = false) {
  for (const jid of [...gcncLoops.keys()]) stopGcncLoop(jid, persistDelete);
  for (const jid of [...csLoops.keys()]) stopCsLoop(jid, persistDelete);
  for (const jid of [...rsLoops.keys()]) stopRsLoop(jid, persistDelete);
  if (persistDelete) clearAllLoopsFromDb();
}

function startPriorityLoop({ map, type, jid, delayMs, label, runTick }) {
  stopLoopFromMap(map, type, jid, false);
  const state = { stopped: false, timer: null, inFlight: false, consecutiveErrors: 0 };
  map.set(jid, state);

  const schedule = (waitMs) => {
    if (state.stopped || isShuttingDown || isLoggedOut) return;
    clearTimeout(state.timer);
    state.timer = setTimeout(loopStep, Math.max(150, waitMs));
  };

  const loopStep = async () => {
    if (state.stopped || isShuttingDown || isLoggedOut) {
      stopLoopFromMap(map, type, jid, false);
      return;
    }

    // Auto-pause during any 428/515/408 disconnect and auto-resume once settled
    if (!isConnected || !activeSock || Date.now() < reconnectReadyAt) {
      schedule(1000);
      return;
    }

    // Priority lane: immediately yield whenever a command is active or just ran
    if (activeCommandCount > 0 || Date.now() < loopYieldUntil) {
      schedule(250);
      return;
    }

    const liveSock = activeSock;
    if (!liveSock || state.inFlight) {
      schedule(delayMs);
      return;
    }

    state.inFlight = true;
    const t0 = Date.now();
    let sendMs = 0;

    try {
      await runTick(liveSock, state);
      sendMs = Date.now() - t0;
      state.consecutiveErrors = 0;
    } catch (err) {
      sendMs = Date.now() - t0;
      const errMsg = String(err?.message || err || '');
      const isTransient =
        !isConnected ||
        /connection closed|timed out|stream errored|428|515|408|socket|precondition|not open|econnreset|enotfound/i.test(errMsg);

      // Never kill the loop on temporary WA drops — pause cleanly and auto-resume
      if (isTransient) {
        schedule(2000);
        return;
      }

      state.consecutiveErrors += 1;
      console.error(`${label} error:`, errMsg);
      if (state.consecutiveErrors >= 5) {
        state.inFlight = false;
        stopLoopFromMap(map, type, jid, true);
        if (isConnected && activeSock) {
          await sendPanel(activeSock, jid, null, hud('ALERT', `${label} AUTO-STOPPED`, [
            `REASON : ${errMsg.slice(0, 32) || '5 consecutive errors'}`,
          ], { icon: '⚠️', strike: true }), [], { human: false });
        }
        return;
      }
    } finally {
      state.inFlight = false;
    }

    // Adaptive backpressure so inbound commands stay instant even under heavy load
    const nextDelay = sendMs > 1200
      ? Math.max(delayMs, Math.min(2500, sendMs))
      : delayMs;
    schedule(nextDelay);
  };

  schedule(delayMs);
  return state;
}

function launchCsLoop(jid, textMsg, delayMs, persist = true) {
  if (persist) saveLoopToDb('cs', jid, textMsg, delayMs);
  let emojiDeck = shuffleArray(CS_EMOJIS);
  let idx = 0;

  startPriorityLoop({
    map: csLoops,
    type: 'cs',
    jid,
    delayMs,
    label: 'CS',
    runTick: async (liveSock) => {
      if (idx >= emojiDeck.length) {
        emojiDeck = shuffleArray(CS_EMOJIS, emojiDeck[emojiDeck.length - 1]);
        idx = 0;
      }
      const emoji = emojiDeck[idx++];
      const formatted = formatBigStackedCs(textMsg, emoji, CS_STACK_LINES);
      rememberPayload(formatted);
      const sent = await withTimeout(liveSock.sendMessage(jid, { text: formatted }), 8000);
      trackSent(sent);
    },
  });
}

function launchRsLoop(jid, textMsg, delayMs, persist = true) {
  if (persist) saveLoopToDb('rs', jid, textMsg, delayMs);
  const templates = buildRsTemplates(textMsg);
  let idx = 0;

  startPriorityLoop({
    map: rsLoops,
    type: 'rs',
    jid,
    delayMs,
    label: 'RS',
    runTick: async (liveSock) => {
      const line = templates[idx % templates.length];
      idx += 1;
      const formatted = formatBigRs(line, RS_STACK_LINES);
      rememberPayload(formatted);
      const sent = await withTimeout(liveSock.sendMessage(jid, { text: formatted }), 8000);
      trackSent(sent);
    },
  });
}

function launchGcncLoop(jid, baseName, delayMs, persist = true) {
  if (persist) saveLoopToDb('gcnc', jid, baseName, delayMs);
  const templates = buildGcncTemplates(baseName);
  let idx = 0;

  startPriorityLoop({
    map: gcncLoops,
    type: 'gcnc',
    jid,
    delayMs,
    label: 'GCNC',
    runTick: async (liveSock) => {
      const subject = templates[idx % templates.length];
      idx += 1;
      await withTimeout(liveSock.groupUpdateSubject(jid, subject), 8000);
    },
  });
}

async function restoreSavedLoops() {
  if (loopsRestored) return;
  loopsRestored = true;
  try {
    const { rows } = await dbQuery('SELECT loop_type, jid, text_arg, delay_ms FROM wa_loops');
    if (!rows.length) return;
    for (const row of rows) {
      const delay = Math.max(200, Math.min(300_000, Number(row.delay_ms) || 1000));
      if (row.loop_type === 'cs' && !csLoops.has(row.jid)) {
        launchCsLoop(row.jid, row.text_arg, delay, false);
      } else if (row.loop_type === 'rs' && !rsLoops.has(row.jid)) {
        launchRsLoop(row.jid, row.text_arg, delay, false);
      } else if (row.loop_type === 'gcnc' && !gcncLoops.has(row.jid)) {
        launchGcncLoop(row.jid, row.text_arg, Math.max(500, delay), false);
      }
    }
    console.log(`Auto-resumed ${rows.length} persistent loop(s) from Postgres.`);
  } catch (err) {
    loopsRestored = false;
    console.error('Loop auto-resume warning:', err.message);
  }
}

// ---------------- SINGLE-INIT RAM-FIRST POSTGRES AUTH STORE ----------------
async function getOrInitAuthStore() {
  if (authStore) return authStore;

  await dbQuery(`
    CREATE TABLE IF NOT EXISTS wa_auth (
      key_id TEXT PRIMARY KEY,
      value TEXT NOT NULL
    )
  `);

  const { rows } = await dbQuery('SELECT key_id, value FROM wa_auth');
  const mem = new Map(rows.map((r) => [r.key_id, r.value]));

  const credsRaw = mem.get('creds');
  let creds = credsRaw ? JSON.parse(credsRaw, BufferJSON.reviver) : initAuthCreds();

  const pendingUpserts = new Map();
  const pendingDeletes = new Set();
  let flushTimer = null;
  let flushing = false;

  const flushToDb = async () => {
    if (flushing) return;
    if (!pendingUpserts.size && !pendingDeletes.size) return;

    flushing = true;
    const upserts = [...pendingUpserts.entries()];
    const deletes = [...pendingDeletes];
    pendingUpserts.clear();
    pendingDeletes.clear();

    try {
      if (upserts.length) {
        await dbQuery(
          `INSERT INTO wa_auth (key_id, value)
           SELECT k, v FROM UNNEST($1::text[], $2::text[]) AS t(k, v)
           ON CONFLICT (key_id) DO UPDATE SET value = EXCLUDED.value`,
          [upserts.map(([k]) => k), upserts.map(([, v]) => v)]
        );
      }
      if (deletes.length) {
        await dbQuery('DELETE FROM wa_auth WHERE key_id = ANY($1::text[])', [deletes]);
      }
    } catch (err) {
      console.error('Auth background flush warning:', err.message);
      for (const [k, v] of upserts) {
        if (!pendingUpserts.has(k) && !pendingDeletes.has(k)) pendingUpserts.set(k, v);
      }
      for (const k of deletes) {
        if (!pendingUpserts.has(k)) pendingDeletes.add(k);
      }
    } finally {
      flushing = false;
      if (pendingUpserts.size || pendingDeletes.size) scheduleFlush();
    }
  };

  const scheduleFlush = () => {
    if (flushTimer || isShuttingDown) return;
    const interval = hasActiveLoops() ? 2500 : 1200;
    flushTimer = setTimeout(() => {
      flushTimer = null;
      void flushToDb();
    }, interval);
  };

  flushAuthNow = async () => {
    if (flushTimer) {
      clearTimeout(flushTimer);
      flushTimer = null;
    }
    await flushToDb();
  };

  const saveCreds = async () => {
    const serialized = JSON.stringify(creds, BufferJSON.replacer);
    mem.set('creds', serialized);
    pendingDeletes.delete('creds');
    pendingUpserts.set('creds', serialized);
    scheduleFlush();
  };

  const keys = {
    get: async (type, ids) => {
      const data = {};
      for (const id of ids) {
        const raw = mem.get(`${type}-${id}`);
        if (raw) {
          let parsed = JSON.parse(raw, BufferJSON.reviver);
          if (type === 'app-state-sync-key' && parsed) {
            parsed = proto.Message.AppStateSyncKeyData.fromObject(parsed);
          }
          data[id] = parsed;
        }
      }
      return data;
    },
    set: async (data) => {
      for (const category in data) {
        for (const id in data[category]) {
          const val = data[category][id];
          const keyId = `${category}-${id}`;
          if (val) {
            const serialized = JSON.stringify(val, BufferJSON.replacer);
            mem.set(keyId, serialized);
            pendingDeletes.delete(keyId);
            pendingUpserts.set(keyId, serialized);
          } else {
            mem.delete(keyId);
            pendingUpserts.delete(keyId);
            pendingDeletes.add(keyId);
          }
        }
      }
      scheduleFlush();
    },
  };

  const signalKeyStore = makeCacheableSignalKeyStore(keys, logger);

  const clearAuth = async () => {
    if (flushTimer) {
      clearTimeout(flushTimer);
      flushTimer = null;
    }
    pendingUpserts.clear();
    pendingDeletes.clear();
    mem.clear();
    creds = initAuthCreds();
    authStore.state.creds = creds;
    await dbQuery('DELETE FROM wa_auth');
  };

  authStore = {
    state: { creds, keys: signalKeyStore },
    saveCreds,
    clearAuth,
  };
  return authStore;
}

// ---------------- MESSAGE EXTRACTION & REAL-USER ENGINE ----------------
function cacheMessage(id, message) {
  if (!id || !message) return;
  msgCache.set(id, { msg: message, ts: Date.now() });
  if (msgCache.size > 550) msgCache.delete(msgCache.keys().next().value);
}

function markProcessed(id) {
  if (!id) return false;
  const now = Date.now();
  const existing = processedIds.get(id);
  if (existing && now < existing) return false;
  processedIds.set(id, now + 120_000);
  if (processedIds.size > 1600) processedIds.delete(processedIds.keys().next().value);
  return true;
}

function payloadFingerprint(text) {
  if (!text) return '';
  return `${text.length}:${text.slice(0, 64)}:${text.slice(-24)}`;
}

function rememberPayload(text) {
  const fp = payloadFingerprint(text);
  if (!fp) return;
  recentBotPayloads.set(fp, Date.now() + 8000);
  if (recentBotPayloads.size > 250) recentBotPayloads.delete(recentBotPayloads.keys().next().value);
}

function isRecentBotPayload(text) {
  const fp = payloadFingerprint(text);
  const exp = recentBotPayloads.get(fp);
  if (!exp) return false;
  if (Date.now() >= exp) {
    recentBotPayloads.delete(fp);
    return false;
  }
  return true;
}

function isBotSentId(id) {
  if (!id) return false;
  const exp = botSentIds.get(id);
  if (!exp) return false;
  if (Date.now() >= exp) {
    botSentIds.delete(id);
    return false;
  }
  return true;
}

function extractTimestampMs(msg) {
  const ts = msg?.messageTimestamp;
  if (!ts) return 0;
  if (typeof ts === 'number') return ts * 1000;
  if (typeof ts === 'string') return Number(ts) * 1000;
  if (typeof ts.toNumber === 'function') return ts.toNumber() * 1000;
  if (typeof ts.low === 'number') return ts.low * 1000;
  return Number(ts) * 1000 || 0;
}

function unwrapMessage(raw) {
  let m = raw;
  for (let depth = 0; depth < 5 && m; depth++) {
    if (m.ephemeralMessage?.message) m = m.ephemeralMessage.message;
    else if (m.viewOnceMessage?.message) m = m.viewOnceMessage.message;
    else if (m.viewOnceMessageV2?.message) m = m.viewOnceMessageV2.message;
    else if (m.viewOnceMessageV2Extension?.message) m = m.viewOnceMessageV2Extension.message;
    else if (m.documentWithCaptionMessage?.message) m = m.documentWithCaptionMessage.message;
    else if (m.editedMessage?.message) m = m.editedMessage.message;
    else break;
  }
  return m || null;
}

function extractText(msg) {
  const m = unwrapMessage(msg.message);
  if (!m) return '';
  return (
    m.conversation ||
    m.extendedTextMessage?.text ||
    m.imageMessage?.caption ||
    m.videoMessage?.caption ||
    m.documentMessage?.caption ||
    ''
  );
}

function extractContext(msg) {
  const m = unwrapMessage(msg.message);
  if (!m) return null;
  return (
    m.extendedTextMessage?.contextInfo ||
    m.imageMessage?.contextInfo ||
    m.videoMessage?.contextInfo ||
    m.documentMessage?.contextInfo ||
    null
  );
}

function extractQuotedText(ctx) {
  const q = unwrapMessage(ctx?.quotedMessage);
  if (!q) return '';
  return (
    q.conversation ||
    q.extendedTextMessage?.text ||
    q.imageMessage?.caption ||
    q.videoMessage?.caption ||
    ''
  );
}

function getExplicitTargetJid(msg, chatJid, isGroup) {
  const ctx = extractContext(msg);
  if (ctx?.mentionedJid?.length) return normalizeId(ctx.mentionedJid[0]);
  if (ctx?.participant) return normalizeId(ctx.participant);
  if (!isGroup) return normalizeId(chatJid);
  return '';
}

function getTargetJid(msg, chatJid, sock, isGroup) {
  const explicit = getExplicitTargetJid(msg, chatJid, isGroup);
  if (explicit) return explicit;
  return normalizeId(msg.key.participant || sock.user?.id || chatJid);
}

function trackSent(sent) {
  if (sent?.key?.id) {
    botSentIds.set(sent.key.id, Date.now() + 60_000);
    cacheMessage(sent.key.id, sent.message);
    if (botSentIds.size > 650) botSentIds.delete(botSentIds.keys().next().value);
  }
}

async function simulateHumanTyping(sock, jid, readKey = null) {
  try {
    if (readKey && !readKey.fromMe) {
      await sock.readMessages([readKey]).catch(() => {});
    }
    await sock.sendPresenceUpdate('composing', jid).catch(() => {});
    await sleep(randInt(320, 620));
  } catch {}
}

async function clearTyping(sock, jid) {
  await sock.sendPresenceUpdate('paused', jid).catch(() => {});
}

async function sendPanel(sock, jid, quoted, text, mentions = [], opts = {}) {
  const liveSock = sock || activeSock;
  if (!liveSock) return null;

  const { human = false, readKey = null } = opts;
  const cleanMentions = [...new Set(mentions.map(normalizeId).filter(Boolean))];
  const payload = cleanMentions.length ? { text, mentions: cleanMentions } : { text };

  rememberPayload(text);

  if (human) {
    await simulateHumanTyping(liveSock, jid, readKey);
  } else if (readKey && !readKey.fromMe) {
    liveSock.readMessages([readKey]).catch(() => {});
  }

  let sent = null;
  try {
    sent = await withTimeout(liveSock.sendMessage(jid, payload, quoted ? { quoted } : undefined), 10_000);
  } catch (err) {
    try {
      sent = await withTimeout(liveSock.sendMessage(jid, payload), 10_000);
    } catch (err2) {
      console.error('sendPanel failed:', err2?.message || err?.message);
    }
  } finally {
    if (human) await clearTyping(liveSock, jid);
  }

  trackSent(sent);
  return sent;
}

async function editPanel(sock, jid, key, text, mentions = []) {
  const liveSock = sock || activeSock;
  if (!liveSock) return null;

  const cleanMentions = [...new Set(mentions.map(normalizeId).filter(Boolean))];
  const payload = cleanMentions.length
    ? { text, edit: key, mentions: cleanMentions }
    : { text, edit: key };

  rememberPayload(text);

  let sent = null;
  try {
    if (!key) throw new Error('Missing message key for edit');
    sent = await withTimeout(liveSock.sendMessage(jid, payload), 10_000);
  } catch {
    sent = await sendPanel(liveSock, jid, null, text, cleanMentions, { human: false });
  }
  trackSent(sent);
  return sent;
}

function formatUptime(ms) {
  const s = Math.max(0, Math.floor(ms / 1000));
  const m = Math.floor(s / 60);
  const h = Math.floor(m / 60);
  return `${h}h ${m % 60}m ${s % 60}s`;
}

async function getGroupMeta(sock, jid, force = false) {
  const cached = groupCache.get(jid);
  if (!force && cached && Date.now() - cached.ts < 60_000) return cached.meta;
  const meta = await withTimeout(sock.groupMetadata(jid), 10_000);
  groupCache.set(jid, { meta, ts: Date.now() });
  if (groupCache.size > 220) groupCache.delete(groupCache.keys().next().value);
  return meta;
}

const VERDICTS = [
  ['CERTIFIED', 'Cleared by FORB1D High Command.'],
  ['SUSPECT', 'Target placed under surveillance.'],
  ['GUILTY', 'Caught lacking in 4K. Denied.'],
  ['ELITE', 'Rare W detected. Respect +100.'],
  ['NPC MODE', 'Default dialogue tree detected.'],
  ['MENACE', 'High threat level. Proceed slow.'],
  ['COPIUM', 'Heavy cope detected in sector.'],
];

const EIGHT_BALL = [
  'LOCKED IN — 100% YES.',
  'SIGNALS POINT TO YES.',
  'ODDS FAVOR IT. PROCEED.',
  'SIGNAL UNCLEAR — ASK LATER.',
  'LOW PROBABILITY. PASS.',
  'HARD NO. ABORT MISSION.',
  'FORB1D ENGINE: ABSOLUTELY NOT.',
];

// ---------------- SYNC 0ms PRE-PASS FOR KILL SWITCHES ----------------
function syncKillPrepass(msg) {
  if (!msg?.message || !msg?.key?.remoteJid) return null;
  const jid = msg.key.remoteJid;
  if (jid === 'status@broadcast') return null;
  if (isBotSentId(msg.key.id)) return null;

  const isGroup = jid.endsWith('@g.us');
  const isOwner = Boolean(msg.key.fromMe);
  if (!isOwner && !isGrantedSender(msg, jid, isGroup)) return null;

  const body = extractText(msg).trim();
  if (!body.startsWith(PREFIX)) return null;

  const firstSpace = body.indexOf(' ');
  const cmd = (firstSpace === -1 ? body.slice(PREFIX.length) : body.slice(PREFIX.length, firstSpace)).trim().toLowerCase();

  if (cmd === 'uncs') return { cmd, cs: stopCsLoop(jid, true) };
  if (cmd === 'unrs') return { cmd, rs: stopRsLoop(jid, true) };
  if (cmd === 'ungcnc' && isGroup) return { cmd, gcnc: stopGcncLoop(jid, true) };
  if (cmd === 'stopall') {
    return {
      cmd,
      cs: stopCsLoop(jid, true),
      rs: stopRsLoop(jid, true),
      gcnc: stopGcncLoop(jid, true),
    };
  }
  return null;
}

// ---------------- NON-BLOCKING PRIORITY COMMAND HANDLER ----------------
async function handleMessage(sock, msg, upsertType, preKilled = null) {
  let claimedPriority = false;

  try {
    if (!msg?.message || !msg?.key?.remoteJid) return;
    if (msg.key.remoteJid === 'status@broadcast') return;

    cacheMessage(msg.key.id, msg.message);
    if (!markProcessed(msg.key.id)) return;
    if (isBotSentId(msg.key.id)) return;

    if (upsertType === 'append') {
      const msgMs = extractTimestampMs(msg);
      if (!msgMs || msgMs < startTime - 5000 || Date.now() - msgMs > 25_000) return;
    }

    const jid = msg.key.remoteJid;
    const isGroup = jid.endsWith('@g.us');
    const isOwner = Boolean(msg.key.fromMe);
    const isGranted = !isOwner && isGrantedSender(msg, jid, isGroup);

    if (!isOwner && !isGranted) return;

    const body = extractText(msg).trim();
    if (!body.startsWith(PREFIX)) return;
    if (isRecentBotPayload(body)) return;

    const firstSpace = body.indexOf(' ');
    const cmd = (firstSpace === -1 ? body.slice(PREFIX.length) : body.slice(PREFIX.length, firstSpace)).trim().toLowerCase();
    if (!cmd) return;

    const args = firstSpace === -1 ? '' : body.slice(firstSpace + 1).trim();
    const chatType = isGroup ? 'GROUP' : 'DM';
    const ctx = extractContext(msg);
    const readKey = isOwner ? null : msg.key;
    const roleLabel = isOwner ? 'OWNER' : 'GRANTED';
    const humanFun = isGranted;

    activeCommandCount += 1;
    claimedPriority = true;

    if (isGranted) {
      const actorKey = getSenderIds(msg, jid, isGroup)[0] || jid;
      const lastAt = userCooldowns.get(actorKey) || 0;
      if (Date.now() - lastAt < GRANTED_COOLDOWN_MS) return;
      userCooldowns.set(actorKey, Date.now());
    }

    const OWNER_ONLY = new Set(['grant', 'revoke', 'ungrant', 'grants', 'del']);
    if (OWNER_ONLY.has(cmd) && !isOwner) {
      await sendPanel(
        sock,
        jid,
        msg,
        hud('LOCKED', 'ACCESS DENIED', [
          `CMD    : ^${cmd}`,
          `REASON : OWNER CLEARANCE ONLY`,
        ], { icon: '⛔', sub: 'SECURITY GATE', strike: true }),
        [],
        { human: false, readKey }
      );
      return;
    }

    // ---------- PRIORITY INSTANT STOP COMMANDS ----------
    if (cmd === 'uncs') {
      const stopped = preKilled ? preKilled.cs : stopCsLoop(jid, true);
      await sendPanel(sock, jid, msg, hud('LOOPS', 'CS LOOP HALTED', [
        `STATUS : ${stopped ? 'STOPPED IMMEDIATELY' : 'NO ACTIVE LOOP'}`,
      ], { icon: '🛑', sub: '0ms KILL SWITCH', strike: stopped }), [], { human: false, readKey });
      return;
    }

    if (cmd === 'unrs') {
      const stopped = preKilled ? preKilled.rs : stopRsLoop(jid, true);
      await sendPanel(sock, jid, msg, hud('LOOPS', 'RS LOOP HALTED', [
        `STATUS : ${stopped ? 'STOPPED IMMEDIATELY' : 'NO ACTIVE LOOP'}`,
      ], { icon: '🛑', sub: '0ms KILL SWITCH', strike: stopped }), [], { human: false, readKey });
      return;
    }

    if (cmd === 'ungcnc') {
      if (!isGroup) {
        await sendPanel(sock, jid, msg, hud('GROUP', 'GROUP ONLY', ['Run ^ungcnc inside a GC.'], { icon: '🛡️' }), [], { human: false, readKey });
        return;
      }
      const stopped = preKilled ? preKilled.gcnc : stopGcncLoop(jid, true);
      await sendPanel(sock, jid, msg, hud('LOOPS', 'GCNC HALTED', [
        `STATUS : ${stopped ? 'STOPPED IMMEDIATELY' : 'NO ACTIVE LOOP'}`,
      ], { icon: '🛑', sub: '0ms KILL SWITCH', strike: stopped }), [], { human: false, readKey });
      return;
    }

    if (cmd === 'stopall') {
      const s1 = preKilled ? preKilled.cs : stopCsLoop(jid, true);
      const s2 = preKilled ? preKilled.rs : stopRsLoop(jid, true);
      const s3 = preKilled ? preKilled.gcnc : stopGcncLoop(jid, true);
      await sendPanel(sock, jid, msg, hud('LOOPS', 'ALL LOOPS HALTED', [
        `CS   : ${s1 ? 'STOPPED' : 'IDLE'}`,
        `RS   : ${s2 ? 'STOPPED' : 'IDLE'}`,
        `GCNC : ${s3 ? 'STOPPED' : 'IDLE'}`,
      ], { icon: '🛑', sub: '0ms MASTER KILL', strike: s1 || s2 || s3 }), [], { human: false, readKey });
      return;
    }

    // ---------- ACCESS CONTROL (OWNER ONLY) ----------
    if (cmd === 'grant') {
      const target = getExplicitTargetJid(msg, jid, isGroup);
      if (!target) {
        await sendPanel(sock, jid, msg, hud('ACCESS', 'GRANT USAGE', [
          '^grant @user (or reply)',
          'In DM: just type ^grant',
        ], { icon: '🔐' }));
        return;
      }
      const linkedIds = await resolveAllIdsForTarget(sock, jid, isGroup, target);
      await addGrantIds(linkedIds);
      const text = hud('ACCESS', 'CLEARANCE GRANTED', [
        `STATUS : AUTHORIZED`,
        `SCOPE  : ALL ^ COMMANDS`,
        `LINKED : ${linkedIds.length} ID(s) (GC + DM)`,
        `REVOKE : ^revoke @user`,
      ], { icon: '🔓', sub: 'OPERATOR PROMOTED', footer: `Operator: ${jidTag(target)}` });
      await sendPanel(sock, jid, msg, text, [target]);

    } else if (cmd === 'revoke' || cmd === 'ungrant') {
      if (args.toLowerCase() === 'all') {
        const cleared = await clearAllGrants();
        await sendPanel(sock, jid, msg, hud('ACCESS', 'ALL GRANTS WIPED', [
          `REMOVED : ${cleared} ID(s)`,
          `MODE    : OWNER ONLY`,
        ], { icon: '🔒', sub: 'LOCKDOWN', strike: true }));
        return;
      }
      const target = getExplicitTargetJid(msg, jid, isGroup);
      if (!target) {
        await sendPanel(sock, jid, msg, hud('ACCESS', 'REVOKE USAGE', [
          '^revoke @user (or reply)',
          '^revoke all   (wipe all)',
        ], { icon: '🔒' }));
        return;
      }
      const linkedIds = await resolveAllIdsForTarget(sock, jid, isGroup, target);
      const removed = await removeGrantIds(linkedIds);
      const text = hud('ACCESS', 'CLEARANCE REVOKED', [
        `STATUS : ${removed ? 'REMOVED' : 'NOT ON LIST'}`,
      ], { icon: '🔒', sub: 'ACCESS TERMINATED', strike: Boolean(removed), footer: `Target: ${jidTag(target)}` });
      await sendPanel(sock, jid, msg, text, [target]);

    } else if (cmd === 'grants') {
      const list = [...grantedUsers];
      if (!list.length) {
        await sendPanel(sock, jid, msg, hud('ACCESS', 'OPERATOR ROSTER', ['NONE — OWNER ONLY MODE'], { icon: '🔐' }));
        return;
      }
      const formatted = list.slice(0, 20).map((id, i) => `> \`${i + 1}.\` ${jidTag(id)}`).join('\n');
      const text = [
        `╬═❖ 🔐 *𝗙𝗢𝗥𝗕𝟭𝗗* // \`ACCESS\` ❖═╬`,
        `> *GRANTED OPERATORS*  _(${list.length} IDs)_`,
        `━━━━━━━━━━━━━━━`,
        formatted,
        `━━━━━━━━━━━━━━━`,
        `_█▓▒░ 👑 FORB1D SYSTEM ░▒▓█_`,
      ].join('\n');
      await sendPanel(sock, jid, msg, text, list.slice(0, 20));

    // ---------- CORE ----------
    } else if (cmd === 'panel' || cmd === 'help') {
      await sendPanel(sock, jid, msg, buildCommandShowcase(chatType, roleLabel), [], { human: false, readKey });

    } else if (cmd === 'ping') {
      const t0 = Date.now();
      const sent = await sendPanel(
        sock,
        jid,
        msg,
        `╬═❖ ⚡ *𝗙𝗢𝗥𝗕𝟭𝗗* // \`PING\` ❖═╬\n> _MEASURING LIVE WS RTT..._`,
        [],
        { human: false }
      );
      const rtt = Date.now() - t0;
      const rating = rtt < 180 ? 'ELITE' : rtt < 380 ? 'FAST' : 'STABLE';
      const sigPct = rtt < 150 ? 100 : rtt < 300 ? 80 : rtt < 500 ? 60 : 40;
      const text = hud('CORE', 'LATENCY TELEMETRY', [
        `WS RTT : ${rtt} ms`,
        `SIGNAL : ${bar(sigPct, 8)}`,
        `TIER   : ${rating}`,
        `ENGINE : v5.0 ZERO-LEAK`,
      ], { icon: '⚡', sub: `${chatType} • ${roleLabel}` });
      await editPanel(sock, jid, sent?.key, text);

    } else if (cmd === 'alive') {
      const mem = process.memoryUsage();
      const rssMb = (mem.rss / 1024 / 1024).toFixed(1);
      const heapMb = (mem.heapUsed / 1024 / 1024).toFixed(1);
      const text = hud('CORE', 'SYSTEM ONLINE', [
        `STATUS : ACTIVE (v5.0 ZERO-LEAK)`,
        `AUTH   : SINGLE-INIT RAM + PG`,
        `GRANTS : ${grantedUsers.size} ID(s)`,
        `LOOPS  : CS(${csLoops.size}) RS(${rsLoops.size}) GC(${gcncLoops.size})`,
        `RECON  : ${totalReconnects} auto-healed`,
        `MEM    : ${rssMb}MB RSS / ${heapMb}MB HEAP`,
        `UPTIME : ${formatUptime(Date.now() - startTime)}`,
      ], { icon: '👑', sub: 'RAILWAY 24/7 NODE' });
      await sendPanel(sock, jid, msg, text, [], { human: false, readKey });

    } else if (cmd === 'uptime') {
      const text = hud('CORE', 'SESSION RUNTIME', [
        `UPTIME : ${formatUptime(Date.now() - startTime)}`,
        `RECON  : ${totalReconnects} reconnect(s)`,
        `MODE   : 24/7 AUTO-RESUME`,
      ], { icon: '⏱️', sub: 'CLOCK TELEMETRY' });
      await sendPanel(sock, jid, msg, text, [], { human: false, readKey });

    // ---------- FUN (DM + GC) ----------
    } else if (cmd === 'vibe') {
      const target = getTargetJid(msg, jid, sock, isGroup);
      const aura = Math.floor(Math.random() * 101);
      const iq = Math.floor(Math.random() * 75) + 75;
      const rank = aura >= 85 ? 'APEX' : aura >= 60 ? 'SOLID' : aura >= 35 ? 'MID' : 'COOKED';
      const text = hud('SCAN', 'VIBE TELEMETRY', [
        `AURA  : ${bar(aura, 8)}`,
        `BRAIN : ${iq} IQ`,
        `CLASS : ${rank}`,
      ], { icon: '🔮', sub: 'BIO-METRIC CHECK', footer: `Target: ${jidTag(target)}` });
      await sendPanel(sock, jid, msg, text, [target], { human: humanFun, readKey });

    } else if (cmd === 'judge') {
      const target = getTargetJid(msg, jid, sock, isGroup);
      const subject = args || extractQuotedText(ctx) || 'Target behavior';
      const [verdict, note] = VERDICTS[Math.floor(Math.random() * VERDICTS.length)];
      const text = hud('COURT', 'FORB1D TRIBUNAL', [
        `CASE    : ${subject.slice(0, 26)}`,
        `VERDICT : ${verdict}`,
        `NOTE    : ${note}`,
      ], { icon: '⚖️', sub: 'HIGH COMMAND RULING', footer: `Subject: ${jidTag(target)}` });
      await sendPanel(sock, jid, msg, text, [target], { human: humanFun, readKey });

    } else if (cmd === 'rate') {
      const subject = args || extractQuotedText(ctx) || 'this';
      const score = Math.floor(Math.random() * 101);
      const tier = score >= 85 ? 'S-TIER' : score >= 65 ? 'A-TIER' : score >= 40 ? 'B-TIER' : 'F-TIER';
      const text = hud('RATE', 'RATING ENGINE', [
        `ITEM  : ${subject.slice(0, 26)}`,
        `SCORE : ${bar(score, 8)}`,
        `TIER  : ${tier}`,
      ], { icon: '🎯', sub: 'PRECISION METER' });
      await sendPanel(sock, jid, msg, text, [], { human: humanFun, readKey });

    } else if (cmd === 'hack') {
      const target = getTargetJid(msg, jid, sock, isGroup);
      const tag = jidTag(target);
      const sent = await sendPanel(
        sock,
        jid,
        msg,
        hud('BREACH', 'INJECTING PAYLOAD', [
          `STAGE : [1/3] LOCATING NODE`,
          `LOAD  : ${bar(30, 10)}`,
        ], { icon: '☠️', sub: 'SIMULATOR', footer: `Target: ${tag}` }),
        [target],
        { human: humanFun, readKey }
      );
      await sleep(950);
      await editPanel(
        activeSock,
        jid,
        sent?.key,
        hud('BREACH', 'BYPASSING FIREWALL', [
          `STAGE : [2/3] DUMPING LOGS`,
          `LOAD  : ${bar(75, 10)}`,
        ], { icon: '☠️', sub: 'SIMULATOR', footer: `Target: ${tag}` }),
        [target]
      );
      await sleep(950);
      const results = [
        '98% chance leaves people on read.',
        'History: 99% memes, 1% work.',
        'Main character syndrome found.',
        'Firewall weak — certified NPC.',
      ];
      const pick = results[Math.floor(Math.random() * results.length)];
      await editPanel(
        activeSock,
        jid,
        sent?.key,
        hud('BREACH', 'SYSTEM COMPROMISED', [
          `LOAD   : ${bar(100, 10)}`,
          `STATUS : OWNED (SIM)`,
          `INTEL  : ${pick}`,
        ], { icon: '💀', sub: 'BREACH COMPLETE', footer: `Target: ${tag}` }),
        [target]
      );

    } else if (cmd === 'type') {
      if (!args) {
        await sendPanel(sock, jid, msg, hud('TYPE', 'USAGE', ['^type <short message>'], { icon: '⌨️' }), [], { readKey });
        return;
      }
      const clean = args.slice(0, 80);
      const sent = await sendPanel(
        sock,
        jid,
        msg,
        hud('DECODE', 'CIPHER STREAM', [`DATA : ████████████`, `SYNC : ${bar(25, 8)}`], { icon: '🧬' }),
        [],
        { readKey }
      );
      const mid = Math.max(1, Math.floor(clean.length / 2));
      await sleep(750);
      await editPanel(
        activeSock,
        jid,
        sent?.key,
        hud('DECODE', 'CIPHER STREAM', [`DATA : ${clean.slice(0, mid)}_`, `SYNC : ${bar(65, 8)}`], { icon: '🧬' })
      );
      await sleep(750);
      const finalCard = [
        `╬═❖ ⚡ *𝗙𝗢𝗥𝗕𝟭𝗗* // \`BROADCAST\` ❖═╬`,
        `> *${clean}*`,
        `_█▓▒░ 👑 FORB1D SYSTEM ░▒▓█_`,
      ].join('\n');
      await editPanel(activeSock, jid, sent?.key, finalCard);

    } else if (cmd === '8ball') {
      if (!args) {
        await sendPanel(sock, jid, msg, hud('ORACLE', 'USAGE', ['^8ball <your question>'], { icon: '🎱' }), [], { readKey });
        return;
      }
      const ans = EIGHT_BALL[Math.floor(Math.random() * EIGHT_BALL.length)];
      const text = hud('ORACLE', 'FORB1D PREDICTION', [
        `Q : ${args.slice(0, 30)}`,
        `A : ${ans}`,
      ], { icon: '🎱', sub: 'FATE ENGINE' });
      await sendPanel(sock, jid, msg, text, [], { human: humanFun, readKey });

    } else if (cmd === 'coin') {
      const side = Math.random() < 0.5 ? 'HEADS' : 'TAILS';
      await sendPanel(sock, jid, msg, hud('RNG', 'COIN FLIP', [
        `RESULT : ${side}`,
        `ODDS   : 50 / 50`,
      ], { icon: '🪙', sub: 'INSTANT DRAW' }), [], { human: humanFun, readKey });

    } else if (cmd === 'roll') {
      const max = Math.min(1000, Math.max(2, parseInt(args, 10) || 6));
      const val = Math.floor(Math.random() * max) + 1;
      await sendPanel(sock, jid, msg, hud('RNG', 'DICE ENGINE', [
        `RANGE  : 1 - ${max}`,
        `ROLLED : ${val}`,
      ], { icon: '🎲', sub: 'INSTANT DRAW' }), [], { human: humanFun, readKey });

    } else if (cmd === 'mock') {
      const src = args || extractQuotedText(ctx);
      if (!src) {
        await sendPanel(sock, jid, msg, hud('MOCK', 'USAGE', ['Reply with ^mock or ^mock <txt>'], { icon: '🎭' }), [], { readKey });
        return;
      }
      const mocked = [...src]
        .map((ch, i) => (i % 2 ? ch.toUpperCase() : ch.toLowerCase()))
        .join('');
      const card = [
        `╬═❖ 🎭 *𝗙𝗢𝗥𝗕𝟭𝗗* // \`MOCK\` ❖═╬`,
        `> *${mocked}*`,
        `_█▓▒░ 👑 FORB1D SYSTEM ░▒▓█_`,
      ].join('\n');
      await sendPanel(sock, jid, msg, card, [], { human: humanFun, readKey });

    } else if (cmd === 'react') {
      const emoji = args.split(/\s+/)[0] || '🔥';
      if (!ctx?.stanzaId) {
        await sendPanel(sock, jid, msg, hud('REACT', 'USAGE', ['Reply to any msg: ^react 🔥'], { icon: '🔥' }), [], { readKey });
        return;
      }
      const selfBare = normalizeId(sock.user?.id).split('@')[0];
      const quotedBare = normalizeId(ctx.participant || '').split('@')[0];
      const reactKey = {
        remoteJid: jid,
        id: ctx.stanzaId,
        fromMe: Boolean(quotedBare && quotedBare === selfBare),
      };
      if (isGroup && ctx.participant) reactKey.participant = ctx.participant;
      await sock.sendMessage(jid, { react: { text: emoji, key: reactKey } });

    // ---------- AUTO-RESUME LOOPS (^cs, ^rs, ^gcnc) ----------
    } else if (cmd === 'cs') {
      const parsed = parseTextAndDelay(args, 1000, 200);
      const textMsg = parsed.text.slice(0, 120);
      const delayMs = parsed.delayMs;

      if (!textMsg) {
        await sendPanel(sock, jid, msg, hud('LOOPS', 'CS USAGE', [
          '^cs <text> [delay]',
          'Ex: ^cs hello test 0.5',
          'Stop: ^uncs',
        ], { icon: '🔥' }), [], { human: false, readKey });
        return;
      }

      await sendPanel(sock, jid, msg, hud('LOOPS', 'CS ENGINE ARMED', [
        `MSG   : ${textMsg.slice(0, 26)}`,
        `DELAY : ${(delayMs / 1000).toFixed(2)}s (AUTO-RESUME)`,
        `SIZE  : ${CS_STACK_LINES}x SPACED STACK`,
        `STOP  : ^uncs  |  ^stopall`,
      ], { icon: '🔥', sub: `BY ${roleLabel}` }), [], { human: false, readKey });

      launchCsLoop(jid, textMsg, delayMs, true);

    } else if (cmd === 'rs') {
      const parsed = parseTextAndDelay(args, 1000, 200);
      const textMsg = parsed.text.slice(0, 80);
      const delayMs = parsed.delayMs;

      if (!textMsg) {
        await sendPanel(sock, jid, msg, hud('LOOPS', 'RS USAGE', [
          '^rs <text> [delay]',
          'Ex: ^rs FORB1D ON TOP 0.5',
          'Stop: ^unrs',
        ], { icon: '👑' }), [], { human: false, readKey });
        return;
      }

      await sendPanel(sock, jid, msg, hud('LOOPS', 'RS ENGINE ARMED', [
        `MSG   : ${textMsg.slice(0, 26)}`,
        `DELAY : ${(delayMs / 1000).toFixed(2)}s (AUTO-RESUME)`,
        `STYLE : 5 FORB1D HUDs (${RS_STACK_LINES}x)`,
        `STOP  : ^unrs  |  ^stopall`,
      ], { icon: '👑', sub: `BY ${roleLabel}` }), [], { human: false, readKey });

      launchRsLoop(jid, textMsg, delayMs, true);

    } else if (cmd === 'gcnc') {
      if (!isGroup) {
        await sendPanel(sock, jid, msg, hud('GROUP', 'GROUP ONLY', ['Run ^gcnc <text> [sec] in a GC.'], { icon: '🛡️' }), [], { human: false, readKey });
        return;
      }

      const parsed = parseTextAndDelay(args, 1000, 500);
      const baseName = parsed.text.slice(0, 40);
      const delayMs = parsed.delayMs;

      if (!baseName) {
        await sendPanel(sock, jid, msg, hud('LOOPS', 'GCNC USAGE', [
          '^gcnc <text> [delay]',
          'Ex: ^gcnc test 1',
          'Stop: ^ungcnc',
        ], { icon: '⚡' }), [], { human: false, readKey });
        return;
      }

      await sendPanel(sock, jid, msg, hud('LOOPS', 'GCNC ENGINE ARMED', [
        `BASE  : ${baseName}`,
        `DELAY : ${(delayMs / 1000).toFixed(2)}s (AUTO-RESUME)`,
        `TEMPL : 3 FORB1D KING`,
        `STOP  : ^ungcnc  |  ^stopall`,
      ], { icon: '⚡', sub: `BY ${roleLabel}` }), [], { human: false, readKey });

      launchGcncLoop(jid, baseName, delayMs, true);

    // ---------- GROUP OPS ----------
    } else if (cmd === 'gcinfo') {
      if (!isGroup) {
        await sendPanel(sock, jid, msg, hud('GROUP', 'GROUP ONLY', ['Run ^gcinfo inside a GC.'], { icon: '🛡️' }), [], { readKey });
        return;
      }
      const meta = await getGroupMeta(sock, jid);
      const admins = meta.participants.filter((p) => p.admin).length;
      const created = meta.creation
        ? new Date(meta.creation * 1000).toISOString().slice(0, 10)
        : 'N/A';
      const text = hud('GROUP', 'SECTOR INTEL', [
        `NAME    : ${meta.subject.slice(0, 24)}`,
        `MEMBERS : ${meta.participants.length}`,
        `ADMINS  : ${admins}`,
        `CREATED : ${created}`,
        `DESC    : ${(meta.desc || 'None').slice(0, 26)}`,
      ], { icon: '🛡️', sub: 'GROUP METADATA' });
      await sendPanel(sock, jid, msg, text, [], { readKey });

    } else if (cmd === 'admins') {
      if (!isGroup) {
        await sendPanel(sock, jid, msg, hud('GROUP', 'GROUP ONLY', ['Run ^admins inside a GC.'], { icon: '🛡️' }), [], { readKey });
        return;
      }
      const meta = await getGroupMeta(sock, jid);
      const adminJids = meta.participants.filter((p) => p.admin).map((p) => p.id);
      const list = adminJids.map((id, i) => `> \`${i + 1}.\` ${jidTag(id)}`).join('\n');
      const text = [
        `╬═❖ 🛡️ *𝗙𝗢𝗥𝗕𝟭𝗗* // \`ADMINS\` ❖═╬`,
        `> *COMMAND ROSTER*  _(${adminJids.length} Active)_`,
        `━━━━━━━━━━━━━━━`,
        list || '> _None_',
        `━━━━━━━━━━━━━━━`,
        `_█▓▒░ 👑 FORB1D SYSTEM ░▒▓█_`,
      ].join('\n');
      await sendPanel(sock, jid, msg, text, adminJids, { readKey });

    } else if (cmd === 'who') {
      if (!isGroup) {
        await sendPanel(sock, jid, msg, hud('GROUP', 'GROUP ONLY', ['Run ^who <q> inside a GC.'], { icon: '🛡️' }), [], { readKey });
        return;
      }
      const meta = await getGroupMeta(sock, jid);
      const members = meta.participants.map((p) => p.id);
      const pick = members[Math.floor(Math.random() * members.length)];
      const q = args || 'is the main character?';
      const text = hud('SELECT', 'TARGET LOCKED', [
        `QUERY  : ${q.slice(0, 26)}`,
        `STATUS : CONFIRMED`,
      ], { icon: '🎯', sub: 'RANDOM SELECTOR', footer: `Selected: ${jidTag(pick)}` });
      await sendPanel(sock, jid, msg, text, [pick], { human: humanFun, readKey });

    } else if (cmd === 'ship') {
      const mentions = ctx?.mentionedJid || [];
      let u1, u2;
      if (mentions.length >= 2) {
        [u1, u2] = mentions;
      } else if (isGroup) {
        const meta = await getGroupMeta(sock, jid);
        const poolIds = meta.participants.map((p) => p.id);
        u1 = mentions[0] || ctx?.participant || poolIds[Math.floor(Math.random() * poolIds.length)];
        const others = poolIds.filter((x) => x !== u1);
        u2 = others[Math.floor(Math.random() * others.length)] || u1;
      } else {
        u1 = normalizeId(sock.user?.id || jid);
        u2 = jid;
      }
      const pct = Math.floor(Math.random() * 101);
      const status = pct >= 80 ? 'ELITE MATCH' : pct >= 50 ? 'SOLID ODDS' : 'FRIENDZONE';
      const text = hud('SHIP', 'COMPATIBILITY SCAN', [
        `SYNC   : ${bar(pct, 8)}`,
        `STATUS : ${status}`,
      ], { icon: '💘', sub: 'PAIR TELEMETRY', footer: `${jidTag(u1)} ╳ ${jidTag(u2)}` });
      await sendPanel(sock, jid, msg, text, [u1, u2], { human: humanFun, readKey });

    } else if (cmd === 'poll') {
      const segs = args.split('|').map((s) => s.trim()).filter(Boolean);
      if (segs.length < 3) {
        await sendPanel(sock, jid, msg, hud('POLL', 'USAGE', ['^poll Question | Opt 1 | Opt 2'], { icon: '📊' }), [], { readKey });
        return;
      }
      const [question, ...options] = segs;
      const sent = await withTimeout(
        sock.sendMessage(jid, {
          poll: {
            name: `⚡ 𝗙𝗢𝗥𝗕𝟭𝗗 // ${question}`,
            values: options.slice(0, 12),
            selectableCount: 1,
          },
        }),
        10_000
      );
      trackSent(sent);

    // ---------- UTILITIES ----------
    } else if (cmd === 'calc') {
      if (!args || args.length > 60 || !/^[0-9+\-*/().%\s]+$/.test(args)) {
        await sendPanel(sock, jid, msg, hud('CALC', 'INVALID INPUT', [
          'Use 0-9 + - * / ( ) % only.',
          'Ex: ^calc (45*12)/3',
        ], { icon: '🧮' }), [], { readKey });
        return;
      }
      let result;
      try {
        result = Function(`"use strict"; return (${args})`)();
      } catch {
        await sendPanel(sock, jid, msg, hud('CALC', 'SYNTAX ERROR', ['Check brackets/operators.'], { icon: '🧮' }), [], { readKey });
        return;
      }
      if (typeof result !== 'number' || !Number.isFinite(result)) {
        await sendPanel(sock, jid, msg, hud('CALC', 'MATH ERROR', ['Result is not finite.'], { icon: '🧮' }), [], { readKey });
        return;
      }
      await sendPanel(sock, jid, msg, hud('CALC', 'COMPUTE RESULT', [
        `EXPR   : ${args}`,
        `RESULT : ${result}`,
      ], { icon: '🧮', sub: 'MATH ENGINE' }), [], { readKey });

    } else if (cmd === 'info') {
      const target = getTargetJid(msg, jid, sock, isGroup);
      const text = hud('INTEL', 'TARGET DOSSIER', [
        `CHAT   : ${chatType}`,
        `ID     : ${target.split('@')[0]}`,
        `GRANT  : ${grantedUsers.has(target) ? 'AUTHORIZED' : 'STANDARD'}`,
        `MSG ID : ${(ctx?.stanzaId || msg.key.id || '').slice(0, 16)}`,
      ], { icon: '🪪', sub: 'USER METADATA', footer: `User: ${jidTag(target)}` });
      await sendPanel(sock, jid, msg, text, [target], { readKey });

    } else if (cmd === 'timer') {
      const [secRaw, ...labelParts] = args.split(/\s+/);
      const secs = parseInt(secRaw, 10);
      if (!secs || secs < 5 || secs > 600) {
        await sendPanel(sock, jid, msg, hud('TIMER', 'USAGE', [
          '^timer <5-600s> [label]',
          'Ex: ^timer 60 break over',
        ], { icon: '⏱️' }), [], { readKey });
        return;
      }
      const label = labelParts.join(' ') || 'Timer complete';
      await sendPanel(sock, jid, msg, hud('TIMER', 'COUNTDOWN ARMED', [
        `TIME  : ${secs}s`,
        `LABEL : ${label.slice(0, 26)}`,
      ], { icon: '⏱️', sub: 'ACTIVE CLOCK' }), [], { readKey });
      const handle = setTimeout(() => {
        activeUserTimers.delete(handle);
        if (isShuttingDown || !isConnected || !activeSock) return;
        sendPanel(activeSock, jid, null, hud('TIMER', 'COUNTDOWN DONE', [
          `LABEL   : ${label.slice(0, 26)}`,
          `ELAPSED : ${secs}s`,
        ], { icon: '🔔', sub: 'TIME UP' }), [], { human: false }).catch(() => {});
      }, secs * 1000);
      activeUserTimers.add(handle);

    } else if (cmd === 'del') {
      if (!ctx?.stanzaId) {
        await sendPanel(sock, jid, msg, hud('DEL', 'USAGE', ['Reply to your msg with ^del'], { icon: '🗑️' }));
        return;
      }
      await sock.sendMessage(jid, {
        delete: {
          remoteJid: jid,
          fromMe: true,
          id: ctx.stanzaId,
        },
      });
    }
  } catch (err) {
    console.error('Message handler fallback:', err?.message || err);
  } finally {
    if (claimedPriority) {
      activeCommandCount = Math.max(0, activeCommandCount - 1);
      loopYieldUntil = Date.now() + 500;
    }
  }
}

// ---------------- CLEAN SOCKET TEARDOWN & MAIN BOT ----------------
function destroySocket(sock) {
  if (!sock) return;
  try { sock.ev.removeAllListeners(); } catch {}
  try { sock.ws?.close?.(); } catch {}
  if (activeSock === sock) activeSock = null;
}

function scheduleReconnect(delayMs) {
  if (isShuttingDown || isLoggedOut) return;
  if (reconnectTimer) clearTimeout(reconnectTimer);
  reconnectTimer = setTimeout(() => {
    reconnectTimer = null;
    void startBot();
  }, delayMs);
}

async function startBot() {
  if (isShuttingDown || isLoggedOut || isStarting) return;
  isStarting = true;

  if (reconnectTimer) {
    clearTimeout(reconnectTimer);
    reconnectTimer = null;
  }

  try {
    await initGrantsTable();
    await initLoopsTable();
    const store = await getOrInitAuthStore();

    let version;
    try {
      ({ version } = await withTimeout(fetchLatestBaileysVersion(), 8000));
    } catch {
      version = [2, 3000, 1015901307];
    }

    // Tear down any lingering previous socket before spawning a new one
    destroySocket(activeSock);
    const gen = ++socketGeneration;

    const sock = makeWASocket({
      version,
      auth: store.state,
      logger,
      browser: ['Mac OS', 'Chrome', '128.0.6613.138'],
      msgRetryCounterCache,
      syncFullHistory: false,
      markOnlineOnConnect: false,
      connectTimeoutMs: 60_000,
      defaultQueryTimeoutMs: 60_000,
      keepAliveIntervalMs: 25_000,
      getMessage: async (key) => msgCache.get(key?.id)?.msg || undefined,
      cachedGroupMetadata: async (jid) => groupCache.get(jid)?.meta,
    });
    activeSock = sock;

    sock.ev.on('creds.update', () => {
      if (gen === socketGeneration) void store.saveCreds();
    });

    sock.ev.on('groups.update', (updates) => {
      if (gen !== socketGeneration) return;
      for (const u of updates) {
        if (!u?.id) continue;
        const existing = groupCache.get(u.id);
        if (existing) {
          groupCache.set(u.id, { meta: { ...existing.meta, ...u }, ts: Date.now() });
        }
      }
    });

    sock.ev.on('group-participants.update', ({ id }) => {
      if (gen === socketGeneration && id) groupCache.delete(id);
    });

    let pairingRequested = false;

    sock.ev.on('connection.update', async ({ connection, lastDisconnect, qr }) => {
      if (gen !== socketGeneration || isShuttingDown) return;

      if (qr && !sock.authState.creds.registered && !pairingRequested) {
        if (!PHONE_NUMBER) {
          console.error('Missing PHONE_NUMBER env var (example: 9198XXXXXXXX).');
          return;
        }
        pairingRequested = true;
        try {
          const code = await sock.requestPairingCode(PHONE_NUMBER);
          console.log(`\n>>> PAIRING CODE: ${code} <<<`);
          console.log('WhatsApp -> Linked Devices -> Link a Device -> Link with phone number instead\n');
        } catch (err) {
          pairingRequested = false;
          console.error('Pairing code failed:', err.message);
        }
      }

      if (connection === 'open') {
        const wasReconnect = lastDisconnectAt > 0;
        reconnectAttempts = 0;
        isStarting = false;
        isConnected = true;
        reconnectReadyAt = Date.now() + 4000;
        if (wasReconnect) totalReconnects += 1;
        console.log(`FORB1D // SYSTEM PANEL v5.0 ZERO-LEAK online${wasReconnect ? ` (auto-resumed #${totalReconnects})` : ''}.`);
        void restoreSavedLoops();
      }

      if (connection === 'close') {
        isStarting = false;
        isConnected = false;
        lastDisconnectAt = Date.now();
        destroySocket(sock);

        const code = lastDisconnect?.error?.output?.statusCode;
        if (code === DisconnectReason.loggedOut) {
          isLoggedOut = true;
          stopAllLoops(true);
          console.log('Logged out (401). Cleared Postgres session & loops — redeploy to re-link.');
          await store.clearAuth().catch(() => {});
          return;
        }
        if (code === DisconnectReason.connectionReplaced) {
          isLoggedOut = true;
          stopAllLoops(false); // Keep DB loops for the newer Railway container
          console.log('Session replaced by newer deployment (440). Standing down cleanly.');
          return;
        }

        const delay = code === DisconnectReason.restartRequired
          ? 1500
          : Math.min(30_000, 3000 * Math.pow(2, reconnectAttempts));
        reconnectAttempts = Math.min(reconnectAttempts + 1, 5);
        console.log(`Disconnected (${code ?? 'unknown'}). Loops paused — reconnecting in ${Math.round(delay / 1000)}s...`);
        scheduleReconnect(delay);
      }
    });

    sock.ev.on('messages.upsert', ({ messages, type }) => {
      if (gen !== socketGeneration || isShuttingDown) return;
      if (type !== 'notify' && type !== 'append') return;

      const preKilledMap = new Map();
      for (const msg of messages) {
        const hit = syncKillPrepass(msg);
        if (hit && msg?.key?.id) preKilledMap.set(msg.key.id, hit);
      }

      for (const msg of messages) {
        void handleMessage(sock, msg, type, preKilledMap.get(msg?.key?.id) || null);
      }
    });
  } catch (err) {
    isStarting = false;
    isConnected = false;
    lastDisconnectAt = Date.now();
    console.error('Startup error — retrying in 5s:', err?.message || err);
    scheduleReconnect(5000);
  }
}

// ---------------- GLOBAL CRASH & SHUTDOWN HANDLERS ----------------
process.on('unhandledRejection', (reason) => {
  console.error('Unhandled Rejection caught:', reason?.message || reason);
});

process.on('uncaughtException', (err) => {
  console.error('Uncaught Exception caught:', err?.message || err);
});

async function gracefulExit(signal) {
  if (isShuttingDown) return;
  isShuttingDown = true;
  console.log(`\nReceived ${signal}. Flushing auth & shutting down cleanly...`);
  clearInterval(sweeperInterval);
  clearInterval(watchdogInterval);
  if (reconnectTimer) clearTimeout(reconnectTimer);
  for (const h of activeUserTimers) clearTimeout(h);
  activeUserTimers.clear();
  stopAllLoops(false); // Preserves wa_loops in Postgres for auto-resume after redeploy
  await flushAuthNow().catch(() => {});
  destroySocket(activeSock);
  await pool.end().catch(() => {});
  process.exit(0);
}

process.on('SIGINT', () => void gracefulExit('SIGINT'));
process.on('SIGTERM', () => void gracefulExit('SIGTERM'));

startBot().catch((err) => console.error('Fatal startup error:', err));
