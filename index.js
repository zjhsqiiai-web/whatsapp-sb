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

const PREFIX = '^';
const BRAND = 'FORB1D // SYSTEM PANEL';
const PHONE_NUMBER = (process.env.PHONE_NUMBER || '').replace(/\D/g, '');
const DB_URL = process.env.DATABASE_URL || '';
const GRANTED_COOLDOWN_MS = 2500;

const logger = pino({ level: 'silent' });
const startTime = Date.now();

// Runtime stores & caches
const botSentIds = new Set();
const processedIds = new Set();
const grantedUsers = new Set();
const userCooldowns = new Map();
const msgCache = new Map();     // Fixes "Waiting for this message" retries
const groupCache = new Map();   // Live GC metadata cache
const gcncLoops = new Map();    // Active ^gcnc loops per GC
const csLoops = new Map();      // Active ^cs loops per chat
const retryMap = new Map();     // Retry counter cache for Baileys

const msgRetryCounterCache = {
  get: (key) => retryMap.get(key),
  set: (key, val) => {
    retryMap.set(key, val);
    if (retryMap.size > 1000) retryMap.delete(retryMap.keys().next().value);
  },
  del: (key) => retryMap.delete(key),
  flushAll: () => retryMap.clear(),
};

let activeSock = null;
let studyCutoffActive = false;
let isStarting = false;
let grantsLoaded = false;
let reconnectAttempts = 0;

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

// ---------------- DB QUERY WITH RETRY FALLBACK ----------------
async function dbQuery(sql, params = [], retries = 3) {
  let lastErr;
  for (let i = 0; i < retries; i++) {
    try {
      return await pool.query(sql, params);
    } catch (err) {
      lastErr = err;
      if (i < retries - 1) await sleep(500 * (i + 1));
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

// ---------------- LOOP ENGINES (^gcnc & ^cs) ----------------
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

function stopGcncLoop(jid) {
  const entry = gcncLoops.get(jid);
  if (!entry) return false;
  entry.stopped = true;
  clearTimeout(entry.timer);
  gcncLoops.delete(jid);
  return true;
}

function stopCsLoop(jid) {
  const entry = csLoops.get(jid);
  if (!entry) return false;
  entry.stopped = true;
  clearTimeout(entry.timer);
  csLoops.delete(jid);
  return true;
}

function stopAllLoops() {
  for (const jid of [...gcncLoops.keys()]) stopGcncLoop(jid);
  for (const jid of [...csLoops.keys()]) stopCsLoop(jid);
}

// ---------------- HARD 10:00 PM IST STUDY CUTOFF ----------------
function getMsUntilCutoff() {
  const IST_OFFSET_MS = 5.5 * 60 * 60 * 1000;
  const nowIst = new Date(Date.now() + IST_OFFSET_MS);
  const cutoffIst = new Date(nowIst);
  cutoffIst.setUTCHours(22, 0, 0, 0);
  return cutoffIst.getTime() - nowIst.getTime();
}

function scheduleStudyCutoff() {
  const msLeft = getMsUntilCutoff();

  const triggerStop = () => {
    studyCutoffActive = true;
    stopAllLoops();
    console.log('\n[10:00 PM IST] STUDY CUTOFF — FORB1D SB paused. Go study!');
    try { activeSock?.end(new Error('10 PM study cutoff')); } catch {}
    setInterval(() => {}, 60 * 60 * 1000);
  };

  if (msLeft <= 0) {
    triggerStop();
    return false;
  }

  console.log(`Hard cutoff armed: pausing in ${Math.ceil(msLeft / 60000)} min (10:00 PM IST).`);
  setTimeout(triggerStop, msLeft);
  return true;
}

// ---------------- POSTGRES AUTH STORE ----------------
async function usePostgresAuthState() {
  await dbQuery(`
    CREATE TABLE IF NOT EXISTS wa_auth (
      key_id TEXT PRIMARY KEY,
      value TEXT NOT NULL
    )
  `);

  const { rows } = await dbQuery("SELECT value FROM wa_auth WHERE key_id = 'creds'");
  const creds = rows.length
    ? JSON.parse(rows[0].value, BufferJSON.reviver)
    : initAuthCreds();

  const saveCreds = async () => {
    try {
      await dbQuery(
        `INSERT INTO wa_auth (key_id, value) VALUES ('creds', $1)
         ON CONFLICT (key_id) DO UPDATE SET value = EXCLUDED.value`,
        [JSON.stringify(creds, BufferJSON.replacer)]
      );
    } catch (err) {
      console.error('saveCreds fallback warning:', err.message);
    }
  };

  const keys = {
    get: async (type, ids) => {
      const data = {};
      if (!ids.length) return data;
      try {
        const fullKeys = ids.map((id) => `${type}-${id}`);
        const res = await dbQuery(
          'SELECT key_id, value FROM wa_auth WHERE key_id = ANY($1::text[])',
          [fullKeys]
        );
        const map = new Map(res.rows.map((r) => [r.key_id, r.value]));
        for (const id of ids) {
          const raw = map.get(`${type}-${id}`);
          if (raw) {
            let parsed = JSON.parse(raw, BufferJSON.reviver);
            if (type === 'app-state-sync-key' && parsed) {
              parsed = proto.Message.AppStateSyncKeyData.fromObject(parsed);
            }
            data[id] = parsed;
          }
        }
      } catch (err) {
        console.error(`Key get fallback (${type}):`, err.message);
      }
      return data;
    },
    set: async (data) => {
      const upserts = [];
      const deletes = [];
      for (const category in data) {
        for (const id in data[category]) {
          const val = data[category][id];
          const keyId = `${category}-${id}`;
          if (val) {
            upserts.push([keyId, JSON.stringify(val, BufferJSON.replacer)]);
          } else {
            deletes.push(keyId);
          }
        }
      }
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
        console.error('Key set fallback warning:', err.message);
      }
    },
  };

  return {
    state: {
      creds,
      keys: makeCacheableSignalKeyStore(keys, logger),
    },
    saveCreds,
    clearAuth: () => dbQuery('DELETE FROM wa_auth'),
  };
}

// ---------------- MESSAGE EXTRACTION & REAL-USER ENGINE ----------------
function cacheMessage(id, message) {
  if (!id || !message) return;
  msgCache.set(id, message);
  if (msgCache.size > 800) msgCache.delete(msgCache.keys().next().value);
}

function markProcessed(id) {
  if (!id || processedIds.has(id)) return false;
  processedIds.add(id);
  if (processedIds.size > 1000) processedIds.delete(processedIds.keys().next().value);
  return true;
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
    botSentIds.add(sent.key.id);
    cacheMessage(sent.key.id, sent.message);
    if (botSentIds.size > 500) botSentIds.delete(botSentIds.keys().next().value);
    setTimeout(() => botSentIds.delete(sent.key.id), 45_000);
  }
}

async function simulateHumanTyping(sock, jid, textLen = 80, readKey = null) {
  try {
    if (readKey && !readKey.fromMe) {
      await sleep(randInt(180, 380));
      await sock.readMessages([readKey]).catch(() => {});
    }
    await sock.sendPresenceUpdate('composing', jid).catch(() => {});
    const typingMs = Math.min(1300, Math.max(420, Math.round(textLen * 7) + randInt(150, 380)));
    await sleep(typingMs);
  } catch {}
}

async function clearTyping(sock, jid) {
  await sock.sendPresenceUpdate('paused', jid).catch(() => {});
}

async function sendPanel(sock, jid, quoted, text, mentions = [], opts = {}) {
  const { human = true, readKey = null } = opts;
  const cleanMentions = [...new Set(mentions.map(normalizeId).filter(Boolean))];
  const payload = cleanMentions.length ? { text, mentions: cleanMentions } : { text };

  if (human) {
    await simulateHumanTyping(sock, jid, text.length, readKey);
  }

  let sent = null;
  try {
    sent = await sock.sendMessage(jid, payload, quoted ? { quoted } : undefined);
  } catch (err) {
    try {
      sent = await sock.sendMessage(jid, payload);
    } catch (err2) {
      console.error('sendPanel failed:', err2?.message || err?.message);
    }
  } finally {
    if (human) await clearTyping(sock, jid);
  }

  trackSent(sent);
  return sent;
}

async function editPanel(sock, jid, key, text, mentions = []) {
  const cleanMentions = [...new Set(mentions.map(normalizeId).filter(Boolean))];
  const payload = cleanMentions.length
    ? { text, edit: key, mentions: cleanMentions }
    : { text, edit: key };

  let sent = null;
  try {
    if (!key) throw new Error('Missing message key for edit');
    sent = await sock.sendMessage(jid, payload);
  } catch {
    sent = await sendPanel(sock, jid, null, text, cleanMentions, { human: false });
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

function bar(pct) {
  const filled = Math.round(pct / 10);
  return `[${'#'.repeat(filled)}${'-'.repeat(10 - filled)}] ${pct}%`;
}

function panelBox(title, lines, footer = '') {
  const out = [`*${BRAND}*`, `> ${title}`, '```', ...lines, '```'];
  if (footer) out.push(footer);
  return out.join('\n');
}

async function getGroupMeta(sock, jid, force = false) {
  const cached = groupCache.get(jid);
  if (!force && cached && Date.now() - cached.ts < 60_000) return cached.meta;
  const meta = await sock.groupMetadata(jid);
  groupCache.set(jid, { meta, ts: Date.now() });
  return meta;
}

const VERDICTS = [
  ['CERTIFIED', 'Cleared by FORB1D High Command. Zero flaws detected.'],
  ['SUSPECT', 'Acting suspicious. Keeping target under surveillance.'],
  ['GUILTY', 'Caught lacking in 4K. Appeal denied immediately.'],
  ['ELITE', 'Rare W detected. Respect level upgraded.'],
  ['NPC MODE', 'Running default dialogue trees. Reboot recommended.'],
  ['MENACE', 'Unpredictable threat level. Handle with caution.'],
  ['COPIUM', 'Heavy cope levels detected in sector.'],
];

const EIGHT_BALL = [
  'LOCKED IN — 100% YES.',
  'SIGNALS POINT TO YES.',
  'ODDS FAVOR IT. PROCEED.',
  'SIGNAL UNCLEAR — ASK LATER.',
  'LOW PROBABILITY. DO NOT BET ON IT.',
  'HARD NO. ABORT MISSION.',
  'FORB1D ENGINE SAYS: ABSOLUTELY NOT.',
];

// ---------------- MAIN BOT ----------------
async function startBot() {
  if (studyCutoffActive || isStarting) return;
  isStarting = true;

  try {
    await initGrantsTable();
    const { state, saveCreds, clearAuth } = await usePostgresAuthState();

    let version;
    try {
      ({ version } = await fetchLatestBaileysVersion());
    } catch {
      version = [2, 3000, 1015901307];
    }

    const sock = makeWASocket({
      version,
      auth: state,
      logger,
      browser: ['Mac OS', 'Chrome', '128.0.6613.138'],
      msgRetryCounterCache,
      syncFullHistory: false,
      markOnlineOnConnect: false,
      connectTimeoutMs: 60_000,
      defaultQueryTimeoutMs: 60_000,
      keepAliveIntervalMs: 25_000,
      getMessage: async (key) => msgCache.get(key?.id) || undefined,
      cachedGroupMetadata: async (jid) => groupCache.get(jid)?.meta,
    });
    activeSock = sock;

    sock.ev.on('creds.update', saveCreds);

    sock.ev.on('groups.update', (updates) => {
      for (const u of updates) {
        if (!u?.id) continue;
        const existing = groupCache.get(u.id);
        if (existing) {
          groupCache.set(u.id, { meta: { ...existing.meta, ...u }, ts: Date.now() });
        }
      }
    });

    sock.ev.on('group-participants.update', ({ id }) => {
      if (id) groupCache.delete(id);
    });

    let pairingRequested = false;

    sock.ev.on('connection.update', async ({ connection, lastDisconnect, qr }) => {
      if (studyCutoffActive) return;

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
        reconnectAttempts = 0;
        isStarting = false;
        console.log(`${BRAND} v3.1 online (Postgres + Grants + Real-User Engine).`);
      }

      if (connection === 'close') {
        isStarting = false;
        if (studyCutoffActive) return;

        const code = lastDisconnect?.error?.output?.statusCode;
        if (code === DisconnectReason.loggedOut) {
          stopAllLoops();
          console.log('Logged out (401). Clearing Postgres session — redeploy to re-link.');
          await clearAuth().catch(() => {});
          return;
        }
        if (code === DisconnectReason.connectionReplaced) {
          stopAllLoops();
          console.log('Session replaced by newer deployment (440). Standing down.');
          return;
        }

        const delay = code === DisconnectReason.restartRequired
          ? 1500
          : Math.min(30_000, 3000 * Math.pow(2, reconnectAttempts));
        reconnectAttempts = Math.min(reconnectAttempts + 1, 5);
        console.log(`Disconnected (${code ?? 'unknown'}). Reconnecting in ${Math.round(delay / 1000)}s...`);
        setTimeout(() => startBot().catch((e) => console.error('Reconnect error:', e.message)), delay);
      }
    });

    sock.ev.on('messages.upsert', async ({ messages, type }) => {
      if (type !== 'notify' || studyCutoffActive) return;

      for (const msg of messages) {
        try {
          if (!msg?.message || !msg?.key?.remoteJid) continue;
          if (msg.key.remoteJid === 'status@broadcast') continue;

          cacheMessage(msg.key.id, msg.message);
          if (!markProcessed(msg.key.id)) continue;
          if (botSentIds.has(msg.key.id)) continue;

          const jid = msg.key.remoteJid;
          const isGroup = jid.endsWith('@g.us');
          const isOwner = Boolean(msg.key.fromMe);
          const isGranted = !isOwner && isGrantedSender(msg, jid, isGroup);

          if (!isOwner && !isGranted) continue;

          const body = extractText(msg).trim();
          if (!body.startsWith(PREFIX)) continue;

          const firstSpace = body.indexOf(' ');
          const cmd = (firstSpace === -1 ? body.slice(PREFIX.length) : body.slice(PREFIX.length, firstSpace)).trim().toLowerCase();
          if (!cmd) continue;

          const args = firstSpace === -1 ? '' : body.slice(firstSpace + 1).trim();
          const chatType = isGroup ? 'GROUP' : 'DM';
          const ctx = extractContext(msg);
          const readKey = isOwner ? null : msg.key;
          const roleLabel = isOwner ? 'OWNER' : 'GRANTED';

          if (isGranted) {
            const actorKey = getSenderIds(msg, jid, isGroup)[0] || jid;
            const lastAt = userCooldowns.get(actorKey) || 0;
            if (Date.now() - lastAt < GRANTED_COOLDOWN_MS) continue;
            userCooldowns.set(actorKey, Date.now());
          }

          const OWNER_ONLY = new Set(['grant', 'revoke', 'ungrant', 'grants', 'del']);
          if (OWNER_ONLY.has(cmd) && !isOwner) {
            await sendPanel(
              sock,
              jid,
              msg,
              panelBox('ACCESS DENIED', [`CMD    : ^${cmd}`, `REASON : OWNER CLEARANCE REQUIRED`]),
              [],
              { readKey }
            );
            continue;
          }

          // ---------- ACCESS CONTROL (OWNER ONLY) ----------
          if (cmd === 'grant') {
            const target = getExplicitTargetJid(msg, jid, isGroup);
            if (!target) {
              await sendPanel(sock, jid, msg, panelBox('USAGE', [
                '^grant @user  (or reply to them)',
                'In a DM: just type ^grant',
              ]));
              continue;
            }
            const linkedIds = await resolveAllIdsForTarget(sock, jid, isGroup, target);
            await addGrantIds(linkedIds);
            const text = panelBox(
              'ACCESS GRANTED',
              [
                `STATUS : AUTHORIZED`,
                `SCOPE  : ALL ^ COMMANDS`,
                `IDS    : ${linkedIds.length} LINKED (GC + DM)`,
                `REVOKE : ^revoke @user`,
              ],
              `Operator: ${jidTag(target)}`
            );
            await sendPanel(sock, jid, msg, text, [target]);

          } else if (cmd === 'revoke' || cmd === 'ungrant') {
            if (args.toLowerCase() === 'all') {
              const cleared = await clearAllGrants();
              await sendPanel(sock, jid, msg, panelBox('ACCESS WIPED', [
                `REVOKED : ${cleared} ID(s)`,
                `MODE    : OWNER ONLY`,
              ]));
              continue;
            }
            const target = getExplicitTargetJid(msg, jid, isGroup);
            if (!target) {
              await sendPanel(sock, jid, msg, panelBox('USAGE', [
                '^revoke @user  (or reply to them)',
                '^revoke all    (clear everyone)',
              ]));
              continue;
            }
            const linkedIds = await resolveAllIdsForTarget(sock, jid, isGroup, target);
            const removed = await removeGrantIds(linkedIds);
            const text = panelBox(
              'ACCESS REVOKED',
              [`STATUS : ${removed ? 'REMOVED' : 'NOT ON LIST'}`],
              `Target: ${jidTag(target)}`
            );
            await sendPanel(sock, jid, msg, text, [target]);

          } else if (cmd === 'grants') {
            const list = [...grantedUsers];
            if (!list.length) {
              await sendPanel(sock, jid, msg, panelBox('GRANTED OPERATORS', ['NONE — OWNER ONLY MODE']));
              continue;
            }
            const formatted = list.slice(0, 20).map((id, i) => `${i + 1}. ${jidTag(id)}`).join('\n');
            await sendPanel(
              sock,
              jid,
              msg,
              `*${BRAND}*\n> GRANTED OPERATORS (${list.length})\n${formatted}`,
              list.slice(0, 20)
            );

          // ---------- CORE ----------
          } else if (cmd === 'panel' || cmd === 'help') {
            const text = panelBox('COMMAND MATRIX v3.1', [
              `PREFIX : ${PREFIX} | CHAT : ${chatType} | ROLE : ${roleLabel}`,
              `----------------------------------------`,
              `[ CORE ]`,
              `^panel   ^ping    ^alive   ^uptime`,
              ``,
              `[ ACCESS // OWNER ]`,
              `^grant @u  ^revoke @u  ^grants`,
              ``,
              `[ FUN // DM + GC ]`,
              `^vibe    ^judge   ^rate    ^hack`,
              `^type    ^8ball   ^coin    ^roll`,
              `^mock    ^react`,
              ``,
              `[ LOOPS // DM + GC ]`,
              `^cs <msg> <sec>    |  ^uncs`,
              `^gcnc <txt> <sec>  |  ^ungcnc`,
              `^stopall           |  halt chat loops`,
              ``,
              `[ GROUP OPS ]`,
              `^gcinfo  ^admins  ^who     ^ship`,
              `^poll <q> | <opt1> | <opt2>`,
              ``,
              `[ UTILITIES ]`,
              `^calc    ^info    ^timer   ^del`,
            ]);
            await sendPanel(sock, jid, msg, text, [], { readKey });

          } else if (cmd === 'ping') {
            const t0 = Date.now();
            const sent = await sendPanel(
              sock,
              jid,
              msg,
              '```[ FORB1D // MEASURING RTT... ]```',
              [],
              { human: false }
            );
            const rtt = Date.now() - t0;
            const rating = rtt < 200 ? 'FAST' : rtt < 450 ? 'STABLE' : 'HIGH';
            const text = panelBox('LATENCY CHECK', [
              `WS RTT  : ${rtt} ms`,
              `SIGNAL  : ${rating}`,
              `CHAT    : ${chatType}`,
              `ROLE    : ${roleLabel}`,
            ]);
            await editPanel(sock, jid, sent?.key, text);

          } else if (cmd === 'alive') {
            const ramMb = (process.memoryUsage().rss / 1024 / 1024).toFixed(1);
            const text = panelBox('SYSTEM ONLINE', [
              `STATUS  : ACTIVE`,
              `SESSION : POSTGRES + RETRY CACHE`,
              `GRANTS  : ${grantedUsers.size} ID(s)`,
              `LOOPS   : CS(${csLoops.size}) GCNC(${gcncLoops.size})`,
              `UPTIME  : ${formatUptime(Date.now() - startTime)}`,
              `RAM     : ${ramMb} MB`,
            ]);
            await sendPanel(sock, jid, msg, text, [], { readKey });

          } else if (cmd === 'uptime') {
            const text = panelBox('SESSION RUNTIME', [
              `UPTIME  : ${formatUptime(Date.now() - startTime)}`,
              `CUTOFF  : ${formatUptime(getMsUntilCutoff())} left (10 PM IST)`,
            ]);
            await sendPanel(sock, jid, msg, text, [], { readKey });

          } else if (cmd === 'stopall') {
            const s1 = stopCsLoop(jid);
            const s2 = stopGcncLoop(jid);
            await sendPanel(sock, jid, msg, panelBox('CHAT LOOPS HALTED', [
              `CS   : ${s1 ? 'STOPPED' : 'IDLE'}`,
              `GCNC : ${s2 ? 'STOPPED' : 'IDLE'}`,
            ]), [], { readKey });

          // ---------- FUN (DM + GC) ----------
          } else if (cmd === 'vibe') {
            const target = getTargetJid(msg, jid, sock, isGroup);
            const aura = Math.floor(Math.random() * 101);
            const iq = Math.floor(Math.random() * 75) + 75;
            const rank = aura >= 85 ? 'APEX' : aura >= 60 ? 'SOLID' : aura >= 35 ? 'MID' : 'COOKED';
            const text = panelBox(
              'VIBE SCANNER',
              [
                `AURA   : ${bar(aura)}`,
                `ENERGY : ${iq} IQ`,
                `CLASS  : ${rank}`,
              ],
              `Target: ${jidTag(target)}`
            );
            await sendPanel(sock, jid, msg, text, [target], { readKey });

          } else if (cmd === 'judge') {
            const target = getTargetJid(msg, jid, sock, isGroup);
            const subject = args || extractQuotedText(ctx) || 'Target behavior';
            const [verdict, note] = VERDICTS[Math.floor(Math.random() * VERDICTS.length)];
            const text = panelBox(
              'FORB1D TRIBUNAL',
              [
                `CASE    : ${subject.slice(0, 36)}`,
                `VERDICT : ${verdict}`,
                `NOTE    : ${note}`,
              ],
              `Subject: ${jidTag(target)}`
            );
            await sendPanel(sock, jid, msg, text, [target], { readKey });

          } else if (cmd === 'rate') {
            const subject = args || extractQuotedText(ctx) || 'this';
            const score = Math.floor(Math.random() * 101);
            const text = panelBox('FORB1D RATING ENGINE', [
              `ITEM  : ${subject.slice(0, 36)}`,
              `SCORE : ${bar(score)}`,
            ]);
            await sendPanel(sock, jid, msg, text, [], { readKey });

          } else if (cmd === 'hack') {
            const target = getTargetJid(msg, jid, sock, isGroup);
            const tag = jidTag(target);
            const sent = await sendPanel(
              sock,
              jid,
              msg,
              panelBox('BREACH SIMULATOR', ['[1/3] Locating target node...'], `Target: ${tag}`),
              [target],
              { readKey }
            );
            await sleep(1100);
            await editPanel(
              sock,
              jid,
              sent?.key,
              panelBox('BREACH SIMULATOR', ['[2/3] Bypassing firewall...', '      Extracting vibe logs...'], `Target: ${tag}`),
              [target]
            );
            await sleep(1100);
            const results = [
              '98% chance they leave people on read.',
              'Browser history: 99% memes & 1% productivity.',
              'Main character syndrome detected.',
              'Firewall too weak — certified NPC.',
            ];
            const pick = results[Math.floor(Math.random() * results.length)];
            await editPanel(
              sock,
              jid,
              sent?.key,
              panelBox('BREACH COMPLETE (SIM)', [`STATUS : COMPROMISED`, `REPORT : ${pick}`], `Target: ${tag}`),
              [target]
            );

          } else if (cmd === 'type') {
            if (!args) {
              await sendPanel(sock, jid, msg, panelBox('USAGE', ['^type <short message>']), [], { readKey });
              continue;
            }
            const clean = args.slice(0, 80);
            const sent = await sendPanel(sock, jid, msg, '```[ DECODING: ######## ]```', [], { readKey });
            const mid = Math.max(1, Math.floor(clean.length / 2));
            await sleep(900);
            await editPanel(sock, jid, sent?.key, '```' + clean.slice(0, mid) + '_```');
            await sleep(900);
            await editPanel(sock, jid, sent?.key, `*FORB1D // MSG*\n${clean}`);

          } else if (cmd === '8ball') {
            if (!args) {
              await sendPanel(sock, jid, msg, panelBox('USAGE', ['^8ball <your question>']), [], { readKey });
              continue;
            }
            const ans = EIGHT_BALL[Math.floor(Math.random() * EIGHT_BALL.length)];
            const text = panelBox('FORB1D ORACLE', [
              `Q : ${args.slice(0, 40)}`,
              `A : ${ans}`,
            ]);
            await sendPanel(sock, jid, msg, text, [], { readKey });

          } else if (cmd === 'coin') {
            const side = Math.random() < 0.5 ? 'HEADS' : 'TAILS';
            await sendPanel(sock, jid, msg, panelBox('COIN FLIP', [`RESULT : ${side}`]), [], { readKey });

          } else if (cmd === 'roll') {
            const max = Math.min(1000, Math.max(2, parseInt(args, 10) || 6));
            const val = Math.floor(Math.random() * max) + 1;
            await sendPanel(sock, jid, msg, panelBox('DICE ROLL', [`RANGE  : 1 - ${max}`, `ROLLED : ${val}`]), [], { readKey });

          } else if (cmd === 'mock') {
            const src = args || extractQuotedText(ctx);
            if (!src) {
              await sendPanel(sock, jid, msg, panelBox('USAGE', ['Reply to a msg with ^mock or type ^mock <text>']), [], { readKey });
              continue;
            }
            const mocked = [...src]
              .map((ch, i) => (i % 2 ? ch.toUpperCase() : ch.toLowerCase()))
              .join('');
            await sendPanel(sock, jid, msg, `*FORB1D // MOCK*\n${mocked}`, [], { readKey });

          } else if (cmd === 'react') {
            const emoji = args.split(/\s+/)[0] || '🔥';
            if (!ctx?.stanzaId) {
              await sendPanel(sock, jid, msg, panelBox('USAGE', ['Reply to any message with ^react 🔥']), [], { readKey });
              continue;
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

          // ---------- LOOPS (^cs & ^gcnc) ----------
          } else if (cmd === 'uncs') {
            const stopped = stopCsLoop(jid);
            await sendPanel(sock, jid, msg, panelBox('CS LOOP HALTED', [
              `STATUS : ${stopped ? 'STOPPED' : 'NO ACTIVE LOOP'}`,
            ]), [], { readKey });

          } else if (cmd === 'cs') {
            const match = args.match(/^([\s\S]*)\s+(\d+(?:\.\d+)?)(s|m)?$/i);
            if (!match) {
              await sendPanel(sock, jid, msg, panelBox('USAGE', [
                '^cs <text> <delaySec>',
                'Example: ^cs FORB1D ON TOP 2',
                'Stop   : ^uncs',
              ]), [], { readKey });
              continue;
            }

            const [, rawText, numStr, unit] = match;
            const textMsg = rawText.trim().slice(0, 120);
            if (!textMsg) {
              await sendPanel(sock, jid, msg, panelBox('CS ERROR', ['Text message cannot be empty.']), [], { readKey });
              continue;
            }

            const mult = unit?.toLowerCase() === 'm' ? 60_000 : 1000;
            const rawMs = Math.round(parseFloat(numStr) * mult);
            const minFloor = isOwner ? 1000 : 2000;
            const delayMs = Math.max(minFloor, Math.min(300_000, rawMs));

            stopCsLoop(jid);
            let emojiDeck = shuffleArray(CS_EMOJIS);
            const state = { stopped: false, idx: 0, timer: null, consecutiveErrors: 0 };
            csLoops.set(jid, state);

            await sendPanel(sock, jid, msg, panelBox('CS LOOP ARMED', [
              `MSG    : ${textMsg.slice(0, 32)}`,
              `DELAY  : ${(delayMs / 1000).toFixed(1)}s`,
              `STYLE  : ${emojiDeck.length} UNIQUE EMOJIS`,
              `BY     : ${roleLabel}`,
              `STOP   : ^uncs`,
            ]), [], { readKey });

            const tick = async () => {
              if (state.stopped || studyCutoffActive) {
                stopCsLoop(jid);
                return;
              }
              const liveSock = activeSock;
              if (!liveSock) {
                state.timer = setTimeout(tick, delayMs);
                return;
              }

              if (state.idx >= emojiDeck.length) {
                const lastEmoji = emojiDeck[emojiDeck.length - 1];
                emojiDeck = shuffleArray(CS_EMOJIS, lastEmoji);
                state.idx = 0;
              }
              const emoji = emojiDeck[state.idx++];
              const formatted = `${textMsg} - ${emoji}`;

              try {
                const sent = await liveSock.sendMessage(jid, { text: formatted });
                trackSent(sent);
                state.consecutiveErrors = 0;
              } catch (err) {
                state.consecutiveErrors += 1;
                console.error('CS error:', err?.message || err);
                if (state.consecutiveErrors >= 5) {
                  stopCsLoop(jid);
                  await sendPanel(liveSock, jid, null, panelBox('CS AUTO-STOPPED', [
                    `REASON : 5 consecutive send errors`,
                  ]), [], { human: false });
                  return;
                }
              }

              if (!state.stopped && !studyCutoffActive) {
                state.timer = setTimeout(tick, delayMs);
              }
            };

            state.timer = setTimeout(tick, delayMs);

          } else if (cmd === 'ungcnc') {
            if (!isGroup) {
              await sendPanel(sock, jid, msg, panelBox('GROUP ONLY', ['Run ^ungcnc inside a GC.']), [], { readKey });
              continue;
            }
            const stopped = stopGcncLoop(jid);
            await sendPanel(sock, jid, msg, panelBox('GCNC HALTED', [
              `STATUS : ${stopped ? 'STOPPED' : 'NO ACTIVE LOOP'}`,
            ]), [], { readKey });

          } else if (cmd === 'gcnc') {
            if (!isGroup) {
              await sendPanel(sock, jid, msg, panelBox('GROUP ONLY', ['Run ^gcnc <text> <delaySec> inside a GC.']), [], { readKey });
              continue;
            }

            const match = args.match(/^(.*)\s+(\d+(?:\.\d+)?)(s|m)?$/i);
            if (!match) {
              await sendPanel(sock, jid, msg, panelBox('USAGE', [
                '^gcnc <text> <delaySec>',
                'Example: ^gcnc test 1',
                'Stop   : ^ungcnc',
              ]), [], { readKey });
              continue;
            }

            const [, rawText, numStr, unit] = match;
            const baseName = rawText.trim().slice(0, 40);
            if (!baseName) {
              await sendPanel(sock, jid, msg, panelBox('GCNC ERROR', ['Base text cannot be empty.']), [], { readKey });
              continue;
            }

            const mult = unit?.toLowerCase() === 'm' ? 60_000 : 1000;
            const rawMs = Math.round(parseFloat(numStr) * mult);
            const minFloor = isOwner ? 500 : 2000;
            const delayMs = Math.max(minFloor, Math.min(300_000, rawMs));

            stopGcncLoop(jid);
            const templates = buildGcncTemplates(baseName);
            const state = { stopped: false, idx: 0, timer: null, consecutiveErrors: 0 };
            gcncLoops.set(jid, state);

            await sendPanel(sock, jid, msg, panelBox('GCNC LOOP ARMED', [
              `BASE   : ${baseName}`,
              `DELAY  : ${(delayMs / 1000).toFixed(1)}s`,
              `BY     : ${roleLabel}`,
              `STOP   : ^ungcnc`,
            ]), [], { readKey });

            const tick = async () => {
              if (state.stopped || studyCutoffActive) {
                stopGcncLoop(jid);
                return;
              }
              const liveSock = activeSock;
              if (!liveSock) {
                state.timer = setTimeout(tick, delayMs);
                return;
              }

              const subject = templates[state.idx % templates.length];
              state.idx += 1;
              try {
                await liveSock.groupUpdateSubject(jid, subject);
                state.consecutiveErrors = 0;
              } catch (err) {
                state.consecutiveErrors += 1;
                console.error('GCNC error:', err?.message || err);
                if (state.consecutiveErrors >= 5) {
                  stopGcncLoop(jid);
                  await sendPanel(liveSock, jid, null, panelBox('GCNC AUTO-STOPPED', [
                    `REASON : 5 consecutive errors (admin/rate-limit)`,
                  ]), [], { human: false });
                  return;
                }
              }

              if (!state.stopped && !studyCutoffActive) {
                state.timer = setTimeout(tick, delayMs);
              }
            };

            state.timer = setTimeout(tick, delayMs);

          // ---------- GROUP OPS ----------
          } else if (cmd === 'gcinfo') {
            if (!isGroup) {
              await sendPanel(sock, jid, msg, panelBox('GROUP ONLY', ['Run ^gcinfo inside a group chat.']), [], { readKey });
              continue;
            }
            const meta = await getGroupMeta(sock, jid);
            const admins = meta.participants.filter((p) => p.admin).length;
            const created = meta.creation
              ? new Date(meta.creation * 1000).toISOString().slice(0, 10)
              : 'N/A';
            const text = panelBox('GROUP INTEL', [
              `NAME    : ${meta.subject}`,
              `MEMBERS : ${meta.participants.length}`,
              `ADMINS  : ${admins}`,
              `CREATED : ${created}`,
              `DESC    : ${(meta.desc || 'None').slice(0, 60)}`,
            ]);
            await sendPanel(sock, jid, msg, text, [], { readKey });

          } else if (cmd === 'admins') {
            if (!isGroup) {
              await sendPanel(sock, jid, msg, panelBox('GROUP ONLY', ['Run ^admins inside a group chat.']), [], { readKey });
              continue;
            }
            const meta = await getGroupMeta(sock, jid);
            const adminJids = meta.participants.filter((p) => p.admin).map((p) => p.id);
            const list = adminJids.map((id, i) => `${i + 1}. ${jidTag(id)}`).join('\n');
            const text = `*${BRAND}*\n> GROUP ADMINS (${adminJids.length})\n${list || 'None'}`;
            await sendPanel(sock, jid, msg, text, adminJids, { readKey });

          } else if (cmd === 'who') {
            if (!isGroup) {
              await sendPanel(sock, jid, msg, panelBox('GROUP ONLY', ['Run ^who <question> inside a group chat.']), [], { readKey });
              continue;
            }
            const meta = await getGroupMeta(sock, jid);
            const members = meta.participants.map((p) => p.id);
            const pick = members[Math.floor(Math.random() * members.length)];
            const q = args || 'is the main character?';
            const text = panelBox(
              'RANDOM SELECTOR',
              [`QUERY  : ${q.slice(0, 40)}`, `STATUS : LOCKED`],
              `Selected: ${jidTag(pick)}`
            );
            await sendPanel(sock, jid, msg, text, [pick], { readKey });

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
            const status = pct >= 80 ? 'ELITE MATCH' : pct >= 50 ? 'DECENT ODDS' : 'FRIENDZONE';
            const text = panelBox(
              'COMPATIBILITY SCAN',
              [`MATCH  : ${bar(pct)}`, `STATUS : ${status}`],
              `${jidTag(u1)} x ${jidTag(u2)}`
            );
            await sendPanel(sock, jid, msg, text, [u1, u2], { readKey });

          } else if (cmd === 'poll') {
            const segs = args.split('|').map((s) => s.trim()).filter(Boolean);
            if (segs.length < 3) {
              await sendPanel(sock, jid, msg, panelBox('USAGE', ['^poll Question | Option 1 | Option 2']), [], { readKey });
              continue;
            }
            const [question, ...options] = segs;
            await simulateHumanTyping(sock, jid, 40, readKey);
            const sent = await sock.sendMessage(jid, {
              poll: {
                name: `FORB1D // ${question}`,
                values: options.slice(0, 12),
                selectableCount: 1,
              },
            });
            await clearTyping(sock, jid);
            trackSent(sent);

          // ---------- UTILITIES ----------
          } else if (cmd === 'calc') {
            if (!args || args.length > 60 || !/^[0-9+\-*/().%\s]+$/.test(args)) {
              await sendPanel(sock, jid, msg, panelBox('CALC ERROR', ['Use numbers & + - * / ( ) % only.', 'Example: ^calc (45*12)/3']), [], { readKey });
              continue;
            }
            let result;
            try {
              result = Function(`"use strict"; return (${args})`)();
            } catch {
              await sendPanel(sock, jid, msg, panelBox('CALC ERROR', ['Invalid math syntax.']), [], { readKey });
              continue;
            }
            if (typeof result !== 'number' || !Number.isFinite(result)) {
              await sendPanel(sock, jid, msg, panelBox('CALC ERROR', ['Invalid math result.']), [], { readKey });
              continue;
            }
            await sendPanel(sock, jid, msg, panelBox('FORB1D CALCULATOR', [`EXPR   : ${args}`, `RESULT : ${result}`]), [], { readKey });

          } else if (cmd === 'info') {
            const target = getTargetJid(msg, jid, sock, isGroup);
            const text = panelBox(
              'TARGET INTEL',
              [
                `CHAT   : ${chatType}`,
                `ID     : ${target.split('@')[0]}`,
                `GRANT  : ${grantedUsers.has(target) ? 'YES' : 'NO'}`,
                `MSG ID : ${(ctx?.stanzaId || msg.key.id || '').slice(0, 16)}`,
              ],
              `User: ${jidTag(target)}`
            );
            await sendPanel(sock, jid, msg, text, [target], { readKey });

          } else if (cmd === 'timer') {
            const [secRaw, ...labelParts] = args.split(/\s+/);
            const secs = parseInt(secRaw, 10);
            if (!secs || secs < 5 || secs > 600) {
              await sendPanel(sock, jid, msg, panelBox('USAGE', ['^timer <5-600 sec> [label]', 'Example: ^timer 60 break over']), [], { readKey });
              continue;
            }
            const label = labelParts.join(' ') || 'Timer complete';
            await sendPanel(sock, jid, msg, panelBox('TIMER ARMED', [`TIME  : ${secs}s`, `LABEL : ${label}`]), [], { readKey });
            setTimeout(() => {
              if (studyCutoffActive || !activeSock) return;
              sendPanel(activeSock, jid, null, panelBox('TIMER DONE', [`LABEL : ${label}`, `ELAPSED: ${secs}s`]), [], { human: false }).catch(() => {});
            }, secs * 1000);

          } else if (cmd === 'del') {
            if (!ctx?.stanzaId) {
              await sendPanel(sock, jid, msg, panelBox('USAGE', ['Reply to your message with ^del']));
              continue;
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
        }
      }
    });
  } catch (err) {
    isStarting = false;
    console.error('Startup error — retrying in 5s:', err?.message || err);
    if (!studyCutoffActive) {
      setTimeout(() => startBot().catch(() => {}), 5000);
    }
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
  console.log(`\nReceived ${signal}. Shutting down cleanly...`);
  stopAllLoops();
  try { activeSock?.end(new Error(signal)); } catch {}
  await pool.end().catch(() => {});
  process.exit(0);
}

process.on('SIGINT', () => gracefulExit('SIGINT'));
process.on('SIGTERM', () => gracefulExit('SIGTERM'));

if (scheduleStudyCutoff()) {
  startBot().catch((err) => console.error('Fatal startup error:', err));
}
