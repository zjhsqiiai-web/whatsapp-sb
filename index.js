import crypto from 'node:crypto';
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
const GRANTED_COOLDOWN_MS = 1200;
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
const snipeVault = new Map();        // id -> { jid, sender, pushName, text, secret, ts }
const snipeAlerted = new Map();      // dedupKey -> expiresAt
const lidToPn = new Map();           // lidJid -> pnJid (@s.whatsapp.net)
const groupCache = new Map();        // jid -> { meta, ts }
const retryMap = new Map();          // key -> { val, ts }

const grantedUsers = new Set();
const snipeChats = new Set();        // Watched chat JIDs (persisted in Postgres)
const autoReactMap = new Map();      // normalizedUserId -> { emoji, displayJid } (persisted in Postgres)
const activeUserTimers = new Set();
const gcncLoops = new Map();         // jid -> loop state
const csLoops = new Map();           // jid -> loop state
const rsLoops = new Map();           // jid -> loop state
const presenceModes = new Map();     // jid -> { mode, timer, toggle }
const radarTargets = new Map();      // bareId -> { targetJid, notifyJid, lastAlertByState: Map }

let globalPresenceMode = null;       // null | 'online' | 'ghost'
let globalPresenceTimer = null;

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

let authStore = null;
let grantsLoaded = false;
let snipeChatsLoaded = false;
let autoReactLoaded = false;
let loopsRestored = false;
let flushAuthNow = async () => {};

if (!DB_URL) {
  console.error('Missing DATABASE_URL. Set your Postgres URI in Railway Variables first.');
  process.exit(1);
}

function sanitizeDbUrl(raw) {
  try {
    const u = new URL(raw);
    u.searchParams.delete('sslmode');
    return u.toString();
  } catch {
    return raw;
  }
}

const useSsl = !DB_URL.includes('.railway.internal') && !DB_URL.includes('localhost');
const pool = new pg.Pool({
  connectionString: sanitizeDbUrl(DB_URL),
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

function extractFirstGrapheme(str) {
  const clean = (str || '').trim();
  if (!clean) return '';
  if (typeof Intl !== 'undefined' && Intl.Segmenter) {
    const seg = new Intl.Segmenter('en', { granularity: 'grapheme' });
    const first = seg.segment(clean)[Symbol.iterator]().next().value;
    return first?.segment || '';
  }
  return [...clean][0] || '';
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

// Single 60s sweeper keeps RAM flat over 24/7 runs
const sweeperInterval = setInterval(() => {
  const now = Date.now();
  for (const [k, exp] of botSentIds) { if (now >= exp) botSentIds.delete(k); }
  for (const [k, exp] of recentBotPayloads) { if (now >= exp) recentBotPayloads.delete(k); }
  for (const [k, exp] of processedIds) { if (now >= exp) processedIds.delete(k); }
  for (const [k, exp] of snipeAlerted) { if (now >= exp) snipeAlerted.delete(k); }

  pruneMapByTtl(userCooldowns, now, 400, (ts) => ts, 60_000);
  pruneMapByTtl(msgCache, now, 500, (e) => e.ts, 30 * 60_000);
  pruneMapByTtl(snipeVault, now, 1500, (e) => e.ts, 2 * 60 * 60_000);
  pruneMapByTtl(groupCache, now, 200, (e) => e.ts, 5 * 60_000);
  pruneMapByTtl(retryMap, now, 500, (e) => e.ts, 10 * 60_000);
  while (lidToPn.size > 1000) lidToPn.delete(lidToPn.keys().next().value);
}, 60_000);

// Watchdog: recovers automatically if a socket ever stalls silently
const watchdogInterval = setInterval(() => {
  if (isShuttingDown || isLoggedOut || isConnected || isStarting || reconnectTimer) return;
  if (lastDisconnectAt && Date.now() - lastDisconnectAt > 45_000) {
    console.log('Watchdog: socket stalled offline — forcing clean reconnect...');
    void startBot();
  }
}, 30_000);

// ---------------- CLEAN MINIMALIST HUD & SHOWCASE ENGINE ----------------
function bar(pct, size = 10) {
  const clamped = Math.max(0, Math.min(100, pct));
  const filled = Math.round((clamped / 100) * size);
  return `${'█'.repeat(filled)}${'░'.repeat(size - filled)} ${clamped}%`;
}

function hud(tag, title, lines, opts = {}) {
  const {
    icon = '◈',
    sub = 'SYSTEM',
    footer = '',
    badge = 'FORB1D // v7.0',
    strike = false,
  } = opts;

  const heading = strike ? `~*${title}*~` : `*${title}*`;
  const out = [
    `${icon} *𝗙𝗢𝗥𝗕𝟭𝗗* ⟐ \`${tag}\``,
    `▸ ${heading}  _${sub}_`,
    '```',
    ...lines,
    '```',
  ];
  if (footer) out.push(`╰▸ ${footer}`);
  out.push(`⟐ _${badge}_`);
  return out.join('\n');
}

function buildCommandShowcase(chatType, roleLabel) {
  return [
    `◈ *𝗙𝗢𝗥𝗕𝟭𝗗 // 𝗖𝗢𝗠𝗠𝗔𝗡𝗗 𝗛𝗨𝗕* ◈`,
    `▸ \`v7.0\` · \`${chatType}\` · \`${roleLabel}\``,
    ``,
    `┌─ *CORE*`,
    `│ \`^panel\`  \`^ping\`  \`^alive\``,
    `└ \`^uptime\`  \`^info\`  \`^del\``,
    ``,
    `┌─ *INTERCEPT & RADAR* _(DM Alerts)_`,
    `│ \`^snipe\`  \`^unsnipe\`  \`^snipes\``,
    `└ \`^radar\`  \`^unradar\`  \`^radars\``,
    ``,
    `┌─ *AUTO-REACT* _(Unlimited Users)_`,
    `│ \`^autoreact @u1 @u2 <emoji>\``,
    `└ \`^unautoreact\`  \`^autoreacts\``,
    ``,
    `┌─ *PRESENCE*  _(\`^p <mode>\`)_`,
    `│ \`typing\` · \`rec\` · \`glitch\` · \`mirror\``,
    `│ \`fake <sec> [rec]\` · \`online\` · \`ghost\``,
    `└ \`off\` · \`alloff\``,
    ``,
    `┌─ *GROUP OPS*`,
    `│ \`^gccreate [name] @u1 @u2\``,
    `│ \`^gcinfo\`  \`^admins\`  \`^poll\``,
    `└ \`^who\`  \`^ship\``,
    ``,
    `┌─ *LOOPS* _(Auto-Resume)_`,
    `│ \`^cs\` ➔ \`^uncs\`   \`^rs\` ➔ \`^unrs\``,
    `└ \`^gcnc\` ➔ \`^ungcnc\`  \`^stopall\``,
    ``,
    `┌─ *FUN & UTILS*`,
    `│ \`^vibe\`  \`^judge\`  \`^rate\`  \`^hack\``,
    `│ \`^type\`  \`^8ball\`  \`^coin\`  \`^roll\``,
    `└ \`^mock\`  \`^react\`  \`^calc\`  \`^timer\``,
    ``,
    `┌─ *ACCESS* _(Full Clearance)_`,
    `└ \`^grant\`  \`^revoke\`  \`^grants\``,
    ``,
    `⟐ _FORB1D // ZERO-LEAK ENGINE_`,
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

function learnIdentityPair(idA, idB) {
  const a = normalizeId(idA);
  const b = normalizeId(idB);
  if (!a || !b || a === b) return;
  if (a.endsWith('@lid') && b.endsWith('@s.whatsapp.net')) lidToPn.set(a, b);
  else if (b.endsWith('@lid') && a.endsWith('@s.whatsapp.net')) lidToPn.set(b, a);
}

function learnFromGroupMeta(meta) {
  if (!meta?.participants) return;
  for (const p of meta.participants) {
    const ids = [p.id, p.lid, p.phoneNumber].map(normalizeId).filter(Boolean);
    const pn = ids.find((x) => x.endsWith('@s.whatsapp.net'));
    const lid = ids.find((x) => x.endsWith('@lid'));
    if (pn && lid) lidToPn.set(lid, pn);
  }
}

function learnFromMessage(msg) {
  if (!msg?.key) return;
  learnIdentityPair(msg.key.participant, msg.key.participantAlt);
  learnIdentityPair(msg.key.remoteJid, msg.key.remoteJidAlt);
}

function toPreferredDmJid(jid) {
  const norm = normalizeId(jid);
  if (!norm) return '';
  if (norm.endsWith('@lid') && lidToPn.has(norm)) return lidToPn.get(norm);
  return norm;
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
  const pn = unique.find((x) => x.endsWith('@s.whatsapp.net'));
  for (const id of unique) {
    if (pn && id.endsWith('@lid')) lidToPn.set(id, pn);
  }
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

function getActualSenderIds(sock, msg, jid, isGroup) {
  if (msg.key.fromMe) {
    return [...new Set([sock?.user?.id, sock?.user?.lid].map(normalizeId).filter(Boolean))];
  }
  return getSenderIds(msg, jid, isGroup);
}

function isGrantedSender(msg, jid, isGroup) {
  return getSenderIds(msg, jid, isGroup).some((id) => grantedUsers.has(id));
}

async function resolveAllIdsForTarget(sock, jid, isGroup, targetJid) {
  const norm = normalizeId(targetJid);
  const found = new Set(norm ? [norm] : []);
  if (norm.endsWith('@lid') && lidToPn.has(norm)) found.add(lidToPn.get(norm));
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

// ---------------- AUTO-REACT ENGINE (POSTGRES PERSISTED, UNLIMITED USERS) ----------------
async function initAutoReactTable() {
  if (autoReactLoaded) return;
  await dbQuery(`
    CREATE TABLE IF NOT EXISTS wa_autoreact (
      user_id TEXT PRIMARY KEY,
      emoji TEXT NOT NULL,
      display_jid TEXT NOT NULL,
      added_at BIGINT NOT NULL
    )
  `);
  const { rows } = await dbQuery('SELECT user_id, emoji, display_jid FROM wa_autoreact');
  autoReactMap.clear();
  for (const row of rows) {
    autoReactMap.set(normalizeId(row.user_id), {
      emoji: row.emoji,
      displayJid: normalizeId(row.display_jid),
    });
  }
  autoReactLoaded = true;
  console.log(`Loaded ${autoReactMap.size} auto-react rule ID(s) from Postgres.`);
}

async function setAutoReactForIds(ids, emoji, displayJid) {
  const unique = [...new Set(ids.map(normalizeId).filter(Boolean))];
  const preferred = toPreferredDmJid(displayJid) || unique[0];
  if (!unique.length || !emoji) return [];
  const now = Date.now();
  for (const id of unique) {
    autoReactMap.set(id, { emoji, displayJid: preferred });
    await dbQuery(
      `INSERT INTO wa_autoreact (user_id, emoji, display_jid, added_at)
       VALUES ($1, $2, $3, $4)
       ON CONFLICT (user_id) DO UPDATE SET
         emoji = EXCLUDED.emoji,
         display_jid = EXCLUDED.display_jid,
         added_at = EXCLUDED.added_at`,
      [id, emoji, preferred, now]
    );
  }
  return unique;
}

async function removeAutoReactForIds(ids) {
  const unique = [...new Set(ids.map(normalizeId).filter(Boolean))];
  if (!unique.length) return 0;
  let removed = 0;
  for (const id of unique) {
    if (autoReactMap.delete(id)) removed++;
  }
  await dbQuery('DELETE FROM wa_autoreact WHERE user_id = ANY($1::text[])', [unique]);
  return removed;
}

async function clearAllAutoReacts() {
  const count = autoReactMap.size;
  autoReactMap.clear();
  await dbQuery('DELETE FROM wa_autoreact');
  return count;
}

function getUniqueAutoReactEntries() {
  const byDisplay = new Map();
  for (const entry of autoReactMap.values()) {
    const key = toPreferredDmJid(entry.displayJid);
    if (key && !byDisplay.has(key)) byDisplay.set(key, entry.emoji);
  }
  return [...byDisplay.entries()]; // [[displayJid, emoji], ...]
}

function checkAutoReact(sock, msg, upsertType) {
  if (!autoReactMap.size || !msg?.key?.id || !msg?.message) return;
  if (isBotSentId(msg.key.id)) return;
  if (upsertType === 'append') {
    const msgMs = extractTimestampMs(msg);
    if (!msgMs || msgMs < startTime - 3000 || Date.now() - msgMs > 20_000) return;
  }

  const raw = msg.message;
  if (raw.reactionMessage || raw.protocolMessage || raw.editedMessage || raw.secretEncryptedMessage) return;

  const jid = normalizeId(msg.key.remoteJid);
  if (!jid || jid === 'status@broadcast') return;
  const isGroup = jid.endsWith('@g.us');

  const senderIds = getActualSenderIds(sock, msg, jid, isGroup);
  let matchedEmoji = null;

  for (const id of senderIds) {
    const hit = autoReactMap.get(id) || autoReactMap.get(toPreferredDmJid(id));
    if (hit?.emoji) {
      matchedEmoji = hit.emoji;
      break;
    }
  }
  if (!matchedEmoji) return;

  void sock.sendMessage(jid, {
    react: { text: matchedEmoji, key: msg.key },
  }).catch(() => {});
}

// ---------------- SNIPE WATCH PERSISTENCE & VAULT ----------------
async function initSnipeTable() {
  if (snipeChatsLoaded) return;
  await dbQuery(`
    CREATE TABLE IF NOT EXISTS wa_snipe_chats (
      jid TEXT PRIMARY KEY,
      added_at BIGINT NOT NULL
    )
  `);
  const { rows } = await dbQuery('SELECT jid FROM wa_snipe_chats');
  snipeChats.clear();
  for (const row of rows) snipeChats.add(normalizeId(row.jid));
  snipeChatsLoaded = true;
  console.log(`Loaded ${snipeChats.size} snipe-watched chat(s) from Postgres.`);
}

async function enableSnipeChat(jid) {
  const norm = normalizeId(jid);
  snipeChats.add(norm);
  await dbQuery(
    `INSERT INTO wa_snipe_chats (jid, added_at) VALUES ($1, $2)
     ON CONFLICT (jid) DO UPDATE SET added_at = EXCLUDED.added_at`,
    [norm, Date.now()]
  );
}

async function disableSnipeChat(jid) {
  const norm = normalizeId(jid);
  const existed = snipeChats.delete(norm);
  await dbQuery('DELETE FROM wa_snipe_chats WHERE jid = $1', [norm]);
  return existed;
}

function describeMessageContent(rawMsg) {
  const m = unwrapMessage(rawMsg);
  if (!m) return '';
  if (m.conversation) return m.conversation;
  if (m.extendedTextMessage?.text) return m.extendedTextMessage.text;
  if (m.imageMessage) {
    return m.imageMessage.caption ? `[Photo] ${m.imageMessage.caption}` : '[Photo]';
  }
  if (m.videoMessage) {
    const tag = m.videoMessage.gifPlayback ? '[GIF]' : '[Video]';
    return m.videoMessage.caption ? `${tag} ${m.videoMessage.caption}` : tag;
  }
  if (m.audioMessage) {
    return m.audioMessage.ptt ? '[Voice Note]' : '[Audio]';
  }
  if (m.stickerMessage) return '[Sticker]';
  if (m.documentMessage) {
    const name = m.documentMessage.fileName || 'Document';
    return m.documentMessage.caption ? `[File: ${name}] ${m.documentMessage.caption}` : `[File: ${name}]`;
  }
  if (m.contactMessage) return `[Contact: ${m.contactMessage.displayName || 'Shared'}]`;
  if (m.locationMessage) return '[Location]';
  if (m.pollCreationMessage || m.pollCreationMessageV3) {
    const name = (m.pollCreationMessage || m.pollCreationMessageV3).name || '';
    return `[Poll] ${name}`.trim();
  }
  return '';
}

function extractMessageSecret(rawMsg) {
  if (!rawMsg) return null;
  const direct = rawMsg.messageContextInfo?.messageSecret;
  if (direct) return Buffer.from(direct);
  const inner = unwrapMessage(rawMsg);
  const nested = inner?.messageContextInfo?.messageSecret;
  return nested ? Buffer.from(nested) : null;
}

function recordForSnipe(msg) {
  if (!msg?.key?.id || !msg?.message) return;
  const jid = normalizeId(msg.key.remoteJid);
  if (!jid || jid === 'status@broadcast') return;
  if (isBotSentId(msg.key.id)) return;

  const raw = msg.message;
  if (raw.protocolMessage || raw.editedMessage || raw.secretEncryptedMessage || raw.reactionMessage) return;

  const text = describeMessageContent(raw);
  if (!text) return;

  const isGroup = jid.endsWith('@g.us');
  const sender = normalizeId(
    isGroup ? (msg.key.participantAlt || msg.key.participant || msg.participant) : (msg.key.fromMe ? activeSock?.user?.id : jid)
  );

  snipeVault.set(msg.key.id, {
    jid,
    sender,
    pushName: msg.pushName || '',
    text: text.slice(0, 1200),
    secret: extractMessageSecret(raw),
    ts: Date.now(),
  });
  if (snipeVault.size > 1600) snipeVault.delete(snipeVault.keys().next().value);
}

function decryptSecretEdit(secEncMsg, vaultEntry, targetId, senderJid) {
  try {
    if (!vaultEntry?.secret || !secEncMsg?.encPayload || !secEncMsg?.encIv || !targetId || !senderJid) {
      return null;
    }
    const secretBuf = Buffer.from(vaultEntry.secret);
    const encPayload = Buffer.from(secEncMsg.encPayload);
    const encIv = Buffer.from(secEncMsg.encIv);
    if (encPayload.length <= 16) return null;

    const senderBuf = Buffer.from(senderJid);
    const sign = Buffer.concat([
      Buffer.from(targetId),
      senderBuf,
      senderBuf,
      Buffer.from('Message Edit'),
      Buffer.from([1]),
    ]);
    const prk = crypto.createHmac('sha256', Buffer.alloc(32)).update(secretBuf).digest();
    const decKey = crypto.createHmac('sha256', prk).update(sign).digest();

    const ciphertext = encPayload.subarray(0, encPayload.length - 16);
    const authTag = encPayload.subarray(encPayload.length - 16);
    const decipher = crypto.createDecipheriv('aes-256-gcm', decKey, encIv);
    decipher.setAuthTag(authTag);
    const decrypted = Buffer.concat([decipher.update(ciphertext), decipher.final()]);
    return proto.Message.decode(decrypted);
  } catch {
    return null;
  }
}

function markSnipeAlerted(dedupKey) {
  const now = Date.now();
  const exp = snipeAlerted.get(dedupKey);
  if (exp && now < exp) return false;
  snipeAlerted.set(dedupKey, now + 30_000);
  return true;
}

async function getSnipeRecipients(sock, sourceJid) {
  if (sourceJid.endsWith('@g.us')) {
    try { await getGroupMeta(sock, sourceJid); } catch {}
  }

  const recipients = new Set();
  const selfJid = normalizeId(sock?.user?.id);
  if (selfJid) recipients.add(selfJid);

  for (const id of grantedUsers) {
    const preferred = toPreferredDmJid(id);
    if (preferred && !preferred.endsWith('@g.us')) {
      recipients.add(preferred);
    }
  }
  return [...recipients];
}

async function dispatchSnipeAlert(sock, { kind, chatJid, senderJid, pushName, originalText, newText }) {
  const recipients = await getSnipeRecipients(sock, chatJid);
  if (!recipients.length) return;

  let chatLabel = 'DIRECT MESSAGE';
  if (chatJid.endsWith('@g.us')) {
    try {
      const meta = await getGroupMeta(sock, chatJid);
      chatLabel = (meta.subject || 'GROUP CHAT').slice(0, 28);
    } catch {
      chatLabel = chatJid.split('@')[0];
    }
  } else {
    chatLabel = `DM (${chatJid.split('@')[0]})`;
  }

  const cleanSender = toPreferredDmJid(senderJid);
  const whoLine = pushName ? `${pushName} (${cleanSender.split('@')[0]})` : cleanSender.split('@')[0] || 'Unknown';
  const timeStr = new Date().toLocaleTimeString('en-IN', {
    timeZone: 'Asia/Kolkata',
    hour: '2-digit',
    minute: '2-digit',
    second: '2-digit',
  });

  const isEdit = kind === 'EDITED';
  const cardParts = [
    `${isEdit ? '✏️' : '🗑️'} *𝗙𝗢𝗥𝗕𝟭𝗗* ⟐ \`SNIPE ${kind}\``,
    `▸ *${isEdit ? 'MESSAGE EDITED' : 'MESSAGE DELETED'}*  _INTERCEPT_`,
    '```',
    `CHAT : ${chatLabel}`,
    `FROM : ${whoLine}`,
    `TIME : ${timeStr} IST`,
    '```',
    `┌─ *ORIGINAL*`,
    `> ${originalText.replace(/\n/g, '\n> ')}`,
  ];

  if (isEdit) {
    cardParts.push(`┌─ *NEW*`);
    cardParts.push(`> ${(newText || '[Empty]').replace(/\n/g, '\n> ')}`);
  }

  if (cleanSender) cardParts.push(`╰▸ Suspect: ${jidTag(cleanSender)}`);
  cardParts.push(`⟐ _FORB1D // SNIPE ENGINE_`);

  const alertText = cardParts.join('\n');
  const mentions = cleanSender ? [cleanSender] : [];

  for (const dmJid of recipients) {
    await sendPanel(sock, dmJid, null, alertText, mentions, { human: false });
    await sleep(180);
  }
}

async function inspectSnipeEvent(sock, msg) {
  if (!msg?.key?.remoteJid || !msg?.message) return;
  const chatJid = normalizeId(msg.key.remoteJid);
  if (!snipeChats.has(chatJid)) return;

  const raw = msg.message;
  const unwrapped = unwrapMessage(raw);
  const pm =
    raw.protocolMessage ||
    raw.editedMessage?.message?.protocolMessage ||
    unwrapped?.protocolMessage ||
    null;

  if (pm && (pm.type === 0 || pm.type === 'REVOKE' || pm.type === proto.Message.ProtocolMessage.Type?.REVOKE)) {
    const targetId = pm.key?.id;
    if (!targetId || isBotSentId(targetId)) return;
    if (!markSnipeAlerted(`del:${targetId}`)) return;

    const cached = snipeVault.get(targetId);
    const originalText = cached?.text || '[Original not in RAM — sent before bot boot]';
    const senderJid =
      cached?.sender ||
      normalizeId(pm.key?.participant || msg.key.participantAlt || msg.key.participant || chatJid);

    await dispatchSnipeAlert(sock, {
      kind: 'DELETED',
      chatJid,
      senderJid,
      pushName: cached?.pushName || msg.pushName || '',
      originalText,
      newText: '',
    });
    return;
  }

  if (
    pm &&
    (pm.type === 14 ||
      pm.type === 'MESSAGE_EDIT' ||
      pm.type === proto.Message.ProtocolMessage.Type?.MESSAGE_EDIT ||
      pm.editedMessage)
  ) {
    const targetId = pm.key?.id;
    if (!targetId || isBotSentId(targetId)) return;
    const newText = describeMessageContent(pm.editedMessage);
    if (!newText) return;
    if (!markSnipeAlerted(`edit:${targetId}:${newText.slice(0, 40)}`)) return;

    const cached = snipeVault.get(targetId);
    const originalText = cached?.text || '[Original not in RAM — sent before bot boot]';
    const senderJid =
      cached?.sender ||
      normalizeId(pm.key?.participant || msg.key.participantAlt || msg.key.participant || chatJid);

    snipeVault.set(targetId, {
      jid: chatJid,
      sender: senderJid,
      pushName: cached?.pushName || msg.pushName || '',
      text: newText.slice(0, 1200),
      secret: cached?.secret || null,
      ts: Date.now(),
    });

    await dispatchSnipeAlert(sock, {
      kind: 'EDITED',
      chatJid,
      senderJid,
      pushName: cached?.pushName || msg.pushName || '',
      originalText,
      newText,
    });
    return;
  }

  const secEnc = raw.secretEncryptedMessage || unwrapped?.secretEncryptedMessage;
  if (secEnc && (secEnc.secretEncType === 1 || secEnc.secretEncType === 'MESSAGE_EDIT')) {
    const targetId = secEnc.targetMessageKey?.id;
    if (!targetId || isBotSentId(targetId)) return;
    const cached = snipeVault.get(targetId);
    const senderJid =
      cached?.sender ||
      normalizeId(secEnc.targetMessageKey?.participant || msg.key.participant || chatJid);

    const decryptedProto = decryptSecretEdit(secEnc, cached, targetId, senderJid);
    const newText = decryptedProto
      ? describeMessageContent(decryptedProto)
      : '[Encrypted edit detected — original secret unavailable]';
    if (!markSnipeAlerted(`sedit:${targetId}:${newText.slice(0, 40)}`)) return;

    if (decryptedProto && newText) {
      snipeVault.set(targetId, {
        jid: chatJid,
        sender: senderJid,
        pushName: cached?.pushName || msg.pushName || '',
        text: newText.slice(0, 1200),
        secret: cached?.secret || null,
        ts: Date.now(),
      });
    }

    await dispatchSnipeAlert(sock, {
      kind: 'EDITED',
      chatJid,
      senderJid,
      pushName: cached?.pushName || msg.pushName || '',
      originalText: cached?.text || '[Original not in RAM]',
      newText,
    });
  }
}

// ---------------- OP PRESENCE & RADAR ENGINE ----------------
function stopChatPresence(jid, sendPaused = true) {
  const norm = normalizeId(jid);
  const entry = presenceModes.get(norm);
  if (!entry) return false;
  if (entry.timer) clearInterval(entry.timer);
  presenceModes.delete(norm);
  if (sendPaused && isConnected && activeSock) {
    void activeSock.sendPresenceUpdate('paused', norm).catch(() => {});
  }
  return true;
}

function stopGlobalPresence() {
  const was = globalPresenceMode;
  globalPresenceMode = null;
  if (globalPresenceTimer) {
    clearInterval(globalPresenceTimer);
    globalPresenceTimer = null;
  }
  return was;
}

function stopAllPresence() {
  for (const jid of [...presenceModes.keys()]) stopChatPresence(jid, false);
  stopGlobalPresence();
}

function startChatPresenceMode(sock, jid, mode) {
  const norm = normalizeId(jid);
  stopChatPresence(norm, false);

  const entry = { mode, timer: null, toggle: false };
  presenceModes.set(norm, entry);

  if (mode === 'typing' || mode === 'rec') {
    const waState = mode === 'typing' ? 'composing' : 'recording';
    const fire = () => {
      if (!isConnected || !activeSock || isShuttingDown) return;
      void activeSock.sendPresenceUpdate(waState, norm).catch(() => {});
    };
    fire();
    entry.timer = setInterval(fire, 7500);
  } else if (mode === 'glitch') {
    const fire = () => {
      if (!isConnected || !activeSock || isShuttingDown) return;
      entry.toggle = !entry.toggle;
      const waState = entry.toggle ? 'composing' : 'recording';
      void activeSock.sendPresenceUpdate(waState, norm).catch(() => {});
    };
    fire();
    entry.timer = setInterval(fire, 2800);
  } else if (mode === 'mirror') {
    if (sock && isConnected) {
      void sock.presenceSubscribe(norm).catch(() => {});
    }
  }
}

function startGlobalPresenceMode(mode) {
  stopGlobalPresence();
  globalPresenceMode = mode;
  const waState = mode === 'online' ? 'available' : 'unavailable';
  const fire = () => {
    if (!isConnected || !activeSock || isShuttingDown) return;
    void activeSock.sendPresenceUpdate(waState).catch(() => {});
  };
  fire();
  globalPresenceTimer = setInterval(fire, 25_000);
}

async function resubscribePresenceWatchers(sock) {
  if (!sock || !isConnected) return;
  for (const [jid, entry] of presenceModes) {
    if (entry.mode === 'mirror') {
      await sock.presenceSubscribe(jid).catch(() => {});
    }
  }
  for (const entry of radarTargets.values()) {
    await sock.presenceSubscribe(entry.targetJid).catch(() => {});
  }
  if (globalPresenceMode) {
    const waState = globalPresenceMode === 'online' ? 'available' : 'unavailable';
    await sock.sendPresenceUpdate(waState).catch(() => {});
  }
}

function handlePresenceUpdate(sock, update) {
  if (!update?.id || !update?.presences) return;
  const chatJid = normalizeId(update.id);
  const selfBare = normalizeId(sock?.user?.id).split('@')[0];

  for (const [rawParticipant, info] of Object.entries(update.presences)) {
    const pJid = normalizeId(rawParticipant);
    const pBare = pJid.split('@')[0];
    if (!pBare || pBare === selfBare) continue;

    const state = info?.lastKnownPresence;
    if (!state) continue;

    const chatMode = presenceModes.get(chatJid);
    if (chatMode?.mode === 'mirror' && isConnected && activeSock) {
      if (state === 'composing' || state === 'recording') {
        void activeSock.sendPresenceUpdate(state, chatJid).catch(() => {});
      } else if (state === 'paused' || state === 'unavailable') {
        void activeSock.sendPresenceUpdate('paused', chatJid).catch(() => {});
      }
    }

    const radar = radarTargets.get(pBare);
    if (radar && (state === 'available' || state === 'composing' || state === 'recording')) {
      const now = Date.now();
      const lastSent = radar.lastAlertByState.get(state) || 0;
      if (now - lastSent < 45_000) continue;
      radar.lastAlertByState.set(state, now);

      const labelMap = {
        available: 'CAME ONLINE 🟢',
        composing: 'STARTED TYPING ⌨️',
        recording: 'RECORDING VOICE 🎙️',
      };
      const timeStr = new Date().toLocaleTimeString('en-IN', {
        timeZone: 'Asia/Kolkata',
        hour: '2-digit',
        minute: '2-digit',
        second: '2-digit',
      });
      const where = chatJid.endsWith('@g.us') ? 'IN GROUP' : 'IN DM';
      const targetDm = toPreferredDmJid(radar.targetJid);
      const alertCard = hud('RADAR', 'LIVE PRESENCE HIT', [
        `STATUS : ${labelMap[state]}`,
        `SCOPE  : ${where}`,
        `TIME   : ${timeStr} IST`,
      ], { icon: '📡', sub: 'TARGET ACTIVITY', footer: `Target: ${jidTag(targetDm)}` });

      void sendPanel(sock, radar.notifyJid, null, alertCard, [targetDm], { human: false });
    }
  }
}

// ---------------- PERSISTENT LOOP STORE ----------------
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

    if (!isConnected || !activeSock || Date.now() < reconnectReadyAt) {
      schedule(1000);
      return;
    }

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

// ---------------- ONE-SHOT GROUP CREATOR WITH FULL FALLBACKS ----------------
async function createGroupWithFallbacks(sock, sourceJid, isGroup, subject, rawTargets) {
  const selfBare = normalizeId(sock?.user?.id).split('@')[0];
  const selfLidBare = normalizeId(sock?.user?.lid).split('@')[0];

  const resolvedTargets = [];
  const seenBare = new Set();

  for (const raw of rawTargets) {
    const linked = await resolveAllIdsForTarget(sock, sourceJid, isGroup, raw);
    const pn = linked.find((x) => x.endsWith('@s.whatsapp.net'));
    const primary = pn || normalizeId(raw);
    const bare = primary.split('@')[0];
    if (!primary || !bare || bare === selfBare || bare === selfLidBare || seenBare.has(bare)) continue;
    seenBare.add(bare);
    resolvedTargets.push({ primary, all: linked });
  }

  if (!resolvedTargets.length) {
    throw new Error('No valid target users found (tag @users, reply, or run in DM).');
  }

  const primaryList = resolvedTargets.map((t) => t.primary);
  let created = null;
  let usedFallback = false;
  const failedTargets = [];

  // Layer 1: Direct groupCreate with all resolved participants
  try {
    created = await withTimeout(sock.groupCreate(subject, primaryList), 15_000);
  } catch (err) {
    usedFallback = true;
    // Layer 2: Isolate bad/privacy-locked JIDs — create with first accepted user, then add remaining one by one
    let seedIndex = -1;
    for (let i = 0; i < resolvedTargets.length; i++) {
      const candidates = [resolvedTargets[i].primary, ...resolvedTargets[i].all.filter((x) => x !== resolvedTargets[i].primary)];
      for (const jidTry of candidates) {
        try {
          created = await withTimeout(sock.groupCreate(subject, [jidTry]), 15_000);
          seedIndex = i;
          break;
        } catch {}
      }
      if (created) break;
      failedTargets.push(resolvedTargets[i].primary);
    }

    if (!created) {
      // Layer 2b: Last-resort empty group create (supported on newer WA servers)
      try {
        created = await withTimeout(sock.groupCreate(subject, []), 15_000);
      } catch (err2) {
        throw new Error(err2?.message || err?.message || 'WhatsApp rejected groupCreate');
      }
    } else {
      for (let i = 0; i < resolvedTargets.length; i++) {
        if (i === seedIndex) continue;
        const target = resolvedTargets[i];
        try {
          const res = await withTimeout(sock.groupParticipantsUpdate(created.id, [target.primary], 'add'), 10_000);
          const status = String(res?.[0]?.status || '200');
          if (status !== '200' && status !== '409') {
            failedTargets.push(target.primary);
          }
        } catch {
          failedTargets.push(target.primary);
        }
        await sleep(300);
      }
    }
  }

  // Verify who actually made it into the created group (catches silent 403 privacy drops)
  const joinedBares = new Set();
  const groupParticipants = created?.participants || [];
  for (const p of groupParticipants) {
    for (const id of [p.id, p.lid, p.phoneNumber]) {
      const b = normalizeId(id).split('@')[0];
      if (b) joinedBares.add(b);
    }
  }

  if (joinedBares.size > 0) {
    for (const t of resolvedTargets) {
      const anyIn = t.all.some((id) => joinedBares.has(id.split('@')[0])) || joinedBares.has(t.primary.split('@')[0]);
      if (!anyIn && !failedTargets.includes(t.primary)) {
        failedTargets.push(t.primary);
      }
    }
  }

  // Layer 3: Pull invite link fallback (and DM anyone blocked by group privacy)
  let inviteLink = '';
  try {
    const code = await withTimeout(sock.groupInviteCode(created.id), 8000);
    if (code) inviteLink = `https://chat.whatsapp.com/${code}`;
  } catch {}

  let dmInvitesSent = 0;
  if (inviteLink && failedTargets.length) {
    for (const targetJid of failedTargets) {
      const dmTarget = toPreferredDmJid(targetJid);
      if (!dmTarget || dmTarget.endsWith('@g.us')) continue;
      const inviteCard = hud('INVITE', 'GROUP ACCESS LINK', [
        `GROUP : ${subject.slice(0, 26)}`,
        `NOTE  : Direct add blocked by privacy`,
      ], { icon: '🔗', sub: 'AUTO FALLBACK', footer: inviteLink });
      const sent = await sendPanel(sock, dmTarget, null, inviteCard, [], { human: false });
      if (sent) dmInvitesSent += 1;
      await sleep(250);
    }
  }

  // Drop clean welcome HUD inside the new GC
  const welcomeCard = hud('GROUP', 'SECTOR ONLINE', [
    `NAME    : ${subject.slice(0, 26)}`,
    `ADDED   : ${Math.max(0, resolvedTargets.length - failedTargets.length)} / ${resolvedTargets.length}`,
    `STATUS  : INITIALIZED`,
  ], { icon: '◈', sub: 'CREATED BY FORB1D' });
  await sendPanel(sock, created.id, null, welcomeCard, [], { human: false });

  return {
    groupJid: created.id,
    subject,
    totalRequested: resolvedTargets.length,
    addedCount: Math.max(0, resolvedTargets.length - failedTargets.length),
    failedTargets,
    inviteLink,
    dmInvitesSent,
    usedFallback,
  };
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

function getAllExplicitTargetJids(msg, chatJid, isGroup) {
  const ctx = extractContext(msg);
  const targets = [];
  if (ctx?.mentionedJid?.length) {
    for (const j of ctx.mentionedJid) {
      const norm = normalizeId(j);
      if (norm) targets.push(norm);
    }
  }
  if (!targets.length && ctx?.participant) {
    const norm = normalizeId(ctx.participant);
    if (norm) targets.push(norm);
  }
  if (!targets.length && !isGroup) {
    const norm = normalizeId(chatJid);
    if (norm) targets.push(norm);
  }
  return [...new Set(targets)];
}

function getExplicitTargetJid(msg, chatJid, isGroup) {
  return getAllExplicitTargetJids(msg, chatJid, isGroup)[0] || '';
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
    if (globalPresenceMode === 'ghost') {
      void liveSock.sendPresenceUpdate('unavailable').catch(() => {});
    }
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
  learnFromGroupMeta(meta);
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
      pres: stopChatPresence(jid, true),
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

    learnFromMessage(msg);
    cacheMessage(msg.key.id, msg.message);

    // Passive Pipelines: run BEFORE auth checks so deletes/edits & auto-reacts work on ANY user
    void inspectSnipeEvent(sock, msg);
    recordForSnipe(msg);
    checkAutoReact(sock, msg, upsertType);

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

    // Both Owner and Granted Users have full command clearance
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
      const s4 = preKilled ? preKilled.pres : stopChatPresence(jid, true);
      await sendPanel(sock, jid, msg, hud('LOOPS', 'ALL ENGINES HALTED', [
        `CS   : ${s1 ? 'STOPPED' : 'IDLE'}`,
        `RS   : ${s2 ? 'STOPPED' : 'IDLE'}`,
        `GCNC : ${s3 ? 'STOPPED' : 'IDLE'}`,
        `PRES : ${s4 ? 'STOPPED' : 'IDLE'}`,
      ], { icon: '🛑', sub: '0ms MASTER KILL', strike: s1 || s2 || s3 || s4 }), [], { human: false, readKey });
      return;
    }

    // ---------- AUTO-REACT ENGINE (^autoreact, ^unautoreact, ^autoreacts) ----------
    if (cmd === 'autoreact' || cmd === 'ar') {
      const targets = getAllExplicitTargetJids(msg, jid, isGroup);
      const stripped = args.replace(/@\S+/g, '').trim();
      const emoji = extractFirstGrapheme(stripped);

      if (!targets.length || !emoji) {
        await sendPanel(sock, jid, msg, hud('REACT', 'AUTOREACT USAGE', [
          '^autoreact @u1 @u2 <emoji>',
          'Reply : ^autoreact 💀',
          'In DM : ^autoreact 🔥',
          'Stop  : ^unautoreact @u1 | all',
        ], { icon: '⚡', sub: 'UNLIMITED TARGETS' }), [], { human: false, readKey });
        return;
      }

      const displayTargets = [];
      for (const t of targets) {
        const linkedIds = await resolveAllIdsForTarget(sock, jid, isGroup, t);
        await setAutoReactForIds(linkedIds, emoji, t);
        displayTargets.push(toPreferredDmJid(t));
      }

      const uniqueDisplay = [...new Set(displayTargets)];
      const tagPreview = uniqueDisplay.slice(0, 12).map((u) => jidTag(u)).join(' ');
      const extra = uniqueDisplay.length > 12 ? ` +${uniqueDisplay.length - 12} more` : '';

      await sendPanel(sock, jid, msg, hud('REACT', 'AUTOREACT ARMED', [
        `EMOJI   : ${emoji}`,
        `TARGETS : ${uniqueDisplay.length} USER(S)`,
        `SCOPE   : ALL CHATS (PERSISTENT)`,
        `STOP    : ^unautoreact @u | all`,
      ], { icon: '⚡', sub: 'SUPABASE SAVED', footer: `${tagPreview}${extra}` }), uniqueDisplay, { human: false, readKey });

    } else if (cmd === 'unautoreact' || cmd === 'unar') {
      if (args.toLowerCase() === 'all') {
        const count = await clearAllAutoReacts();
        await sendPanel(sock, jid, msg, hud('REACT', 'ALL AUTOREACTS CLEARED', [
          `REMOVED : ${count} LINKED ID(s)`,
        ], { icon: '🛑', strike: true }), [], { human: false, readKey });
        return;
      }

      const targets = getAllExplicitTargetJids(msg, jid, isGroup);
      if (!targets.length) {
        await sendPanel(sock, jid, msg, hud('REACT', 'USAGE', [
          '^unautoreact @u1 @u2',
          '^unautoreact all',
        ], { icon: '⚡' }), [], { human: false, readKey });
        return;
      }

      let removedTotal = 0;
      const cleanedTags = [];
      for (const t of targets) {
        const linkedIds = await resolveAllIdsForTarget(sock, jid, isGroup, t);
        removedTotal += await removeAutoReactForIds(linkedIds);
        cleanedTags.push(toPreferredDmJid(t));
      }

      await sendPanel(sock, jid, msg, hud('REACT', 'AUTOREACT REMOVED', [
        `STATUS  : ${removedTotal ? 'DISABLED' : 'NOT ON LIST'}`,
        `TARGETS : ${cleanedTags.length} USER(S)`,
      ], { icon: '🛑', strike: removedTotal > 0, footer: cleanedTags.slice(0, 10).map(jidTag).join(' ') }), cleanedTags, { human: false, readKey });

    } else if (cmd === 'autoreacts' || cmd === 'ars') {
      const entries = getUniqueAutoReactEntries();
      if (!entries.length) {
        await sendPanel(sock, jid, msg, hud('REACT', 'AUTOREACT ROSTER', [
          'NONE ACTIVE',
          'Run ^autoreact @user <emoji>',
        ], { icon: '⚡' }), [], { readKey });
        return;
      }

      const slice = entries.slice(0, 25);
      const mentions = slice.map(([u]) => u);
      const rows = slice.map(([u, e], i) => `│ \`${i + 1}.\` ${e} ➔ ${jidTag(u)}`).join('\n');
      const card = [
        `⚡ *𝗙𝗢𝗥𝗕𝟭𝗗* ⟐ \`AUTOREACT\``,
        `▸ *ACTIVE TARGETS*  _(${entries.length} Total)_`,
        `┌───────────────────`,
        rows,
        `└───────────────────`,
        `⟐ _FORB1D // SUPABASE SAVED_`,
      ].join('\n');
      await sendPanel(sock, jid, msg, card, mentions, { readKey });

    // ---------- ONE-SHOT GROUP CREATOR WITH FALLBACKS (^gccreate) ----------
    } else if (cmd === 'gccreate' || cmd === 'mkgroup') {
      const targets = getAllExplicitTargetJids(msg, jid, isGroup);
      const rawName = args.replace(/@\S+/g, '').trim();
      const subject = (rawName || 'FORB1D // HQ').slice(0, 100);

      if (!targets.length) {
        await sendPanel(sock, jid, msg, hud('GROUP', 'GCCREATE USAGE', [
          '^gccreate <name> @u1 @u2 ...',
          'Ex: ^gccreate Squad @u1 @u2',
          'Reply or DM: ^gccreate <name>',
        ], { icon: '◈', sub: 'WITH PRIVACY FALLBACKS' }), [], { human: false, readKey });
        return;
      }

      const statusMsg = await sendPanel(
        sock,
        jid,
        msg,
        hud('GROUP', 'BUILDING SECTOR', [
          `NAME    : ${subject.slice(0, 26)}`,
          `TARGETS : ${targets.length} USER(S)`,
          `STATUS  : INITIALIZING...`,
        ], { icon: '◈', sub: 'FALLBACK ENGINE' }),
        [],
        { human: false, readKey }
      );

      try {
        const res = await createGroupWithFallbacks(sock, jid, isGroup, subject, targets);
        const lines = [
          `NAME     : ${res.subject.slice(0, 26)}`,
          `ADDED    : ${res.addedCount} / ${res.totalRequested}`,
          `FALLBACK : ${res.usedFallback ? 'ISOLATION MODE USED' : 'DIRECT OK'}`,
        ];
        if (res.failedTargets.length) {
          lines.push(`PRIVACY  : ${res.failedTargets.length} blocked direct add`);
          lines.push(`DM SENT  : ${res.dmInvitesSent} invite link(s)`);
        }

        const footerParts = [];
        if (res.inviteLink) footerParts.push(`Invite: ${res.inviteLink}`);
        if (res.failedTargets.length) {
          footerParts.push(`Invited: ${res.failedTargets.slice(0, 8).map(jidTag).join(' ')}`);
        }

        await editPanel(
          activeSock,
          jid,
          statusMsg?.key,
          hud('GROUP', 'GROUP CREATED', lines, {
            icon: '✅',
            sub: 'SECTOR READY',
            footer: footerParts.join('\n╰▸ '),
          }),
          res.failedTargets
        );
      } catch (err) {
        await editPanel(
          activeSock,
          jid,
          statusMsg?.key,
          hud('GROUP', 'CREATE FAILED', [
            `REASON : ${String(err?.message || err).slice(0, 34)}`,
          ], { icon: '⚠️', sub: 'ALL FALLBACKS EXHAUSTED', strike: true })
        );
      }

    // ---------- SNIPE WATCH ENGINE (^snipe, ^unsnipe, ^snipes) ----------
    } else if (cmd === 'snipe') {
      await enableSnipeChat(jid);
      const recipients = await getSnipeRecipients(sock, jid);
      await sendPanel(sock, jid, msg, hud('SNIPE', 'WATCH ARMED', [
        `CHAT   : ${chatType} (PERSISTENT)`,
        `EVENTS : DELETES + EDITS`,
        `ALERT  : DM TO ${recipients.length} OPERATOR(S)`,
        `STOP   : ^unsnipe`,
      ], { icon: '👁️', sub: 'LIVE INTERCEPT ACTIVE' }), [], { human: false, readKey });

    } else if (cmd === 'unsnipe') {
      const existed = await disableSnipeChat(jid);
      await sendPanel(sock, jid, msg, hud('SNIPE', 'WATCH DISABLED', [
        `STATUS : ${existed ? 'DISARMED FOR THIS CHAT' : 'NOT ACTIVE HERE'}`,
      ], { icon: '👁️', sub: 'INTERCEPT OFF', strike: existed }), [], { human: false, readKey });

    } else if (cmd === 'snipes') {
      const list = [...snipeChats];
      if (!list.length) {
        await sendPanel(sock, jid, msg, hud('SNIPE', 'WATCH ROSTER', ['NO CHATS ARMED', 'Run ^snipe in any GC/DM'], { icon: '👁️' }), [], { readKey });
        return;
      }
      const rows = [];
      for (let i = 0; i < Math.min(15, list.length); i++) {
        const cJid = list[i];
        let name = cJid.split('@')[0];
        if (cJid.endsWith('@g.us')) {
          try { name = (await getGroupMeta(sock, cJid)).subject.slice(0, 22); } catch {}
        }
        rows.push(`${i + 1}. ${name}`);
      }
      await sendPanel(sock, jid, msg, hud('SNIPE', `ARMED SECTORS (${list.length})`, rows, { icon: '👁️', sub: 'SUPABASE PERSISTED' }), [], { readKey });

    // ---------- OP PRESENCE SUITE (^p / ^presence) ----------
    } else if (cmd === 'p' || cmd === 'presence') {
      const parts = args.toLowerCase().split(/\s+/).filter(Boolean);
      const sub = parts[0] || '';

      if (!sub || sub === 'help') {
        await sendPanel(sock, jid, msg, hud('PRESENCE', 'OP MODES', [
          '^p typing          (perma type)',
          '^p rec             (perma record)',
          '^p glitch          (type/rec strobe)',
          '^p mirror          (copycat chat)',
          '^p fake <sec> [rec](phantom bait)',
          '^p online          (24/7 online)',
          '^p ghost           (stealth offline)',
          '^p off | ^p alloff (stop modes)',
        ], { icon: '👻', sub: 'CHATSTATE ENGINE' }), [], { human: false, readKey });
        return;
      }

      if (sub === 'typing' || sub === 'type') {
        startChatPresenceMode(sock, jid, 'typing');
        await sendPanel(sock, jid, msg, hud('PRESENCE', 'PERMA-TYPING LOCKED', [
          `STATE : COMPOSING (LOOP 7.5s)`,
          `STOP  : ^p off`,
        ], { icon: '⌨️', sub: chatType }), [], { human: false, readKey });

      } else if (sub === 'rec' || sub === 'recording') {
        startChatPresenceMode(sock, jid, 'rec');
        await sendPanel(sock, jid, msg, hud('PRESENCE', 'PERMA-RECORDING LOCKED', [
          `STATE : RECORDING AUDIO (7.5s)`,
          `STOP  : ^p off`,
        ], { icon: '🎙️', sub: chatType }), [], { human: false, readKey });

      } else if (sub === 'glitch' || sub === 'strobe') {
        startChatPresenceMode(sock, jid, 'glitch');
        await sendPanel(sock, jid, msg, hud('PRESENCE', 'GLITCH STROBE ARMED', [
          `CYCLE : TYPING <-> RECORDING`,
          `RATE  : 2.8s ALTERNATING`,
          `STOP  : ^p off`,
        ], { icon: '⚡', sub: 'DUAL-STATE ILLUSION' }), [], { human: false, readKey });

      } else if (sub === 'mirror' || sub === 'copy') {
        startChatPresenceMode(sock, jid, 'mirror');
        await sendPanel(sock, jid, msg, hud('PRESENCE', 'SHADOW MIRROR ARMED', [
          `MODE  : LIVE COPYCAT HOOK`,
          `SYNC  : MIRRORS TYPING & AUDIO`,
          `STOP  : ^p off`,
        ], { icon: '🪞', sub: 'PRESENCE SUBSCRIBE' }), [], { human: false, readKey });

      } else if (sub === 'fake') {
        const secs = Math.min(60, Math.max(3, parseInt(parts[1], 10) || 12));
        const fakeState = parts[2] === 'rec' || parts[2] === 'recording' ? 'recording' : 'composing';
        const label = fakeState === 'recording' ? 'RECORDING' : 'TYPING';
        await sendPanel(sock, jid, msg, hud('PRESENCE', 'PHANTOM BAIT LAUNCHED', [
          `STATE : ${label} FOR ${secs}s`,
          `DROP  : SILENT PAUSE AFTER`,
        ], { icon: '👻', sub: 'ZERO-MSG BAIT' }), [], { human: false, readKey });

        stopChatPresence(jid, false);
        const endAt = Date.now() + secs * 1000;
        const pulse = () => {
          if (isShuttingDown || !isConnected || !activeSock) return;
          void activeSock.sendPresenceUpdate(fakeState, jid).catch(() => {});
        };
        pulse();
        const iv = setInterval(() => {
          if (Date.now() >= endAt || isShuttingDown) {
            clearInterval(iv);
            if (isConnected && activeSock) void activeSock.sendPresenceUpdate('paused', jid).catch(() => {});
            return;
          }
          pulse();
        }, 6500);
        const killHandle = setTimeout(() => {
          clearInterval(iv);
          activeUserTimers.delete(killHandle);
          if (isConnected && activeSock) void activeSock.sendPresenceUpdate('paused', jid).catch(() => {});
        }, secs * 1000);
        activeUserTimers.add(killHandle);

      } else if (sub === 'online') {
        startGlobalPresenceMode('online');
        await sendPanel(sock, jid, msg, hud('PRESENCE', 'IMMORTAL ONLINE', [
          `SCOPE : GLOBAL ACCOUNT`,
          `STATE : ALWAYS AVAILABLE`,
          `STOP  : ^p alloff`,
        ], { icon: '🟢', sub: '24/7 ONLINE LOCK' }), [], { human: false, readKey });

      } else if (sub === 'ghost' || sub === 'offline') {
        startGlobalPresenceMode('ghost');
        await sendPanel(sock, jid, msg, hud('PRESENCE', 'GHOST MODE ACTIVE', [
          `SCOPE : GLOBAL ACCOUNT`,
          `STATE : UNAVAILABLE (STEALTH)`,
          `PUSH  : PHONE ALERTS PRESERVED`,
          `STOP  : ^p alloff`,
        ], { icon: '👻', sub: 'STEALTH CLOAK' }), [], { human: false, readKey });

      } else if (sub === 'off' || sub === 'stop') {
        const stopped = stopChatPresence(jid, true);
        await sendPanel(sock, jid, msg, hud('PRESENCE', 'CHAT PRESENCE OFF', [
          `STATUS : ${stopped ? 'PAUSED & CLEARED' : 'NO ACTIVE CHAT MODE'}`,
          `GLOBAL : ${globalPresenceMode || 'NONE'}`,
        ], { icon: '🛑', strike: stopped }), [], { human: false, readKey });

      } else if (sub === 'alloff' || sub === 'reset') {
        stopAllPresence();
        await sendPanel(sock, jid, msg, hud('PRESENCE', 'ALL PRESENCE CLEARED', [
          `CHAT   : ALL STOPPED`,
          `GLOBAL : RESET TO NORMAL`,
        ], { icon: '🛑', strike: true }), [], { human: false, readKey });

      } else {
        await sendPanel(sock, jid, msg, hud('PRESENCE', 'UNKNOWN MODE', ['Run ^p help to view modes.'], { icon: '👻' }), [], { readKey });
      }

    // ---------- LIVE PRESENCE RADAR (^radar, ^unradar, ^radars) ----------
    } else if (cmd === 'radar') {
      const target = getExplicitTargetJid(msg, jid, isGroup);
      if (!target) {
        await sendPanel(sock, jid, msg, hud('RADAR', 'USAGE', [
          '^radar @user (or reply)',
          'In DM: just type ^radar',
          'Stop : ^unradar @user',
        ], { icon: '📡' }), [], { readKey });
        return;
      }
      const resolved = toPreferredDmJid(target);
      const bare = resolved.split('@')[0];
      const notifyJid = isOwner
        ? normalizeId(sock.user?.id || jid)
        : toPreferredDmJid(getSenderIds(msg, jid, isGroup)[0] || jid);

      radarTargets.set(bare, {
        targetJid: resolved,
        notifyJid,
        lastAlertByState: new Map(),
      });
      await sock.presenceSubscribe(resolved).catch(() => {});
      if (isGroup) await sock.presenceSubscribe(jid).catch(() => {});

      await sendPanel(sock, jid, msg, hud('RADAR', 'TARGET LOCKED', [
        `TRACKING : ONLINE / TYPE / REC`,
        `ALERTS   : SENT TO YOUR DM`,
        `COOLDOWN : 45s ANTI-SPAM`,
        `STOP     : ^unradar @user`,
      ], { icon: '📡', sub: 'LIVE TELEMETRY SPY', footer: `Target: ${jidTag(resolved)}` }), [resolved], { human: false, readKey });

    } else if (cmd === 'unradar') {
      if (args.toLowerCase() === 'all') {
        const count = radarTargets.size;
        radarTargets.clear();
        await sendPanel(sock, jid, msg, hud('RADAR', 'ALL RADARS CLEARED', [`REMOVED : ${count}`], { icon: '📡', strike: true }), [], { readKey });
        return;
      }
      const target = getExplicitTargetJid(msg, jid, isGroup);
      if (!target) {
        await sendPanel(sock, jid, msg, hud('RADAR', 'USAGE', ['^unradar @user', '^unradar all'], { icon: '📡' }), [], { readKey });
        return;
      }
      const resolved = toPreferredDmJid(target);
      const removed = radarTargets.delete(resolved.split('@')[0]) || radarTargets.delete(target.split('@')[0]);
      await sendPanel(sock, jid, msg, hud('RADAR', 'TARGET RELEASED', [
        `STATUS : ${removed ? 'STOPPED TRACKING' : 'NOT ON RADAR'}`,
      ], { icon: '📡', strike: removed, footer: `Target: ${jidTag(resolved)}` }), [resolved], { readKey });

    } else if (cmd === 'radars') {
      const list = [...radarTargets.values()];
      if (!list.length) {
        await sendPanel(sock, jid, msg, hud('RADAR', 'ACTIVE TARGETS', ['NONE — Run ^radar @user'], { icon: '📡' }), [], { readKey });
        return;
      }
      const mentions = list.slice(0, 15).map((e) => e.targetJid);
      const formatted = mentions.map((id, i) => `│ \`${i + 1}.\` ${jidTag(id)}`).join('\n');
      const text = [
        `📡 *𝗙𝗢𝗥𝗕𝟭𝗗* ⟐ \`RADAR\``,
        `▸ *TRACKED TARGETS*  _(${list.length} Active)_`,
        `┌───────────────────`,
        formatted,
        `└───────────────────`,
        `⟐ _FORB1D // v7.0_`,
      ].join('\n');
      await sendPanel(sock, jid, msg, text, mentions, { readKey });

    // ---------- ACCESS CONTROL (OWNER + GRANTED) ----------
    } else if (cmd === 'grant') {
      const targets = getAllExplicitTargetJids(msg, jid, isGroup);
      if (!targets.length) {
        await sendPanel(sock, jid, msg, hud('ACCESS', 'GRANT USAGE', [
          '^grant @u1 @u2 (or reply)',
          'In DM: just type ^grant',
        ], { icon: '🔐' }), [], { readKey });
        return;
      }
      let totalLinked = 0;
      for (const target of targets) {
        const linkedIds = await resolveAllIdsForTarget(sock, jid, isGroup, target);
        await addGrantIds(linkedIds);
        totalLinked += linkedIds.length;
      }
      const text = hud('ACCESS', 'FULL CLEARANCE GRANTED', [
        `USERS  : ${targets.length} OPERATOR(S)`,
        `SCOPE  : ALL ^ COMMANDS + SNIPE DM`,
        `LINKED : ${totalLinked} ID(s) (GC + DM)`,
        `REVOKE : ^revoke @user`,
      ], { icon: '🔓', sub: 'OPERATOR PROMOTED', footer: targets.slice(0, 10).map(jidTag).join(' ') });
      await sendPanel(sock, jid, msg, text, targets, { readKey });

    } else if (cmd === 'revoke' || cmd === 'ungrant') {
      if (args.toLowerCase() === 'all') {
        const cleared = await clearAllGrants();
        await sendPanel(sock, jid, msg, hud('ACCESS', 'ALL GRANTS WIPED', [
          `REMOVED : ${cleared} ID(s)`,
          `MODE    : OWNER ONLY`,
        ], { icon: '🔒', sub: 'LOCKDOWN', strike: true }), [], { readKey });
        return;
      }
      const targets = getAllExplicitTargetJids(msg, jid, isGroup);
      if (!targets.length) {
        await sendPanel(sock, jid, msg, hud('ACCESS', 'REVOKE USAGE', [
          '^revoke @u1 @u2 (or reply)',
          '^revoke all   (wipe all)',
        ], { icon: '🔒' }), [], { readKey });
        return;
      }
      let removed = 0;
      for (const target of targets) {
        const linkedIds = await resolveAllIdsForTarget(sock, jid, isGroup, target);
        removed += await removeGrantIds(linkedIds);
      }
      const text = hud('ACCESS', 'CLEARANCE REVOKED', [
        `STATUS : ${removed ? 'REMOVED' : 'NOT ON LIST'}`,
      ], { icon: '🔒', sub: 'ACCESS TERMINATED', strike: Boolean(removed), footer: targets.slice(0, 10).map(jidTag).join(' ') });
      await sendPanel(sock, jid, msg, text, targets, { readKey });

    } else if (cmd === 'grants') {
      const list = [...grantedUsers];
      if (!list.length) {
        await sendPanel(sock, jid, msg, hud('ACCESS', 'OPERATOR ROSTER', ['NONE — OWNER ONLY MODE'], { icon: '🔐' }), [], { readKey });
        return;
      }
      const formatted = list.slice(0, 20).map((id, i) => `│ \`${i + 1}.\` ${jidTag(id)}`).join('\n');
      const text = [
        `🔐 *𝗙𝗢𝗥𝗕𝟭𝗗* ⟐ \`ACCESS\``,
        `▸ *GRANTED OPERATORS*  _(${list.length} IDs)_`,
        `┌───────────────────`,
        formatted,
        `└───────────────────`,
        `⟐ _FORB1D // FULL CLEARANCE_`,
      ].join('\n');
      await sendPanel(sock, jid, msg, text, list.slice(0, 20), { readKey });

    // ---------- CORE ----------
    } else if (cmd === 'panel' || cmd === 'help') {
      await sendPanel(sock, jid, msg, buildCommandShowcase(chatType, roleLabel), [], { human: false, readKey });

    } else if (cmd === 'ping') {
      const t0 = Date.now();
      const sent = await sendPanel(
        sock,
        jid,
        msg,
        `⚡ *𝗙𝗢𝗥𝗕𝟭𝗗* ⟐ \`PING\`\n▸ _Measuring live WS RTT..._`,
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
        `ENGINE : v7.0 ZERO-LEAK`,
      ], { icon: '⚡', sub: `${chatType} · ${roleLabel}` });
      await editPanel(sock, jid, sent?.key, text);

    } else if (cmd === 'alive') {
      const mem = process.memoryUsage();
      const rssMb = (mem.rss / 1024 / 1024).toFixed(1);
      const heapMb = (mem.heapUsed / 1024 / 1024).toFixed(1);
      const text = hud('CORE', 'SYSTEM ONLINE', [
        `STATUS : ACTIVE (v7.0)`,
        `AUTH   : SINGLE-INIT RAM + PG`,
        `SNIPE  : ${snipeChats.size} chat(s) | ${snipeVault.size} cached`,
        `REACT  : ${getUniqueAutoReactEntries().length} user(s) armed`,
        `PRES   : ${presenceModes.size} chat / ${globalPresenceMode || 'off'} | R:${radarTargets.size}`,
        `LOOPS  : CS(${csLoops.size}) RS(${rsLoops.size}) GC(${gcncLoops.size})`,
        `RECON  : ${totalReconnects} auto-healed`,
        `MEM    : ${rssMb}MB RSS / ${heapMb}MB HEAP`,
        `UPTIME : ${formatUptime(Date.now() - startTime)}`,
      ], { icon: '◈', sub: 'RAILWAY 24/7 NODE' });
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
        `⚡ *𝗙𝗢𝗥𝗕𝟭𝗗* ⟐ \`BROADCAST\``,
        `> *${clean}*`,
        `⟐ _FORB1D // v7.0_`,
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
        `🎭 *𝗙𝗢𝗥𝗕𝟭𝗗* ⟐ \`MOCK\``,
        `> *${mocked}*`,
        `⟐ _FORB1D // v7.0_`,
      ].join('\n');
      await sendPanel(sock, jid, msg, card, [], { human: humanFun, readKey });

    } else if (cmd === 'react') {
      const emoji = extractFirstGrapheme(args) || '🔥';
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
      const list = adminJids.map((id, i) => `│ \`${i + 1}.\` ${jidTag(id)}`).join('\n');
      const text = [
        `🛡️ *𝗙𝗢𝗥𝗕𝟭𝗗* ⟐ \`ADMINS\``,
        `▸ *COMMAND ROSTER*  _(${adminJids.length} Active)_`,
        `┌───────────────────`,
        list || '│ _None_',
        `└───────────────────`,
        `⟐ _FORB1D // v7.0_`,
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
            name: `◈ 𝗙𝗢𝗥𝗕𝟭𝗗 // ${question}`,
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
      const arEntry = autoReactMap.get(target) || autoReactMap.get(toPreferredDmJid(target));
      const text = hud('INTEL', 'TARGET DOSSIER', [
        `CHAT   : ${chatType}`,
        `ID     : ${target.split('@')[0]}`,
        `GRANT  : ${grantedUsers.has(target) ? 'AUTHORIZED' : 'STANDARD'}`,
        `REACT  : ${arEntry ? arEntry.emoji : 'NONE'}`,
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
        await sendPanel(sock, jid, msg, hud('DEL', 'USAGE', ['Reply to a bot msg with ^del'], { icon: '🗑️' }), [], { readKey });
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
    await initSnipeTable();
    await initAutoReactTable();
    await initLoopsTable();
    const store = await getOrInitAuthStore();

    let version;
    try {
      ({ version } = await withTimeout(fetchLatestBaileysVersion(), 8000));
    } catch {
      version = [2, 3000, 1015901307];
    }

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

    sock.ev.on('presence.update', (update) => {
      if (gen !== socketGeneration || isShuttingDown) return;
      handlePresenceUpdate(sock, update);
    });

    sock.ev.on('messages.update', (updates) => {
      if (gen !== socketGeneration || isShuttingDown) return;
      for (const { key, update } of updates) {
        if (!key?.remoteJid || !update) continue;
        const chatJid = normalizeId(key.remoteJid);
        if (!snipeChats.has(chatJid)) continue;

        if (update.message) {
          void inspectSnipeEvent(sock, { key, message: update.message });
        } else if (update.messageStubType === 1 && key.id && !isBotSentId(key.id)) {
          if (!markSnipeAlerted(`del:${key.id}`)) continue;
          const cached = snipeVault.get(key.id);
          void dispatchSnipeAlert(sock, {
            kind: 'DELETED',
            chatJid,
            senderJid: cached?.sender || normalizeId(key.participant || chatJid),
            pushName: cached?.pushName || '',
            originalText: cached?.text || '[Original not in RAM]',
            newText: '',
          });
        }
      }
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
        console.log(`FORB1D // SYSTEM PANEL v7.0 online${wasReconnect ? ` (auto-resumed #${totalReconnects})` : ''}.`);
        void restoreSavedLoops();
        void resubscribePresenceWatchers(sock);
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
          stopAllPresence();
          console.log('Logged out (401). Cleared Postgres session & loops — redeploy to re-link.');
          await store.clearAuth().catch(() => {});
          return;
        }
        if (code === DisconnectReason.connectionReplaced) {
          isLoggedOut = true;
          stopAllLoops(false);
          stopAllPresence();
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
  stopAllLoops(false);
  stopAllPresence();
  await flushAuthNow().catch(() => {});
  destroySocket(activeSock);
  await pool.end().catch(() => {});
  process.exit(0);
}

process.on('SIGINT', () => void gracefulExit('SIGINT'));
process.on('SIGTERM', () => void gracefulExit('SIGTERM'));

startBot().catch((err) => console.error('Fatal startup error:', err));
