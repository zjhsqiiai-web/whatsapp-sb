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

const logger = pino({ level: 'silent' });
const startTime = Date.now();
const botSentIds = new Set();
const msgCache = new Map();   // Fixes "Waiting for this message" retries
const groupCache = new Map(); // Prevents GC sender-key desyncs
const gcncLoops = new Map();  // Active ^gcnc loops per GC
const retryMap = new Map();   // Retry counter store for Baileys
const msgRetryCounterCache = {
  get: (key) => retryMap.get(key),
  set: (key, val) => retryMap.set(key, val),
  del: (key) => retryMap.delete(key),
  flushAll: () => retryMap.clear(),
};

let activeSock = null;
let studyCutoffActive = false;

if (!DB_URL) {
  console.error('Missing DATABASE_URL. Link Postgres in Railway Variables first.');
  process.exit(1);
}

const useSsl = !DB_URL.includes('.railway.internal') && !DB_URL.includes('localhost');
const pool = new pg.Pool({
  connectionString: DB_URL,
  ssl: useSsl ? { rejectUnauthorized: false } : false,
});

// ---------------- GCNC HELPERS ----------------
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

function stopAllGcncLoops() {
  for (const jid of [...gcncLoops.keys()]) {
    stopGcncLoop(jid);
  }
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
    stopAllGcncLoops();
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
  await pool.query(`
    CREATE TABLE IF NOT EXISTS wa_auth (
      key_id TEXT PRIMARY KEY,
      value TEXT NOT NULL
    )
  `);

  const { rows } = await pool.query("SELECT value FROM wa_auth WHERE key_id = 'creds'");
  const creds = rows.length
    ? JSON.parse(rows[0].value, BufferJSON.reviver)
    : initAuthCreds();

  const saveCreds = async () => {
    await pool.query(
      `INSERT INTO wa_auth (key_id, value) VALUES ('creds', $1)
       ON CONFLICT (key_id) DO UPDATE SET value = EXCLUDED.value`,
      [JSON.stringify(creds, BufferJSON.replacer)]
    );
  };

  const keys = {
    get: async (type, ids) => {
      const data = {};
      if (!ids.length) return data;
      const fullKeys = ids.map((id) => `${type}-${id}`);
      const res = await pool.query(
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
      if (upserts.length) {
        await pool.query(
          `INSERT INTO wa_auth (key_id, value)
           SELECT k, v FROM UNNEST($1::text[], $2::text[]) AS t(k, v)
           ON CONFLICT (key_id) DO UPDATE SET value = EXCLUDED.value`,
          [upserts.map(([k]) => k), upserts.map(([, v]) => v)]
        );
      }
      if (deletes.length) {
        await pool.query('DELETE FROM wa_auth WHERE key_id = ANY($1::text[])', [deletes]);
      }
    },
  };

  return {
    state: {
      creds,
      keys: makeCacheableSignalKeyStore(keys, logger),
    },
    saveCreds,
    clearAuth: () => pool.query('DELETE FROM wa_auth'),
  };
}

// ---------------- HELPERS ----------------
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

function cacheMessage(id, message) {
  if (!id || !message) return;
  msgCache.set(id, message);
  if (msgCache.size > 500) {
    const oldestKey = msgCache.keys().next().value;
    msgCache.delete(oldestKey);
  }
}

function unwrapMessage(raw) {
  let m = raw;
  if (!m) return null;
  if (m.ephemeralMessage?.message) m = m.ephemeralMessage.message;
  if (m.viewOnceMessage?.message) m = m.viewOnceMessage.message;
  if (m.viewOnceMessageV2?.message) m = m.viewOnceMessageV2.message;
  if (m.documentWithCaptionMessage?.message) m = m.documentWithCaptionMessage.message;
  return m;
}

function extractText(msg) {
  const m = unwrapMessage(msg.message);
  if (!m) return '';
  return (
    m.conversation ||
    m.extendedTextMessage?.text ||
    m.imageMessage?.caption ||
    m.videoMessage?.caption ||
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

function jidTag(jid) {
  return `@${(jid || '').split('@')[0].split(':')[0]}`;
}

function getTargetJid(msg, chatJid, sock) {
  const ctx = extractContext(msg);
  if (ctx?.mentionedJid?.length) return ctx.mentionedJid[0];
  if (ctx?.participant) return ctx.participant;
  if (!chatJid.endsWith('@g.us')) return chatJid;
  return sock.user?.id?.replace(/:\d+@/, '@') || chatJid;
}

function trackSent(sent) {
  if (sent?.key?.id) {
    botSentIds.add(sent.key.id);
    cacheMessage(sent.key.id, sent.message);
    setTimeout(() => botSentIds.delete(sent.key.id), 30_000);
  }
}

async function sendPanel(sock, jid, quoted, text, mentions = []) {
  const payload = mentions.length ? { text, mentions } : { text };
  const sent = await sock.sendMessage(jid, payload, quoted ? { quoted } : undefined);
  trackSent(sent);
  return sent;
}

async function editPanel(sock, jid, key, text, mentions = []) {
  const payload = mentions.length ? { text, edit: key, mentions } : { text, edit: key };
  const sent = await sock.sendMessage(jid, payload);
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

async function getGroupMeta(sock, jid) {
  const cached = groupCache.get(jid);
  if (cached && Date.now() - cached.ts < 60_000) return cached.meta;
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
  if (studyCutoffActive) return;

  const { state, saveCreds, clearAuth } = await usePostgresAuthState();
  const { version } = await fetchLatestBaileysVersion();

  const sock = makeWASocket({
    version,
    auth: state,
    logger,
    browser: ['Ubuntu', 'Chrome', '20.0.04'],
    msgRetryCounterCache,
    syncFullHistory: false,
    markOnlineOnConnect: false,
    getMessage: async (key) => msgCache.get(key?.id) || undefined,
    cachedGroupMetadata: async (jid) => groupCache.get(jid)?.meta,
  });
  activeSock = sock;

  sock.ev.on('creds.update', saveCreds);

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
      console.log(`${BRAND} online (retry cache + Postgres active).`);
    }

    if (connection === 'close') {
      if (studyCutoffActive) return;
      const code = lastDisconnect?.error?.output?.statusCode;
      if (code === DisconnectReason.loggedOut) {
        console.log('Logged out (401). Clearing Postgres session — redeploy to re-link.');
        await clearAuth().catch(() => {});
        return;
      }
      if (code === DisconnectReason.connectionReplaced) {
        console.log('Session replaced by newer deployment (440). Standing down.');
        return;
      }
      console.log(`Disconnected (${code ?? 'unknown'}). Reconnecting in 3s...`);
      setTimeout(startBot, 3000);
    }
  });

  sock.ev.on('messages.upsert', async ({ messages, type }) => {
    if (type !== 'notify' || studyCutoffActive) return;

    for (const msg of messages) {
      if (!msg.message) continue;
      cacheMessage(msg.key.id, msg.message);

      if (!msg.key.fromMe) continue;
      if (botSentIds.has(msg.key.id)) continue;

      const body = extractText(msg).trim();
      if (!body.startsWith(PREFIX)) continue;

      const parts = body.slice(PREFIX.length).trim().split(/\s+/);
      const cmd = (parts.shift() || '').toLowerCase();
      const args = parts.join(' ').trim();
      const jid = msg.key.remoteJid;
      const isGroup = jid?.endsWith('@g.us');
      const chatType = isGroup ? 'GROUP' : 'DM';
      const ctx = extractContext(msg);

      try {
        // ---------- CORE ----------
        if (cmd === 'panel' || cmd === 'help') {
          const text = panelBox('COMMAND MATRIX v2.2', [
            `PREFIX : ${PREFIX}   |   CHAT : ${chatType}`,
            `----------------------------------`,
            `[ CORE ]`,
            `^panel   ^ping    ^alive   ^uptime`,
            ``,
            `[ FUN // DM + GC ]`,
            `^vibe    ^judge   ^rate    ^hack`,
            `^type    ^8ball   ^coin    ^roll`,
            `^mock    ^react`,
            ``,
            `[ GROUP OPS ]`,
            `^gcinfo  ^admins  ^who     ^ship`,
            `^gcnc <text> <sec>  |  ^ungcnc`,
            `^poll <q> | <opt1> | <opt2>`,
            ``,
            `[ UTILITIES ]`,
            `^calc    ^info    ^timer   ^del`,
          ]);
          await sendPanel(sock, jid, msg, text);

        } else if (cmd === 'ping') {
          const t0 = Date.now();
          const sent = await sendPanel(sock, jid, msg, '```[ FORB1D // MEASURING RTT... ]```');
          const rtt = Date.now() - t0;
          const rating = rtt < 200 ? 'FAST' : rtt < 450 ? 'STABLE' : 'HIGH';
          const text = panelBox('LATENCY CHECK', [
            `WS RTT  : ${rtt} ms`,
            `SIGNAL  : ${rating}`,
            `CHAT    : ${chatType}`,
          ]);
          await editPanel(sock, jid, sent.key, text);

        } else if (cmd === 'alive') {
          const ramMb = (process.memoryUsage().rss / 1024 / 1024).toFixed(1);
          const text = panelBox('SYSTEM ONLINE', [
            `STATUS  : ACTIVE`,
            `SESSION : POSTGRES + RETRY CACHE`,
            `UPTIME  : ${formatUptime(Date.now() - startTime)}`,
            `RAM     : ${ramMb} MB`,
          ]);
          await sendPanel(sock, jid, msg, text);

        } else if (cmd === 'uptime') {
          const text = panelBox('SESSION RUNTIME', [
            `UPTIME  : ${formatUptime(Date.now() - startTime)}`,
            `CUTOFF  : ${formatUptime(getMsUntilCutoff())} left (10 PM IST)`,
          ]);
          await sendPanel(sock, jid, msg, text);

        // ---------- FUN (DM + GC) ----------
        } else if (cmd === 'vibe') {
          const target = getTargetJid(msg, jid, sock);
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
          await sendPanel(sock, jid, msg, text, [target]);

        } else if (cmd === 'judge') {
          const target = getTargetJid(msg, jid, sock);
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
          await sendPanel(sock, jid, msg, text, [target]);

        } else if (cmd === 'rate') {
          const subject = args || extractQuotedText(ctx) || 'this';
          const score = Math.floor(Math.random() * 101);
          const text = panelBox('FORB1D RATING ENGINE', [
            `ITEM  : ${subject.slice(0, 36)}`,
            `SCORE : ${bar(score)}`,
          ]);
          await sendPanel(sock, jid, msg, text);

        } else if (cmd === 'hack') {
          const target = getTargetJid(msg, jid, sock);
          const tag = jidTag(target);
          const sent = await sendPanel(
            sock,
            jid,
            msg,
            panelBox('BREACH SIMULATOR', ['[1/3] Locating target node...'], `Target: ${tag}`),
            [target]
          );
          await sleep(1100);
          await editPanel(
            sock,
            jid,
            sent.key,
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
            sent.key,
            panelBox('BREACH COMPLETE (SIM)', [`STATUS : COMPROMISED`, `REPORT : ${pick}`], `Target: ${tag}`),
            [target]
          );

        } else if (cmd === 'type') {
          if (!args) {
            await sendPanel(sock, jid, msg, panelBox('USAGE', ['^type <short message>']));
            continue;
          }
          const clean = args.slice(0, 80);
          const sent = await sendPanel(sock, jid, msg, '```[ DECODING: ######## ]```');
          const mid = Math.max(1, Math.floor(clean.length / 2));
          await sleep(900);
          await editPanel(sock, jid, sent.key, '```' + clean.slice(0, mid) + '_```');
          await sleep(900);
          await editPanel(sock, jid, sent.key, `*FORB1D // MSG*\n${clean}`);

        } else if (cmd === '8ball') {
          if (!args) {
            await sendPanel(sock, jid, msg, panelBox('USAGE', ['^8ball <your question>']));
            continue;
          }
          const ans = EIGHT_BALL[Math.floor(Math.random() * EIGHT_BALL.length)];
          const text = panelBox('FORB1D ORACLE', [
            `Q : ${args.slice(0, 40)}`,
            `A : ${ans}`,
          ]);
          await sendPanel(sock, jid, msg, text);

        } else if (cmd === 'coin') {
          const side = Math.random() < 0.5 ? 'HEADS' : 'TAILS';
          await sendPanel(sock, jid, msg, panelBox('COIN FLIP', [`RESULT : ${side}`]));

        } else if (cmd === 'roll') {
          const max = Math.min(1000, Math.max(2, parseInt(args, 10) || 6));
          const val = Math.floor(Math.random() * max) + 1;
          await sendPanel(sock, jid, msg, panelBox('DICE ROLL', [`RANGE  : 1 - ${max}`, `ROLLED : ${val}`]));

        } else if (cmd === 'mock') {
          const src = args || extractQuotedText(ctx);
          if (!src) {
            await sendPanel(sock, jid, msg, panelBox('USAGE', ['Reply to a msg with ^mock or type ^mock <text>']));
            continue;
          }
          const mocked = [...src]
            .map((ch, i) => (i % 2 ? ch.toUpperCase() : ch.toLowerCase()))
            .join('');
          await sendPanel(sock, jid, msg, `*FORB1D // MOCK*\n${mocked}`);

        } else if (cmd === 'react') {
          const emoji = args.split(/\s+/)[0] || '🔥';
          if (!ctx?.stanzaId) {
            await sendPanel(sock, jid, msg, panelBox('USAGE', ['Reply to any message with ^react 🔥']));
            continue;
          }
          await sock.sendMessage(jid, {
            react: {
              text: emoji,
              key: {
                remoteJid: jid,
                id: ctx.stanzaId,
                participant: ctx.participant,
              },
            },
          });

        // ---------- GROUP OPS ----------
        } else if (cmd === 'gcinfo') {
          if (!isGroup) {
            await sendPanel(sock, jid, msg, panelBox('GROUP ONLY', ['Run ^gcinfo inside a group chat.']));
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
          await sendPanel(sock, jid, msg, text);

        } else if (cmd === 'admins') {
          if (!isGroup) {
            await sendPanel(sock, jid, msg, panelBox('GROUP ONLY', ['Run ^admins inside a group chat.']));
            continue;
          }
          const meta = await getGroupMeta(sock, jid);
          const adminJids = meta.participants.filter((p) => p.admin).map((p) => p.id);
          const list = adminJids.map((id, i) => `${i + 1}. ${jidTag(id)}`).join('\n');
          const text = `*${BRAND}*\n> GROUP ADMINS (${adminJids.length})\n${list || 'None'}`;
          await sendPanel(sock, jid, msg, text, adminJids);

        } else if (cmd === 'who') {
          if (!isGroup) {
            await sendPanel(sock, jid, msg, panelBox('GROUP ONLY', ['Run ^who <question> inside a group chat.']));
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
          await sendPanel(sock, jid, msg, text, [pick]);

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
            u1 = sock.user?.id?.replace(/:\d+@/, '@') || jid;
            u2 = jid;
          }
          const pct = Math.floor(Math.random() * 101);
          const status = pct >= 80 ? 'ELITE MATCH' : pct >= 50 ? 'DECENT ODDS' : 'FRIENDZONE';
          const text = panelBox(
            'COMPATIBILITY SCAN',
            [`MATCH  : ${bar(pct)}`, `STATUS : ${status}`],
            `${jidTag(u1)} x ${jidTag(u2)}`
          );
          await sendPanel(sock, jid, msg, text, [u1, u2]);

        } else if (cmd === 'poll') {
          const segs = args.split('|').map((s) => s.trim()).filter(Boolean);
          if (segs.length < 3) {
            await sendPanel(sock, jid, msg, panelBox('USAGE', ['^poll Question | Option 1 | Option 2']));
            continue;
          }
          const [question, ...options] = segs;
          const sent = await sock.sendMessage(jid, {
            poll: {
              name: `FORB1D // ${question}`,
              values: options.slice(0, 12),
              selectableCount: 1,
            },
          });
          trackSent(sent);

        } else if (cmd === 'ungcnc') {
          if (!isGroup) {
            await sendPanel(sock, jid, msg, panelBox('GROUP ONLY', ['Run ^ungcnc inside a GC.']));
            continue;
          }
          const stopped = stopGcncLoop(jid);
          await sendPanel(sock, jid, msg, panelBox('GCNC HALTED', [
            `STATUS : ${stopped ? 'STOPPED' : 'NO ACTIVE LOOP'}`,
          ]));

        } else if (cmd === 'gcnc') {
          if (!isGroup) {
            await sendPanel(sock, jid, msg, panelBox('GROUP ONLY', ['Run ^gcnc <text> <delaySec> inside a GC.']));
            continue;
          }

          const match = args.match(/^(.*)\s+(\d+(?:\.\d+)?)(s|m)?$/i);
          if (!match) {
            await sendPanel(sock, jid, msg, panelBox('USAGE', [
              '^gcnc <text> <delaySec>',
              'Example: ^gcnc test 1',
              'Stop   : ^ungcnc',
            ]));
            continue;
          }

          const [, rawText, numStr, unit] = match;
          const baseName = rawText.trim().slice(0, 40);
          if (!baseName) {
            await sendPanel(sock, jid, msg, panelBox('GCNC ERROR', ['Base text cannot be empty.']));
            continue;
          }

          const mult = unit?.toLowerCase() === 'm' ? 60_000 : 1000;
          const rawMs = Math.round(parseFloat(numStr) * mult);
          const delayMs = Math.max(500, Math.min(300_000, rawMs));

          stopGcncLoop(jid);
          const templates = buildGcncTemplates(baseName);
          const state = { stopped: false, idx: 0, timer: null };
          gcncLoops.set(jid, state);

          await sendPanel(sock, jid, msg, panelBox('GCNC LOOP ARMED', [
            `BASE   : ${baseName}`,
            `DELAY  : ${(delayMs / 1000).toFixed(1)}s`,
            `TEMPL  : 3 FORB1D KING`,
            `STOP   : ^ungcnc`,
          ]));

          const tick = async () => {
            if (state.stopped || studyCutoffActive) {
              stopGcncLoop(jid);
              return;
            }
            const subject = templates[state.idx % templates.length];
            state.idx += 1;
            try {
              await sock.groupUpdateSubject(jid, subject);
            } catch (err) {
              console.error('GCNC error:', err?.message || err);
            }
            if (!state.stopped && !studyCutoffActive) {
              state.timer = setTimeout(tick, delayMs);
            }
          };

          state.timer = setTimeout(tick, delayMs);

        // ---------- UTILITIES ----------
        } else if (cmd === 'calc') {
          if (!args || args.length > 60 || !/^[0-9+\-*/().%\s]+$/.test(args)) {
            await sendPanel(sock, jid, msg, panelBox('CALC ERROR', ['Use numbers & + - * / ( ) % only.', 'Example: ^calc (45*12)/3']));
            continue;
          }
          const result = Function(`"use strict"; return (${args})`)();
          if (typeof result !== 'number' || !Number.isFinite(result)) {
            await sendPanel(sock, jid, msg, panelBox('CALC ERROR', ['Invalid math result.']));
            continue;
          }
          await sendPanel(sock, jid, msg, panelBox('FORB1D CALCULATOR', [`EXPR   : ${args}`, `RESULT : ${result}`]));

        } else if (cmd === 'info') {
          const target = getTargetJid(msg, jid, sock);
          const text = panelBox(
            'TARGET INTEL',
            [
              `CHAT   : ${chatType}`,
              `ID     : ${target.split('@')[0].split(':')[0]}`,
              `MSG ID : ${(ctx?.stanzaId || msg.key.id || '').slice(0, 16)}`,
            ],
            `User: ${jidTag(target)}`
          );
          await sendPanel(sock, jid, msg, text, [target]);

        } else if (cmd === 'timer') {
          const [secRaw, ...labelParts] = args.split(/\s+/);
          const secs = parseInt(secRaw, 10);
          if (!secs || secs < 5 || secs > 600) {
            await sendPanel(sock, jid, msg, panelBox('USAGE', ['^timer <5-600 sec> [label]', 'Example: ^timer 60 break over']));
            continue;
          }
          const label = labelParts.join(' ') || 'Timer complete';
          await sendPanel(sock, jid, msg, panelBox('TIMER ARMED', [`TIME  : ${secs}s`, `LABEL : ${label}`]));
          setTimeout(() => {
            if (studyCutoffActive) return;
            sendPanel(sock, jid, msg, panelBox('TIMER DONE', [`LABEL : ${label}`, `ELAPSED: ${secs}s`])).catch(() => {});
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
        console.error(`Command error (${cmd}):`, err.message);
      }
    }
  });
}

if (scheduleStudyCutoff()) {
  startBot().catch((err) => console.error('Fatal startup error:', err));
}
