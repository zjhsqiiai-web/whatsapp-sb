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

// Hard 10:00 PM IST cutoff (works on Railway UTC without TZ env var)
function scheduleStudyCutoff() {
  const IST_OFFSET_MS = 5.5 * 60 * 60 * 1000;
  const nowIst = new Date(Date.now() + IST_OFFSET_MS);
  const cutoffIst = new Date(nowIst);
  cutoffIst.setUTCHours(22, 0, 0, 0);
  const msLeft = cutoffIst.getTime() - nowIst.getTime();

  const triggerStop = () => {
    studyCutoffActive = true;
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

// Full Postgres auth store (persists login + all GC & DM Signal keys across redeploys)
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

// Extracts text cleanly from normal, GC, DM, and disappearing messages
function extractText(msg) {
  let m = msg.message;
  if (!m) return '';
  if (m.ephemeralMessage?.message) m = m.ephemeralMessage.message;
  if (m.viewOnceMessage?.message) m = m.viewOnceMessage.message;
  if (m.viewOnceMessageV2?.message) m = m.viewOnceMessageV2.message;
  return (
    m.conversation ||
    m.extendedTextMessage?.text ||
    m.imageMessage?.caption ||
    m.videoMessage?.caption ||
    ''
  );
}

function trackSent(sent) {
  if (sent?.key?.id) {
    botSentIds.add(sent.key.id);
    setTimeout(() => botSentIds.delete(sent.key.id), 30_000);
  }
}

async function safeReply(sock, jid, quoted, text) {
  const sent = await sock.sendMessage(jid, { text }, { quoted });
  trackSent(sent);
  return sent;
}

function formatUptime(ms) {
  const s = Math.floor(ms / 1000);
  const m = Math.floor(s / 60);
  const h = Math.floor(m / 60);
  return `${h}h ${m % 60}m ${s % 60}s`;
}

function panelBox(title, lines) {
  return [
    `*${BRAND}*`,
    `> ${title}`,
    '```',
    ...lines,
    '```',
  ].join('\n');
}

async function startBot() {
  if (studyCutoffActive) return;

  const { state, saveCreds, clearAuth } = await usePostgresAuthState();
  const { version } = await fetchLatestBaileysVersion();

  const sock = makeWASocket({
    version,
    auth: state,
    logger,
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
      console.log(`${BRAND} online (Postgres session active — all GCs & DMs ready).`);
    }

    if (connection === 'close') {
      if (studyCutoffActive) return;
      const code = lastDisconnect?.error?.output?.statusCode;
      if (code === DisconnectReason.loggedOut) {
        console.log('Logged out (401). Clearing old Postgres session — redeploy to link again.');
        await clearAuth().catch(() => {});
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
      if (!msg.key.fromMe) continue; // Runs in EVERY GC & DM where YOU send a command
      if (botSentIds.has(msg.key.id)) continue;

      const body = extractText(msg);
      if (!body.startsWith(PREFIX)) continue;

      const [cmdRaw] = body.slice(PREFIX.length).trim().split(/\s+/);
      const cmd = (cmdRaw || '').toLowerCase();
      const jid = msg.key.remoteJid;
      const chatType = jid?.endsWith('@g.us') ? 'GROUP' : 'DM';

      try {
        if (cmd === 'panel' || cmd === 'help') {
          const text = panelBox('COMMAND MATRIX', [
            `PREFIX  : ${PREFIX}`,
            `SCOPE   : ALL GCs + DMs`,
            `CHAT    : ${chatType}`,
            `-----------------------`,
            `${PREFIX}panel  : open system panel`,
            `${PREFIX}ping   : live ws latency`,
            `${PREFIX}alive  : node + ram status`,
            `${PREFIX}uptime : session runtime`,
          ]);
          await safeReply(sock, jid, msg, text);

        } else if (cmd === 'ping') {
          const t0 = Date.now();
          const sent = await safeReply(sock, jid, msg, '```[ FORB1D // MEASURING RTT... ]```');
          const rtt = Date.now() - t0;
          const rating = rtt < 200 ? 'FAST' : rtt < 450 ? 'STABLE' : 'HIGH';

          const text = panelBox('LATENCY CHECK', [
            `WS RTT  : ${rtt} ms`,
            `SIGNAL  : ${rating}`,
            `CHAT    : ${chatType}`,
          ]);
          await sock.sendMessage(jid, { text, edit: sent.key });

        } else if (cmd === 'alive') {
          const ramMb = (process.memoryUsage().rss / 1024 / 1024).toFixed(1);
          const text = panelBox('SYSTEM ONLINE', [
            `STATUS  : ACTIVE`,
            `SESSION : POSTGRES (PERSISTENT)`,
            `UPTIME  : ${formatUptime(Date.now() - startTime)}`,
            `RAM     : ${ramMb} MB`,
          ]);
          await safeReply(sock, jid, msg, text);

        } else if (cmd === 'uptime') {
          const text = panelBox('SESSION RUNTIME', [
            `UPTIME  : ${formatUptime(Date.now() - startTime)}`,
            `CUTOFF  : 10:00 PM IST`,
          ]);
          await safeReply(sock, jid, msg, text);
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
