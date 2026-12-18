import makeWASocket, {
  useMultiFileAuthState,
  DisconnectReason,
  fetchLatestBaileysVersion,
} from '@whiskeysockets/baileys';
import pino from 'pino';

const PREFIX = '^';
const AUTH_DIR = process.env.AUTH_DIR || 'auth_session';
const PHONE_NUMBER = (process.env.PHONE_NUMBER || '').replace(/\D/g, '');

const startTime = Date.now();
const botSentIds = new Set();
let activeSock = null;
let studyCutoffActive = false;

// Hard 10:00 PM IST cutoff — disconnects WhatsApp & idles so Railway doesn't restart-loop
function scheduleStudyCutoff() {
  const cutoff = new Date();
  cutoff.setHours(22, 0, 0, 0);
  const msLeft = cutoff.getTime() - Date.now();

  const triggerStop = () => {
    studyCutoffActive = true;
    console.log('\n[10:00 PM] STUDY CUTOFF — WhatsApp SB paused. Go study!');
    try { activeSock?.end(new Error('10 PM study cutoff')); } catch {}
    setInterval(() => {}, 60 * 60 * 1000); // keep container idle instead of crash-looping
  };

  if (msLeft <= 0) {
    triggerStop();
    return false;
  }

  console.log(`Hard cutoff armed: pausing in ${Math.ceil(msLeft / 60000)} min (10:00 PM).`);
  setTimeout(triggerStop, msLeft);
  return true;
}

async function safeReply(sock, jid, quoted, text) {
  const sent = await sock.sendMessage(jid, { text }, { quoted });
  if (sent?.key?.id) {
    botSentIds.add(sent.key.id);
    setTimeout(() => botSentIds.delete(sent.key.id), 30_000);
  }
}

function formatUptime(ms) {
  const s = Math.floor(ms / 1000);
  const m = Math.floor(s / 60);
  const h = Math.floor(m / 60);
  return `${h}h ${m % 60}m ${s % 60}s`;
}

async function startBot() {
  if (studyCutoffActive) return;

  const { state, saveCreds } = await useMultiFileAuthState(AUTH_DIR);
  const { version } = await fetchLatestBaileysVersion();

  const sock = makeWASocket({
    version,
    auth: state,
    logger: pino({ level: 'silent' }),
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
      console.log('Connected on Railway. Send ^ping in Message Yourself.');
    }

    if (connection === 'close') {
      if (studyCutoffActive) return;
      const code = lastDisconnect?.error?.output?.statusCode;
      if (code === DisconnectReason.loggedOut) {
        console.log('Logged out (401). Clear /app/auth_session and redeploy to re-link.');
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
      if (!msg.key.fromMe) continue; // Self-bot: only your own messages
      if (botSentIds.has(msg.key.id)) continue; // Anti-loop guard

      const body =
        msg.message.conversation ||
        msg.message.extendedTextMessage?.text ||
        '';
      if (!body.startsWith(PREFIX)) continue;

      const [cmdRaw] = body.slice(PREFIX.length).trim().split(/\s+/);
      const cmd = (cmdRaw || '').toLowerCase();
      const jid = msg.key.remoteJid;

      try {
        if (cmd === 'ping') {
          const t0 = Date.now();
          await safeReply(sock, jid, msg, `Pong! (~${Date.now() - t0} ms)`);
        } else if (cmd === 'alive') {
          await safeReply(sock, jid, msg, 'WhatsApp SB online (Railway test).');
        } else if (cmd === 'uptime') {
          await safeReply(sock, jid, msg, `Uptime: ${formatUptime(Date.now() - startTime)}`);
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
