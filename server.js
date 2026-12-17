import express from 'express';
import { createServer } from 'node:http';
import { readFileSync } from 'node:fs';
import { createHash, randomBytes } from 'node:crypto';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { Server } from 'socket.io';

const __dirname = dirname(fileURLToPath(import.meta.url));

// ---------------------------------------------------------------------------
// Configuration
// ---------------------------------------------------------------------------
const PORT = Number(process.env.PORT || 3000);
const ROUND_SECONDS = Math.max(30, Math.min(600, Number(process.env.ROUND_SECONDS || 180)));
const ROTATION_MINUTES = Math.max(1, Math.min(1440, Number(process.env.ROTATION_MINUTES || 4)));
const TOPIC_ID_OVERRIDE = (process.env.TOPIC_ID_OVERRIDE || '').trim();
const NIGHT_WINDOW_START_WAT = Number(process.env.NIGHT_WINDOW_START_WAT ?? 21);
const NIGHT_WINDOW_END_WAT = Number(process.env.NIGHT_WINDOW_END_WAT ?? 23);
const ENFORCE_NIGHT_WINDOW = String(process.env.ENFORCE_NIGHT_WINDOW || 'false').toLowerCase() === 'true';
const ADMIN_TOKEN = (process.env.ADMIN_TOKEN || '').trim();

const ALLOWED_ORIGINS = (process.env.CORS_ORIGIN || '')
  .split(',')
  .map((s) => s.trim().replace(/\/$/, ''))
  .filter(Boolean);

const MSG_MAX_CHARS = 280;
const MSG_COOLDOWN_MS = 1500;
const MAX_MESSAGES_PER_ROOM = 120;
const MAX_SUBMISSIONS = 200;
const QUEUE_COOLDOWN_MS = 15 * 60 * 1000; // 15 min cooldown after repeated flags
const JOIN_RATE_WINDOW_MS = 60 * 1000;
const MAX_JOINS_PER_MIN = 20;
const SUBMIT_RATE_WINDOW_MS = 10 * 60 * 1000;
const MAX_SUBMITS_PER_WINDOW = 5;
const REMATCH_AVOID_MS = 60 * 1000;
const FLAG_WINDOW_MS = 15 * 60 * 1000;
const FLAG_THRESHOLD = 2;

const TOPICS = JSON.parse(readFileSync(join(__dirname, 'topics.json'), 'utf8'));
if (!Array.isArray(TOPICS) || TOPICS.length === 0) {
  throw new Error('topics.json must contain at least one topic');
}
const TOPIC_MAP = new Map(TOPICS.map((t) => [t.id, t]));

// ---------------------------------------------------------------------------
// Privacy-preserving daily IP hashing (never logs or stores raw IPs)
// ---------------------------------------------------------------------------
let currentSaltDay = '';
let dailySalt = process.env.IP_SALT || randomBytes(24).toString('hex');

function getDailySalt() {
  const day = new Date().toISOString().slice(0, 10);
  if (day !== currentSaltDay) {
    currentSaltDay = day;
    if (!process.env.IP_SALT) {
      dailySalt = randomBytes(24).toString('hex');
    }
  }
  return dailySalt;
}

function getClientIpFromHeaders(headers, fallbackAddress = '') {
  const xff = headers['x-forwarded-for'];
  if (typeof xff === 'string' && xff.length > 0) {
    return xff.split(',')[0].trim();
  }
  return fallbackAddress || 'unknown';
}

function hashIp(rawIp) {
  return createHash('sha256')
    .update(`${rawIp}:${getDailySalt()}`)
    .digest('hex')
    .slice(0, 20);
}

// ---------------------------------------------------------------------------
// Topic rotation & night window (WAT = UTC+1, no DST)
// ---------------------------------------------------------------------------
function getWatHour(nowMs = Date.now()) {
  const watDate = new Date(nowMs + 60 * 60 * 1000);
  return watDate.getUTCHours();
}

function isNightWindowOpen(nowMs = Date.now()) {
  const h = getWatHour(nowMs);
  if (NIGHT_WINDOW_START_WAT === NIGHT_WINDOW_END_WAT) return true;
  if (NIGHT_WINDOW_START_WAT < NIGHT_WINDOW_END_WAT) {
    return h >= NIGHT_WINDOW_START_WAT && h < NIGHT_WINDOW_END_WAT;
  }
  return h >= NIGHT_WINDOW_START_WAT || h < NIGHT_WINDOW_END_WAT;
}

function getNextWindowOpenMs(nowMs = Date.now()) {
  if (isNightWindowOpen(nowMs)) return null;
  const watNow = new Date(nowMs + 60 * 60 * 1000);
  const target = new Date(watNow.getTime());
  target.setUTCHours(NIGHT_WINDOW_START_WAT, 0, 0, 0);
  if (target.getTime() <= watNow.getTime()) {
    target.setUTCDate(target.getUTCDate() + 1);
  }
  return target.getTime() - 60 * 60 * 1000;
}

let lastTopicId = null;
let topicVotes = { agree: 0, disagree: 0 };

function getActiveTopicInfo(nowMs = Date.now()) {
  const intervalMs = ROTATION_MINUTES * 60 * 1000;
  let topic;
  let nextRotationAt;

  if (TOPIC_ID_OVERRIDE && TOPIC_MAP.has(TOPIC_ID_OVERRIDE)) {
    topic = TOPIC_MAP.get(TOPIC_ID_OVERRIDE);
    nextRotationAt = null;
  } else {
    const slot = Math.floor(nowMs / intervalMs);
    topic = TOPICS[slot % TOPICS.length];
    nextRotationAt = (slot + 1) * intervalMs;
  }

  if (topic.id !== lastTopicId) {
    lastTopicId = topic.id;
    topicVotes = { agree: 0, disagree: 0 };
  }

  return { topic, nextRotationAt, serverNow: nowMs };
}

function getSplitStats() {
  const total = topicVotes.agree + topicVotes.disagree;
  if (total === 0) {
    return { agreeCount: 0, disagreeCount: 0, agreePct: 50, disagreePct: 50, totalVotes: 0 };
  }
  const agreePct = Math.round((topicVotes.agree / total) * 100);
  return {
    agreeCount: topicVotes.agree,
    disagreeCount: topicVotes.disagree,
    agreePct,
    disagreePct: 100 - agreePct,
    totalVotes: total,
  };
}

// ---------------------------------------------------------------------------
// Content filters & anti-spam guards
// ---------------------------------------------------------------------------
const LINK_OR_CONTACT_RE =
  /(https?:\/\/|www\.|\b[a-z0-9-]+\.(com|org|net|io|xyz|app|social|gg|me|co|ng|dev|ai|ly|t\.me)\b|@[a-z0-9_]{3,}|\b0x[a-fA-F0-9]{10,}\b|\b[1-9A-HJ-NP-Za-km-z]{32,44}\b|\b[A-Z0-9._%+-]+@[A-Z0-9.-]+\.[A-Z]{2,}\b|(?:\+?\d[\d\s\-().]{8,}\d))/i;

const BLOCKED_WORDS_RE = /\b(nigg(?:er|a)s?|fagg?ots?|kikes?|retards?|rape|kys|kill\s+yourself)\b/gi;

function sanitizeText(raw, maxLen) {
  if (typeof raw !== 'string') return '';
  return raw
    .replace(/[\u0000-\u0008\u000B\u000C\u000E-\u001F\u007F]/g, '')
    .replace(/\r\n?/g, '\n')
    .replace(/\n{3,}/g, '\n\n')
    .replace(/[ \t]{2,}/g, ' ')
    .trim()
    .slice(0, maxLen);
}

function validateOutboundMessage(raw) {
  const text = sanitizeText(raw, MSG_MAX_CHARS + 20);
  if (!text) return { ok: false, reason: 'empty' };
  if (text.length > MSG_MAX_CHARS) return { ok: false, reason: `max ${MSG_MAX_CHARS} characters` };
  if (LINK_OR_CONTACT_RE.test(text)) {
    return { ok: false, reason: 'links, handles, wallets, and contact info are blocked' };
  }
  const masked = text.replace(BLOCKED_WORDS_RE, (m) => '*'.repeat(m.length));
  return { ok: true, text: masked };
}

// ---------------------------------------------------------------------------
// In-memory state (zero database — all rooms wiped at endTime / disconnect)
// ---------------------------------------------------------------------------
const agreeQueue = [];    // array of { socketId, ipHash, steelman, joinedAt, topicId }
const disagreeQueue = [];
const rooms = new Map();       // roomId -> room object
const socketToRoom = new Map(); // socketId -> roomId
const socketMeta = new Map();   // socketId -> { ipHash, lastMsgAt, lastTypingAt }
const joinHistory = new Map();  // ipHash -> number[] timestamps
const submitHistory = new Map();// ipHash -> number[] timestamps
const flagHistory = new Map();  // ipHash -> number[] timestamps
const cooldowns = new Map();    // ipHash -> expiresAtMs
const recentPairs = new Map();  // "hashA|hashB" -> expiresAtMs
const submissions = [];         // bounded ring buffer of submitted takes

function isRateLimited(map, key, windowMs, maxCount, nowMs = Date.now()) {
  const list = (map.get(key) || []).filter((ts) => nowMs - ts < windowMs);
  if (list.length >= maxCount) {
    map.set(key, list);
    return true;
  }
  list.push(nowMs);
  map.set(key, list);
  return false;
}

function pairKey(a, b) {
  return a < b ? `${a}|${b}` : `${b}|${a}`;
}

function removeFromQueues(socketId) {
  for (const q of [agreeQueue, disagreeQueue]) {
    const idx = q.findIndex((item) => item.socketId === socketId);
    if (idx !== -1) q.splice(idx, 1);
  }
}

function getQueueBySide(side) {
  return side === 'agree' ? agreeQueue : disagreeQueue;
}

function oppositeSide(side) {
  return side === 'agree' ? 'disagree' : 'agree';
}

function sideLabel(side) {
  return side === 'agree' ? 'FOR' : 'AGAINST';
}

function isCoolingDown(ipHash, nowMs = Date.now()) {
  const until = cooldowns.get(ipHash);
  if (!until) return 0;
  if (until <= nowMs) {
    cooldowns.delete(ipHash);
    return 0;
  }
  return until - nowMs;
}

// ---------------------------------------------------------------------------
// Express HTTP server
// ---------------------------------------------------------------------------
const app = express();
app.set('trust proxy', 1);
app.disable('x-powered-by');
app.use(express.json({ limit: '16kb' }));

// Security & CORS headers
app.use((req, res, next) => {
  res.setHeader('X-Content-Type-Options', 'nosniff');
  res.setHeader('Referrer-Policy', 'no-referrer');
  res.setHeader('X-Frame-Options', 'DENY');

  const origin = req.headers.origin;
  if (origin) {
    const isAllowed =
      ALLOWED_ORIGINS.length === 0 || ALLOWED_ORIGINS.includes(origin.replace(/\/$/, ''));
    if (isAllowed) {
      res.setHeader('Access-Control-Allow-Origin', origin);
      res.setHeader('Vary', 'Origin');
      res.setHeader('Access-Control-Allow-Methods', 'GET,POST,OPTIONS');
      res.setHeader('Access-Control-Allow-Headers', 'Content-Type,Authorization');
    }
  }
  if (req.method === 'OPTIONS') {
    return res.status(204).end();
  }
  return next();
});

app.use(express.static(join(__dirname, 'public'), { extensions: ['html'] }));

function buildStatusPayload() {
  const now = Date.now();
  const { topic, nextRotationAt } = getActiveTopicInfo(now);
  const open = !ENFORCE_NIGHT_WINDOW || isNightWindowOpen(now);
  return {
    online: io.engine.clientsCount,
    activeRooms: rooms.size,
    queue: {
      agree: agreeQueue.length,
      disagree: disagreeQueue.length,
    },
    topic,
    nextRotationAt,
    roundSeconds: ROUND_SECONDS,
    split: getSplitStats(),
    window: {
      enforce: ENFORCE_NIGHT_WINDOW,
      isOpen: open,
      startWat: NIGHT_WINDOW_START_WAT,
      endWat: NIGHT_WINDOW_END_WAT,
      nextOpenAt: getNextWindowOpenMs(now),
    },
    serverNow: now,
  };
}

app.get('/health', (_req, res) => {
  res.json({
    ok: true,
    uptimeSec: Math.floor(process.uptime()),
    online: io.engine.clientsCount,
    activeRooms: rooms.size,
  });
});

app.get('/status', (_req, res) => {
  res.json(buildStatusPayload());
});

app.get('/topics', (_req, res) => {
  const { topic } = getActiveTopicInfo();
  res.json({ activeId: topic.id, topics: TOPICS });
});

app.post('/submit-take', (req, res) => {
  const ipHash = hashIp(getClientIpFromHeaders(req.headers, req.socket.remoteAddress));
  if (isRateLimited(submitHistory, ipHash, SUBMIT_RATE_WINDOW_MS, MAX_SUBMITS_PER_WINDOW)) {
    return res.status(429).json({ ok: false, error: 'too many submissions, try again later' });
  }

  const rawClaim = sanitizeText(req.body?.claim, 140);
  const rawSector = sanitizeText(req.body?.sector || 'wildcard', 32).toLowerCase();
  const allowedSectors = new Set(['crypto', 'sports', 'engineering', 'people', 'wildcard']);
  const sector = allowedSectors.has(rawSector) ? rawSector : 'wildcard';

  if (rawClaim.length < 10 || rawClaim.length > 120) {
    return res.status(400).json({ ok: false, error: 'take must be between 10 and 120 characters' });
  }
  if (LINK_OR_CONTACT_RE.test(rawClaim)) {
    return res.status(400).json({ ok: false, error: 'no links or handles in submitted takes' });
  }
  if (BLOCKED_WORDS_RE.test(rawClaim)) {
    return res.status(400).json({ ok: false, error: 'take contains blocked language' });
  }

  submissions.unshift({
    id: randomBytes(6).toString('hex'),
    claim: rawClaim,
    sector,
    createdAt: new Date().toISOString(),
  });
  if (submissions.length > MAX_SUBMISSIONS) submissions.pop();

  return res.status(201).json({ ok: true });
});

app.get('/admin/submissions', (req, res) => {
  if (!ADMIN_TOKEN) {
    return res.status(404).json({ ok: false, error: 'admin endpoint disabled' });
  }
  const auth = req.headers.authorization || '';
  if (auth !== `Bearer ${ADMIN_TOKEN}`) {
    return res.status(401).json({ ok: false, error: 'unauthorized' });
  }
  return res.json({ ok: true, count: submissions.length, submissions });
});

// ---------------------------------------------------------------------------
// Socket.IO server
// ---------------------------------------------------------------------------
const server = createServer(app);
const io = new Server(server, {
  cors: {
    origin: (origin, callback) => {
      if (!origin) return callback(null, true);
      if (ALLOWED_ORIGINS.length === 0) return callback(null, true);
      if (ALLOWED_ORIGINS.includes(origin.replace(/\/$/, ''))) return callback(null, true);
      return callback(new Error('Origin not allowed by CORS'));
    },
    methods: ['GET', 'POST'],
  },
  pingInterval: 20000,
  pingTimeout: 20000,
  maxHttpBufferSize: 16 * 1024, // 16 KB hard cap per packet
});

let statusBroadcastTimer = null;
function scheduleStatusBroadcast() {
  if (statusBroadcastTimer) return;
  statusBroadcastTimer = setTimeout(() => {
    statusBroadcastTimer = null;
    io.emit('status_update', buildStatusPayload());
  }, 250);
}

function sendQueueState(socketId, side) {
  const s = io.sockets.sockets.get(socketId);
  if (!s) return;
  const myQ = getQueueBySide(side);
  const oppQ = getQueueBySide(oppositeSide(side));
  const idx = myQ.findIndex((item) => item.socketId === socketId);
  if (idx === -1) return;

  s.emit('queue_state', {
    side,
    position: idx + 1,
    waitingOnMySide: myQ.length,
    waitingOnOpposite: oppQ.length,
    suggestSteelman: myQ.length >= 1 && oppQ.length === 0,
  });
}

function notifyAllQueued() {
  for (const item of agreeQueue) sendQueueState(item.socketId, 'agree');
  for (const item of disagreeQueue) sendQueueState(item.socketId, 'disagree');
}

function endRoom(roomId, reason, endedBySocketId = null) {
  const room = rooms.get(roomId);
  if (!room || room.ended) return;
  room.ended = true;
  if (room.timer) {
    clearTimeout(room.timer);
    room.timer = null;
  }

  const endedAt = Date.now();
  const basePayload = {
    roomId: room.id,
    reason,
    topic: room.topic,
    startedAt: room.startedAt,
    endedAt,
    durationMs: Math.max(0, endedAt - room.startedAt),
    messages: room.messages.map((m) => ({
      side: m.side,
      label: sideLabel(m.side),
      text: m.text,
      elapsedSec: m.elapsedSec,
    })),
  };

  for (const side of ['agree', 'disagree']) {
    const p = room.players[side];
    socketToRoom.delete(p.socketId);
    const sock = io.sockets.sockets.get(p.socketId);
    if (sock) {
      sock.emit('room_ended', {
        ...basePayload,
        youSide: side,
        youLabel: sideLabel(side),
        oppLabel: sideLabel(oppositeSide(side)),
        endedByYou: endedBySocketId === p.socketId,
      });
    }
  }

  // Wipe room and transcript immediately from memory
  room.messages.length = 0;
  rooms.delete(roomId);
  scheduleStatusBroadcast();
}

function tryMatch(preferredSide) {
  const now = Date.now();
  const oppSide = oppositeSide(preferredSide);
  const myQ = getQueueBySide(preferredSide);
  const oppQ = getQueueBySide(oppSide);

  // Drop stale sockets first
  for (const q of [myQ, oppQ]) {
    for (let i = q.length - 1; i >= 0; i -= 1) {
      if (!io.sockets.sockets.has(q[i].socketId)) {
        q.splice(i, 1);
      }
    }
  }

  if (myQ.length === 0 || oppQ.length === 0) return false;

  const first = myQ.shift();
  // Prefer someone we didn't just play (if multiple waiting)
  let oppIndex = oppQ.findIndex((cand) => {
    if (cand.socketId === first.socketId) return false;
    const exp = recentPairs.get(pairKey(first.ipHash, cand.ipHash));
    return !exp || exp <= now;
  });
  if (oppIndex === -1) {
    oppIndex = oppQ.findIndex((cand) => cand.socketId !== first.socketId);
  }
  if (oppIndex === -1) {
    myQ.unshift(first);
    return false;
  }

  const second = oppQ.splice(oppIndex, 1)[0];
  const agreePlayer = preferredSide === 'agree' ? first : second;
  const disagreePlayer = preferredSide === 'disagree' ? first : second;

  const { topic } = getActiveTopicInfo(now);
  const roomId = randomBytes(8).toString('hex');
  const endTime = now + ROUND_SECONDS * 1000;

  const room = {
    id: roomId,
    topic,
    startedAt: now,
    endTime,
    ended: false,
    messages: [],
    players: {
      agree: agreePlayer,
      disagree: disagreePlayer,
    },
    timer: setTimeout(() => endRoom(roomId, 'time_up'), ROUND_SECONDS * 1000),
  };

  rooms.set(roomId, room);
  socketToRoom.set(agreePlayer.socketId, roomId);
  socketToRoom.set(disagreePlayer.socketId, roomId);
  recentPairs.set(pairKey(agreePlayer.ipHash, disagreePlayer.ipHash), now + REMATCH_AVOID_MS);

  const agreeSock = io.sockets.sockets.get(agreePlayer.socketId);
  const disagreeSock = io.sockets.sockets.get(disagreePlayer.socketId);

  if (agreeSock) {
    agreeSock.emit('match_found', {
      roomId,
      youSide: 'agree',
      youLabel: 'FOR',
      oppLabel: 'AGAINST',
      topic,
      startedAt: now,
      endTime,
      serverNow: now,
      roundSeconds: ROUND_SECONDS,
      isSteelman: Boolean(agreePlayer.steelman),
    });
  }
  if (disagreeSock) {
    disagreeSock.emit('match_found', {
      roomId,
      youSide: 'disagree',
      youLabel: 'AGAINST',
      oppLabel: 'FOR',
      topic,
      startedAt: now,
      endTime,
      serverNow: now,
      roundSeconds: ROUND_SECONDS,
      isSteelman: Boolean(disagreePlayer.steelman),
    });
  }

  notifyAllQueued();
  scheduleStatusBroadcast();
  return true;
}

function getRoomAndSide(socketId) {
  const roomId = socketToRoom.get(socketId);
  if (!roomId) return null;
  const room = rooms.get(roomId);
  if (!room || room.ended) return null;
  if (room.players.agree.socketId === socketId) {
    return { room, side: 'agree', oppSide: 'disagree' };
  }
  if (room.players.disagree.socketId === socketId) {
    return { room, side: 'disagree', oppSide: 'agree' };
  }
  return null;
}

io.on('connection', (socket) => {
  const ipHash = hashIp(
    getClientIpFromHeaders(socket.handshake.headers, socket.handshake.address)
  );
  socketMeta.set(socket.id, { ipHash, lastMsgAt: 0, lastTypingAt: 0 });

  socket.emit('status_update', buildStatusPayload());
  scheduleStatusBroadcast();

  socket.on('join_queue', (payload = {}) => {
    const now = Date.now();
    const meta = socketMeta.get(socket.id);
    if (!meta) return;

    if (ENFORCE_NIGHT_WINDOW && !isNightWindowOpen(now)) {
      socket.emit('queue_error', { error: 'night window is closed right now' });
      return;
    }

    const remainCooldown = isCoolingDown(meta.ipHash, now);
    if (remainCooldown > 0) {
      const mins = Math.ceil(remainCooldown / 60000);
      socket.emit('queue_error', { error: `temporary cooldown active (${mins}m remaining)` });
      return;
    }

    if (socketToRoom.has(socket.id)) {
      socket.emit('queue_error', { error: 'already in an active debate' });
      return;
    }

    if (isRateLimited(joinHistory, meta.ipHash, JOIN_RATE_WINDOW_MS, MAX_JOINS_PER_MIN, now)) {
      socket.emit('queue_error', { error: 'joining too fast — wait a moment' });
      return;
    }

    const side = payload.side === 'agree' ? 'agree' : payload.side === 'disagree' ? 'disagree' : null;
    if (!side) {
      socket.emit('queue_error', { error: 'invalid side' });
      return;
    }

    const steelman = Boolean(payload.steelman);
    const { topic } = getActiveTopicInfo(now);

    removeFromQueues(socket.id);
    getQueueBySide(side).push({
      socketId: socket.id,
      ipHash: meta.ipHash,
      steelman,
      joinedAt: now,
      topicId: topic.id,
    });

    if (!steelman) {
      topicVotes[side] += 1;
    }

    const matched = tryMatch(side);
    if (!matched) {
      notifyAllQueued();
      scheduleStatusBroadcast();
    }
  });

  socket.on('leave_queue', () => {
    removeFromQueues(socket.id);
    socket.emit('queue_left');
    notifyAllQueued();
    scheduleStatusBroadcast();
  });

  socket.on('send_message', (payload = {}) => {
    const now = Date.now();
    const meta = socketMeta.get(socket.id);
    const ctx = getRoomAndSide(socket.id);
    if (!meta || !ctx) return;

    const { room, side } = ctx;
    if (now >= room.endTime) {
      endRoom(room.id, 'time_up');
      return;
    }
    if (room.messages.length >= MAX_MESSAGES_PER_ROOM) {
      socket.emit('message_rejected', { reason: 'room message cap reached' });
      return;
    }
    if (now - meta.lastMsgAt < MSG_COOLDOWN_MS) {
      socket.emit('message_rejected', { reason: 'slow down (1.5s between messages)' });
      return;
    }

    const check = validateOutboundMessage(payload.text);
    if (!check.ok) {
      socket.emit('message_rejected', { reason: check.reason });
      return;
    }

    meta.lastMsgAt = now;
    const elapsedSec = Math.max(0, Math.floor((now - room.startedAt) / 1000));
    const msg = {
      id: randomBytes(4).toString('hex'),
      side,
      label: sideLabel(side),
      text: check.text,
      elapsedSec,
      sentAt: now,
    };
    room.messages.push(msg);

    for (const pSide of ['agree', 'disagree']) {
      const sock = io.sockets.sockets.get(room.players[pSide].socketId);
      if (sock) {
        sock.emit('new_message', {
          ...msg,
          isSelf: pSide === side,
        });
      }
    }
  });

  socket.on('typing', (isTyping) => {
    const now = Date.now();
    const meta = socketMeta.get(socket.id);
    const ctx = getRoomAndSide(socket.id);
    if (!meta || !ctx) return;
    if (isTyping && now - meta.lastTypingAt < 400) return;
    meta.lastTypingAt = now;

    const peerSock = io.sockets.sockets.get(ctx.room.players[ctx.oppSide].socketId);
    if (peerSock) {
      peerSock.emit('peer_typing', { isTyping: Boolean(isTyping) });
    }
  });

  socket.on('skip_room', () => {
    const ctx = getRoomAndSide(socket.id);
    if (!ctx) return;
    endRoom(ctx.room.id, 'skipped', socket.id);
  });

  socket.on('end_early', () => {
    const ctx = getRoomAndSide(socket.id);
    if (!ctx) return;
    endRoom(ctx.room.id, 'ended_early', socket.id);
  });

  socket.on('flag_peer', () => {
    const now = Date.now();
    const ctx = getRoomAndSide(socket.id);
    if (!ctx) return;
    const peerHash = ctx.room.players[ctx.oppSide].ipHash;
    const flags = (flagHistory.get(peerHash) || []).filter((ts) => now - ts < FLAG_WINDOW_MS);
    flags.push(now);
    flagHistory.set(peerHash, flags);
    if (flags.length >= FLAG_THRESHOLD) {
      cooldowns.set(peerHash, now + QUEUE_COOLDOWN_MS);
    }
    endRoom(ctx.room.id, 'flagged', socket.id);
  });

  socket.on('disconnect', () => {
    removeFromQueues(socket.id);
    const ctx = getRoomAndSide(socket.id);
    if (ctx) {
      endRoom(ctx.room.id, 'opponent_left', socket.id);
    }
    socketMeta.delete(socket.id);
    notifyAllQueued();
    scheduleStatusBroadcast();
  });
});

// Periodic sweep to keep memory flat + broadcast topic rotations
const sweepTimer = setInterval(() => {
  const now = Date.now();
  const prevTopicId = lastTopicId;
  getActiveTopicInfo(now);
  if (lastTopicId !== prevTopicId) {
    io.emit('status_update', buildStatusPayload());
  }

  for (const [k, exp] of recentPairs.entries()) {
    if (exp <= now) recentPairs.delete(k);
  }
  for (const [k, exp] of cooldowns.entries()) {
    if (exp <= now) cooldowns.delete(k);
  }
  for (const [k, list] of flagHistory.entries()) {
    const kept = list.filter((ts) => now - ts < FLAG_WINDOW_MS);
    if (kept.length === 0) flagHistory.delete(k);
    else flagHistory.set(k, kept);
  }
  for (const [k, list] of joinHistory.entries()) {
    const kept = list.filter((ts) => now - ts < JOIN_RATE_WINDOW_MS);
    if (kept.length === 0) joinHistory.delete(k);
    else joinHistory.set(k, kept);
  }
  for (const [k, list] of submitHistory.entries()) {
    const kept = list.filter((ts) => now - ts < SUBMIT_RATE_WINDOW_MS);
    if (kept.length === 0) submitHistory.delete(k);
    else submitHistory.set(k, kept);
  }
}, 15000);
sweepTimer.unref();

server.listen(PORT, () => {
  console.log(`ColdTake live on port ${PORT}`);
  if (ALLOWED_ORIGINS.length === 0) {
    console.log('CORS_ORIGIN unset — allowing all origins (fine locally; lock down in production).');
  }
  console.log(`Loaded ${TOPICS.length} topics | round=${ROUND_SECONDS}s | rotate=${ROTATION_MINUTES}m | nightWindowEnforced=${ENFORCE_NIGHT_WINDOW}`);
});

function shutdown() {
  clearInterval(sweepTimer);
  io.close(() => {
    server.close(() => process.exit(0));
  });
  setTimeout(() => process.exit(0), 3000).unref();
}
process.on('SIGTERM', shutdown);
process.on('SIGINT', shutdown);
