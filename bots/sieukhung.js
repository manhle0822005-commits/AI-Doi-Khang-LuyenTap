'use strict';

// Bot Siêu khủng khiếp (insane), chạy trực tiếp trong bộ luyện tập Node 22.
// File tự chứa thuật toán và API client; không cần file khác khi chạy.
// Tạo lại bằng tools/extract-insane-bot.cjs; client ở tools/sieukhung-client.cjs.
// App tự cấp API_URL, GAME_ID, PLAYER_ID, PLAYER_TOKEN khi bấm Chạy bot.

// Kích thước vật phẩm
var Zt = {
  bomb: 1,
  megabomb: 2,
  wing: 1,
  hourglass: 1,
  saber: 2
};

// Luật mặc định
var Ci = () => ({
  stunTurns: 10,
  collisionStunTurns: 2,
  maxTrail: 120,
  breakBonus: 10,
  bombSize: [3, 5],
  megaBombSize: 5,
  wingTurns: [5, 10],
  freezeTurns: [10, 20],
  freezeTargets: 2,
  itemWarnTurns: 2,
  saberRows: 2,
  saberDelayTurns: 4
});

// Giải mã lưới lãnh thổ
var hn = -1;
var Qp = t => {
  let e = new Int8Array(t.width * t.height);
  t.owner.forEach((n, a) => {
    for (let i = 0; i < t.width; i++) {
      let r = n.charCodeAt(i);
      e[a * t.width + i] = r >= 48 && r <= 57 ? r - 48 : hn;
    }
  });
  return e;
};

// Kiểm tra ô chứa vật phẩm
var Pa = (t, e, n) => t.findIndex(a => {
  let i = Zt[a.type] ?? 1;
  return e >= a.x && e < a.x + i && n >= a.y && n < a.y + i;
});

// Các hàm dùng chung và xử lý lượt có cánh
var vn = ["up", "right", "down", "left"];
var tu = {
  up: [0, -1],
  down: [0, 1],
  left: [-1, 0],
  right: [1, 0]
};
var S$ = {
  up: "down",
  down: "up",
  left: "right",
  right: "left"
};
var E$ = {
  up: ["left", "right"],
  down: ["left", "right"],
  left: ["up", "down"],
  right: ["up", "down"]
};
var wZ = t => {
  let e = t >>> 0;
  return () => {
    e = e + 1831565813 >>> 0;
    let n = Math.imul(e ^ e >>> 15, e | 1);
    n ^= n + Math.imul(n ^ n >>> 7, n | 61);
    return ((n ^ n >>> 14) >>> 0) / 4294967296;
  };
};
var Ne = (t, e, n) => n * t.w + e;
var Ti = (t, e) => [e % t.w, Math.floor(e / t.w)];
var ye = (t, e, n) => {
  const x = e % t.w;
  let cell;
  switch (n) {
    case 'up': cell = e < t.w ? -1 : e - t.w; break;
    case 'right': cell = x === t.w - 1 ? -1 : e + 1; break;
    case 'down': cell = e >= t.w * (t.h - 1) ? -1 : e + t.w; break;
    case 'left': cell = x === 0 ? -1 : e - 1; break;
    default: return -1;
  }
  return cell < 0 || t.blocked[cell] ? -1 : cell;
};
var $$ = (t, e) => e >= 0 && Pa(t.state.items, ...Ti(t, e)) >= 0;
var mo = (t, e, n, a) => Math.abs(e % t.w - n) + Math.abs(Math.floor(e / t.w) - a);
var Gn = t => Ne(t, t.me.x, t.me.y);
var it = (t, e) => {
  if (!t.occupiedCells) {
    t.occupiedCells = new Uint8Array(t.w * t.h);
    for (const player of t.others) t.occupiedCells[player.y * t.w + player.x] = 1;
  }
  return t.occupiedCells[e] === 1;
};
var xn = (t, e) => {
  if (!t.dangerCells) {
    t.dangerCells = new Uint8Array(t.w * t.h);
    for (const player of t.others) {
      if (player.stun !== 0 || player.freeze !== 0) continue;
      const radius = player.wing > 0 ? 2 : 1;
      for (let dy = -radius; dy <= radius; dy++) {
        const y = player.y + dy;
        if (y < 0 || y >= t.h) continue;
        const reach = radius - Math.abs(dy);
        for (let x = Math.max(0, player.x - reach); x <= Math.min(t.w - 1, player.x + reach); x++) {
          t.dangerCells[y * t.w + x] = 1;
        }
      }
    }
  }
  return t.dangerCells[e] === 1;
};
var k$ = (t, e, n, a, i) => {
  let r = t.players.filter(s => s.index !== a.index);
  let o = {
    state: t,
    config: e,
    turn: n,
    w: t.width,
    h: t.height,
    grid: i,
    rules: t.rules ?? {
      ...Ci(),
      ...e
    },
    blocked: new Uint8Array(t.width * t.height),
    me: a,
    others: r,
    myTrail: new Set(),
    enemyTrail: new Map(),
    rnd: wZ(n * 7919 + a.index * 104729 + 17)
  };
  for (let [s, p] of a.trail) {
    o.myTrail.add(Ne(o, s, p));
  }
  for (let s of t.obstacles ?? []) {
    o.blocked[Ne(o, s.x, s.y)] = 1;
  }
  for (let s of r) {
    for (let [p, u] of s.trail) {
      o.enemyTrail.set(Ne(o, p, u), s);
    }
  }
  return o;
};
var gn = (t, e) => (!t.me.lastDir || S$[e] !== t.me.lastDir) && ye(t, Gn(t), e) >= 0;
var Ct = (t, e, n, a, i, r = Infinity) => {
  const size = t.w * t.h;
  const work = t.searchWork ??= {
    parent: new Int32Array(size),
    first: new Uint8Array(size),
    queue: new Int32Array(size),
    seen: new Uint32Array(size),
    epoch: 0
  };
  // Dấu lượt thay cho fill toàn bộ lưới ở mỗi lần tìm đường.
  if (work.epoch === 0xffffffff) {
    work.seen.fill(0);
    work.epoch = 0;
  }
  const epoch = ++work.epoch;
  const { parent, first, queue, seen } = work;
  let tail = 0;
  seen[e] = epoch;
  parent[e] = -1;
  for (let dir = 0; dir < vn.length; dir++) {
    if (n && S$[vn[dir]] === n) continue;
    const cell = ye(t, e, vn[dir]);
    if (cell < 0 || seen[cell] === epoch || !i(cell)) continue;
    seen[cell] = epoch;
    parent[cell] = e;
    first[cell] = dir;
    queue[tail++] = cell;
  }
  const startX = e % t.w;
  const startY = Math.floor(e / t.w);
  for (let head = 0; head < tail; head++) {
    const cell = queue[head];
    if (a(cell)) {
      const path = [];
      for (let prev = parent[cell]; prev !== e && prev >= 0; prev = parent[prev]) path.push(prev);
      path.reverse();
      return { firstDir: vn[first[cell]], dist: path.length + 1, path, target: cell };
    }
    // Giữ giới hạn Manhattan của bản gốc, không đổi sang độ dài đường đi.
    if (r !== Infinity && mo(t, cell, startX, startY) >= r) continue;
    for (const dir of vn) {
      const next = ye(t, cell, dir);
      if (next < 0 || seen[next] === epoch || !i(next)) continue;
      seen[next] = epoch;
      parent[next] = cell;
      first[next] = first[cell];
      queue[tail++] = next;
    }
  }
  return null;
};
var bn = (t, e, n, a, i = false) => Ct(t, e, n, r => t.grid[r] === t.me.index, r => !t.myTrail.has(r) && !a?.has(r) && !it(t, r) && (!i || !xn(t, r)));
var rb = (t, e) => {
  const { w, h, grid } = t;
  const size = w * h;
  let work = t.captureWork;
  if (!work) {
    const base = new Uint8Array(size);
    for (let cell = 0; cell < size; cell++) {
      if (grid[cell] === t.me.index) base[cell] = 1;
    }
    for (const cell of t.myTrail) base[cell] = 1;
    work = t.captureWork = {
      base, walls: new Uint8Array(size), seen: new Uint8Array(size), stack: new Int32Array(size)
    };
  }
  const { base, walls, seen, stack } = work;
  walls.set(base);
  for (const cell of e) walls[cell] = 1;
  seen.fill(0);
  let top = 0;
  const push = (cell) => {
    if (!walls[cell] && !seen[cell]) {
      seen[cell] = 1;
      stack[top++] = cell;
    }
  };
  for (let x = 0; x < w; x++) {
    push(x);
    push((h - 1) * w + x);
  }
  for (let y = 0; y < h; y++) {
    push(y * w);
    push(y * w + w - 1);
  }
  // Giữ nguyên quy tắc flood fill gốc, kể cả việc đi xuyên ô obstacle.
  while (top) {
    const cell = stack[--top];
    const x = cell % w;
    if (x > 0) push(cell - 1);
    if (x < w - 1) push(cell + 1);
    if (cell >= w) push(cell - w);
    if (cell < w * (h - 1)) push(cell + w);
  }
  let score = 0;
  for (let cell = 0; cell < size; cell++) {
    if (!seen[cell] && grid[cell] !== t.me.index && !t.blocked[cell]) {
      score += grid[cell] >= 0 ? 1.5 : 1;
    }
  }
  return score;
};
var nu = (t, e) => {
  let n = 0;
  let a = Gn(t);
  for (let i = 0; i < 8 && (a = ye(t, a, e), !(a < 0)); i++) {
    if (t.grid[a] !== t.me.index) {
      n++;
    }
  }
  return n;
};
var Vt = (t, e) => {
  let n = Infinity;
  let a = [...e];
  if (!a.length) {
    return n;
  }
  for (let i of t.others) {
    let r = Infinity;
    for (let s of a) {
      r = Math.min(r, mo(t, s, i.x, i.y));
    }
    let o = Math.ceil(r / (i.wing > 0 ? 2 : 1)) + Math.max(i.stun, i.freeze);
    n = Math.min(n, o);
  }
  return n;
};
var j$ = (t, e) => {
  let n = new Set(e.trail.map(([i, r]) => Ne(t, i, r)));
  return (Ct(t, Ne(t, e.x, e.y), e.lastDir, i => t.grid[i] === e.index, i => !n.has(i))?.dist ?? Infinity) + Math.max(e.stun, e.freeze);
};
var _Z = (t, e, n) => {
  let a = t.x + tu[n][0];
  let i = t.y + tu[n][1];
  let r = e.grid[Ne(e, a, i)] === t.index;
  return {
    ...t,
    x: a,
    y: i,
    lastDir: n,
    trail: r ? [] : [...t.trail, [a, i]]
  };
};
var kZ = (t, e, n, a, i, r) => {
  let o = n.players.find(d => d.playerId === a);
  if (!o || o.stun > 0 || o.freeze > 0) {
    return null;
  }
  let s = (t[e] || Object.values(t)[0]).pick;
  let p = Qp(n);
  let u = {
    index: o.index,
    x: o.x,
    y: o.y,
    lastDir: o.lastDir,
    trail: o.trail,
    wing: o.wing
  };
  let c = k$(n, i, r, u, p);
  let l = s(c);
  if (!l) {
    return {
      type: "stay"
    };
  }
  if (o.wing > 0 && e !== "idle") {
    let d = _Z(u, c, l);
    let v = s(k$(n, i, r, d, p));
    if (v) {
      return {
        type: "move",
        data: {
          directions: [l, v]
        }
      };
    }
  }
  return {
    type: "move",
    data: {
      direction: l
    }
  };
};

// Thuật toán Siêu khủng khiếp (insane)
var O$ = {
  saber: 6,
  megabomb: 5,
  hourglass: 4,
  wing: 3,
  bomb: 3
};
var jZ = (t, e) => {
  let n = Infinity;
  for (let a of t.others) {
    let i = mo(t, e, a.x, a.y) / (a.wing > 0 ? 2 : 1) + Math.max(a.stun, a.freeze);
    n = Math.min(n, i);
  }
  return n;
};
var CZ = t => {
  let e = Gn(t);
  let n = t.me;
  let a = t.config.maxTurns - t.turn;
  let i = n.wing > 0 ? 2 : 1;
  let r = (t.state.slashes ?? []).map(h => ({
    y0: h.rows[0],
    y1: h.rows[1],
    left: h.turn - t.turn + 1,
    by: h.by
  }));
  let o = (h, x) => {
    let g = Math.floor(h / t.w);
    return r.some(b => b.left <= x && g >= b.y0 && g <= b.y1);
  };
  let s = h => {
    if (!gn(t, h)) {
      return false;
    }
    let x = ye(t, e, h);
    return !t.myTrail.has(x) && !it(t, x) && !xn(t, x) && (t.grid[x] === n.index || !o(x, 8));
  };
  let p = vn.filter(s);
  if (!p.length) {
    return vn.find(h => gn(t, h) && !t.myTrail.has(ye(t, e, h))) ?? null;
  }
  let u = bn(t, e, n.lastDir, undefined, true) ?? bn(t, e, n.lastDir);
  let c = () => u && p.includes(u.firstDir) || u?.firstDir && gn(t, u.firstDir) ? u.firstDir : p[0];
  let l = t.grid[e] === n.index;
  if (n.trail.length && a <= Math.ceil((u?.dist ?? 0) / i) + 3) {
    return c();
  }
  if (!n.trail.length && l && a <= 4) {
    return null;
  }
  if (n.trail.length) {
    let h = Math.ceil((u?.dist ?? 99) / i);
    if ([...t.myTrail].some(x => o(x, h + 2))) {
      return c();
    }
  }
  let d = p.map(h => ({
    d: h,
    victim: t.enemyTrail.get(ye(t, e, h))
  })).filter(h => h.victim).sort((h, x) => x.victim.trail.length - h.victim.trail.length);
  if (d[0]) {
    return d[0].d;
  }
  {
    let h = new Map();
    for (let g of t.state.items) {
      let b = Zt[g.type] ?? 1;
      for (let w = 0; w < b; w++) {
        for (let k = 0; k < b; k++) {
          h.set(Ne(t, g.x + k, g.y + w), O$[g.type] ?? 2);
        }
      }
    }
    let x = new Map();
    for (let g of t.state.upcoming ?? []) {
      let b = Zt[g.type] ?? 1;
      for (let w = 0; w < b; w++) {
        for (let k = 0; k < b; k++) {
          let E = Ne(t, g.x + k, g.y + w);
          h.set(E, (O$[g.type] ?? 2) * 0.9);
          x.set(E, g.turn);
        }
      }
    }
    if (h.size) {
      if (x.has(e) && x.get(e) >= t.turn && Vt(t, t.myTrail) > 2) {
        return null;
      }
      let g = Ct(t, e, n.lastDir, b => !!h.has(b) && (!(Pa(t.state.items, ...Ti(t, b)) < 0) || !!x.has(b)), b => !t.myTrail.has(b) && !it(t, b) && !xn(t, b) && (t.grid[b] === n.index || !o(b, 8)), 12);
      if (g && p.includes(g.firstDir)) {
        let b = h.get(g.target);
        let w = Math.ceil(g.dist / i);
        let k = x.has(g.target) ? x.get(g.target) - t.turn + 1 : 0;
        let E = Math.max(0, k - w);
        let j = w < jZ(t, g.target);
        let T = g.path.filter(Te => t.grid[Te] !== n.index);
        let O = t.grid[g.target] === n.index ? {
          dist: 0
        } : bn(t, g.target, null, new Set(g.path));
        let q = n.trail.length + T.length + (O?.dist ?? Infinity);
        let Wt = Math.ceil((g.dist + (O?.dist ?? Infinity)) / i) + E;
        let It = !T.length || Wt + 2 < Vt(t, [...t.myTrail, ...T]);
        if (j && It && q < Math.min(t.rules.maxTrail - 5, 60) && E <= 3 && b / (w + E + 1) >= 0.35) {
          return g.firstDir;
        }
      }
    }
  }
  if (n.trail.length <= 2) {
    let h = Ct(t, e, n.lastDir, g => {
      let b = t.enemyTrail.get(g);
      return !!b && b.trail.length >= 5;
    }, g => !t.myTrail.has(g) && !it(t, g) && !xn(t, g), 12);
    let x = h && t.enemyTrail.get(h.target);
    if (h && x && p.includes(h.firstDir) && Math.ceil(h.dist / i) < j$(t, x)) {
      return h.firstDir;
    }
  }
  if (!n.trail.length) {
    if (!l) {
      return c();
    }
    let h = b => {
      let [w, k] = Ti(t, b);
      let E = 0;
      for (let j = Math.max(0, k - 5); j <= Math.min(t.h - 1, k + 5); j++) {
        for (let T = Math.max(0, w - 5); T <= Math.min(t.w - 1, w + 5); T++) {
          let O = Ne(t, T, j);
          let q = t.grid[O];
          if (q !== n.index && !t.blocked[O] && !o(O, 8)) {
            E += q >= 0 ? 1.5 : 1;
          }
        }
      }
      return E - 8 / Math.max(1, Vt(t, [b]));
    };
    let x = p.filter(b => t.grid[ye(t, e, b)] !== n.index).map(b => ({
      d: b,
      v: h(ye(t, e, b)) + t.rnd() * 0.5
    })).sort((b, w) => w.v - b.v);
    if (x[0] && x[0].v > 0) {
      return x[0].d;
    } else {
      return Ct(t, e, n.lastDir, b => t.grid[b] !== n.index, b => !it(t, b))?.firstDir ?? p[0];
    }
  }
  let v = Vt(t, t.myTrail);
  let m = Math.min(t.rules.maxTrail - 5, n.wing > 0 ? 80 : 60);
  if (!u || Math.ceil(u.dist / i) + 2 >= v || n.trail.length + u.dist >= m) {
    return c();
  }
  let f = null;
  for (let h of p) {
    let x = ye(t, e, h);
    let g;
    if (t.grid[x] === n.index) {
      g = rb(t, []) / n.trail.length;
    } else {
      let b = bn(t, x, h, new Set([x]), true);
      if (!b || b.path.some(k => t.grid[k] !== n.index && o(k, Math.ceil(b.dist / i) + 2))) {
        continue;
      }
      let w = Vt(t, [...t.myTrail, x]);
      if (Math.ceil(b.dist / i) + 2 >= w || n.trail.length + 1 + b.dist > m) {
        continue;
      }
      g = rb(t, [x, ...b.path]) / (n.trail.length + 1 + b.dist);
    }
    g += t.rnd() * 0.01;
    if (!f || g > f.score) {
      f = {
        d: h,
        score: g
      };
    }
  }
  return f?.d ?? c();
};
var A$ = {
  level: {
    id: "insane",
    name: "Siêu khủng khiếp",
    description: "Đọc bản đồ: né dải kiếm laser sắp chém, canh item sắp xuất hiện, tranh item đáng giá, săn đường vẽ dài, vòng khép có lợi nhất"
  },
  pick: CZ
};

// Đoạn này được nhúng sau thuật toán gốc bởi tools/extract-insane-bot.cjs.
// Không chạy riêng file này; dùng bots/sieukhung.js.
const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

/** Chuyển public state qua tên trường nội bộ mà thuật toán gốc sử dụng. */
function chooseAction(state, playerId, config = state.config ?? {}, turn = (state.turn ?? 0) + 1) {
  const internal = {
    ...state,
    upcoming: state.upcomingItems ?? state.upcoming ?? [],
    slashes: state.pendingSlashes ?? state.slashes ?? []
  };
  return kZ({ insane: A$ }, 'insane', internal, playerId, config, turn);
}

// Giao diện giống bot mẫu: trả về hướng, mảng hai hướng khi có cánh, hoặc null.
function decide(state, options = {}) {
  const action = chooseAction(state, options.playerId ?? process.env.PLAYER_ID,
    options.config ?? state.config, options.turn ?? (state.turn ?? 0) + 1);
  return action?.type === 'move' ? action.data.directions ?? action.data.direction : null;
}

async function main() {
  const { API_URL, GAME_ID, PLAYER_ID, PLAYER_TOKEN } = process.env;
  if (!API_URL || !GAME_ID || !PLAYER_ID || !PLAYER_TOKEN) {
    throw new Error('Thiếu API_URL, GAME_ID, PLAYER_ID hoặc PLAYER_TOKEN. Hãy chọn sieukhung.js và bấm Chạy bot trong app.');
  }
  const base = API_URL.replace(/\/+$/, '') + '/game/' + encodeURIComponent(GAME_ID);
  const playerPath = '/player/' + encodeURIComponent(PLAYER_ID) + '/';
  const practice = GAME_ID === 'local';
  let tick = 500;
  let lastTurn = -1;
  let submittedTurn = -1;
  let previousStart;
  let previousStatus;
  let lastError = '';
  let errors = 0;

  async function request(route, body) {
    const response = await fetch(base + route, {
      method: body === undefined ? 'GET' : 'POST',
      headers: {
        'Content-Type': 'application/json',
        'x-player-token': PLAYER_TOKEN
      },
      ...(body === undefined ? {} : { body: JSON.stringify(body) }),
      signal: AbortSignal.timeout(Math.max(100, Math.min(2000, tick)))
    });
    if (!response.ok) {
      throw new Error(`${route}: HTTP ${response.status} ${await response.text()}`);
    }
    return response.json();
  }

  console.log('Bot Siêu khủng khiếp:', PLAYER_ID, '— trận', GAME_ID);
  for (;;) {
    const polledAt = performance.now();
    try {
      const status = await request('/status');
      if (!Number.isInteger(status.currentTurn) || status.currentTurn < 0 ||
          !['waiting', 'playing', 'paused', 'finished'].includes(status.status)) {
        throw new Error('Dữ liệu trạng thái trận không hợp lệ.');
      }
      tick = Math.max(50, Number(status.tickInterval) || 500);
      if (status.status === 'waiting' ||
          (status.startedAt && status.startedAt !== previousStart)) {
        lastTurn = -1;
        submittedTurn = -1;
      }
      previousStart = status.startedAt;
      if (status.status !== previousStatus) {
        if (status.status === 'waiting') console.log('Đang chờ bấm Bắt đầu.');
        if (status.status === 'paused') console.log('Trận đang tạm dừng.');
        if (status.status === 'finished') {
          console.log('Trận đã kết thúc ở lượt', status.currentTurn);
          if (!practice) return;
          console.log('Đang chờ trận luyện tập mới.');
        }
        previousStatus = status.status;
      }
      if (status.status === 'playing' && status.currentTurn !== lastTurn &&
          status.currentTurn + 1 > submittedTurn) {
        const state = await request('/state');
        if (!Number.isInteger(state.turn) || state.turn < status.currentTurn) {
          throw new Error('Trạng thái bàn chơi chưa đồng bộ.');
        }
        if (state.turn !== lastTurn && state.turn + 1 > submittedTurn) {
          const config = { ...state.config, maxTurns: state.config?.maxTurns ?? status.maxTurns };
          const action = chooseAction(state, PLAYER_ID, config, state.turn + 1);
          // Không gửi lại cùng lượt kể cả POST bị timeout: lệnh có thể đã tới server.
          lastTurn = state.turn;
          if (action) {
            const accepted = await request(playerPath + action.type, action.data ?? {});
            submittedTurn = Number.isInteger(accepted.turn) ? accepted.turn : state.turn + 1;
            const move = action.data?.directions ?? action.data?.direction ?? 'đứng yên';
            console.log('Lượt', submittedTurn, 'đi', move);
          }
        }
      }
      errors = 0;
      lastError = '';
      const delay = status.status === 'playing' ? Math.min(200, Math.max(10, tick / 5)) : 250;
      await sleep(Math.max(1, delay - (performance.now() - polledAt)));
    } catch (error) {
      if (error.message !== lastError) console.log('Lỗi:', error.message);
      lastError = error.message;
      errors = Math.min(5, errors + 1);
      await sleep(Math.min(2000, Math.max(25, tick / 5) * 2 ** (errors - 1)));
    }
  }
}

if (require.main === module) {
  main().catch((error) => {
    console.error(error.message);
    process.exitCode = 1;
  });
} else {
  module.exports = { level: A$.level, decide, chooseAction, main };
}