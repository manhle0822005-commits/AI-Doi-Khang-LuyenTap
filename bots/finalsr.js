'use strict';

// Bot cho map lớn, gồm mê cung 50x50, Bad Apple và custom map tới 200x200.
// Tự chứa, chỉ dùng Node.js chuẩn. App cấp API_URL/GAME_ID/PLAYER_ID/PLAYER_TOKEN.
// Kết hợp beam search, vòng nhiều đoạn, BFS đường rút, giữ kế hoạch đã kiểm tra lại.
// Luật đối chiếu app/output/deobfuscated.js: lZ, fZ, h$, bZ, f$.
// QUAN TRỌNG: đá chặn di chuyển nhưng KHÔNG chặn flood-fill khép vùng.
// Chạy kiểm thử: ./runtime/node --test tools/test-botfinal.cjs

const DIRECTIONS = ['up', 'right', 'down', 'left'];
const INF = 1000000;
const DEFAULT_PLAYER = process.env.PLAYER_ID;
const sessions = new Map();
let cachedGeometry;

// Thời gian tính bằng nửa lượt: bước thường ở 1,3,5,...; có cánh ở 1,2,3,4,...
function moveTime(steps, wing) {
  return steps <= 0 ? 0 : steps <= 2 * wing ? steps : 2 * (steps - wing) - 1;
}

function geometry(width, height) {
  if (cachedGeometry?.width === width && cachedGeometry.height === height) return cachedGeometry;
  const size = width * height;
  const neighbors = new Int32Array(size * 4).fill(-1);
  const x = new Int16Array(size), y = new Int16Array(size);
  for (let p = 0; p < size; p++) {
    x[p] = p % width;
    y[p] = Math.floor(p / width);
    if (y[p]) neighbors[p * 4] = p - width;
    if (x[p] + 1 < width) neighbors[p * 4 + 1] = p + 1;
    if (y[p] + 1 < height) neighbors[p * 4 + 2] = p + width;
    if (x[p]) neighbors[p * 4 + 3] = p - 1;
  }
  cachedGeometry = { width, height, size, neighbors, x, y };
  return cachedGeometry;
}

function makeBoard(state, me) {
  const g = geometry(state.width, state.height);
  const { width, height, size, neighbors } = g;
  const cells = state.owner.join('');
  const mine = String(me.index);
  const blocked = new Uint8Array(size), home = new Uint8Array(size);
  const trail = new Uint8Array(size), occupied = new Uint8Array(size);
  const enemyTrail = new Uint8Array(size);
  const weights = new Float32Array(size);
  const homeCells = [];
  const enemies = state.players.filter((p) => p.index !== me.index);
  const leader = enemies.reduce((a, b) => (a?.score ?? -1) > (b.score ?? b.area ?? 0) ? a : b, null);
  for (const o of state.obstacles ?? []) {
    for (let dy = 0; dy < (o.h ?? 1); dy++) {
      for (let dx = 0; dx < (o.w ?? 1); dx++) {
        const x = o.x + dx, y = o.y + dy;
        if (x >= 0 && y >= 0 && x < width && y < height) blocked[y * width + x] = 1;
      }
    }
  }
  for (let p = 0; p < size; p++) {
    if (cells[p] === mine) { home[p] = 1; homeCells.push(p); }
    else if (!blocked[p]) weights[p] = cells[p] === '.' ? 1 : cells[p] === String(leader?.index) ? 1.85 : 1.5;
  }
  for (const [x, y] of me.trail ?? []) trail[y * width + x] = 1;
  for (const enemy of enemies) {
    occupied[enemy.y * width + enemy.x] = 1;
    for (const [x, y] of enemy.trail ?? []) enemyTrail[y * width + x] |= 1 << enemy.index;
  }
  const slashes = Array.from({ length: height }, () => []);
  for (const event of state.pendingSlashes ?? state.slashes ?? []) {
    if (event.by === me.playerId) continue;
    const at = (event.turn - state.turn) * 2;
    if (at <= 0) continue;
    for (let y = Math.max(0, event.rows[0]); y <= Math.min(height - 1, event.rows[1]); y++) slashes[y].push(at);
  }
  for (const events of slashes) events.sort((a, b) => a - b);
  const homeDistance = new Int32Array(size).fill(INF);
  const queue = new Int32Array(size);
  let tail = 0;
  for (const p of homeCells) {
    if (trail[p] || blocked[p]) continue;
    homeDistance[p] = 0;
    queue[tail++] = p;
  }
  for (let head = 0; head < tail; head++) {
    const p = queue[head];
    for (let d = 0; d < 4; d++) {
      const q = neighbors[p * 4 + d];
      if (q < 0 || blocked[q] || trail[q] || homeDistance[q] !== INF) continue;
      homeDistance[q] = homeDistance[p] + 1;
      queue[tail++] = q;
    }
  }
  // Đầu tàu nằm trên trail nên bị loại khỏi BFS ngược, nhưng vẫn cần cận dưới đường về.
  const origin = me.y * width + me.x;
  if (homeDistance[origin] === INF) {
    let lower = INF;
    for (let d = 0; d < 4; d++) {
      const p = neighbors[origin * 4 + d];
      if (p >= 0 && !blocked[p] && !trail[p]) lower = Math.min(lower, homeDistance[p] + 1);
    }
    homeDistance[origin] = lower;
  }
  return { ...g, state, me, enemies, cells, blocked, home, trail, occupied, enemyTrail,
    weights, homeCells, slashes, homeDistance, origin: me.y * width + me.x,
    work: { seen: new Uint32Array(size), parent: new Int32Array(size),
      direction: new Uint8Array(size), queue, mask: new Uint32Array(size), epoch: 0, mark: 0 } };
}

// BFS hướng của đối thủ, không đi ngược đầu. Bỏ qua trail để có cận dưới bảo thủ.
// Không dùng Manhattan: hành lang mê cung có thể dài gấp nhiều lần đường chim bay.
function enemyThreat(board, maxSteps) {
  const { size, neighbors, blocked } = board;
  const time = new Int32Array(size).fill(INF);
  const first = new Uint8Array(size), second = new Uint8Array(size);
  const returns = new Float64Array(10).fill(INF);
  const distance = new Int32Array(size * 4);
  const queue = new Int32Array(size * 4);
  for (const enemy of board.enemies) {
    distance.fill(-1);
    const start = enemy.y * board.width + enemy.x;
    const delay = Math.max(enemy.stun || 0, enemy.freeze || 0);
    const wing = Math.max(0, (enemy.wing || 0) - delay);
    const last = DIRECTIONS.indexOf(enemy.lastDir);
    let tail = 0;
    for (let d = 0; d < 4; d++) {
      if (last >= 0 && d !== last) continue;
      const key = start * 4 + d;
      distance[key] = 0;
      queue[tail++] = key;
    }
    const mine = String(enemy.index);
    if (!delay) { first[start] = 1; second[start] = 1; }
    for (let head = 0; head < tail; head++) {
      const key = queue[head], p = key >> 2, dir = key & 3;
      const steps = distance[key];
      const eta = 2 * delay + (steps ? moveTime(steps, wing) : 1);
      if (eta < time[p]) time[p] = eta;
      if (board.cells[p] === mine && eta < returns[enemy.index]) returns[enemy.index] = eta;
      // Có thể đứng yên sau bước đầu, kể cả đối thủ có cánh.
      if (!delay && steps === 1) { first[p] = 1; second[p] = 1; }
      if (!delay && enemy.wing > 0 && steps === 2) second[p] = 1;
      if (steps >= maxSteps) continue;
      for (let d = 0; d < 4; d++) {
        if (d === (dir ^ 2)) continue;
        const q = neighbors[p * 4 + d];
        if (q < 0 || blocked[q]) continue;
        const next = q * 4 + d;
        if (distance[next] >= 0) continue;
        distance[next] = steps + 1;
        queue[tail++] = next;
      }
    }
  }
  // occupied vẫn dùng riêng: không giả định rằng tàu đứng trên đích sẽ nhường đường.
  return { time, first, second, returns };
}

function itemValue(type, board, remaining, tick) {
  const rules = board.state.rules ?? {};
  const areas = board.enemies.map((e) => e.area ?? 0);
  const biggest = Math.max(0, ...areas);
  switch (type) {
    case 'saber': {
      const delay = rules.saberDelayTurns ?? 4;
      if (remaining <= (delay > 0 ? Math.max(delay, Math.ceil(2500 / tick)) : 0)) return 0;
      // Dải kiếm ngẫu nhiên: giảm điểm theo phần lãnh thổ đã có của mình.
      return board.width * Math.min(board.height, rules.saberRows ?? 2) *
        Math.max(0.15, 1 - board.homeCells.length / board.size) * 0.85;
    }
    case 'megabomb': {
      const side = rules.megaBombSize ?? rules.bombSize?.[1] ?? 5;
      return areas.reduce((sum, area) => sum + Math.min(area, side * side * 0.6), 0) * 0.65;
    }
    case 'bomb': {
      const range = rules.bombSize ?? [3, 5];
      return Math.min(biggest, ((range[0] + range[1]) / 2) ** 2 * 0.65) * 0.8;
    }
    case 'wing': {
      const range = rules.wingTurns ?? [5, 10];
      return Math.min(remaining - 1, (range[0] + range[1]) / 2) * (board.me.wing > 4 ? 0.9 : 3.3);
    }
    case 'hourglass': {
      const frozen = rules.freezeTurns ?? [10, 20];
      return Math.min(remaining - 1, (frozen[0] + frozen[1]) / 2) * 1.6 *
        Math.min(board.enemies.length, rules.freezeTargets ?? 2) / Math.max(1, board.enemies.length);
    }
    default: return 0;
  }
}

function makeItems(board, remaining, tick) {
  const at = new Int16Array(board.size).fill(-1), items = [];
  const state = board.state;
  for (const item of [...(state.items ?? []), ...(state.upcomingItems ?? state.upcoming ?? [])]) {
    const value = itemValue(item.type, board, remaining, tick);
    if (value <= 0 || items.length >= 1000) continue;
    const span = item.type === 'saber' || item.type === 'megabomb' ? 2 : 1;
    const entry = { ...item, value, ready: Math.max(0, (item.turn ?? state.turn) - state.turn), cells: [] };
    for (let dy = 0; dy < span; dy++) {
      for (let dx = 0; dx < span; dx++) {
        const x = item.x + dx, y = item.y + dy;
        if (x < 0 || y < 0 || x >= board.width || y >= board.height) continue;
        const p = y * board.width + x;
        if (board.blocked[p]) continue;
        at[p] = items.length;
        entry.cells.push(p);
      }
    }
    items.push(entry);
  }
  return { at, items };
}

function rootNode(board, context) {
  const { me, origin } = board;
  let deadline = INF, slash = INF, area = 0;
  const original = me.trail ?? [];
  const anchor = original.length ? original[0][1] * board.width + original[0][0] : origin;
  let prev = anchor;
  for (const [x, y] of original) {
    const p = y * board.width + x;
    deadline = Math.min(deadline, context.threat.time[p]);
    slash = Math.min(slash, board.slashes[y][0] ?? INF);
    area += (board.x[prev] - board.x[anchor]) * (y - board.y[anchor]) -
      (board.y[prev] - board.y[anchor]) * (x - board.x[anchor]);
    prev = p;
  }
  return { p: origin, dir: DIRECTIONS.indexOf(me.lastDir), parent: null,
    steps: 0, time: 0, outside: !board.home[origin] || original.length > 0,
    length: original.length, deadline, slash, area, anchor, reward: 0, cuts: 0, item: -1, collision: 0 };
}

function contains(node, p) {
  for (; node?.outside; node = node.parent) if (node.p === p) return true;
  return false;
}

function nextCell(board, node, dir) {
  if (node.dir >= 0 && dir === (node.dir ^ 2)) return -1;
  const p = board.neighbors[node.p * 4 + dir];
  return p < 0 || board.blocked[p] || board.trail[p] || contains(node, p) || board.occupied[p] ? -1 : p;
}

function advance(board, node, p, dir, context) {
  const steps = node.steps + 1, time = moveTime(steps, context.wing);
  const outside = !board.home[p];
  const tight = time === 1 ? context.threat.first[p] : time === 2 ? context.threat.second[p] : 0;
  const anchor = node.outside ? node.anchor : node.p;
  const area = node.outside ? node.area +
    (board.x[node.p] - board.x[anchor]) * (board.y[p] - board.y[anchor]) -
    (board.y[node.p] - board.y[anchor]) * (board.x[p] - board.x[anchor]) : 0;
  let reward = node.reward, cuts = node.cuts, item = -1;
  const turn = Math.ceil(time / 2), itemId = context.items.at[p];
  if (itemId >= 0) {
    const entry = context.items.items[itemId];
    // Item sinh SAU cả hai bước. Đi qua ở đúng lượt sinh chưa nhặt được.
    // Đứng tại đó cuối lượt sinh thì được nhặt tự động.
    if (turn > entry.ready || turn === entry.ready && (time % 2 === 0 || turn > context.wing)) {
      let seen = false;
      for (let prior = node; prior; prior = prior.parent) if (prior.item === itemId) { seen = true; break; }
      if (!seen) {
        item = itemId;
        reward += entry.value / (1 + steps * 0.035) * (time < context.threat.time[p] ? 1 : 0.35);
      }
    }
  }
  const victims = board.enemyTrail[p] & ~cuts;
  if (victims && turn <= 8) {
    for (const enemy of board.enemies) {
      const bit = 1 << enemy.index;
      if (!(victims & bit)) continue;
      const margin = context.threat.returns[enemy.index] - time;
      if (margin < 0) continue;
      reward += (context.breakBonus * 1.7 + Math.min(30, enemy.trail?.length ?? 0)) *
        (turn === 1 ? 1 : Math.min(1, (margin + 1) / 6) / (1 + turn * 0.6));
      cuts |= bit;
    }
  }
  const slashAt = board.slashes[board.y[p]].find((at) => at >= time) ?? INF;
  return { p, dir, steps, time, outside, anchor, area, reward, cuts, item, parent: node,
    length: node.length + Number(outside), collision: node.collision + Number(Boolean(tight)),
    deadline: outside ? Math.min(node.deadline, context.threat.time[p]) : node.deadline,
    slash: outside ? Math.min(node.slash, slashAt) : node.slash };
}

function risk(node, closeTime) {
  const margin = node.deadline - closeTime;
  return (margin >= 7 ? 0 : margin > 0 ? (7 - margin) * 0.06 : 0.65 - margin * 0.16) +
    node.collision * 1.1 + (node.slash < closeTime ? 4 : 0);
}

function estimate(node, gain, context) {
  const danger = risk(node, node.time);
  const duration = Math.ceil(node.time / 2);
  // Chỉ tính lời của lần khép sắp tới, không thưởng trail chưa kịp về khi hết trận.
  if (duration > context.remaining) return -INF;
  const safety = 1 / (1 + danger * context.riskWeight);
  return (gain * safety + node.reward / (1 + danger * 1.2)) / (3 + duration) ** 0.9 - danger * 1.8;
}

function directionsOf(node) {
  const route = [];
  for (; node?.parent; node = node.parent) route.push(node.dir);
  return route.reverse();
}

// Đánh dấu chỉ đoạn trail còn mở, không cấm việc quay lại một ô trong vùng nhà.
function markRoute(board, node) {
  const work = board.work;
  const stamp = ++work.mark;
  for (let cur = node; cur?.outside; cur = cur.parent) work.mask[cur.p] = stamp;
  return stamp;
}

// BFS riêng không bị beam loại. Loại trail giả lập và kiểm tra heading bước đầu.
function returnRoute(board, node, context, maxExtra = context.depth - node.steps) {
  if (!node.outside) return node;
  if (maxExtra <= 0 || board.homeDistance[node.p] > maxExtra) return null;
  const { seen, parent, direction, queue, mask } = board.work;
  const mark = markRoute(board, node), epoch = ++board.work.epoch;
  let head = 0, tail = 0, target = -1, visits = 0;
  seen[node.p] = epoch;
  parent[node.p] = -1;
  queue[tail++] = node.p;
  // Dùng từng lớp để không phải cấp thêm mảng khoảng cách cho mỗi ứng viên.
  let layerEnd = tail, distance = 0;
  search: while (head < tail && distance < maxExtra) {
    distance++;
    const nextTime = moveTime(node.steps + distance, context.wing);
    for (; head < layerEnd; head++) {
      const p = queue[head];
      const last = p === node.p ? node.dir : direction[p];
      for (let d = 0; d < 4; d++) {
        if (last >= 0 && d === (last ^ 2)) continue;
        const q = board.neighbors[p * 4 + d];
        if (q < 0 || board.blocked[q] || board.trail[q] || board.occupied[q] ||
            mask[q] === mark || seen[q] === epoch) continue;
        if (nextTime === 1 && context.threat.first[q] || nextTime === 2 && context.threat.second[q]) continue;
        if (node.length + distance - Number(board.home[q]) > context.maxTrail) continue;
        if (board.homeDistance[q] > maxExtra - distance) continue;
        seen[q] = epoch;
        parent[q] = p;
        direction[q] = d;
        if (board.home[q]) { target = q; break search; }
        queue[tail++] = q;
      }
      // Giới hạn công việc cho prefix xấu, nhưng đường cứu đầu tiên có thể tìm toàn map.
      if (++visits >= context.returnLimit) break search;
    }
    layerEnd = tail;
  }
  if (target < 0) return null;
  const route = [];
  for (let p = target; p !== node.p; p = parent[p]) route.push(direction[p]);
  route.reverse();
  let last = node;
  for (const d of route) {
    const p = nextCell(board, last, d);
    if (p < 0) return null;
    last = advance(board, last, p, d, context);
  }
  return last;
}

function follow(board, root, dirs, context, close = false) {
  let node = root;
  for (const dir of dirs) {
    if (node.steps >= context.depth) return null;
    const p = nextCell(board, node, dir);
    if (p < 0) return null;
    const child = advance(board, node, p, dir, context);
    if (child.length > context.maxTrail || child.time > 2 * context.remaining) return null;
    if (node.outside && !child.outside) return child;
    node = child;
  }
  return close && node.outside ? returnRoute(board, node, context) : node;
}

// Chính xác như engine: flood từ biên thật, qua đá, nhưng không qua nhà/trail.
// Chỉ chạy cho shortlist. Bộ đệm và dấu epoch tránh cấp mảng trong từng vòng loang.
function captureCounter(board) {
  const { width, height, size, home, trail, weights, neighbors } = board;
  const boundary = new Uint32Array(size), seen = new Uint32Array(size), queue = new Int32Array(size);
  let epoch = 0;
  let total = 0;
  for (const value of weights) total += value;
  return (node) => {
    const stamp = ++epoch;
    for (let cur = node.parent; cur?.outside; cur = cur.parent) boundary[cur.p] = stamp;
    let tail = 0, gain = total;
    const push = (p) => {
      if (home[p] || trail[p] || boundary[p] === stamp || seen[p] === stamp) return;
      seen[p] = stamp;
      queue[tail++] = p;
    };
    for (let x = 0; x < width; x++) { push(x); push((height - 1) * width + x); }
    for (let y = 1; y + 1 < height; y++) { push(y * width); push(y * width + width - 1); }
    for (let head = 0; head < tail; head++) {
      const p = queue[head];
      gain -= weights[p];
      for (let d = 0; d < 4; d++) {
        const q = neighbors[p * 4 + d];
        if (q >= 0) push(q);
      }
    }
    return Math.max(0, gain);
  };
}

// Tìm cả heading trong nhà. Vùng nhà lớn không bị giới hạn điều hướng ở 28 ô.
function homeStarts(board, root, context) {
  // Khoảng cách tới biên nhà giúp tiến ra ngoài ngay cả khi BFS hết ngân sách
  // trước khi tới biên của một lãnh thổ rất lớn.
  const frontierDistance = new Int32Array(board.size).fill(INF);
  const workQueue = board.work.queue;
  let tail = 0;
  for (const p of board.homeCells) {
    if (board.blocked[p] || board.occupied[p] || board.trail[p]) continue;
    for (let d = 0; d < 4; d++) {
      const q = board.neighbors[p * 4 + d];
      if (q >= 0 && !board.home[q] && !board.blocked[q] && !board.occupied[q] && !board.trail[q]) {
        frontierDistance[p] = 0;
        workQueue[tail++] = p;
        break;
      }
    }
  }
  for (let head = 0; head < tail; head++) {
    const p = workQueue[head];
    for (let d = 0; d < 4; d++) {
      const q = board.neighbors[p * 4 + d];
      if (q < 0 || !board.home[q] || board.blocked[q] || board.occupied[q] || board.trail[q] || frontierDistance[q] !== INF) continue;
      frontierDistance[q] = frontierDistance[p] + 1;
      workQueue[tail++] = q;
    }
  }
  let reposition = null;
  const seen = new Uint8Array(board.size * 4);
  const queue = [root], fronts = [];
  if (root.dir >= 0) seen[root.p * 4 + root.dir] = 1;
  for (let head = 0; head < queue.length; head++) {
    const node = queue[head];
    if (node.steps >= context.remaining + Math.min(context.remaining, context.wing) - 1) continue;
    let frontier = false;
    for (let d = 0; d < 4; d++) {
      if (node.dir >= 0 && d === (node.dir ^ 2)) continue;
      const p = board.neighbors[node.p * 4 + d];
      if (p < 0 || board.blocked[p] || board.occupied[p] || board.trail[p]) continue;
      if (!board.home[p]) { frontier = true; continue; }
      const key = p * 4 + d;
      if (seen[key]) continue;
      const child = advance(board, node, p, d, context);
      if (child.collision) continue;
      if (child.steps <= (context.wing ? 2 : 1) && frontierDistance[p] < frontierDistance[root.p] &&
          (!reposition || frontierDistance[p] < frontierDistance[reposition.p])) reposition = child;
      seen[key] = 1;
      queue.push(child);
    }
    if (frontier) fronts.push(node);
    if ((head & 255) === 255 && performance.now() >= context.searchEnd) break;
  }
  // Mật độ đất chưa chiếm trong cửa sổ nhỏ, tính O(1) bằng summed-area table.
  const stride = board.width + 1;
  const sum = new Float32Array(stride * (board.height + 1));
  for (let y = 0; y < board.height; y++) {
    let row = 0;
    for (let x = 0; x < board.width; x++) {
      row += board.weights[y * board.width + x];
      sum[(y + 1) * stride + x + 1] = sum[y * stride + x + 1] + row;
    }
  }
  for (const node of fronts) {
    const x = board.x[node.p], y = board.y[node.p], radius = 6;
    const l = Math.max(0, x - radius), r = Math.min(board.width, x + radius + 1);
    const t = Math.max(0, y - radius), b = Math.min(board.height, y + radius + 1);
    const potential = sum[b * stride + r] - sum[t * stride + r] - sum[b * stride + l] + sum[t * stride + l];
    node.frontRank = potential / (6 + Math.ceil(node.time / 2)) +
      Math.min(35, context.threat.time[node.p]) * 0.08 + node.reward * 0.1;
  }
  fronts.sort((a, b) => b.frontRank - a.frontRank || a.steps - b.steps);
  const selected = [];
  const nearest = [...fronts].sort((a, b) => a.steps - b.steps);
  const add = (node, spacing) => {
    if (selected.some((old) => old.p === node.p ||
      Math.abs(board.x[old.p] - board.x[node.p]) + Math.abs(board.y[old.p] - board.y[node.p]) < spacing)) return;
    selected.push(node);
  };
  for (const node of nearest) { add(node, 2); if (selected.length >= 3) break; }
  for (const node of fronts) { add(node, 4); if (selected.length >= context.startCount) break; }
  return { starts: selected, queue, reposition };
}

// Một BFS từ đầu tàu tìm vật phẩm và đường vẽ địch.
// Mỗi đường được mô phỏng và tìm lối về riêng, không tự cắt.
function targetRoutes(board, root, context, consider) {
  const { seen, parent, direction, queue } = board.work;
  const epoch = ++board.work.epoch;
  seen[root.p] = epoch;
  parent[root.p] = -1;
  let tail = 1, head = 0, depth = 0, layerEnd = 1;
  queue[0] = root.p;
  const goals = [], foundItems = new Set(), foundVictims = new Set();
  const maxDepth = Math.min(context.depth - 2, 36 + context.wing);
  while (head < tail && depth < maxDepth) {
    depth++;
    for (; head < layerEnd; head++) {
      const p = queue[head], last = p === root.p ? root.dir : direction[p];
      for (let d = 0; d < 4; d++) {
        if (last >= 0 && d === (last ^ 2)) continue;
        const q = board.neighbors[p * 4 + d];
        if (q < 0 || seen[q] === epoch || board.blocked[q] || board.trail[q] || board.occupied[q]) continue;
        const time = moveTime(depth, context.wing);
        if (time === 1 && context.threat.first[q] || time === 2 && context.threat.second[q]) continue;
        seen[q] = epoch;
        parent[q] = p;
        direction[q] = d;
        queue[tail++] = q;
        const id = context.items.at[q], victims = board.enemyTrail[q];
        let value = 0;
        if (id >= 0 && !foundItems.has(id)) {
          const entry = context.items.items[id];
          const ready = entry.ready * 2;
          if (time >= ready - 2 && time < context.threat.time[q]) {
            value += entry.value;
            foundItems.add(id);
          }
        }
        if (victims && !foundVictims.has(victims) && depth <= 12) {
          for (const enemy of board.enemies) {
            if (victims & (1 << enemy.index) && time <= context.threat.returns[enemy.index]) value += context.breakBonus * 2;
          }
          foundVictims.add(victims);
        }
        if (value > 0) goals.push({ p: q, rank: value / (4 + Math.ceil(time / 2)) });
      }
    }
    layerEnd = tail;
    if (performance.now() >= context.searchEnd) break;
  }
  // Trích đường TRƯỚC consider vì BFS đường về dùng lại các bộ đệm này.
  goals.sort((a, b) => b.rank - a.rank);
  const paths = goals.slice(0, 8).map((goal) => {
    const path = [];
    for (let p = goal.p; p !== root.p; p = parent[p]) path.push(direction[p]);
    return path.reverse();
  });
  for (const path of paths) {
    if (performance.now() >= context.searchEnd) break;
    const node = follow(board, root, path, context, true);
    if (node && (!node.outside || !node.length)) consider(node);
  }
}

// Các vòng lớn/đường gấp khúc giúp beam không chỉ chọn vòng nhỏ trên biển rộng.
// Sau mỗi prefix, BFS tìm đường về riêng nên vẫn dùng được ở mê cung.
function macroLoops(board, starts, context, consider) {
  const lengths = [1, 2, 3, 5, 8, 12, 17, 23, 30];
  const candidates = [];
  let generated = 0;
  const generateEnd = performance.now() + Math.max(0, context.searchEnd - performance.now()) * 0.45;
  generation: for (const start of starts) {
    for (let dir = 0; dir < 4; dir++) {
      let forward = start;
      for (let a = 1; a <= 30 && start.steps + a + 2 < context.depth; a++) {
        const p = nextCell(board, forward, dir);
        if (p < 0 || !forward.outside && board.home[p]) break;
        forward = advance(board, forward, p, dir, context);
        if (!forward.outside || forward.length >= context.maxTrail) break;
        if (!lengths.includes(a)) continue;
        for (const side of [(dir + 1) & 3, (dir + 3) & 3]) {
          let node = forward;
          for (let b = 1; b <= 30 && node.steps + 1 < context.depth; b++) {
            const q = nextCell(board, node, side);
            if (q < 0) break;
            node = advance(board, node, q, side, context);
            if (node.length > context.maxTrail) break;
            if (!node.outside) { consider(node); break; }
            if (!lengths.includes(b)) continue;
            const back = board.homeDistance[q];
            if (node.steps + back > context.depth || node.length + back - 1 > context.maxTrail) continue;
            const eta = moveTime(node.steps + back, context.wing);
            const danger = risk(node, eta);
            if (danger > 1.4) continue;
            candidates.push({ node, rank: (node.length + Math.abs(node.area) * 0.55 + a * b * 0.5) /
              (4 + Math.ceil(eta / 2)) / (1 + danger * 3) });
          }
        }
        if ((++generated & 7) === 0 && performance.now() >= generateEnd) break generation;
      }
    }
  }
  candidates.sort((a, b) => b.rank - a.rank);
  const endpoints = new Uint8Array(board.size * 4);
  let checked = 0;
  for (const { node } of candidates) {
    if (performance.now() >= context.searchEnd || checked >= context.macroCount) break;
    const key = node.p * 4 + node.dir;
    if (endpoints[key] >= 2) continue;
    endpoints[key]++;
    checked++;
    const closed = returnRoute(board, node, context);
    if (closed) consider(closed);
  }
}

function beamSearch(board, root, starts, context, consider) {
  const fronts = Array.from({ length: context.depth + 1 }, () => []);
  for (const start of starts) if (start.steps < context.depth) fronts[start.steps].push(start);
  const expanded = new Uint8Array(board.size * 8);
  let beam = root.outside ? [root] : [];
  for (let step = 0; step < context.depth; step++) {
    if (step >= 2 && performance.now() >= context.searchEnd) break;
    const next = [];
    for (const node of beam.concat(fronts[step])) {
      for (let dir = 0; dir < 4; dir++) {
        const p = nextCell(board, node, dir);
        if (p < 0 || !node.outside && board.home[p]) continue;
        const child = advance(board, node, p, dir, context);
        if (child.length > context.maxTrail || child.collision) continue;
        if (!child.outside) { consider(child); continue; }
        const distance = board.homeDistance[p];
        if (child.steps + distance > context.depth || child.length + distance - 1 > context.maxTrail) continue;
        const eta = moveTime(child.steps + distance, context.wing), danger = risk(child, eta);
        if (danger > 1.5) continue;
        child.priority = (child.length + Math.abs(child.area) * 0.5 + child.reward * 1.3) /
          (1 + danger * 3) - danger * 12 + Math.min(12, distance) * 0.25;
        next.push(child);
      }
    }
    next.sort((a, b) => b.priority - a.priority);
    expanded.fill(0);
    beam = [];
    // Giữ hai đường cho mỗi ô/hướng/chiều vòng để không mất các đường vòng khác nhau.
    for (const node of next) {
      const key = node.p * 8 + node.dir * 2 + Number(node.area < 0);
      if (expanded[key] >= 2) continue;
      expanded[key]++;
      beam.push(node);
      if (beam.length >= context.beamWidth) break;
    }
    if (!beam.length && !fronts.slice(step + 1).some((list) => list.length)) break;
  }
}

function emergency(board, root, context) {
  let best = null, bestScore = -INF;
  for (let dir = 0; dir < 4; dir++) {
    const p = nextCell(board, root, dir);
    if (p < 0) continue;
    const node = advance(board, root, p, dir, context);
    const score = node.reward - node.collision * 100 - Math.min(INF / 10, board.homeDistance[p]) * 2 +
      Math.min(50, context.threat.time[p]) * 0.12;
    if (score > bestScore) { best = node; bestScore = score; }
  }
  return best;
}

function decide(state, options = {}) {
  if (typeof options === 'number') options = { tickInterval: options };
  const playerId = options.playerId ?? DEFAULT_PLAYER;
  const me = state.players.find((p) => p.playerId === playerId);
  if (!me || me.stun > 0 || me.freeze > 0) { sessions.delete(playerId); return null; }
  const remaining = (state.config?.maxTurns ?? options.maxTurns ?? 300) - state.turn;
  if (remaining <= 0) return null;
  const tick = Math.max(50, options.tickInterval ?? state.config?.tickInterval ?? 500);
  const started = performance.now();
  // Chừa thời gian gửi HTTP và tính chính xác diện tích cho các phương án cuối.
  const budget = Math.max(6, Math.min(95, tick * 0.22));
  const board = makeBoard(state, me);
  const wing = me.wing || 0;
  const maxTrail = state.rules?.maxTrail ?? 120;
  // Chân trời dài cho map rộng. Rút ngắn đường vẽ theo nguy cơ thực tế,
  // không cố định 32/43 bước khiến bot đứng yên khi ở xa biên lãnh thổ.
  const depth = Math.min(150, remaining + Math.min(remaining, wing),
    Math.max(72, Math.min(maxTrail + 24, 130)));
  const context = { wing, remaining, maxTrail, depth,
    searchEnd: started + budget * 0.78, deadline: started + budget,
    threat: enemyThreat(board, Math.min(170, depth + 12)),
    items: makeItems(board, remaining, tick), breakBonus: state.rules?.breakBonus ?? 10,
    beamWidth: tick < 160 ? 30 : board.size >= 10000 ? 44 : 60,
    startCount: tick < 160 ? 7 : 12, macroCount: tick < 160 ? 8 : 28,
    returnLimit: board.size, riskWeight: 3.7 };
  const leaderScore = Math.max(0, ...board.enemies.map((p) => p.score ?? p.area ?? 0));
  if ((me.score ?? me.area ?? 0) < leaderScore - board.size * 0.04) context.riskWeight = 2.9;
  if (remaining < 45 && (me.score ?? 0) > leaderScore) context.riskWeight = 5;
  const root = rootNode(board, context);
  const candidates = [];
  const consider = (node) => {
    if (!node.steps || node.outside || node.length > maxTrail || Math.ceil(node.time / 2) > remaining) return;
    const approx = node.length ? Math.max(node.length, Math.abs(node.area) * 0.48 + node.length * 0.65) : 0;
    node.rating = estimate(node, approx, context);
    candidates.push(node);
  };
  let rescue = null;
  if (root.outside) {
    // Toujours calculer la sortie de secours avant la recherche de rendement.
    rescue = returnRoute(board, root, context);
    if (rescue) consider(rescue);
  }
  const memory = sessions.get(playerId);
  let continuation = null;
  if (memory?.turn === state.turn && memory.p === root.p && memory.dir === root.dir &&
      memory.trailLength === (me.trail?.length ?? 0) && memory.width === board.width && memory.height === board.height) {
    continuation = follow(board, root, memory.dirs, context, true);
    if (continuation && !continuation.outside) consider(continuation);
  }
  sessions.delete(playerId);
  const urgent = root.outside && rescue && (Math.min(root.deadline, root.slash) <= rescue.time + 4 ||
    remaining <= Math.ceil(rescue.time / 2) + 2 || root.length + 3 >= maxTrail);
  let routes = null;
  if (!urgent) {
    if (!root.outside) routes = homeStarts(board, root, context);
    if (routes) for (const node of routes.queue) if (node.reward > 0) consider(node);
    if (performance.now() < context.searchEnd) targetRoutes(board, root, context, consider);
    // Giới hạn thời gian tìm vòng nhiều đoạn để còn ngân sách cho beam search.
    const fullEnd = context.searchEnd;
    context.searchEnd = Math.min(fullEnd, performance.now() + budget * 0.24);
    macroLoops(board, root.outside ? [root] : routes?.starts ?? [], context, consider);
    context.searchEnd = fullEnd;
    beamSearch(board, root, routes?.starts ?? [], context, consider);
  }
  candidates.sort((a, b) => b.rating - a.rating);
  const capture = captureCounter(board);
  const scored = new Set();
  let best = null, bestScore = -INF;
  const scoreNode = (node, bonus = 1) => {
    if (!node || scored.has(node)) return;
    scored.add(node);
    const gain = node.length ? capture(node) : 0;
    const value = estimate(node, gain, context) * bonus;
    if (value > bestScore) { bestScore = value; best = node; }
  };
  scoreNode(rescue);
  scoreNode(continuation, 1.045);
  const sampleLimit = Math.min(22, Math.max(4, Math.floor(160000 / board.size)));
  let checked = 0;
  for (const node of candidates) {
    if (scored.has(node)) continue;
    scoreNode(node);
    if (++checked >= sampleLimit || checked >= 2 && performance.now() >= context.deadline) break;
  }
  if (urgent && rescue) {
    // Khi nguy cấp, không bỏ đường về chỉ vì điểm vật phẩm lớn.
    best = rescue;
  }
  if (!root.outside && bestScore <= 0) best = null;
  if (!best && root.outside) best = emergency(board, root, context);
  if (!best && routes && remaining > 4) {
    // Di chuyển trong nhà nếu chưa tìm thấy chu trình ở vị trí hiện tại.
    best = routes.starts.find((node) => node.steps > 0 && node.collision === 0) ?? routes.reposition;
  }
  // Attendre un item annoncé sous la tête: il apparaît après le mouvement.
  const incoming = context.items.at[root.p];
  if (!root.outside && incoming >= 0) {
    const item = context.items.items[incoming];
    if (item.ready > 0 && item.ready <= 2 && context.threat.time[root.p] > item.ready * 2 &&
      item.value / (3 + item.ready) ** 0.9 > bestScore) return null;
  }
  if (!best && root.outside) {
    // Kẹt kín bởi chính đường vẽ: tự thu hồi thay vì đứng yên mãi.
    // Máy chủ gây choáng khi tự cắt, nên chỉ dùng khi không còn bước sạch nào.
    for (let dir = 0; dir < 4; dir++) {
      if (root.dir >= 0 && dir === (root.dir ^ 2)) continue;
      const p = board.neighbors[root.p * 4 + dir];
      if (p >= 0 && board.trail[p] && !board.blocked[p] && !board.occupied[p] && !context.threat.first[p]) {
        return DIRECTIONS[dir];
      }
    }
  }
  if (!best) return null;
  const route = directionsOf(best);
  const used = wing && route.length >= 2 ? 2 : 1;
  let step = root;
  for (let i = 0; i < used; i++) step = advance(board, step, board.neighbors[step.p * 4 + route[i]], route[i], context);
  if (route.length > used) {
    // Đường được cắt tại lần khép vùng đầu tiên, kể cả còn cánh.
    const trailLength = step.outside ? step.length : 0;
    sessions.set(playerId, { turn: state.turn + 1, p: step.p, dir: step.dir, trailLength,
      dirs: route.slice(used), width: board.width, height: board.height });
  }
  return used === 2 ? [DIRECTIONS[route[0]], DIRECTIONS[route[1]]] : DIRECTIONS[route[0]];
}

const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

async function main() {
  const { API_URL, GAME_ID, PLAYER_ID, PLAYER_TOKEN } = process.env;
  if (!API_URL || !GAME_ID || !PLAYER_ID || !PLAYER_TOKEN) {
    throw new Error('Thiếu biến môi trường. Chọn botfinal.js trong app rồi bấm Chạy bot.');
  }
  const base = API_URL.replace(/\/+$/, '') + '/game/' + encodeURIComponent(GAME_ID);
  const player = '/player/' + encodeURIComponent(PLAYER_ID) + '/';
  const local = GAME_ID === 'local';
  let tick = 500, lastTurn = -1, submittedTurn = -1, previousStart, previousStatus, errors = 0, lastError = '';
  async function request(route, body) {
    const response = await fetch(base + route, {
      method: body === undefined ? 'GET' : 'POST',
      headers: { 'Content-Type': 'application/json', 'x-player-token': PLAYER_TOKEN },
      ...(body === undefined ? {} : { body: JSON.stringify(body) }),
      signal: AbortSignal.timeout(Math.max(100, Math.min(2000, tick)))
    });
    if (!response.ok) throw new Error(`${route}: HTTP ${response.status} ${await response.text()}`);
    return response.json();
  }
  console.log('Bot Final map lớn:', PLAYER_ID, 'trận', GAME_ID);
  for (;;) {
    const polledAt = performance.now();
    try {
      const status = await request('/status');
      if (!Number.isInteger(status.currentTurn) || !['waiting', 'playing', 'paused', 'finished'].includes(status.status)) {
        throw new Error('Trạng thái trận không hợp lệ.');
      }
      tick = Math.max(50, Number(status.tickInterval) || 500);
      if (status.status === 'waiting' || status.currentTurn < lastTurn || status.startedAt !== previousStart) {
        lastTurn = -1;
        submittedTurn = -1;
        sessions.clear();
      }
      previousStart = status.startedAt;
      if (status.status !== previousStatus) {
        console.log('Trạng thái:', status.status, 'lượt', status.currentTurn);
        previousStatus = status.status;
      }
      if (status.status === 'finished' && !local) return;
      if (status.status === 'playing' && status.currentTurn !== lastTurn && status.currentTurn + 1 > submittedTurn) {
        const state = await request('/state');
        if (!Number.isInteger(state.turn) || state.turn < status.currentTurn) throw new Error('State chưa đồng bộ.');
        if (state.turn !== lastTurn && state.turn + 1 > submittedTurn) {
          const began = performance.now();
          const move = decide(state, { playerId: PLAYER_ID, tickInterval: tick, maxTurns: status.maxTurns });
          // Không POST lại khi timeout: lệnh cũ có thể đã đến máy chủ.
          lastTurn = state.turn;
          if (move) {
            const accepted = await request(player + 'move', Array.isArray(move) ? { directions: move } : { direction: move });
            submittedTurn = Number.isInteger(accepted.turn) ? accepted.turn : state.turn + 1;
            console.log('Lượt', submittedTurn, Array.isArray(move) ? move.join(' + ') : move,
              Math.round(performance.now() - began) + 'ms');
          }
        }
      }
      errors = 0;
      lastError = '';
      // Không vượt giới hạn 20 action/giây ở tick 50ms, chỉ gửi mỗi lượt một lần.
      const delay = status.status === 'playing' ? Math.min(150, Math.max(10, tick / 6)) : 250;
      await sleep(Math.max(1, delay - (performance.now() - polledAt)));
    } catch (error) {
      if (error.message !== lastError) console.error('Lỗi:', error.message);
      lastError = error.message;
      errors = Math.min(5, errors + 1);
      await sleep(Math.min(2000, Math.max(25, tick / 5) * 2 ** (errors - 1)));
    }
  }
}

if (require.main === module) {
  main().catch((error) => { console.error(error.message); process.exitCode = 1; });
} else {
  module.exports = { decide, main,
    // Hàm thuần để kiểm thử luật/hình học, không gọi API khi require.
    testing: { moveTime, makeBoard, enemyThreat, makeItems, rootNode, advance,
      nextCell, follow, returnRoute, captureCounter, directionsOf, risk, homeStarts } };
}
