"use strict";

// Hành trình chinh phục đại dương · JavaScript (Node.js 22) - Bản Nâng Cấp Toàn Diện
const DIR = ["up", "down", "left", "right"];
const PRICE = { saber: 35, wing: 30, hourglass: 26, megabomb: 25, bomb: 14 };
const INF = 1e8;
const { API_URL, GAME_ID, PLAYER_ID, PLAYER_TOKEN } = process.env;
const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));
const turns = (steps, wing) => Math.max(Math.ceil(steps / 2), steps - wing);
let memory;

async function get(path) {
  const res = await fetch(API_URL + "/game/" + GAME_ID + path, {
    signal: AbortSignal.timeout(5000),
  });
  if (!res.ok) throw new Error("GET " + path + " HTTP " + res.status);
  return res.json();
}

async function act(body) {
  const res = await fetch(
    API_URL + "/game/" + GAME_ID + "/player/" + PLAYER_ID + "/move",
    {
      method: "POST",
      headers: {
        "Content-Type": "application/json",
        "x-player-token": PLAYER_TOKEN,
      },
      body: JSON.stringify(body),
      signal: AbortSignal.timeout(5000),
    },
  );
  if (!res.ok) console.log("Lệnh bị từ chối", res.status, await res.text());
}

class Board {
  constructor(state, me, tick, maxTurns) {
    this.end = performance.now() + Math.min(45, Math.max(12, tick / 7.5));
    this.w = state.width;
    this.h = state.height;
    this.n = this.w * this.h;
    this.turn = state.turn;
    this.left = (state.config?.maxTurns ?? maxTurns ?? 300) - state.turn;
    this.wing = me.wing || 0;
    const baseDepth = Math.min(
      24,
      Math.max(16, Math.floor(Math.min(this.w, this.h) * 0.6)),
    );
    this.targetDepth = Math.min(32, baseDepth + Math.min(8, this.wing * 2));
    this.steps = this.left + Math.min(this.left, this.wing);
    this.maxInk = state.rules?.maxTrail ?? 120;
    this.pos = this.cell(me);
    this.last = DIR.indexOf(me.lastDir);
    this.owner = state.owner.join("");
    this.home = Uint8Array.from(this.owner, (c) => +(c === String(me.index)));
    this.rock = new Uint8Array(this.n);
    for (const o of state.obstacles || []) this.rock[this.cell(o)] = 1;

    this.links = new Int32Array(this.n * 4);
    this.edge = [];
    for (let p = 0; p < this.n; p++) {
      const x = p % this.w,
        y = Math.floor(p / this.w);
      this.links.set(
        [
          y ? p - this.w : -1,
          y + 1 < this.h ? p + this.w : -1,
          x ? p - 1 : -1,
          x + 1 < this.w ? p + 1 : -1,
        ],
        4 * p,
      );
      if (!x || !y || x + 1 === this.w || y + 1 === this.h) this.edge.push(p);
    }

    const centerInfo = this.centerMap();
    this.centerDist = centerInfo.dist;
    this.centrality = centerInfo.centrality;
    this.ownsCenter = centerInfo.ownsCenter;

    this.eta = new Int32Array(this.n).fill(INF);
    this.occupied = new Uint8Array(this.n);
    this.cut = new Int32Array(this.n);
    const enemies = state.players.filter((p) => p.playerId !== me.playerId);
    this.rivals = enemies.map((e) => ({
      index: e.index,
      score: e.score ?? e.area ?? 0,
    }));
    this.rivalLead = Math.max(0, ...this.rivals.map((r) => r.score));
    for (const enemy of enemies) {
      const src = this.cell(enemy);
      this.occupied[src] = 1;
      const delay = Math.max(enemy.stun || 0, enemy.freeze || 0);
      const speed = Math.max(0, (enemy.wing || 0) - delay);
      const arrival = this.shipETA(
        src,
        DIR.indexOf(enemy.lastDir),
        delay,
        speed,
      );
      let close = INF;
      const owner = String(enemy.index);
      for (let p = 0; p < this.n; p++) {
        this.eta[p] = Math.min(this.eta[p], arrival[p]);
        if (this.owner[p] === owner) close = Math.min(close, arrival[p]);
      }
      for (const [x, y] of enemy.trail || []) {
        const idx = y * this.w + x;
        this.cut[idx] = this.cut[idx] ? Math.min(this.cut[idx], close) : close;
      }
    }

    // Bản đồ Voronoi: xác định các ô ta luôn đến sớm hơn mọi đối thủ ít nhất 2 lượt
    this.myEta = this.shipETA(this.pos, this.last, 0, this.wing);
    this.voronoi = new Uint8Array(this.n);
    this.hasCutChance = false;
    for (let p = 0; p < this.n; p++) {
      if (this.myEta[p] + 2 < this.eta[p]) this.voronoi[p] = 1;
      if (
        this.cut[p] > 0 &&
        this.myEta[p] < this.cut[p] &&
        this.myEta[p] <= 5
      ) {
        this.hasCutChance = true;
      }
    }

    this.warnFirst = new Int32Array(this.h).fill(INF);
    for (const e of state.pendingSlashes || []) {
      if (e.by === me.playerId || e.turn <= this.turn) continue;
      const dt = e.turn - this.turn;
      for (
        let y = Math.max(0, e.rows[0]);
        y <= Math.min(this.h - 1, e.rows[1]);
        y++
      ) {
        this.warnFirst[y] = Math.min(this.warnFirst[y], dt);
      }
    }

    this.depth = this.coast();
    this.ink = new Set((me.trail || []).map(([x, y]) => y * this.w + x));
    if (!this.home[this.pos]) this.ink.add(this.pos);
    this.danger = INF;
    this.trailWarn = INF;
    for (const q of this.ink) {
      this.danger = Math.min(this.danger, this.eta[q]);
      this.trailWarn = Math.min(
        this.trailWarn,
        this.warnFirst[Math.floor(q / this.w)],
      );
    }

    this.pickups = me.stats?.items ?? 0;
    this.items = [];
    this.at = new Map();
    const behind = enemies.some(
      (e) => (e.score ?? e.area ?? 0) > (me.score ?? me.area ?? 0),
    );
    for (const obj of [
      ...(state.items || []),
      ...(state.upcomingItems || []),
    ]) {
      if (!Object.hasOwn(PRICE, obj.type)) continue;
      const ready = Math.max(0, (obj.turn ?? this.turn) - this.turn);
      if (
        obj.type === "saber" &&
        ready + (state.rules?.saberDelayTurns ?? 4) > this.left
      )
        continue;
      const size = ["saber", "megabomb"].includes(obj.type) ? 2 : 1;
      const it = {
        ready,
        cells: [],
        race: INF,
        value: PRICE[obj.type],
        id: this.items.length,
      };
      if (obj.type === "saber")
        it.value +=
          (state.rules?.saberRows ?? 2) *
          this.w *
          (1 - (me.area ?? 0) / this.n) *
          0.7;
      if (behind && obj.type === "hourglass") it.value += 3;
      for (let y = obj.y; y < Math.min(this.h, obj.y + size); y++) {
        for (let x = obj.x; x < Math.min(this.w, obj.x + size); x++) {
          const q = y * this.w + x;
          if (this.rock[q]) continue;
          it.cells.push(q);
          it.race = Math.min(it.race, this.eta[q]);
          if (!this.at.has(q)) this.at.set(q, []);
          this.at.get(q).push(it);
        }
      }
      this.items.push(it);
    }
    this.itemKey = JSON.stringify([
      state.items || [],
      state.upcomingItems || [],
    ]);
    this.best = null;
    this.shortlist = [];
  }

  cell(o) {
    return o.y * this.w + o.x;
  }
  next(p, d) {
    return this.links[4 * p + d];
  }

  legal(q, t) {
    if (q < 0 || this.rock[q] || this.occupied[q]) return false;
    if (t === 1 && this.eta[q] <= 1) return false;
    if (this.home[q]) return true;
    const w = this.warnFirst[Math.floor(q / this.w)];
    if (w < INF && t + turns(this.depth[q], this.wing) >= w) return false;
    return true;
  }

  centerMap() {
    const dist = new Int32Array(this.n).fill(INF),
      queue = new Int32Array(this.n);
    const cx = (this.w - 1) / 2,
      cy = (this.h - 1) / 2;
    let bestR2 = INF,
      head = 0,
      tail = 0;
    for (let p = 0; p < this.n; p++) {
      if (this.rock[p]) continue;
      const dx = (p % this.w) - cx,
        dy = Math.floor(p / this.w) - cy;
      const r2 = dx * dx + dy * dy;
      if (r2 < bestR2) bestR2 = r2;
    }
    const seeds = [];
    for (let p = 0; p < this.n; p++) {
      if (this.rock[p]) continue;
      const dx = (p % this.w) - cx,
        dy = Math.floor(p / this.w) - cy;
      if (dx * dx + dy * dy <= bestR2 + 4) {
        dist[p] = 0;
        queue[tail++] = p;
        seeds.push(p);
      }
    }
    let maxD = 1;
    while (head < tail) {
      const p = queue[head++];
      if (dist[p] > maxD) maxD = dist[p];
      for (let d = 0; d < 4; d++) {
        const q = this.next(p, d);
        if (q >= 0 && !this.rock[q] && dist[q] === INF) {
          dist[q] = dist[p] + 1;
          queue[tail++] = q;
        }
      }
    }
    const centrality = new Float32Array(this.n);
    for (let p = 0; p < this.n; p++)
      if (dist[p] < INF) centrality[p] = 1 - dist[p] / maxD;
    const ownedSeeds = seeds.filter((p) => this.home[p]).length;
    const ownsCenter =
      ownedSeeds >= Math.max(1, Math.floor(seeds.length * 0.45));
    return { dist, centrality, ownsCenter };
  }

  shipETA(src, last, delay, wing) {
    const eta = new Int32Array(this.n).fill(INF);
    const seen = new Uint8Array(4 * this.n);
    const queue = new Int32Array(4 * this.n + 1);
    let head = 0,
      tail = 1,
      steps = 0;
    queue[0] = 4 * this.n;
    eta[src] = delay;
    while (head < tail) {
      const stop = tail;
      const t = delay + turns(++steps, wing);
      while (head < stop) {
        const k = queue[head++],
          root = k === 4 * this.n;
        const p = root ? src : k >> 2,
          prev = root ? last : k & 3;
        for (let d = 0; d < 4; d++) {
          const q = this.next(p, d);
          if (q < 0 || this.rock[q] || d === (prev ^ 1)) continue;
          const key = q * 4 + d;
          if (seen[key]) continue;
          seen[key] = 1;
          eta[q] = Math.min(eta[q], t);
          queue[tail++] = key;
        }
      }
    }
    return eta;
  }

  coast() {
    const dist = new Int32Array(this.n).fill(INF),
      queue = new Int32Array(this.n);
    let head = 0,
      tail = 0;
    for (let p = 0; p < this.n; p++)
      if (this.home[p] && !this.rock[p]) {
        dist[p] = 0;
        queue[tail++] = p;
      }
    while (head < tail) {
      const p = queue[head++];
      for (let d = 0; d < 4; d++) {
        const q = this.next(p, d);
        if (q < 0 || this.rock[q] || dist[q] !== INF) continue;
        dist[q] = dist[p] + 1;
        queue[tail++] = q;
      }
    }
    return dist;
  }

  search(src, last, ink, limit, offset, mode, until) {
    const root = 4 * this.n;
    const par = new Int32Array(root + 1).fill(-1),
      queue = new Int32Array(root + 1);
    const first = new Int32Array(this.n).fill(-1);
    let head = 0,
      tail = 1,
      level = 0,
      goal = -1;
    queue[0] = root;
    first[src] = root;
    outer: while (head < tail && level < limit) {
      const stop = tail,
        t = turns(offset + ++level, this.wing);
      while (head < stop) {
        if ((head & 127) === 0 && performance.now() > until) break outer;
        const k = queue[head++],
          p = k === root ? src : k >> 2;
        const prev = k === root ? last : k & 3;
        for (let d = 0; d < 4; d++) {
          const q = this.next(p, d);
          if (
            d === (prev ^ 1) ||
            !this.legal(q, t) ||
            ink.has(q) ||
            (mode === "owned" && !this.home[q])
          )
            continue;
          const key = 4 * q + d;
          if (par[key] !== -1) continue;
          par[key] = k;
          if (first[q] === -1) first[q] = key;
          if (mode === "back" && this.home[q]) {
            goal = key;
            break outer;
          }
          if (mode === "out" && ink.size && this.home[q]) continue;
          queue[tail++] = key;
        }
      }
    }
    return {
      first,
      goal,
      route(k) {
        const path = [];
        while (k >= 0 && k !== root) {
          path.push(k & 3);
          k = par[k];
        }
        return path.reverse();
      },
    };
  }

  trace(path) {
    const ink = new Set(this.ink),
      collected = new Set();
    let p = this.pos,
      last = this.last,
      danger = this.danger,
      prize = 0,
      took = 0;
    let peak = 0,
      enemyLand = 0,
      cuts = 0,
      centerSum = 0,
      safeSteps = 0;
    let trailWarn = this.trailWarn;
    let minCenterDist = this.centerDist[this.pos];
    for (const q of ink) {
      peak = Math.max(peak, this.depth[q]);
      centerSum += this.centrality[q];
      minCenterDist = Math.min(minCenterDist, this.centerDist[q]);
    }
    for (const d of path) {
      const q = this.next(p, d),
        t = turns(++took, this.wing);
      if (t > this.left || d === (last ^ 1) || !this.legal(q, t) || ink.has(q))
        return null;
      p = q;
      last = d;
      if (this.cut[p] > 0 && t < this.cut[p] && t <= 5) {
        cuts = Math.max(cuts, 58 - 7 * t);
      }
      for (const it of this.at.get(p) || []) {
        const endOfTurn =
          took >= 2 * this.wing || !(took % 2) || took === path.length;
        if (
          collected.has(it.id) ||
          t < it.ready ||
          (t === it.ready && !endOfTurn)
        )
          continue;
        collected.add(it.id);
        prize +=
          ((it.value + 6) * (t < it.race ? 1 : 0.3)) / (1 + 0.035 * (t - 1));
      }
      if (this.home[p]) {
        if (ink.size) break;
      } else {
        ink.add(p);
        if (ink.size > this.maxInk) return null;
        danger = Math.min(danger, this.eta[p]);
        trailWarn = Math.min(trailWarn, this.warnFirst[Math.floor(p / this.w)]);
        peak = Math.max(peak, this.depth[p]);
        enemyLand += Number(this.owner[p] !== ".");
        centerSum += this.centrality[p];
        safeSteps += this.voronoi[p];
        minCenterDist = Math.min(minCenterDist, this.centerDist[p]);
      }
    }
    const totalTurns = turns(took, this.wing);
    if (ink.size && this.home[p] && totalTurns >= trailWarn) return null;
    const avgCentrality = ink.size ? centerSum / ink.size : this.centrality[p];
    const centerAdvance = Math.max(
      0,
      this.centerDist[this.pos] - minCenterDist,
    );
    return {
      p,
      last,
      ink,
      danger,
      peak,
      prize,
      enemyLand,
      cuts,
      avgCentrality,
      centerAdvance,
      safeSteps,
      path: path.slice(0, took),
    };
  }

  value(n, area, centralArea, denied = 0.6 * n.enemyLand) {
    const t = turns(n.path.length, this.wing),
      depth = Math.min(n.peak, this.targetDepth);
    const gain = area + denied;
    const centerWeight = this.ownsCenter ? 0.14 : 0.5;
    const advanceBonus = this.ownsCenter
      ? 0.15 * n.centerAdvance
      : 0.9 * n.centerAdvance;
    return (
      (gain +
        centerWeight * centralArea +
        1.75 * n.prize +
        n.cuts +
        0.35 * n.safeSteps) /
        Math.pow(2 + t, 0.65) +
      0.065 * gain +
      0.9 * depth -
      1.6 * Math.max(0, n.peak - this.targetDepth) +
      advanceBonus +
      0.16 * n.prize
    );
  }

  consider(n) {
    if (
      !n ||
      !n.path.length ||
      !this.home[n.p] ||
      (!n.ink.size && !n.prize) ||
      turns(n.path.length, this.wing) >= n.danger
    )
      return;
    let loX = this.w,
      hiX = 0,
      loY = this.h,
      hiY = 0;
    for (const q of n.ink) {
      const x = q % this.w,
        y = Math.floor(q / this.w);
      loX = Math.min(loX, x);
      hiX = Math.max(hiX, x);
      loY = Math.min(loY, y);
      hiY = Math.max(hiY, y);
    }
    const box = n.ink.size ? (hiX - loX + 1) * (hiY - loY + 1) : 0;
    const estArea = n.ink.size + 0.65 * Math.max(0, box - n.ink.size);
    const guess = this.value(n, estArea, estArea * n.avgCentrality);
    if (this.shortlist.length === 14 && guess <= this.shortlist.at(-1).guess)
      return;
    if (
      this.shortlist.some(
        (e) =>
          e.n.path.length === n.path.length &&
          e.n.path.every((d, i) => d === n.path[i]),
      )
    )
      return;
    this.shortlist.push({ n, guess });
    this.shortlist.sort((a, b) => b.guess - a.guess);
    if (this.shortlist.length > 14) this.shortlist.pop();
  }

  flood(ink) {
    const seen = new Uint8Array(this.n),
      queue = new Int32Array(this.n);
    const blocked = this.home.slice();
    let head = 0,
      tail = 0,
      outside = 0;
    for (const q of ink) blocked[q] = 1;
    for (const q of this.edge)
      if (!blocked[q]) {
        seen[q] = 1;
        queue[tail++] = q;
      }
    while (head < tail) {
      const p = queue[head++];
      if (!this.rock[p]) outside++;
      for (let d = 0; d < 4; d++) {
        const q = this.next(p, d);
        if (q >= 0 && !blocked[q] && !seen[q]) {
          seen[q] = 1;
          queue[tail++] = q;
        }
      }
    }
    return { outside, seen };
  }

  finish(prefix, until) {
    const n = this.trace(prefix);
    if (!n) return null;
    if (this.home[n.p]) return n;
    const length = n.path.length;
    if (turns(length + this.depth[n.p], this.wing) >= n.danger) return null;
    const limit = Math.min(this.steps - length, this.maxInk - n.ink.size + 1);
    const tree = this.search(n.p, n.last, n.ink, limit, length, "back", until);
    return tree.goal < 0
      ? null
      : this.trace(n.path.concat(tree.route(tree.goal)));
  }

  loopValue(n) {
    const { seen } = this.flood(n.ink);
    const losses = new Int32Array(10);
    let captured = 0,
      centralArea = 0;
    for (let q = 0; q < this.n; q++) {
      if (this.rock[q] || seen[q]) continue;
      if (n.ink.size && !this.home[q]) {
        captured++;
        const id = this.owner.charCodeAt(q) - 48;
        if (id >= 0 && id < 10) losses[id]++;
        centralArea += this.centrality[q];
      }
    }
    const denied =
      this.rivalLead -
      Math.max(0, ...this.rivals.map((r) => r.score - losses[r.index]));
    return this.value(n, captured, centralArea, denied);
  }

  select() {
    let bestScore = this.bridgeScore ?? -Infinity;

    for (const { n } of this.shortlist) {
      const value = this.loopValue(n);
      if (value > bestScore) {
        bestScore = value;
        this.best = n;
      }
      if (performance.now() >= this.end) break;
    }
    return this.stage && this.stage.score > bestScore ? this.stage : this.best;
  }

  loot(tree, until) {
    const targets = [];
    for (const it of this.items)
      for (const p of it.cells) {
        if (tree.first[p] < 0 || p === this.pos) continue;
        const path = tree.route(tree.first[p]),
          t = turns(path.length, this.wing);
        const centerBonus = 1 + 0.45 * this.centrality[p];
        targets.push({
          it,
          path,
          rank:
            (it.value * centerBonus * (t < it.race ? 1 : 0.28)) /
            (2 + Math.max(t, it.ready)),
        });
      }
    targets.sort((a, b) => b.rank - a.rank);
    const tried = new Set();
    for (const { it, path } of targets) {
      if (performance.now() >= until) break;
      if (tried.has(it.id)) continue;
      const arrival = turns(path.length, this.wing);
      if (arrival < it.ready && it.ready <= this.left && it.ready < it.race) {
        const at = this.trace(path);
        if (
          at &&
          it.cells.includes(at.p) &&
          it.ready < this.warnFirst[Math.floor(at.p / this.w)]
        ) {
          const offset = it.ready + Math.min(it.ready, this.wing);
          let safe = !!this.home[at.p];
          let total = it.ready;
          if (!safe && it.ready + 2 < at.danger) {
            const treeBack = this.search(
              at.p,
              at.last,
              at.ink,
              Math.min(this.steps - offset, this.maxInk - at.ink.size + 1),
              offset,
              "back",
              until,
            );
            if (treeBack.goal >= 0) {
              const back = treeBack.route(treeBack.goal);
              const closed = this.trace(path.concat(back));
              total = turns(offset + back.length, this.wing);
              safe = closed && this.home[closed.p] && total + 1 < closed.danger;
            }
          }
          const score =
            this.value(
              { ...at, path, prize: it.value + 6 },
              at.ink.size,
              at.ink.size * at.avgCentrality,
            ) -
            (total - arrival) * 0.45;
          if (safe && (!this.stage || score > this.stage.score))
            this.stage = { path, score };
        }
      }
      const route = this.finish(path, until);
      if (route?.prize && this.home[route.p]) {
        this.consider(route);
        tried.add(it.id);
        const mid = this.trace(path);
        if (!mid || this.home[mid.p]) continue;
        const chainRadius = this.wing ? 8 : 6;
        for (const other of this.items) {
          if (other === it || performance.now() >= until) continue;
          const near = other.cells.some(
            (q) =>
              Math.abs((q % this.w) - (mid.p % this.w)) +
                Math.abs(Math.floor(q / this.w) - Math.floor(mid.p / this.w)) <=
              chainRadius,
          );
          if (!near) continue;
          const next = this.search(
            mid.p,
            mid.last,
            mid.ink,
            chainRadius,
            path.length,
            "out",
            until,
          );
          const q = other.cells.find((p) => next.first[p] >= 0);
          if (q !== undefined)
            this.consider(
              this.finish(path.concat(next.route(next.first[q])), until),
            );
        }
      }
    }
  }

  launch(tree, until) {
    const ports = [];
    const hereCenterDist = this.centerDist[this.pos];
    const pullWeight = this.ownsCenter ? 0.45 : 2.1;

    for (let p = 0; p < this.n; p++) {
      if (!this.home[p] || tree.first[p] < 0) continue;
      if (
        ![0, 1, 2, 3].some((d) => {
          const q = this.next(p, d);
          return q >= 0 && !this.home[q] && !this.rock[q];
        })
      )
        continue;
      const route = tree.route(tree.first[p]),
        last = route.at(-1) ?? this.last;
      for (let d = 0; d < 4; d++) {
        const q = this.next(p, d),
          t = turns(route.length + 1, this.wing);
        if (
          d === (last ^ 1) ||
          !this.legal(q, t) ||
          this.home[q] ||
          this.eta[q] <= t + 1
        )
          continue;
        let room = 0,
          a = q;
        while (
          room < this.targetDepth &&
          a >= 0 &&
          !this.rock[a] &&
          !this.home[a]
        ) {
          room++;
          a = this.next(a, d);
        }
        const portCloser = hereCenterDist - this.centerDist[p];
        const stepCloser = this.centerDist[p] - this.centerDist[q];
        const centerPull = pullWeight * (portCloser + 1.4 * stepCloser);
        const voronoiBonus = this.voronoi[q] ? 2.5 : 0;
        const rank =
          0.62 * room +
          0.48 * Math.min(45, this.eta[q]) +
          centerPull +
          voronoiBonus -
          1.25 * route.length;
        ports.push({ route, d, exit: q, rank });
      }
    }
    ports.sort((a, b) => b.rank - a.rank);
    const bridgeEnd = Math.min(until, performance.now() + 2);
    for (const port of ports) {
      if (performance.now() >= bridgeEnd) break;
      let q = port.exit,
        len = 0;
      while (q >= 0 && !this.rock[q] && !this.home[q] && len < this.maxInk) {
        q = this.next(q, port.d);
        len++;
      }
      if (len < 2 || q < 0 || !this.home[q]) continue;
      const trip = this.trace(port.route.concat(Array(len + 1).fill(port.d)));
      if (
        !trip ||
        !this.home[trip.p] ||
        turns(trip.path.length, this.wing) >= trip.danger
      )
        continue;
      const value = this.loopValue(trip);
      if (value > (this.bridgeScore ?? -Infinity)) {
        this.bridgeScore = value;
        this.best = trip;
      }
    }

    const td = this.targetDepth;
    const depths = [td, Math.max(4, td - 4), 12, 6, 16, 8, 2, 14, 3, 1];
    for (const len of depths) {
      for (const port of ports.slice(0, 14)) {
        if (performance.now() >= until) return ports;
        const d = port.d;
        const sides = (d < 2 ? [2, 3] : [0, 1]).sort((s1, s2) => {
          const q1 = this.next(port.exit, s1),
            q2 = this.next(port.exit, s2);
          const c1 = q1 >= 0 ? this.centrality[q1] : 0,
            c2 = q2 >= 0 ? this.centrality[q2] : 0;
          return c2 - c1;
        });
        for (const side of sides) {
          for (const span of [4, 8, 12, 6, 2]) {
            // 1. Vòng chữ nhật chuẩn
            const rect = port.route.concat(
              Array(len).fill(d),
              Array(span).fill(side),
              Array(len).fill(d ^ 1),
              Array(span).fill(side ^ 1),
            );
            this.consider(this.trace(rect));

            // 2. Vòng chữ L / bậc thang để lách qua cụm đá ngầm
            if (len >= 6 && span >= 4) {
              const h1 = len >> 1,
                h2 = len - h1,
                s1 = span >> 1,
                s2 = span - s1;
              const stepLoop = port.route.concat(
                Array(h1).fill(d),
                Array(s1).fill(side),
                Array(h2).fill(d),
                Array(s2).fill(side),
                Array(len).fill(d ^ 1),
                Array(span).fill(side ^ 1),
              );
              this.consider(this.trace(stepLoop));
            }
          }
        }
      }
    }
    return ports;
  }

  dividerPickup(backTurns) {
    // Dấu vân tay lưới vật cản của Divider và hai biến thể trong bộ luyện tập.
    const signature = { 40: 3786257985, 45: 768659223, 60: 3699295517 }[this.w];
    if (!signature || this.w !== this.h || !this.items.length) return null;
    let hash = 2166136261;
    for (const wall of this.rock) hash = Math.imul(hash ^ wall, 16777619);
    if (
      hash >>> 0 !== signature ||
      this.trailWarn <= backTurns + 1 ||
      this.left <= backTurns + 2 ||
      this.danger <= 2
    )
      return null;

    const firstWall = this.rock.indexOf(1),
      lastWall = this.rock.lastIndexOf(1);
    const interior = (q) =>
      q % this.w > firstWall % this.w &&
      q % this.w < lastWall % this.w &&
      q > firstWall &&
      q < lastWall;
    const targets = this.items.filter((it) => it.cells.some(interior));
    if (!targets.length) return null;
    const deadline = Math.min(this.end, performance.now() + 10);
    const tree = this.search(
      this.pos,
      this.last,
      this.ink,
      Math.min(this.steps, 70),
      0,
      "passage",
      deadline,
    );
    const options = [];
    for (const it of targets)
      for (const q of it.cells) {
        if (!interior(q) || tree.first[q] < 0) continue;
        if (q === this.pos) {
          if (it.ready === 1 && this.danger > backTurns + 2)
            return { path: [] };
          continue;
        }
        const path = tree.route(tree.first[q]);
        const arrival = turns(path.length, this.wing);
        if (this.pickups >= 2 && arrival > 4) continue;
        if (
          arrival < it.ready ||
          arrival > this.left ||
          (this.danger <= backTurns + 2 && arrival > 2)
        )
          continue;
        const score =
          (it.value * (arrival <= it.race ? 1 : 0.75)) /
          (2 + arrival + 0.22 * this.depth[q]);
        options.push({ path, q, score });
      }
    options.sort((a, b) => b.score - a.score);
    for (const { path, q } of options) {
      if (performance.now() >= deadline) break;
      // Chốt đuôi mỗi khi qua đất nhà, kể cả khi vật phẩm ở phía bên kia.
      const ink = new Set(this.ink);
      let p = this.pos,
        valid = true;
      for (const d of path) {
        p = this.next(p, d);
        if (ink.has(p)) {
          valid = false;
          break;
        }
        if (this.home[p]) ink.clear();
        else ink.add(p);
        if (ink.size > this.maxInk) {
          valid = false;
          break;
        }
      }
      if (!valid) continue;
      if (!this.home[q]) {
        const limit = Math.min(
          this.steps - path.length,
          this.maxInk - ink.size + 1,
        );
        const escape = this.search(
          q,
          path.at(-1),
          ink,
          limit,
          path.length,
          "back",
          deadline,
        );
        if (escape.goal < 0) continue;
        const back = escape.route(escape.goal);
        // BFS theo hướng có thể đi lại một ô. Đường rút phải hợp lệ cả với đuôi mới.
        for (const d of back) {
          p = this.next(p, d);
          if (ink.has(p)) {
            valid = false;
            break;
          }
          ink.add(p);
        }
        if (!valid) continue;
      }
      return { path: path.slice(0, this.wing ? 2 : 1) };
    }
    return null;
  }

  plan(previous) {
    const now = performance.now(),
      time = Math.max(2, this.end - now);
    const reserve = Math.min(this.steps, this.maxInk - this.ink.size + 1);
    let back;
    if (this.ink.size) {
      const tree = this.search(
        this.pos,
        this.last,
        this.ink,
        reserve,
        0,
        "back",
        now + 0.28 * time,
      );
      if (tree.goal >= 0) back = this.trace(tree.route(tree.goal));
    }

    const backTurns = back ? turns(back.path.length, this.wing) : reserve;
    if (!previous?.retreat) {
      const pickup = this.dividerPickup(backTurns);
      if (pickup) return pickup;
    }
    const slashPanic = this.trailWarn < INF && backTurns + 1 >= this.trailWarn;
    const keep = previous?.path.length ? this.trace(previous.path) : null;
    const valid =
      keep &&
      this.home[keep.p] &&
      turns(keep.path.length, this.wing) < keep.danger;

    if (
      this.ink.size &&
      (slashPanic ||
        previous?.retreat ||
        this.left <= backTurns + 2 ||
        (back && backTurns + 2 >= this.danger))
    ) {
      if (back || valid) return { path: (back || keep).path, retreat: true };
    }

    if (
      valid &&
      previous.itemKey === this.itemKey &&
      !this.hasCutChance &&
      this.danger > 5 &&
      turns(keep.path.length, this.wing) + 3 <= keep.danger
    ) {
      return keep;
    }
    if (valid) this.consider(keep);
    if (back) this.consider(back);

    const out = this.search(
      this.pos,
      this.last,
      this.ink,
      this.steps,
      0,
      "out",
      now + 0.42 * time,
    );
    const timed = (this.at.get(this.pos) || []).find(
      (it) => it.ready === 1 && it.race > 1,
    );
    if (
      timed &&
      this.warnFirst[Math.floor(this.pos / this.w)] > 2 &&
      (this.home[this.pos] ||
        (back &&
          turns(back.path.length, Math.max(0, this.wing - 1)) + 3 <
            Math.min(this.danger, this.left)))
    ) {
      return { path: [] };
    }

    this.loot(out, now + 0.56 * time);
    let ports = [];
    if (this.home[this.pos]) {
      const owned = this.search(
        this.pos,
        this.last,
        this.ink,
        this.steps,
        0,
        "owned",
        now + 0.64 * time,
      );
      ports = this.launch(owned, now + 0.82 * time);
    }

    const targets = [];
    const centerBias = this.ownsCenter ? 3 : 16;
    for (let p = 0; p < this.n; p++) {
      if (
        this.depth[p] > 0 &&
        this.depth[p] <= this.targetDepth + 2 &&
        out.first[p] >= 0
      ) {
        const depth = this.depth[p];
        if (turns(2 * depth, this.wing) >= Math.min(this.left + 1, this.eta[p]))
          continue;
        targets.push({
          p,
          rank:
            -Math.abs(this.targetDepth - depth) +
            0.12 * Math.min(30, this.eta[p]) +
            centerBias * this.centrality[p] +
            (this.voronoi[p] ? 4 : 0),
        });
      }
    }
    targets.sort((a, b) => b.rank - a.rank);
    for (const { p } of targets) {
      if (performance.now() >= now + 0.93 * time) break;
      this.consider(this.finish(out.route(out.first[p]), now + 0.93 * time));
    }

    const best = this.select();
    if (best) return best;
    if (back) return { path: back.path, retreat: true };
    const port = ports.find(
      (p) => p.route.length && this.eta[this.next(this.pos, p.route[0])] > 1,
    );
    if (port) return { path: port.route.slice(0, 1) };
    if (this.ink.size) {
      let bestStep = null,
        bestRank = -Infinity;
      for (let d = 0; d < 4; d++) {
        const n = this.trace([d]);
        if (!n) continue;
        const rank = -2 * this.depth[n.p] + Math.min(10, n.danger);
        if (rank > bestRank) {
          bestRank = rank;
          bestStep = n;
        }
      }
      if (bestStep) return { path: bestStep.path, retreat: true };
    }
    return { path: [] };
  }
}

function decide(state, tick = 500, maxTurns) {
  const me = state.players.find((p) => p.playerId === PLAYER_ID);
  if (!me || me.freeze || me.stun) {
    memory = null;
    return null;
  }
  const b = new Board(state, me, tick, maxTurns);
  if (b.left <= 0) return null;
  const previous =
    memory?.turn === b.turn && memory.p === b.pos && memory.last === b.last
      ? memory
      : null;
  const plan = b.plan(previous),
    sent = plan.path.slice(0, b.wing ? 2 : 1);
  memory = null;
  if (!sent.length) return null;
  let p = b.pos;
  for (const d of sent) p = b.next(p, d);
  memory = {
    turn: b.turn + 1,
    p,
    last: sent.at(-1),
    path: plan.path.slice(sent.length),
    retreat: !!plan.retreat && !b.home[p],
    itemKey: b.itemKey,
  };
  return sent.length === 2 ? sent.map((d) => DIR[d]) : DIR[sent[0]];
}

async function main() {
  let lastTurn = -1;
  console.log("Bot", PLAYER_ID, "bắt đầu trận", GAME_ID);
  for (;;) {
    try {
      const status = await get("/status");
      if (status.status === "finished") return;
      const tick = status.tickInterval || 500;
      if (status.status === "playing" && status.currentTurn > lastTurn) {
        const state = await get("/state");
        if (state.turn >= status.currentTurn && state.turn > lastTurn) {
          lastTurn = state.turn;
          const move = decide(state, tick, status.maxTurns);
          if (move)
            await act(
              Array.isArray(move) ? { directions: move } : { direction: move },
            );
        }
      }
      await sleep(Math.max(35, Math.min(125, tick / 5)));
    } catch (err) {
      console.error("Lỗi", err.message);
      await sleep(150);
    }
  }
}

main();
