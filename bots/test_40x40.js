"use strict";

const t = Set, n = Map, e = Math, o = Array, s = Int16Array, r = BigInt, i = Number, c = Boolean, f = performance, l = Object,
  [a, u, p, h, d, m, w, g, y, b, x, k, v, M, K, I, P, z, A, q, R, T, Z, S, $, C, N, O, B, D, E, L, G, Y, F, U, j, V, _, J, H, X, W, Q, tt, nt, et, ot, st] =
    "turn filter toString length charCodeAt push entries score fill distances next trace items kind slice wing freeze wingTurns trail stunTurns owner index maxTrail options stats rules area freezeTargets checkBudget breakBonus itemValue freezeTurns move saberDelayTurns route control etaSteps returnPath maxNodes deadline evaluate legal lastTurn expected objective recovery width observeRecovery stringify".split(" "),
  rt = t => new Int32Array(t), it = t => new Uint8Array(t), ct = t => new Int8Array(t),
  ft = t => new Uint32Array(t), lt = t => new Float64Array(t), at = () => new t, ut = () => new n,
  pt = "optimized", ht = ["up", "right", "down", "left"], dt = [2, 3, 0, 1, -1], mt = 1e6,
  wt = Symbol("search budget"), { min: gt, max: yt, abs: bt, floor: xt } = e,
  kt = (t, n) => (t <= 2 * n ? (t + 1) >> 1 : t - n),
  vt = t => (t.t ? t[a] : t[a] - 1),
  Mt = t => { const n = ht.indexOf(t.lastDir); return n < 0 ? 4 : n; },
  Kt = o.from({ length: 16 }, (t, n) => [0, 1, 2, 3][u](t => n & (1 << t))),
  It = t => (t < 58 ? t - 48 : t - 87),
  Pt = t => {
    if (!t) return 0;
    let n = 0;
    const e = t[p](16);
    for (let t = 0; t < e[h]; ++t) n += Kt[It(e[d](t))][h];
    return n;
  };

function* zt(t) {
  const n = t[p](16);
  for (let t = n[h] - 1, e = 0; t >= 0; --t, e += 4)
    for (const o of Kt[It(n[d](t))]) yield e + o;
}

function At(t, n) {
  let e, o = -1 / 0;
  for (const s of t) { const t = n(s); t > o && ((e = s), (o = t)); }
  return e;
}

function qt(t, n, e) {
  const o = [], s = [];
  for (const r of t) {
    const t = e(r);
    if (o[h] === n && t <= s[n - 1]) continue;
    let i = gt(n - 1, o[h]);
    for (; i > 0 && t > s[i - 1]; --i) o[i] = o[i - 1], s[i] = s[i - 1];
    o[i] = r, s[i] = t;
  }
  return o;
}

class Rt {
  constructor() { this.o = []; this.e = 0; }
  get length() { return this.o[h]; }
  static before(t, n) { return t.r < n.r || (t.r === n.r && t.id < n.id); }

  push(t, n) {
    const e = { r: t, id: this.e++, f: n }, o = this.o;
    let s = o[h];
    for (o[m](e); s > 0; ) {
      const t = (s - 1) >> 1;
      if (!Rt.before(e, o[t])) break;
      o[s] = o[t], s = t;
    }
    o[s] = e;
  }

  pop() {
    const t = this.o, n = t[0], e = t.pop();
    if (t[h]) {
      let n = 0;
      for (let o = 1; o < t[h] && (o + 1 < t[h] && Rt.before(t[o + 1], t[o]) && ++o, Rt.before(t[o], e)); o = 2 * n + 1)
        t[n] = t[o], n = o;
      t[n] = e;
    }
    return n.f;
  }
}

class Tt {
  constructor(t) { this.limit = t; this[w] = []; }

  offer(t, n) {
    const e = this[w];
    let o = gt(e[h], this.limit - 1);
    if (!(e[h] === this.limit && n <= e[o][g])) {
      for (; o > 0 && n > e[o - 1][g]; ) e[o] = e[o - 1], --o;
      e[o] = { f: t, score: n };
    }
  }
}

class Zt {
  constructor(t, n, e) {
    const i = this;
    i.w = t, i.h = n, i.n = t * n;
    const c = i.n;
    i.l = it(c);
    for (const t of e) i.l[t] = 1;
    i.u = !e[h], i.step = rt(4 * c)[y](-1), i.x = new s(c), i.y = new s(c), i.a = lt(c);
    i.d = it(c), i.m = it(c), i.g = it(c), i.b = rt(c), i.queue = rt(c);
    i.k = (1n << r(t)) - 1n, i.A = r(t), i.M = o(n)[y](i.k);
    i.v = o.from({ length: t }, (t, n) => 1n << r(n));
    i.S = c <= 6500 ? o.from({ length: c }, (t, n) => 1n << r(n)) : null;
    i.I = { free: o(n), seed: o(n), seen: o(n), N: it(n), queue: rt(n + 1) };
    for (const n of e) i.M[xt(n / t)] ^= i.v[n % t];
    let f = 0;
    for (let e = 0; e < c; ++e) {
      const o = (i.x[e] = e % t), s = (i.y[e] = xt(e / t));
      if (i.l[e]) continue;
      const r = [s ? e - t : -1, o + 1 < t ? e + 1 : -1, s + 1 < n ? e + t : -1, o ? e - 1 : -1];
      for (let t = 0; t < 4; ++t) r[t] >= 0 && !i.l[r[t]] && ((i.step[4 * e + t] = r[t]), ++i.d[e]);
      i.d[e] > 0 && i.d[e] <= 2 && ++f;
      i.u && ((i.m[e] = i.d[e]), (i.b[e] = c), (i.a[e] = 1 - 0.5 * (bt(2 * o - t + 1) / t + bt(2 * s - n + 1) / n)));
    }
    i.B = gt(1, (2 * e[h]) / c + f / yt(1, c - e[h]));
    i.u || i.analyze();
  }

  next(t, n) { return this.step[4 * t + n]; }
  bit(t) { return this.S ? this.S[t] : 1n << r(t); }

  core() {
    const t = this;
    if (t.$) return t.$;
    const n = [];
    t.R = 0n;
    for (let e = 0; e < t.n; ++e)
      4 * t.x[e] < t.w || 4 * t.x[e] >= 3 * t.w || 4 * t.y[e] < t.h || 4 * t.y[e] >= 3 * t.h || t.d[e] < 2 ||
        (n[m](e), (t.R |= t.bit(e)));
    return (t.$ = t[b](n));
  }

  ink(t) {
    let n = 0n;
    for (const [e, o] of t) n |= this.bit(o * this.w + e);
    return n;
  }

  distances(t, n = mt, e = rt(this.n)) {
    e[y](mt);
    const o = this.queue, s = this.step;
    let r = 0, i = 0;
    for (const n of t) e[n] === mt && ((e[n] = 0), (o[i++] = n));
    for (; r < i; ) {
      const t = o[r++], c = e[t] + 1;
      if (!(c > n))
        for (let n = 4 * t, r = n + 4; n < r; ++n) {
          const t = s[n];
          t >= 0 && e[t] === mt && ((e[t] = c), (o[i++] = t));
        }
    }
    return e;
  }

  analyze() {
    const t = this, n = t.n, e = rt(n)[y](-1), o = rt(n), s = rt(n)[y](-1), r = it(n), i = it(n),
      c = rt(n), f = rt(n), l = rt(n), a = rt(n), u = rt(n)[y](-1);
    let p = 0;
    for (let d = 0; d < n; ++d) {
      if (e[d] >= 0 || t.l[d]) continue;
      let n = 1;
      c[0] = d, e[d] = o[d] = p++;
      const w = [d];
      for (; n; ) {
        const f = c[n - 1];
        if (4 === i[f]) {
          --n;
          const i = s[f];
          i < 0 ? r[f] > 1 && (t.g[f] = 1) : ((o[i] = gt(o[i], o[f])), s[i] >= 0 && o[f] >= e[i] && (t.g[i] = 1));
          continue;
        }
        const l = t[x](f, i[f]++);
        l < 0 || (e[l] < 0 ? ((s[l] = f), ++r[f], (e[l] = o[l] = p++), w[m](l), (c[n++] = l)) : l !== s[f] && (o[f] = gt(o[f], e[l])));
      }
      let g = d;
      for (const t of w) f[t] = mt;
      if (w[h] > 4)
        for (let n = 0; n < 5; ++n) {
          t[b]([g], mt, a);
          let n = -1;
          for (const t of w) l[t] += a[t], f[t] = gt(f[t], a[t]), f[t] > n && ((g = t), (n = f[t]));
        }
      let y = 0, k = mt;
      for (const t of w) y = yt(y, l[t]), k = gt(k, l[t]);
      for (const n of w) {
        let e = t.d[n];
        for (let o = 0; o < 4; ++o) {
          const s = t[x](n, o);
          if (!(s < 0))
            for (let o = 0; o < 4; ++o) {
              const r = t[x](s, o);
              r >= 0 && u[r] !== n && ((u[r] = n), ++e);
            }
        }
        t.b[n] = w[h], t.m[n] = e, t.a[n] = 0.72 * (y === k ? 0.5 : (y - l[n]) / (y - k)) + 0.28 * gt(1, e / 13);
      }
    }
  }

  floodGain(t, n, e, o = !1) {
    const s = this, { free: r, seed: i, seen: c, N: f, queue: l } = s.I, a = s.h, u = l[h], p = 1n | s.v[s.w - 1];
    c[y](0n), f[y](1);
    for (let e = 0; e < a; ++e)
      r[e] = s.k ^ (t[e] | (n & s.k)), n >>= s.A, i[e] = 0 === e || e === a - 1 ? r[e] : r[e] & p, l[e] = e;
    let d = 0, m = a;
    for (; d !== m; ) {
      const t = l[d];
      d = (d + 1) % u, f[t] = 0;
      let n = i[t] | c[t];
      if (n !== c[t]) {
        for (;;) { const e = (n | (n << 1n) | (n >> 1n)) & r[t]; if (e === n) break; n = e; }
        c[t] = n;
        for (let e = t - 1; e <= t + 1; e += 2)
          if (e >= 0 && e < a) {
            const t = n & r[e] & ~i[e];
            if (!t) continue;
            i[e] |= t, f[e] || ((f[e] = 1), (l[m] = e), (m = (m + 1) % u));
          }
      }
    }
    let w = 0, g = 0, b = 0n;
    for (let n = a - 1; n >= 0; --n) {
      const r = s.M[n] & ~(t[n] | c[n]);
      w += Pt(r), g += Pt(r & e[n]), o && (b = (b << s.A) | r);
    }
    return [w, g, b];
  }

  horizon(t) {
    if (this.u) return 25;
    const { x: n, y: e, w: o, h: s, l: r, d: i, g: c } = this;
    let f = 0, l = 0;
    for (let a = yt(1, e[t] - 6); a <= gt(s - 2, e[t] + 6); ++a)
      for (let e = yt(1, n[t] - 6); e <= gt(o - 2, n[t] + 6); ++e) {
        const t = a * o + e;
        ++f, l += r[t] ? 2 : 0.52 * (4 - i[t]) + 0.8 * c[t];
      }
    const a = 0.48 * this.B + (0.83 * l) / yt(1, f);
    return 25 - 13 * gt(1, 2.7 * a);
  }

  directed(t, n, e = 52) {
    const o = this, s = (o.E ??= {}), r = (s[n] ??= rt(5 * o.n)), i = (s.queue ??= rt(5 * o.n));
    r[y](mt);
    let c = 0, f = 0;
    for (const n of t) for (let t = 0; t < 5; ++t) { const e = 5 * n + t; r[e] = 0, i[f++] = e; }
    for (; c < f; ) {
      const t = i[c++], n = t % 5, s = r[t] + 1;
      if (4 === n || s > e) continue;
      const l = o[x](xt(t / 5), dt[n]);
      if (!(l < 0))
        for (let t = 0; t < 5; ++t) {
          const e = 5 * l + t;
          n !== dt[t] && r[e] === mt && ((r[e] = s), (i[f++] = e));
        }
    }
    return r;
  }
}

class St {
  constructor(e) {
    const s = this, { map: r, z: i, rules: c } = e, f = r.n,
      l = (r.O ??= { P: rt(f), T: [], wing: [], trace: o.from({ length: 4 }, () => it(f)), cut: o.from({ length: 4 }, () => it(f)), L: it(f) });
    s.P = l.P, s.P[y](mt), s.U = [], s[k] = l[k], s.cut = l.cut, s.L = l.L, s.L[y](0);
    s._ = [new t, new t, new t, new t], s.j = [0n, 0n, 0n, 0n];
    for (let t = 0; t < 4; ++t) s[k][t][y](0), s.cut[t][y](0);
    const a = [...e[v]][u](([, t]) => "wing" === t[M]),
      d = a[K](0, 3).map(([t, n], e) => [t, n.C, r[b]([t], 30, (l[I][e] ??= rt(f)))]);
    for (let t = 0; t < i[h]; ++t) {
      const o = i[t], w = e.cell(o), g = o[I];
      s.L[w] = 1;
      const y = yt(o.stun, o[P]), v = yt(0, g - y), M = r[b]([w], mt, (l.T[t] ??= rt(f))),
        K = a.some(([t, n]) => n.C <= 1 && M[t] <= (g ? 2 : 1)),
        S = d[u](([t]) => M[t] !== mt).map(([t, n, e]) => [yt(1, n, y + kt(M[t], v)), e]);
      for (let t = 0; t < f; ++t) {
        let n = M[t] === mt ? mt : y + kt(M[t], v);
        for (const [e, o] of S) o[t] !== mt && (n = gt(n, e + kt(o[t], c[z][1])));
        M[t] = n, s.P[t] = gt(s.P[t], n);
      }
      s.U[m](M);
      let $ = [[w, Mt(o), r.ink(o[A]), y, o[A][h]]];
      for (let t = 0; t < 2; ++t) {
        let i = $;
        const l = new n, a = t < g || (1 === t && K);
        for (let u = 0; u < 2; ++u) {
          const h = 2 * t + u, d = new n;
          for (const n of i) {
            const [i, m, w, g, y] = n;
            if (((s[k][h][i] = 1), l.set(`${i}/${m}/${g}/${w[p](16)}`, n), !(t < g || u >= (a ? 2 : 1))))
              for (let n = 0; n < 4; ++n) {
                const l = r[x](i, n);
                if (l < 0 || n === dt[m]) continue;
                s[k][h][l] = 1, s.cut[h][l] = 1, s._[h].add(l * f + i);
                const a = r.bit(l);
                s.j[h] |= a;
                const u = w & a ? [l, 4, 0n, t + 1 + c[q], 0] : e[R][l] === o[T] || y >= e[Z] ? [l, n, 0n, g, 0] : [l, n, w | a, g, y + 1];
                d.set(`${l}/${u[1]}/${u[3]}/${u[2][p](16)}`, u);
              }
          }
          i = [...d.values()];
          if (1 === u) for (const [t, n] of l) d.has(t) || i[m](n);
        }
        $ = i;
      }
    }
  }
}

class $t {
  constructor(t, s, i, c, f) {
    const l = this;
    l.s = t, l.me = s, l.map = i, l.w = i.w, l[S] = c, l[$] = f, l.D = s[T], l[C] = t[C], l[Z] = l[C][Z];
    l.q = t.config.maxTurns - t[a], l.J = t[a] / t.config.maxTurns;
    l.z = t.players[u](t => t[T] !== s[T]), l.Y = At(l.z, t => t[g] ?? 0), l.leading = (s[g] ?? 0) - (l.Y?.[g] ?? 0);
    l.G = l.z[K]().sort((t, n) => n[N] - t[N]), l.K = l.cell(s), l.F = i.horizon(l.K), l.H = (25 - l.F) / 13;
    l.V = yt(1, gt(l.q, e.round(1.36 * l.F)));
    const p = (i.Q ??= { rows: [], owner: ct(i.n), own: [], W: o(i.h)[y](0n), X: o(i.h)[y](0n), from: -1 }),
      { rows: w, owner: k, own: P, W: z, X: q } = p;
    let B = !1, D = !p.Z;
    for (let n = 0; n < i.h; ++n) {
      const e = t[R][n];
      if (e === w[n]) continue;
      B = !0, w[n] = e;
      let o = 0n, s = 0n;
      for (let t = 0; t < i.w; ++t) {
        const r = e[d](t), c = 46 === r ? -1 : r - 48;
        k[n * i.w + t] = c, c === l.D ? (o |= i.v[t]) : c >= 0 && (s |= i.v[t]);
      }
      D ||= o !== z[n], z[n] = o, q[n] = s;
    }
    B && (p.tt = (p.tt ?? 0) + 1);
    if (D) {
      P[h] = 0;
      for (let t = 0; t < i.h; ++t) for (const n of zt(z[t])) P[m](t * i.w + n);
      p.Z = i[b](P, mt, p.Z), p.st = null;
      const t = P[u](t => {
        for (let n = 0; n < 4; n++) { const e = i[x](t, n); if (e >= 0 && k[e] !== l.D) return !0; }
        return !1;
      });
      p.it = i[b](t, mt, p.it);
    }
    p.from !== l.K && ((p.nt = i[b]([l.K], 48, p.nt)), (p.from = l.K));
    l[R] = k, l.own = P, l.W = z, l.X = q, l.Z = p.Z, l.ot = l.Z[l.K], l.nt = p.nt;
    l.et = (i.ht ??= rt(i.h))[y](mt);
    for (const n of t.pendingSlashes ?? [])
      if (n.by !== s.playerId) {
        const e = yt(1, n[a] - t[a]);
        for (let t = yt(0, n.rows[0]); t <= gt(i.h - 1, n.rows[1]); ++t) l.et[t] = gt(l.et[t], e);
      }
    l.rt = new n;
    for (let t = 0; t < l.z[h]; ++t)
      for (const [n, e] of l.z[t][A]) {
        const o = e * i.w + n, s = l.rt.get(o);
        s ? s[m](t) : l.rt.set(o, [t]);
      }
    l[v] = new n;
    const E = [...t[v], ...(t.upcomingItems ?? [])];
    for (let n = 0; n < E[h]; ++n) {
      const { type: e, turn: o, x: s, y: c } = E[n], f = yt(0, (o ?? t[a]) - t[a]);
      if (f > gt(l.q, 14)) continue;
      const u = "megabomb" === e || "saber" === e ? 2 : 1,
        p = { ct: [], bit: 1n << r(n), i: n, kind: e, C: f, ft: mt };
      for (let t = c; t < gt(i.h, c + u); ++t)
        for (let n = s; n < gt(i.w, s + u); ++n) {
          const e = t * i.w + n;
          i.l[e] || (p.ct[m](e), l[v].set(e, p));
        }
    }
    const L = [...l[v]][u](([, t]) => "saber" === t[M] || "wing" === t[M] || "hourglass" === t[M]).map(([t]) => t),
      G = L.join(",");
    i.lt !== G && ((i.lt = G), (i.ut = i[b](L, 48, i.ut)));
    l.pt = new St(l);
    for (const [t, n] of l[v]) n.ft = gt(n.ft, l.pt.P[t]);
    l.dt = null, l.mt = l.G[u](t => t[N] > s[N])[h] <= l[C][O];
    if (l.mt)
      for (const [t, n] of l[v]) {
        if ("hourglass" !== n[M]) continue;
        const e = yt(1, n.C, n.ft), o = yt(1, n.C, kt(l.nt[t], s[I]));
        e > 7 || o < e || ((l.dt && !(e < l.dt[a])) || (l.dt = { turn: e, bit: n.bit }));
      }
    const Y = l.G[l[C][O]]?.[N] ?? -1;
    l.wt = 0;
    for (const t of l.G[K](0, l[C][O])) t[N] > Y && (l.wt |= 1 << l.z.indexOf(t));
    l.yt = mt, l.gt = mt;
    for (const [t, n] of s[A]) l.yt = gt(l.yt, l.et[n]), l.gt = gt(l.gt, l.pt.P[n * i.w + t]);
    const [F, U] = s[A][0] ?? [s.x, s.y];
    l.bt = U * i.w + F;
    l.kt = {
      p: l.K, At: Mt(s), Mt: "", trail: i.ink(s[A]), vt: s[A][h], xt: 0n, turn: 1, t: 0, wing: s[I],
      St: gt(l.yt, l.gt), It: 0, ft: l.gt, Nt: l.yt, items: 0n, Bt: 0, $t: 0, Rt: 0, Et: 0, zt: 0,
      Ot: 0, deep: 0, a: i.a[l.K], Pt: 0, Tt: 0, Lt: 0, arc: 0
    };
    let j = l.bt;
    for (const [t, n] of s[A])
      l.kt.arc += (i.x[j] - i.x[l.bt]) * (n - i.y[l.bt]) - (i.y[j] - i.y[l.bt]) * (t - i.x[l.bt]), j = n * l.w + t;
    l.Ut = o.from({ length: 8 }, () => []), l.modelOpponents(), l._t = new n, l.jt = new n, l.Ct = (i.Dt ??= lt(i.n))[y](NaN);
  }

  modelOpponents() {
    const t = this, o = t.map, s = (o.qt ??= new n);
    t.Jt = new n;
    t.Yt = t.z.map((n, e) => {
      const r = s.get(n[T]), i = t.cell(n), c = Mt(n), f = t.s[a] - (r?.[a] ?? t.s[a]),
        l = f > 0 ? 0.88 * r.Gt + 0.12 * yt(-4, gt(5, (n[g] - r[g]) / f)) : 0,
        u = 1 === f && i !== r.K ? 0.75 * r.Kt + 0.25 * (c === r.dir) : (r?.Kt ?? 0.5);
      let p = r?.Z, d = r?.Ft;
      if (!p || r.tt !== o.Q.tt) {
        const e = [];
        d = 0n;
        for (let s = o.h - 1; s >= 0; --s) {
          let r = 0n;
          for (let i = 0; i < o.w; ++i) t[R][s * o.w + i] === n[T] && (e[m](s * o.w + i), (r |= o.v[i]));
          d = (d << o.A) | r;
        }
        p = o[b](e, mt, p);
      }
      const w = o.ink(n[A]), y = yt(n[P], n.stun), k = y + kt(p[i], yt(0, n[I] - y)),
        K = n[g] + l * t.V + (k < t.V ? 0.65 * n[A][h] : 0),
        z = { ship: n, K: i, dir: c, Kt: u, Z: p, Ft: d, Gt: l, score: n[g], turn: t.s[a], tt: o.Q.tt, Ht: K, ink: w, wait: y, wing: n[I], index: e };
      s.set(n[T], z);
      let q = -1 / 0;
      for (const [n, o] of t[v]) {
        const s = yt(1, o.C, t.pt.U[e][n]), r = ("wing" === o[M] || "hourglass" === o[M] ? 15 : 11) / (s + 1);
        s <= 10 && r > q && ((q = r), (z.goal = n));
      }
      let Z = { ...z }, S = mt;
      const $ = [];
      for (let s = 1; s <= 7 && S === mt; ++s)
        for (let r = 0; r < (Z[I] >= s ? 2 : 1); ++r) {
          if (s <= Z.wait) continue;
          const r = t.Vt(Z, t.K, t.kt[A], s);
          if (!(r < 0)) {
            Z.K = o[x](Z.K, r), Z.dir = r, t.Ut[s][m]([Z.K, e]);
            if (t[R][Z.K] === n[T]) { if (Z.ink) { S = s; break; } }
            else Z.ink |= o.bit(Z.K), $[m]([Z.K, s]);
          }
        }
      z.close = S;
      for (const [n, o] of $)
        if (o < S && !t.rt.has(n)) {
          const s = t.Jt.get(n) ?? [];
          s[m]({ i: e, start: o, end: gt(S, 8) }), t.Jt.set(n, s);
        }
      return z;
    });
    t.Qt = e.max(0, ...t.Yt.map(t => t.Ht));
    const r = o.Wt, i = t.me[g] ?? 0,
      c = r && t.s[a] > r[a] ? 0.88 * r.Gt + 0.12 * yt(-4, gt(5, (i - r[g]) / (t.s[a] - r[a]))) : 0;
    o.Wt = { turn: t.s[a], score: i, Gt: c }, t.leading = i + c * t.V - t.Qt, t.Y = At(t.Yt, t => t.Ht)?.ship;
  }

  Vt(t, n, e, o) {
    const s = this, { map: r } = s, i = (t, n) => bt(r.x[t] - r.x[n]) + bt(r.y[t] - r.y[n]),
      c = t.ink && (t.ship[A][h] + o >= 8 || s.nt[t.K] <= 5 || t.Z[t.K] + t.ship[A][h] + o >= s[Z] - 2);
    let f = -1, l = -1 / 0;
    for (let o = 0; o < 4; ++o) {
      const a = r[x](t.K, o);
      if (a < 0 || o === dt[t.dir] || t.ink & r.bit(a)) continue;
      let u = (o === t.dir) * (0.65 + t.Kt) + 0.22 * r.d[a];
      e & r.bit(a) && (u += 12);
      c ? (u -= 2.8 * t.Z[a]) : null != t.goal ? (u -= 1.7 * i(a, t.goal)) : (u += 0.6 * (s[R][a] !== t.ship[T]) + 0.09 * (e ? -i(a, n) : r.a[a]));
      u > l && ((l = u), (f = o));
    }
    return f;
  }

  Xt(t) { return this.Yt[h] ? this.Qt - e.max(...this.Yt.map(n => n.Ht - Pt(t & n.Ft))) : 0; }

  Zt(n) {
    const e = this;
    if (!n.Bt && !n.Rt && e.pt.P[e.K] > 6 && e.gt > 5) return 0;
    const o = e.Yt.map(t => ({ ...t })), s = e.map;
    let r = e.K, c = e.kt[A], f = 0, l = 0, a = e.me[I], u = 0n;
    for (let p = 1; p <= gt(4, e.q); ++p) {
      e[B]();
      const d = p <= a ? 2 : 1, m = o.map(t => p <= t[I]);
      for (let w = 0; w < 2; ++w) {
        const g = r, y = w < d && f < n.Mt[h];
        y && (r = s[x](r, i(n.Mt[f++])));
        if (r < 0) return l - 8;
        const b = o.map((t, n) => {
            const o = p <= t.wait || (w > 0 && !m[n]) ? -1 : e.Vt(t, g, c, p);
            return { dir: o, to: o < 0 ? t.K : s[x](t.K, o) };
          }),
          k = new t;
        for (let t = 0; t < o[h]; ++t) {
          let t = !1;
          for (let n = 0; n < b[h]; ++n)
            for (let e = 0; e < n; ++e) {
              const s = k.has(n) ? o[n].K : b[n].to, r = k.has(e) ? o[e].K : b[e].to;
              (s === r || (s === o[e].K && r === o[n].K)) && ((k.has(n) && k.has(e)) || (t = !0), k.add(n), k.add(e));
            }
          if (!t) break;
        }
        for (let t = 0; t < o[h]; ++t) {
          const i = o[t];
          if (k.has(t)) {
            i.ink = 0n, i.dir = 4, i.wait = yt(i.wait, p + (e[C].collisionStunTurns ?? 1));
            if (r === i.K) return l - 8;
            continue;
          }
          const { to: f, dir: h } = b[t];
          if (f === r || (f === g && i.K === r)) return l - 8 - 0.4 * Pt(c);
          if (h >= 0 && c & s.bit(f)) return l - e[C][D] - 3;
          y && i.ink & s.bit(r) && ((l += n.Rt ? 2 : 6), (i.ink = 0n), (i.wait = p + e[C][q]));
          if (h < 0) continue;
          i.K = f, i.dir = p > i.wait ? h : 4;
          p > i.wait && (i.ink = e[R][f] === i.ship[T] ? 0n : i.ink | s.bit(f));
          const d = e[v].get(f);
          if (d && !(u & d.bit) && d.C < p) {
            u |= d.bit, n[v] & d.bit && (l -= 0.65 * e[E](d, p, a)), "wing" === d[M] && (i[I] = p + e[C][z][0]);
            if ("hourglass" === d[M] && e.mt) return l - 3;
          }
        }
        if (y) {
          c = e[R][r] === e.D ? 0n : c | s.bit(r);
          const t = e[v].get(r);
          if (t && !(u & t.bit) && t.C < p) {
            u |= t.bit, "wing" === t[M] && (a = p + e[C][z][0]);
            if ("hourglass" === t[M]) for (const t of o) e.wt & (1 << t[T]) && (t.wait = p + e[C][L][0]);
          }
        }
      }
    }
    return l;
  }

  ts(t, n) {
    const o = this;
    if (!n || t[A] || o.q - vt(t) < 3) return 0;
    const s = o.map, i = o.W.map((t, e) => t | ((n >> r(e * s.w)) & s.k));
    let c = 0;
    for (let r = 0; r < 4; ++r)
      for (const f of [(r + 1) % 4, (r + 3) % 4]) {
        o[B]();
        let l = { ...t, xt: n }, a = !1;
        const u = o.H > 0.4 ? 2 : 3;
        for (const [p, h] of [[r, u], [f, u], [dt[r], u + 1], [dt[f], u]]) {
          for (let r = 0; r < h; ++r) {
            const r = l;
            if (!(l = o[G](l, p))) break;
            l[A] && (a = !0);
            if (r[A] && !l[A]) {
              const [f, , a] = s.floodGain(i, r[A], o.X, !0), u = vt(l) - vt(t),
                p = ((f + o.Xt(a | n) - o.Xt(n)) * e.exp(-0.12 * (l.It - t.It) - 0.015 * (l.zt - t.zt))) / (1 + 0.16 * u);
              c = yt(c, p);
              break;
            }
          }
          if (!l || (a && !l[A])) break;
        }
      }
    return c;
  }

  cell(t) { return t.y * this.w + t.x; }

  control(t) {
    const n = this;
    if (!i.isNaN(n.Ct[t])) return n.Ct[t];
    const e = kt(n.nt[t], n.me[I]), o = n.pt.P[t], s = gt(1, yt(-1, (gt(40, o) - gt(40, e)) / 18)),
      r = n.map.d[t] / 4, c = n.map.u ? r : gt(1, n.map.m[t] / 13), f = 1.25 - 0.6 * n.J;
    return (n.Ct[t] = f * (1.1 * n.map.a[t] + 0.25 * (r + c) + 0.35 * s - 0.32 * n.map.g[t] - 0.4 * (r <= 0.25)));
  }

  itemBase(t, n, o) {
    const s = this, r = yt(0, s.q - n), i = s[C];
    if ("wing" === t) { const [t, e] = i[z]; return 4 * yt(0, gt(r, (t + e) / 2) - yt(0, o - n)); }
    if ("hourglass" === t) {
      let t = 0;
      const e = gt(r, (i[L][0] + i[L][1]) / 2);
      for (const o of s.G[K](0, i[O]))
        t += yt(0, e - yt(0, yt(o[P], o.stun) - n)) * (1.25 + 0.5 * (o === s.Y) + 0.035 * gt(20, o[A][h]));
      return t;
    }
    if ("saber" === t)
      return r < (i[Y] > 0 ? yt(i[Y], e.ceil(2500 / (s[S].tick ?? 200))) : 0) ? 0 : 0.8 * s.w * i.saberRows * (1 - s.own[h] / s.map.n);
    if (!s.jt.has(t)) {
      const n = "bomb" === t ? s.G[K](0, 1) : s.G,
        o = "bomb" === t ? (i.bombSize[0] + i.bombSize[1]) >> 1 : i.megaBombSize, r = (o - 1) >> 1;
      s.ss ??= s.G.map(t => { const n = []; for (let e = 0; e < s.map.n; ++e) s[R][e] === t[T] && n[m](e); return n; });
      let c = 0;
      for (let t = 0; t < n[h]; ++t) {
        const i = s.ss[t], f = n[t] === s.Y ? 1 : 0.53, l = yt(1, e.ceil(i[h] / 8));
        let a = 0, u = 0;
        for (let t = l >> 1; t < i[h]; t += l) {
          const n = s.map.x[i[t]] - r, e = s.map.y[i[t]] - r;
          for (let t = yt(0, e); t < gt(s.map.h, e + o); ++t)
            for (let e = yt(0, n); e < gt(s.w, n + o); ++e) {
              const n = t * s.w + e, o = s[R][n];
              o >= 0 && o !== s.D && !s.pt.L[n] && (a += f);
            }
          ++u;
        }
        c += a / yt(1, u);
      }
      s.jt.set(t, c);
    }
    return s.jt.get(t);
  }

  move(t, n, e = !0) {
    const o = this, s = o[$];
    (15 & s.nodes++) || o[B]();
    const { p: r, turn: i, t: f } = t, l = o.map;
    if (n === dt[t.At] || i > o.q) return null;
    const a = l[x](r, n);
    if (a < 0) return null;
    const u = l.bit(a);
    if (t[A] & u) return null;
    const p = o.et[l.y[a]], d = p >= i && (o[R][a] === o.D || c(t.xt & u));
    if (!d && t.vt >= o[Z]) return null;
    if (t[A] && t.Nt < i) return null;
    const m = o.pt, w = 2 * (i - 1) + f, g = 1 === i, y = i <= 2 && (m[k][w][a] || m._[w].has(r * l.n + a));
    if (g && (m.L[a] || (y && e))) return null;
    const b = d ? 0n : t[A] | u, K = d && t[A], P = K ? t.xt | t[A] : t.xt, T = 0 === f && i <= t[I] ? 1 : 0,
      S = b ? gt(t.Nt, p >= i ? p : mt) : mt;
    if (b && S <= i - T) return null;
    let N = m.P[a], O = i <= 2 && c(t[A] & m.j[w]);
    if (t.Pt && N >= t.Tt) {
      N = mt;
      for (let n = 0; n < o.z[h]; ++n) {
        const e = m.U[n][a];
        N = gt(N, t.Pt & (1 << n) && e > t.Tt ? e + yt(0, t.Lt - yt(t.Tt, o.Yt[n].wait)) : e);
      }
    }
    const G = b ? gt(t.ft, N) : mt, Y = K ? t.ft : gt(G, S), F = gt(t.St, Y - i);
    let U = t.It, j = t.zt;
    y && (U += g ? 2.5 : 0.55), O && (U += g ? 0.65 : 0.25), K && ((U += 0.13 * yt(0, i + 1 - Y)), p === i && (U += 0.25));
    if (b) { const t = gt(12, yt(0, i + 2 - Y)); j += t * (T ? 0.52 : 1), U += 0.034 * t; }
    let { items: V, Bt: _, wing: J, $t: H, Rt: X, Pt: W, Tt: Q, Lt: tt } = t;
    const nt = o[v].get(a);
    if (!o.is && nt && !(V & nt.bit) && (nt.C < i || (nt.C === i && !T))) {
      const t = (nt.values ??= []);
      _ += ("wing" === nt[M] ? o[E](nt, i, J) : (t[i] ??= o[E](nt, i, J))) / (1 + 0.026 * (i - 1)), V |= nt.bit;
      "wing" === nt[M] && yt(nt.ft, nt.C) >= i && (J = yt(J, i + o[C][z][0]));
      "hourglass" === nt[M] && nt.ft > i && o.wt && ((W = o.wt), (Q = i), (tt = i + o[C][L][0]));
    }
    if (i <= 7 && t[A])
      for (const [n, e] of o.Ut[i])
        if (!(t.Pt & (1 << e) && i <= t.Lt) && t[A] & l.bit(n)) { U += 0.75; break; }
    for (const t of o.Jt.get(a) ?? [])
      t.start >= i || i > t.end || H & (1 << t.i) || ((X += (0.48 * o[C][D]) / (1 + 0.14 * i)), (H |= 1 << t.i));
    const et = o.rt.get(a);
    if (et)
      for (const t of et)
        if (!(H & (1 << t))) {
          const n = o.z[t];
          if (i > o.Yt[t].close) continue;
          X += (o[C][D] + 0.65 * n[A][h] + 0.55 * o[C][q]) / (1 + 0.52 * (i - 1)), H |= 1 << t;
        }
    const ot = t.Mt + n;
    s.depth = yt(s.depth, ot[h]);
    const st = t.Et + (4 !== t.At && t.At !== n), rt = K ? yt(t.Ot, t.vt + 1) : t.Ot,
      it = b ? yt(t.deep, gt(16, o.Z[a])) : t.deep, ct = b ? yt(t.a, l.a[a]) : t.a, ft = t[A] ? (t.anchor ?? o.bt) : r;
    return {
      anchor: ft,
      arc: t.arc + (b || K ? (l.x[r] - l.x[ft]) * (l.y[a] - l.y[r]) - (l.y[r] - l.y[ft]) * (l.x[a] - l.x[r]) : 0),
      p: a, At: n, Mt: ot, trail: b, xt: P, turn: i + !T, t: T, wing: J, vt: d ? 0 : t.vt + 1,
      St: F, It: U, zt: j, ft: G, Nt: S, items: V, Bt: _, $t: H, Rt: X, Et: st, Ot: rt,
      deep: it, a: ct, Pt: W, Tt: Q, Lt: tt
    };
  }

  gain(t) {
    const n = this;
    return t ? (n._t.has(t) || (n[B](), n._t.set(t, n.map.floodGain(n.W, t, n.X, !0))), n._t.get(t)) : [0, 0, 0n];
  }

  walk(t, n) {
    for (let e = 0; e < n[h]; ++e) if (!(t = this[G](t, i(n[e])))) return null;
    return t;
  }

  legal(t, n) {
    const e = this;
    if (!t || t[h] > (e.me[I] ? 2 : 1)) return !1;
    let o = e.kt;
    for (let s = 0; s < t[h]; ++s) {
      const r = i(t[s]);
      if (!i.isInteger(r) || r < 0 || r > 3 || !(o = e[G](o, r, n))) return !1;
    }
    return !((o[A] && o.Nt <= 1) || (n && 1 === t[h] && e.pt.cut[1][o.p]));
  }

  returnPath(t, n = 144, e = !0) { return this[F](t, -1, n, e); }

  frontier() {
    const n = this;
    if (n.kt[A] || 0 !== n.ot) return [];
    if (n.ns) return n.ns;
    const e = new Rt, o = new t, s = [];
    for (e[m](0, n.kt); e[h] && o.size < 95 && s[h] < 28; ) {
      const t = e.pop(), r = 5 * t.p + t.At;
      if (o.has(r)) continue;
      o.add(r);
      if (t.Mt[h] > 10) continue;
      const i = [];
      let c = 0;
      for (let e = 0; e < 4; ++e) {
        const o = n.map[x](t.p, e);
        o >= 0 && e !== dt[t.At] && n[R][o] !== n.D && (i[m](e), (c += n[U](o)));
      }
      i[h] && s[m]([c / i[h] + 0.13 * gt(10, n.pt.P[t.p]) + 0.2 * i[h] - 0.3 * vt(t) - 2 * t.It, t, i]);
      for (let s = 0; s < 4; ++s) {
        const r = n.map[x](t.p, s);
        if (r < 0 || n[R][r] !== n.D || o.has(5 * r + s)) continue;
        const i = n[G](t, s);
        i && e[m](i.Mt[h] + 4 * i.It + 0.35 * n.map.g[r], i);
      }
    }
    return (n.ns = s.sort((t, n) => n[0] - t[0]));
  }

  *sweep(t) {
    const n = this, o = yt(2, e.round(n.F / 4)),
      s = [[gt(14, o + xt(n.pt.P[n.K] / 5), o + xt(n.q / 12)), o], [o, o], [o + 3, o - 1], [o + 2, o + 2], [o - 2, o + 3], [o - 2, o + 1], [o - 3, o - 3], [o + 5, o]];
    (n.q < 8 || n.pt.P[n.K] < 8) && s.unshift([2, 3], [3, 4]);
    for (const [, e, o] of t[K](0, 6))
      for (const t of o) {
        let o = e.p, s = 0;
        for (; s++ < gt(24, n[Z]) && ((o = n.map[x](o, t)), !(o < 0)); )
          if (n[R][o] === n.D) {
            if (s >= 3 && n.pt.P[e.p] > vt(e) + n[j](e, s) - 2) {
              let o = e;
              for (let e = 0; e < s && o; e++) o = n[G](o, t);
              o?.xt && !o[A] && (yield o);
            }
            break;
          }
      }
    for (const [e, o] of s)
      for (const [, s, r] of t[K](0, 5))
        for (const t of r)
          for (const r of [(t + 1) % 4, (t + 3) % 4]) {
            let i = s;
            for (const [s, c] of [[t, yt(2, e)], [r, yt(2, o)], [dt[t], yt(2, e) + 1], [dt[r], yt(2, o)]]) {
              for (let t = 0; t < c && ((i = n[G](i, s)), i && !i.xt); ++t);
              if (!i || i.xt) break;
            }
            i?.xt && !i[A] && (yield i);
          }
  }

  *beam(n, e = r.F + 8, s = 5) {
    const r = this, c = r.map, f = o.from({ length: 3 }, () => new Tt(2)), l = o.from({ length: 3 }, () => new Tt(2));
    let a = n.map(t => ({ f: t, bt: r.bt, area: 0 }));
    const u = gt(e, r.q + gt(r.q, r.me[I]), r[Z] + 1), p = t => (t < 0.61 * r.F ? 0 : t < 0.9 * r.F ? 1 : 2),
      d = (c.os ??= { es: rt(8 * c.n), index: rt(8 * c.n), epoch: 0 });
    for (let n = 0; n < u && a[h]; ++n) {
      r[B]();
      const e = o.from({ length: 3 }, () => new Tt(s)), y = [], b = ++d.epoch;
      for (const { f: t, bt: n, area: e } of a)
        for (let o = 0; o < 4; ++o) {
          const s = r[G](t, o);
          if (!s) continue;
          const l = s.p, a = r.Z[l], u = t[A] ? n : t.p,
            w = e + (c.x[t.p] - c.x[u]) * (c.y[l] - c.y[u]) - (c.y[t.p] - c.y[u]) * (c.x[l] - c.x[u]),
            x = s[A] ? s.vt + a : s.Ot, k = p(x), v = vt(s) + r[j](s, a);
          if (s[A] && (x > r[Z] + 1 || v > r.q || s.Nt < v)) continue;
          const M = yt(0, v - s.ft),
            K = 0.43 * bt(w) + 0.8 * s.vt + 1.5 * s.deep + 3 * r[U](l) + 0.55 * s.Bt + 0.64 * s.Rt -
              0.22 * v - 1.8 * s.It - 0.48 * M - 0.23 * (1 - r.H) * s.Et;
          if (!s[A]) { s.xt && f[k].offer(s, K); continue; }
          const I = 8 * l + 2 * o + i(w >= 0), P = { f: s, bt: u, area: w, score: K, hs: k };
          d.es[I] !== b ? ((d.es[I] = b), (d[T][I] = y[h]), y[m](P)) : K > y[d[T][I]][g] && (y[d[T][I]] = P);
        }
      for (const t of y) e[t.hs].offer(t, t[g]);
      a = [];
      const x = new t, k = [0, 0, 0];
      for (const t of e)
        for (const { f: n } of t[w]) {
          const t = n.f, e = 8 * ((c.x[t.p] >> 2) + c.w * (c.y[t.p] >> 2)) + 2 * i(t.Mt[0]) + i(n[N] >= 0), o = 8 * n.hs * c.n + e;
          (k[n.hs] >= 2 && x.has(o)) || (x.add(o), ++k[n.hs], a[m](n));
        }
      if (n % 3 == 1) for (const t of e) { const n = t[w][0]?.f; n && l[n.hs].offer(n.f, n[g]); }
      for (const t of f) { for (const { f: n } of t[w]) yield n; t[w][h] = 0; }
      if (n % 6 == 4 || n + 1 === u)
        for (const t of l) {
          const n = t[w][0]?.f;
          t[w][h] = 0;
          if (!n) continue;
          const e = r[V](n, c.u ? 28 : 45);
          e?.xt && !e[A] && (yield e);
        }
    }
  }

  escape() {
    const t = this, n = t.map;
    if (n.u || (!n.g[t.K] && n.d[t.K] > 2)) return [];
    const e = [];
    for (let o = 0; o < n.n; ++o) {
      const s = t.nt[o];
      s < 2 || s > 18 || n.d[o] < 3 || s + t.Z[o] > gt(t[Z] - t.kt.vt + 1, t.q + gt(t.q, t.me[I])) || e[m](o);
    }
    const o = new Ct(t), s = [];
    for (const r of qt(e, 3, e => (n.m[e] + 4 * t[U](e)) / (3 + t.nt[e]) - 0.1 * t.Z[e])) {
      const n = o.guide(t.kt, r, 100);
      if (!n) continue;
      const e = n[A] ? t[V](n, 110) : n;
      e?.xt && !e[A] ? s[m](e) : !n[A] && n.Mt && s[m](n);
    }
    return s;
  }

  *pursue(t = 3) {
    const e = this, o = new n;
    for (const [t, n] of e[v]) {
      const s = e.nt[t];
      if (s > ("saber" === n[M] ? 40 : 28) || e.Z[t] === mt) continue;
      const r = yt(1, n.C, kt(s, e.me[I])), i = e[E](n, r, e.me[I]) / (r + 0.35 * e.Z[t] + 3) - 0.08 * yt(0, r - e.pt.P[t]);
      i > yt(0.1, o.get(n.i)?.r ?? 0) && o.set(n.i, { cell: t, item: n, r: i });
    }
    for (const [t, n] of e.rt) {
      const s = e.nt[t], r = n[0];
      if (s > 5 || e.Z[t] === mt) continue;
      const i = (e[C][D] + 0.65 * e.z[r][A][h]) / (s + 0.34 * e.Z[t] + 2), c = -r - 1;
      i > (o.get(c)?.r ?? 0) && o.set(c, { cell: t, index: r, r: i });
    }
    for (const [t, n] of e.Jt)
      for (const { i: s, start: r, end: i } of n) {
        const n = kt(e.nt[t], e.me[I]);
        if (n <= r || n > i) continue;
        const c = (0.62 * e[C][D]) / (n + 0.34 * e.Z[t] + 1), f = -1 - s;
        c > (o.get(f)?.r ?? 0) && o.set(f, { cell: t, index: s, r: c });
      }
    for (const n of qt(o.values(), t, t => t.r)) {
      const { cell: t, item: o, index: s } = n;
      if (t === e.K) continue;
      let r = e[F](e.kt, t, e.map.u ? 56 : 88, !0, !1, o);
      if (r && (o ? r[v] & o.bit : r.$t & (1 << s))) {
        if (r[A]) {
          const t = e[V](r, 80);
          t && (yield t);
          1 === vt(r) && r.Bt && r.ft > 1 && r.Nt > 1 && (yield r);
        } else yield r;
      }
    }
  }

  evaluate(t, n) {
    const o = this;
    if (!t) return -mt;
    if (!n && t.rs) return t.rs[0];
    const s = vt(t), r = t[A] ? o[j](t, o.Z[t.p]) : 0;
    if (s + r > o.q || (t[A] && t.Nt < s + r)) return -mt;
    const [i, c] = n ?? o.gain(t.xt), f = s + r, l = yt(0, o.V - f), u = t.Ot || t.vt, p = o[U](t.p) - o[U](o.K),
      d = t.zt + 0.43 * r * yt(0, f - t.ft), m = 1 + 0.3 * (o.leading > 0 && o.J > 0.75), w = o.dt,
      g = w && u && !(t[v] & w.bit) && f >= w[a] && s - kt(u, o.me[I]) <= w[a] ? 0.1 + 0.012 * gt(12, u) : 0,
      y = yt(0, 1 - o.own[h] / 36), b = e.exp(-m * (0.092 * t.It + 0.011 * d + 0.026 * yt(0, -t.St) + g));
    let k = 0;
    for (let n = 0; n < 4; ++n) {
      const e = o.map[x](t.p, n);
      e >= 0 && n !== dt[t.At] && o[R][e] !== o.D && !(t.xt & o.map.bit(e)) &&
        (k += 0.45 + 0.55 * gt(1, yt(0, o.pt.P[e] - f) / 10));
    }
    const M = yt(0, 1 - bt(u - o.F) / o.F), K = yt(0, t.a - o.kt.a),
      P = gt(9, t.deep) * (0.42 - 0.16 * o.H) + (4.5 + 8 * (1 - o.J)) * K + 2.65 * p + 0.8 * k +
        (i > 0 ? 0.9 * (gt(24, o.map.ut[o.K]) - gt(24, o.map.ut[t.p])) : 0),
      z = gt(10, l) * (0.24 + 0.19 * k) * gt(1, (o.q - f) / 8),
      T = (1 - b) * (0.74 * o[C][D] + 0.44 * gt(o[C][q], o.q - s) + 0.22 * o.kt.vt),
      Z = i + (null != n?.[2] ? o.Xt(n[2]) + 0.12 * c : 0.56 * c),
      S = (2.7 + 5 * (1 - o.H) * (1 - y)) * M, $ = 1 / (1 + (0.024 + 0.044 * y) * f),
      N = (0.12 + 0.18 * y) * s + 0.185 * r + (0.11 - 0.075 * o.H) * t.Et,
      O = (b * ($ * (Z + P + S) + z) + (0.75 + 0.25 * b) * t.Bt + b * t.Rt - T - N) / o.V;
    return (t.cs = b), n || (t.rs = [O, b]), O;
  }

  itemValue(t, n, e) {
    const o = this, s = yt(t.C, t.ft) - n, r = s >= 1 ? 1 : 0 === s ? 0.72 : yt(0.12, 0.56 + 0.12 * s), i = yt(0, 1 - bt(s) / 7);
    let c = 0;
    if ("hourglass" === t[M]) o.mt && (c = 0.9 * gt(o.q - n, o[C][L][1]) + 0.45 * o.kt.vt);
    else if ("megabomb" === t[M] || ("bomb" === t[M] && o.own[h] >= (o.G[1]?.[N] ?? 0))) {
      const n = "megabomb" === t[M] ? o[C].megaBombSize : o[C].bombSize[0];
      c = gt(o.own[h], 0.62 * n * n);
    }
    "wing" === t[M] && (c = 2 * gt(o.q - n, o[C][z][0]));
    "saber" === t[M] && (c = 0.45 * o.w * o[C].saberRows * gt(1, (o.own[h] / o.map.n) * 3));
    return r * (o.itemBase(t[M], n, e) + i * c * 0.68);
  }

  checkBudget() { const t = this; if (!t[$].fs && (t[$].nodes >= t[S][_] || f.now() >= t[$][J])) throw wt; }
  etaSteps(t, n) { return kt(n + t.t, yt(0, t[I] - t[a] + 1)) - t.t; }

  route(t, e, o, s = !0, r = !1, i = null) {
    const f = this;
    f[B]();
    const u = t => (e < 0 ? !t[A] && f[R][t.p] === f.D : i ? c(t[v] & i.bit) : t.p === e);
    if (u(t)) return t;
    const p = f.map, d = e < 0 ? f.Z : null;
    let w = null;
    if (e < 0) {
      if (!p.u || d[t.p] <= 2) { const t = p.Q; w = t.st ??= p.directed(f.own, "home"); }
    } else if (!p.u) {
      if (i) {
        const t = (p.ls ??= new n), e = i.ct.join(",");
        w = t.get(e);
        if (!w) w = p.directed(i.ct, "pickup", 48)[K](), t.size >= 24 && t.delete(t.keys()[x]().value), t.set(e, w);
      } else w = p.directed([e], "goal", 48);
    }
    const y = t => (w ? w[5 * t.p + t.At] : d ? d[t.p] : bt(p.x[t.p] - p.x[e]) + bt(p.y[t.p] - p.y[e])), b = y(t);
    if (b === mt) return null;
    const k = new Rt, M = new n;
    for (k[m](b, t); k[h] && o-- > 0; ) {
      const n = k.pop();
      if (u(n)) return n;
      if (!(n.Mt[h] - t.Mt[h] >= 48))
        for (let e = 0; e < 4; ++e) {
          const o = f[G](n, e, s);
          if (!o || (r && n[A] && !o[A])) continue;
          const c = u(o) ? 0 : y(o);
          if (c === mt || vt(o) + f[j](o, c) > f.q) continue;
          if (o[A] && o.vt + f.Z[o.p] > f[Z] + 1) continue;
          const d = 2 * (5 * o.p + o.At) + o.t, w = o.Mt[h] - t.Mt[h] + 2.2 * o.It + 0.055 * (o.zt - t.zt) + 0.08 * o.Et;
          let b = M.get(d);
          b || M.set(d, (b = []));
          const x = b.find(t => t[A] === o[A] && t[a] === o[a] && t[v] === o[v]),
            K = { trail: o[A], turn: o[a], items: o[v], score: w };
          if (x) { if (x[g] <= w) continue; l.assign(x, K); }
          else if (b[h] < 3) b[m](K);
          else { const t = b.reduce((t, n) => (t[g] > n[g] ? t : n)); if (t[g] <= w) continue; l.assign(t, K); }
          const I = i ? yt(0, i.C - vt(o) - f[j](o, c)) : 0;
          k[m](w + 1.13 * c + I + (p.g[o.p] ? 0.12 : 0), o);
        }
    }
    return null;
  }
}

class Ct {
  constructor(t) { this.c = t, this.map = t.map, this.kt = t.kt; }
  step(t, n) { return this.c[G](t, n); }
  replay(t) { return this.c.walk(this.kt, t); }
  distance(t, n) { const e = this; return bt(e.map.x[t] - e.map.x[n]) + bt(e.map.y[t] - e.map.y[n]); }
  score(t) { return this.c[H](t); }
  guide(t, n, e, o = null, s = !1) { return this.c[F](t, n, e, !0, s); }
  value(t, n) { return t ? [this.c[H](t, n), t.rs?.[1] ?? t.cs ?? 0] : [-mt, 0]; }

  *propose() {
    const t = this.c;
    if (this.kt[A] || t.ot) return;
    const n = t.frontier();
    yield* t.sweep(n);
    yield* t.beam([this.kt, ...n[K](0, 5).map(t => t[1])], t.F + 8, t[S].deeper ? 8 : 6);
  }

  close(t, n = 60) {
    const e = t[A] ? this.c[V](t, n) : t;
    return e?.xt && !e[A] ? e : null;
  }

  *returns(t = n.close(n.kt, 132)) {
    const n = this, o = n.c;
    t && (yield t);
    if (!n.kt[A] || o.yt <= 1 || n.kt.vt >= o[Z]) return;
    for (let s = 0; s < 4; ++s) {
      let r = n.kt;
      const i = yt(3, gt(7, e.round((o.F - n.kt.vt) / 3)));
      for (let e = 1; e <= i && ((r = n.step(r, s)), r); ++e) {
        if (!r[A] || 1 === e || 3 === e || e === i) {
          const o = n.close(r, 1 === e ? 45 : 28);
          o && o.Mt !== t?.Mt && (yield o);
        }
        if (!r[A]) break;
      }
    }
  }

  *inward() {
    const n = this, e = n.c, o = n.map, s = o.core(), r = s[e.K];
    if (r < 1 || r === mt || e.J > 0.65) return;
    const i = o[b]([e.K], mt, (o.us ??= rt(o.n))), c = yt(r + 1, xt(gt(o.w, o.h) / 4)), f = new t;
    for (const t of [0.68, 1, 0.47]) {
      const l = c * t;
      let a = -1 / 0, u = -1;
      for (let t = 0; t < o.n; ++t) {
        if (s[t] >= r || i[t] < 3 || e[R][t] === e.D || f.has(t) || kt(i[t] + e.Z[t] + 2, e.me[I]) > e.q) continue;
        const n = 1.7 * (r - s[t]) - 2.05 * bt(l - i[t]) + o.a[t] + 0.08 * gt(20, e.pt.P[t]);
        n > a && ((a = n), (u = t));
      }
      if (u < 0) continue;
      f.add(u);
      const p = n.guide(n.kt, u, 100, null, !0);
      if (p?.[A])
        for (const t of [(p.At + 1) % 4, (p.At + 3) % 4]) {
          let e = p;
          const o = yt(3, xt(0.65 * l));
          for (let s = 1; s <= o; ++s) {
            const r = n.step(e, t);
            if (!r) break;
            e = r;
            if (3 === s || s === o || !e[A]) { const t = n.close(e, 85); t && (yield t); }
            if (!e[A]) break;
          }
        }
    }
  }
}

const Nt = 5, Ot = 36, Bt = 28, Dt = 4;

class Et {
  constructor(t, o, s) {
    const r = this;
    r.w = t, r.h = o, r.D = s, r.as = null, r.ps = e.ceil(t / 8), r.ds = rt(r.ps * e.ceil(o / 8)), r.ws = rt(t * o);
    r.ys = new n, r.gs = [], r.bs = 0, r.ks = rt(gt(t * o, 384)), r.heap = new Rt, r.As = new n, r[F] = null, r.Ms = 0;
  }

  observe(t) {
    const n = this, e = t[R], o = n.as;
    if (!o) return void (n.as = e[K]());
    const s = 48 + n.D;
    for (let r = 0; r < n.h; ++r) {
      const i = e[r], c = o[r];
      if (i === c) continue;
      o[r] = i;
      const f = (r >> 3) * n.ps;
      for (let e = 0; e < n.w; ++e) {
        const o = c[d](e), l = i[d](e);
        if (o === l) continue;
        n.ds[f + (e >> 3)] = t[a] + 1;
        const u = r * n.w + e;
        l === s ? (n.ys.delete(u), (n.ws[u] = 0)) : o === s && (n.ys.set(u, t[a]), (n.ws[u] = 0));
      }
    }
  }

  groupLosses(t) {
    const n = this, { ys: e, ks: o, ws: s } = n, r = t.map, i = t.s[a];
    if (e.size < 5) return;
    let c = 512;
    for (const [t, l] of e) {
      if (c < 5 || f.now() >= n[J]) break;
      e.delete(t), --c;
      if (i - l > Ot) continue;
      let a = 1, u = l;
      o[0] = t;
      for (let t = 0; t < a && c && a < o[h] && (31 & ~t || !(f.now() >= n[J])); ++t) {
        const n = o[t];
        for (let t = 0; t < 4 && c && a < o[h]; ++t) {
          const s = r[x](n, t), f = e.get(s);
          void 0 !== f && (e.delete(s), --c, i - f > Ot || ((o[a++] = s), (u = yt(u, f))));
        }
      }
      if (a < 5) continue;
      const p = ++n.bs;
      let d = r.w, w = r.h, g = 0, y = 0;
      for (let t = 0; t < a; ++t) {
        const n = o[t];
        s[n] = p, d = gt(d, r.x[n]), g = yt(g, r.x[n]), w = gt(w, r.y[n]), y = yt(y, r.y[n]);
      }
      n.gs[m]({ id: p, age: u, ct: o[K](0, a), vs: { x0: d, x1: g, y0: w, y1: y }, tt: -1 }), n.Ms = i;
    }
    n.gs[h] > 12 && (n.gs.sort((t, n) => (n[N] ?? n.ct[h]) - (t[N] ?? t.ct[h]) || n.age - t.age), (n.gs[h] = 12));
  }

  refresh(t, n) {
    const e = this, { x0: s, x1: r, y0: i, y1: c } = n.vs, f = t.map;
    let a = 0;
    for (let t = yt(0, i - 1) >> 3; t <= gt(f.h - 1, c + 1) >> 3; ++t)
      for (let n = yt(0, s - 1) >> 3; n <= gt(f.w - 1, r + 1) >> 3; ++n) a = yt(a, e.ds[t * e.ps + n]);
    if (n.tt === a) return;
    const u = (n.rows ??= o(c - i + 1)), p = (n.live ??= []);
    p[h] = 0, u[y](0n);
    let d = 0, w = 0, g = r, b = s, k = c, v = i, M = !0;
    for (const o of n.ct) {
      if (e.ws[o] !== n.id) continue;
      const s = f.x[o], r = f.y[o];
      p[m](o), u[r - i] |= f.v[s], ++d, w += t[R][o] >= 0;
      if (M)
        for (let s = 0; s < 4; ++s) {
          const r = f[x](o, s);
          if (r < 0 || (t[R][r] !== t.D && e.ws[r] !== n.id)) { M = !1; break; }
        }
      g = gt(g, s), b = yt(b, s), k = gt(k, r), v = yt(v, r);
    }
    l.assign(n, { tt: a, area: d, xs: w, q: g, right: b, top: k, bottom: v, Ss: M });
  }

  rank(t, n) {
    const o = [];
    for (const s of this.gs) {
      if (f.now() >= this[J]) break;
      this.refresh(t, s);
      if (s[N] < 5) continue;
      let r = 0, i = -1;
      const c = e.ceil(s.live[h] / 36);
      for (let e = 0; e < s.live[h]; e += c) {
        const o = s.live[e], c = t.Z[o], f = t.nt[o] + c;
        if (f > n || t.kt.vt + c > t[Z] + 1) continue;
        const l = yt(1, kt(f, t.me[I]));
        if (t.et[t.map.y[o]] <= l) continue;
        const a = 1 / (1 + 0.08 * yt(0, l + 1 - t.pt.P[o])),
          u = ((gt(s[N], 72) + 0.6 * gt(s.xs, 72)) * (t[R][o] === t.Y?.[T] ? 1.3 : 1) * a) / (l + 3 + 0.12 * c);
        u > r && ((r = u), (i = o));
      }
      i >= 0 && o[m]({ Is: s, point: i, r });
    }
    return o.sort((t, n) => n.r - t.r)[K](0, 3);
  }

  ideas(n, e, o) {
    const s = n.map, r = [];
    for (const { Is: i, point: c, r: f } of e) {
      const e = s.x[c], l = s.y[c], a = new t,
        u = yt(i.q, e - 7), p = gt(i.right, e + 7), h = yt(i.top, l - 7), d = gt(i.bottom, l + 7),
        w = [[u, h], [p, h], [p, d], [u, d]].map(([t, e]) => {
          let r = -1, c = mt;
          for (let f = yt(h, e - 2); f <= gt(d, e + 2); ++f)
            for (let l = yt(u, t - 2); l <= gt(p, t + 2); ++l) {
              const a = f * s.w + l;
              if (this.ws[a] !== i.id || n.nt[a] + n.Z[a] > o) continue;
              const u = 3 * (bt(t - l) + bt(e - f)) + 0.04 * n.nt[a];
              u < c && ((r = a), (c = u));
            }
          return r;
        }),
        g = (t, e = t) => {
          if (t < 0 || e < 0) return;
          const c = bt(s.x[t] - s.x[e]) + bt(s.y[t] - s.y[e]), l = n.nt[t] + c + n.Z[e];
          if (l > o) return;
          const u = t * s.n + e;
          if (a.has(u)) return;
          a.add(u);
          const p = kt(l, n.me[I]), h = gt(n.pt.P[t], n.pt.P[e]) - p, d = gt(6, yt(n.Z[t], n.Z[e])),
            w = c ? (c + 1) * (d + 0.35) : 3 + 0.62 * d * d, g = i.Ss ? i[N] : gt(i[N], w),
            y = (g + (0.28 * i.xs * g) / i[N]) / ((p + 3) * (1 + 0.1 * yt(0, 1 - h)));
          r[m]({ Is: i, Ns: t, Bs: e, score: y + 0.1 * f });
        };
      g(c);
      for (let t = 0; t < 4; ++t) { const e = s[x](n.K, t); this.ws[e] === i.id && t !== dt[n.kt.At] && g(e); }
      for (let t = 0; t < 4; ++t) g(w[t]), g(w[t], w[(t + 1) % 4]), g(w[t], w[(t + 3) % 4]);
    }
    return r.sort((t, n) => n[g] - t[g])[K](0, 4);
  }

  search(t, n, e, o, s) {
    const r = this;
    if (!n || n.xt || n.p === e) return n;
    const { heap: i, As: c } = r, l = t.map, a = e < 0 ? n => t.Z[n] : t => bt(l.x[t] - l.x[e]) + bt(l.y[t] - l.y[e]);
    i.o[h] = 0, i.e = 0, c.clear(), i[m](a(n.p), n);
    let u = 58;
    for (; i[h] && u-- && r.$s < 480 && (7 & r.$s || !(f.now() >= r[J])); ) {
      ++r.$s;
      const n = i.pop();
      if (n.xt || n.p === e) return n;
      if (!(n.Mt[h] + a(n.p) > o))
        for (let r = 0; r < 4; ++r) {
          const f = l[x](n.p, r);
          if (f < 0 || l.x[f] < s.x0 || l.x[f] > s.x1 || l.y[f] < s.y0 || l.y[f] > s.y1) continue;
          const u = t[G](n, r);
          if (!u || (e >= 0 && u.xt)) continue;
          u[I] = n[I];
          const d = t.Z[f], w = u.Mt[h], g = kt(w + d, t.me[I]);
          if (w + d > o || u.vt + d > t[Z] + 1 || (u[A] && u.ft + 5 < g)) continue;
          const y = u.xt ? 0 : a(f);
          if (w + y > o) continue;
          const b = `${f}/${r}/${u[A][p](16)}`, k = w + 1.6 * u.It + (u[A] ? 0.03 * u.vt : 0);
          k >= (c.get(b) ?? mt) || (c.set(b, k), i[m](k + 1.1 * y, u));
        }
    }
    return null;
  }

  capture(t, n) {
    if (f.now() >= this[J]) return null;
    const [e, , o] = t.gain(n), s = [];
    let r = o;
    for (let n = 0; r; ++n, r >>= t.map.A) { const e = r & t.map.k; e && s[m]([n, e, Pt(e)]); }
    return { area: e, rows: s, land: o };
  }

  value(t, n, e, o) {
    if (!e?.xt || e[A] || f.now() >= this[J]) return 0;
    const s = this.capture(t, e.xt);
    if (!s?.[N]) return 0;
    const i = vt(e), { y0: c } = o.vs;
    let l = s[N], a = 0, u = 0, p = 0, h = s.land;
    for (let n = 0; n < t.map.h; ++n) if (t.et[n] < i && t.W[n]) return 0;
    for (const [n, e, f] of s.rows) {
      if (t.et[n] < i) return 0;
      if (t.et[n] <= gt(i + 1, t.q)) { l -= f, h &= ~(e << r(n * t.w)); continue; }
      a += Pt(e & t.X[n]);
      const s = e & (o.rows[n - c] ?? 0n);
      u += Pt(s);
      for (const e of zt(s)) p += t.pt.P[n * t.w + e] <= i + 2;
    }
    if (u < 5) return 0;
    const [d, m] = n.value(e, [l - 0.22 * p, a, h]);
    return m >= 0.56 ? d + (0.1 * u * m) / t.V : 0;
  }

  select(n, e) {
    const o = this, s = o[F];
    o[F] = null;
    const r = n.s[a], c = gt(Bt, n.q + gt(n.q, n.me[I]));
    if (c < 2 || (o.ys.size < 5 && !o.gs[h])) return null;
    o[J] = gt(n[$][J], f.now() + gt(4, 0.17 * n[S].maxMs)), o.$s = 0;
    if (f.now() >= o[J]) return null;
    o.gs = o.gs[u](t => r - t.age <= Ot && (void 0 === t[N] || t[N] >= 5)), o.groupLosses(n);
    const l = s?.[a] === r - 1 && s.end === n.K && s.At === n.kt.At && o.gs.includes(s.Is);
    if (!l && (r < o.Ms || !o.gs[h])) return null;
    const p = new Ct(n), d = n.me[I] ? 2 : 1, m = e?.xt ? p.value(e, n.gain(e.xt))[0] : e ? n[H](e) : 0;
    if (l && s.Mt[h] <= c) {
      o.refresh(n, s.Is);
      let t = n.kt;
      for (const n of s.Mt) if (((t = p.step(t, i(n))), !t || t.xt)) break;
      if (t?.Mt && o.value(n, p, t, s.Is) > yt(0.12, 1.02 * m + 0.02) && n[X](t.Mt[K](0, d), !0) && f.now() < o[J])
        return { f: t, Is: s.Is };
    }
    if (r < o.Ms || f.now() >= o[J]) return null;
    o.Ms = r + 3;
    const w = o.rank(n, c);
    if (!w[h]) return null;
    let g = null, y = yt(0.12, 1.08 * m + 0.08), b = null, x = -1 / 0;
    const k = new t;
    for (const { Is: t, Ns: s, Bs: r } of o.ideas(n, w, c)) {
      if (f.now() >= o[J] || o.$s >= 480) break;
      const { x: i, y: l } = n.map,
        a = { x0: gt(i[n.K], i[s], i[r]) - 5, x1: yt(i[n.K], i[s], i[r]) + 5, y0: gt(l[n.K], l[s], l[r]) - 5, y1: yt(l[n.K], l[s], l[r]) + 5 };
      let u = o.search(n, n.kt, s, c, a);
      u = o.search(n, u, r, c, a), u = o.search(n, u, -1, c, a);
      const p = u?.Mt + "/" + t.id;
      if (!u?.Mt || u.Mt === e?.Mt || k.has(p)) continue;
      k.add(p);
      const h = n[H](u, [yt(u.Ot, 0.5 * bt(u.arc)), 0]);
      h > x && ((x = h), (b = { f: u, Is: t }));
    }
    b && o.value(n, p, b.f, b.Is) > y && n[X](b.f.Mt[K](0, d), !0) && (g = b);
    return f.now() < o[J] ? g : null;
  }
}

class Lt {
  constructor(t = {}) {
    const n = this;
    n[S] = { mode: pt, maxNodes: 1e4, tick: 200, ...t }, n.plan = "", n.Rs = -mt, n[W] = -1, n[Q] = -1, n.Es = [], n[tt] = "stay", n[M] = "stay", n.map = null;
  }

  visitCount(t) { let n = 0; for (const e of this.Es) n += e === t; return n; }
  save(t, n, e = !0) { this.zs = { f: t, score: n, strict: e }; }

  base(n, e) {
    const o = this, s = n.me[I] ? 2 : 1, r = new t, i = o.zs?.f;
    let f = null, l = null;
    const u = (t, e = 0) => {
      if (!t?.Mt || r.has(t.Mt)) return;
      r.add(t.Mt);
      if (!n[X](t.Mt[K](0, s), !0)) return;
      const i = t.xt ? yt(t.Ot - 1, 0.5 * bt(t.arc) + 0.5 * t.Ot) : 0,
        c = n[H](t, t.xt && (!n.map.u || t.Ot > 12) ? n.gain(t.xt) : [i, 0]);
      if (c <= -mt) return;
      let a = c + e;
      if (n.kt[A] && l?.xt && !l[A] && t !== l) {
        const e = vt(t) - vt(l), o = t.Bt - l.Bt;
        e > 0 && o < 8 && (a -= ((0.55 + 0.65 * (n.own[h] < 30)) * e) / n.V);
      }
      t.xt || t.Bt || t.Rt || (a -= 0.075 * o.visitCount(t.p));
      o.Os.offer({ f: t, bias: a - c }, a);
      a > (f?.[g] ?? -mt) && ((f = { f: t, score: a }), o.save(t, a));
    };
    l = o.plan && n.walk(n.kt, o.plan), l && !l[A] && u(l, n.kt[A] ? 0.11 : 0.045);
    const p = c(n.kt[A] || n.ot), d = n.kt[A] && (n.yt <= 1 || n.kt.vt >= n[Z]), m = p ? n[V](n.kt, 120) : null;
    if (p) {
      u(m);
      if (d && m && f?.f === m && 1 === vt(m)) return (o[M] = "emergency"), m;
    }
    const w = l === f?.f && l?.xt && l.Mt[h] >= 3 && l.cs >= 0.76 && n.s[a] - o.Rs < (n.kt[A] ? 4 : 3) && (!n.kt[A] || n.yt > vt(l));
    for (const t of n.pursue(w ? 1 : 3)) u(t);
    if (w) return f.f;
    o.Rs = n.s[a];
    if (p) {
      if (!d) {
        for (const t of e.returns(m)) u(t);
        if (!n.kt[A] || !f || f[g] < 0.85 || n.kt.vt < 0.62 * n.F)
          for (const t of n.beam([n.kt], yt(6, n.F + 6 - n.kt.vt), 4)) u(t);
        if (!f) for (const t of n.escape()) u(t);
      }
    } else {
      const t = n.frontier();
      for (const [, n] of t[K](0, 6)) u(n, -0.12);
      if (n.H > 0.25) for (const t of n.escape()) u(t);
      for (const t of e.propose()) u(t);
      if (n[S].strategy) for (const t of e.inward()) u(t);
    }
    const y = n[v].get(n.K);
    return 1 === y?.C && !p && n.pt.P[n.K] > 1 && n[E](y, 1, n.me[I]) / n.V > (f?.[g] ?? 0) + 0.22
      ? ((o.Ps = !0), null)
      : f && (f[g] > 0 || p) ? f.f : i;
  }

  fallback(t, n) {
    const e = t.kt[A] || t.ot;
    for (const o of [!0, !1]) {
      const s = [];
      for (let e = 0; e < 4; ++e) {
        const r = t[G](t.kt, e, o);
        if (r) {
          t[X](r.Mt, o) && s[m](r);
          if (2 === n) for (let n = 0; n < 4; ++n) { const e = t[G](r, n, o); e && t[X](e.Mt, o) && s[m](e); }
        }
      }
      if (!s[h]) continue;
      if (!o && !e && t.pt.P[t.K] > 1) return null;
      const r = At(s, n =>
        3 * c(n.xt) - 0.65 * gt(24, t.Z[n.p]) - 3.2 * n.It + 0.25 * gt(10, t.pt.P[n.p]) + 0.4 * t[U](n.p) + 0.28 * n.Rt -
        (e ? 0 : 0.95 * gt(32, t.map.Q.it[n.p]) + 0.24 * gt(30, t.map.ut[n.p])) - 0.27 * this.visitCount(n.p) + 0.1 * n.Mt[h]
      );
      return this.save(r, -mt, o), r;
    }
    return null;
  }

  choose(t) { return this.base(t, new Ct(t)); }

  observeRecovery(t, n, e) {
    const o = this;
    !1 !== o[S][nt] &&
      ((o[nt] && !e && o[nt].D === n[T] && o[nt].w === t[et] && o[nt].h === t.height) || (o[nt] = new Et(t[et], t.height, n[T])),
      o[nt].observe(t));
  }

  decide(n, e, o = f.now()) {
    const s = this, r = n.players.find(t => t.playerId === e), c = s[S].tick, l = gt(40, s[S].maxMs ?? 40, yt(2, 0.2 * c)),
      u = (s[$] = { nodes: 0, depth: 0, stop: !1, fs: !0, deadline: o + l });
    s[M] = s[tt] = "stay", s.zs = null, s.Os = new Tt(4), s.Ps = !1;
    if (!r) return [];
    const p = n[a], d = p <= s[W];
    let g = r.y * n[et] + r.x;
    (d || s[W] + 1 !== p || g !== s[Q] || r.stun || r[P]) && ((s.plan = ""), (s.Rs = -mt));
    d && (s.Es[h] = 0), s[W] = p;
    if (r.stun || r[P] || p >= n.config.maxTurns) return s[ot](n, r, d), [];
    s.Es[m](g), s.Es[h] > 12 && s.Es.shift();
    if (!s.map || d || s.map.w !== n[et] || s.map.h !== n.height) {
      const e = [...new t(n.obstacles.map(t => t.y * n[et] + t.x))];
      s.map = new Zt(n[et], n.height, e);
    }
    const y = { ...s[S], maxMs: l }, b = new $t(n, r, s.map, y, u), k = r[I] ? 2 : 1;
    b.is = !0;
    const v = s.fallback(b, k), z = s.zs?.strict ?? !0;
    b.is = !1, u.nodes = u.depth = 0, u.fs = !1;
    const A = u[J];
    u[J] -= gt(14, 0.42 * l);
    const q = y[_];
    let R;
    y[_] = xt(0.8 * q);
    try { b[B](), R = s.choose(b), b[B](); }
    catch (n) { if (n !== wt) throw n; u.stop = !0, R = s.zs?.f; }
    u[J] = A - gt(4, 0.14 * l), y[_] = q;
    if (!s.Ps && "emergency" !== s[M]) {
      let t = -1 / 0;
      for (const { f: e } of s.Os[w]) {
        try {
          b[B]();
          const n = e.f, o = b.gain(n.xt), s = b[H](n, o) + e.bias + (b.Zt(n) + 0.55 * n.cs * b.ts(n, o[2])) / b.V;
          u.Ts = (u.Ts ?? 0) + 1, s > t && ((t = s), (R = n));
        } catch (n) { if (n !== wt) throw n; u.stop = !0; break; }
      }
    }
    const T = R !== v || z;
    let Z;
    u.searchNodes = u.nodes, u[J] = A, u.fs = !0, s[ot](n, r, d);
    s[nt] && f.now() < A - 1 && !s.Ps && "emergency" !== s[M] && !R?.Rt && (Z = s[nt].select(b, R));
    const C = R;
    Z && (R = Z.f), R || s.Ps || (R = v);
    let N = R?.Mt[K](0, k);
    N && !b[X](N, !!Z || T) && ((R = v), (N = v?.Mt[K](0, k)), N && !b[X](N, z) && (N = ""), (Z = null));
    s[Q] = g, s.plan = "";
    if (!N) return [];
    Z ? (s[M] = s[tt] = "recovery")
      : R === v ? (s[M] = "fallback")
      : "emergency" === s[M] ? (s[tt] = "retreat")
      : ((s[tt] = R.Rt ? "attack" : R.Bt ? "item" : R.xt ? "expand" : "frontier"),
        (s[M] = "frontier" === s[tt] ? "frontier" : "planned"));
    const O = R.Mt[K](N[h]);
    Z || R === v || (s.plan = O), Z && C?.Mt.startsWith(N) && (s.plan = C.Mt[K](N[h]));
    const D = [];
    for (const t of N) g = b.map[x](g, i(t)), D[m](ht[t]);
    return (s[Q] = g), Z && O && (s[nt][F] = { Mt: O, turn: p, end: g, At: i(N.at(-1)), Is: Z.Is }), D;
  }
}

async function Gt() {
  const { API_URL: t, GAME_ID: n, PLAYER_ID: e, PLAYER_TOKEN: o } = process.env;
  if (!(t && n && e && o)) throw Error("Missing API_URL, GAME_ID, PLAYER_ID or PLAYER_TOKEN");
  const s = `${t.replace(/\/+$/, "")}/game/${encodeURIComponent(n)}`, r = encodeURIComponent(e), i = new Lt;
  let c = -1;

  async function f(t, n) {
    const e = { signal: AbortSignal.timeout(3e3) };
    n && ((e.method = "POST"), (e.body = JSON[st](n)), (e.headers = { "content-type": "application/json", "x-player-token": o }));
    const r = await fetch(s + t, e);
    if (!r.ok) throw await (r.body?.cancel()), Error(`HTTP ${r.status} ${t}`);
    return r.json();
  }

  for (console.log(`Territory planner ready (${i[S].mode})`); ; ) {
    let t = 70;
    try {
      const n = await f("/status");
      if ("finished" === n.status) return;
      const o = n.tickInterval ?? 500;
      t = gt(100, yt(18, o / 10)), i[S].tick = o;
      if ("playing" === n.status && n.currentTurn !== c) {
        const t = await f("/state"), n = t.currentTurn ?? t[a];
        if (n !== c) {
          c = n;
          const o = i.decide(t, e);
          o[h] && (await f(`/player/${r}/move`, 1 === o[h] ? { direction: o[0] } : { directions: o }));
        }
      }
    } catch (n) { console.error(n.message), t = yt(t, 120); }
    await new Promise(n => setTimeout(n, t));
  }
}

function Yt() {
  const t = require("node:readline").createInterface({ input: process.stdin }), e = new n;
  t.on("line", t => {
    try {
      const n = JSON.parse(t), o = n.me;
      (e.has(o) && !n.reset) || e.set(o, new Lt(n.profile));
      const s = e.get(o), r = process.cpuUsage(), l = f.now(), a = n.state.players.find(t => t.playerId === o),
        u = s.plan, p = s[tt], d = s[Q], m = s.decide(n.state, o, l), w = f.now() - l, g = process.cpuUsage(r),
        y = {
          directions: m, ms: w, cpuMs: (g.user + g.system) / 1e3, peakRssBytes: 1024 * process.resourceUsage().maxRSS,
          nodes: s[$].searchNodes ?? 0, depth: s[$].depth, budgetStops: i(s[$].stop)
        };
      if (n.telemetry) {
        const t = "expand" === p && d === a.y * n.state[et] + a.x && !a.stun && !a[P],
          e = m.map(t => ht.indexOf(t)).join("") + s.plan, o = t && e === u;
        y.plan = { expansion: t, started: "expand" === s[tt] && c(m[h]) && !o, switchedToItem: "item" === s[tt] && t && !o };
      }
      n[k] && (y.decision = {
        tactic: s[M], objective: s[tt],
        remaining: [..."recovery" === s[M] ? (s[nt][F]?.Mt ?? "") : s.plan].map(t => ht[i(t)])
      });
      process.stdout.write(JSON[st](y) + "\n");
    } catch (t) { process.stdout.write(JSON[st]({ error: t.stack ?? String(t) }) + "\n"); }
  });
}

module.exports = { Bot: Lt, Context: $t, Terrain: Zt, Planner: Ct, TerritoryRecovery: Et, DIR: ht };

require.main === module &&
  (process.argv.includes("--worker") ? Yt() : Gt().catch(t => { console.error(t.message), process.exitCode = 1; }));