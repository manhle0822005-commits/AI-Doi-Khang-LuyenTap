"use strict";
const t=Math, e=Array, n=Int16Array, s=BigInt, o=Number, r=Boolean, i=performance, c=Object, [f, l, u, a, p, h, d, m,
  w, y, b, g, k, x, v, N, q, A, J, C, K, z, $, I, S, P, T, E, D, O, R, V, B, Y, F, M, U, X, _, G, H, L]="turn filter toString length charCodeAt push entries score fill distances next trace items kind slice wing freeze wingTurns trail stunTurns owner index maxTrail options stats rules players area freezeTargets freezeTurns saberDelayTurns breakBonus move width delete value deadline lastTurn expected objective recovery stringify".split(" "),
  j=t=>new Int32Array(t), Q=t=>new Uint8Array(t), Z=t=>new Int8Array(t), W=t=>new Uint32Array(t), tt=t=>new Float64Array(t),
  et=()=>new Set, nt=()=>new Map, st="optimized", ot=["up", "right", "down", "left"], rt=[2, 3, 0, 1, -1], it=1e6, ct=Symbol("search budget"),
  {min:ft, max:lt, abs:ut, floor:at}=t, pt=(t, e)=>t<=2*e?t+1>>1:t-e, ht=t=>t.t?t[f]:t[f]-1, dt=t=>{
  const e=ot.indexOf(t.lastDir);
  return e<0?4:e}, mt=e.from({length:16}, (t, e)=>[0, 1, 2, 3][l](t=>e&1<<t)), wt=t=>t<58?t-48:t-87, yt=t=>{
  if(!t)return 0;
  let e=0;
  const n=t[u](16);
  for(let t=0;t<n[a];++t)e+=mt[wt(n[p](t))][a];
  return e};

function*bt(t){
  const e=t[u](16);
  for(let t=e[a]-1, n=0;t>=0;--t, n+=4)for(const s of mt[wt(e[p](t))])yield n+s
}

function gt(t, e){
  let n, s=-1/0;
  for(const o of t){
    const t=e(o);
    t>s&&(n=o, s=t)}
  return n}

function kt(t, e, n){
  const s=[], o=[];
  for(const r of t){
    const t=n(r);
    if(s[a]===e&&t<=o[e-1])continue;
    let i=ft(e-1, s[a]);
    for(;i>0&&t>o[i-1];--i)s[i]=s[i-1], o[i]=o[i-1];
    s[i]=r, o[i]=t}
  return s}

class xt{

  constructor(){
    this.o=[], this.e=0}

  get length(){
    return this.o[a]}

  static before(t, e){
    return t.r<e.r||t.r===e.r&&t.id<e.id}

  push(t, e){
    const n={r:t, id:this.e++, f:e }, s=this.o;
    let o=s[a];
    for(s[h](n);o>0;){
      const t=o-1>>1;
      if(!xt.before(n, s[t]))break;
      s[o]=s[t], o=t}
    s[o]=n}

  pop(){
    const t=this.o, e=t[0], n=t.pop();
    if(t[a]){
      let e=0;
      for(let s=1;s<t[a]&&(s+1<t[a]&&xt.before(t[s+1], t[s])&&++s, xt.before(t[s], n));s=2*e+1)t[e]=t[s], e=s;
      t[e]=n}
    return e.f}}

class vt{

  constructor(t){
    this.limit=t, this[d]=[]}

  offer(t, e){
    const n=this[d];
    let s=ft(n[a], this.limit-1);
    if(!(n[a]===this.limit&&e<=n[s][m])){
      for(;s>0&&e>n[s-1][m];)n[s]=n[s-1], --s;
      n[s]={f:t, score:e}}}}

class Nt{

  constructor(t, o, r){
    const i=this;
    i.w=t, i.h=o, i.n=t*o;
    const c=i.n;
    i.l=Q(c);
    for(const t of r)i.l[t]=1;
    i.u=!r[a], i.step=j(4*c)[w](-1), i.x=new n(c), i.y=new n(c), i.a=tt(c), i.d=Q(c), i.m=Q(c), i.b=Q(c), i.g=j(c),i.queue=j(c),
      i.k=(1n<<s(t))-1n, i.A=s(t), i.v=e(o)[w](i.k), i.N=e.from({length:t }, (t, e)=>1n<<s(e)), i.M=c<=6500?e.from({length:c},
      (t, e)=>1n<<s(e)):null, i.I={free:e(o), seed:e(o), seen:e(o), B:Q(o), queue:j(o+1)};
    for(const e of r)i.v[at(e/t)]^=i.N[e%t];
    let f=0;
    for(let e=0;e<c;++e){
      const n=i.x[e]=e%t, s=i.y[e]=at(e/t);
      if(i.l[e])continue;
      const r=[s?e-t:-1, n+1<t?e+1:-1, s+1<o?e+t:-1, n?e-1:-1];
      for(let t=0;t<4;++t)r[t]>=0&&!i.l[r[t]]&&(i.step[4*e+t]=r[t], ++i.d[e]);
      i.d[e]>0&&i.d[e]<=2&&++f, i.u&&(i.m[e]=i.d[e], i.g[e]=c, i.a[e]=1-.5*(ut(2*n-t+1)/t+ut(2*s-o+1)/o))
    }
    i.$=ft(1, 2*r[a]/c+f/lt(1, c-r[a])), i.u||i.analyze()}

  next(t, e){
    return this.step[4*t+e]}

  bit(t){
    return this.M?this.M[t]:1n<<s(t)}

  core(){
    const t=this;
    if(t.R)return t.R;
    const e=[];
    t.E=0n;
    for(let n=0;n<t.n;++n)4*t.x[n]<t.w||4*t.x[n]>=3*t.w||4*t.y[n]<t.h||4*t.y[n]>=3*t.h||t.d[n]<2||(e[h](n), t.E|=t.bit(n));
    return t.R=t[y](e)}

  ink(t){
    let e=0n;
    for(const[n, s]of t)e|=this.bit(s*this.w+n);
    return e}

  distances(t, e=it, n=j(this.n)){
    n[w](it);
    const s=this.queue, o=this.step;
    let r=0, i=0;
    for(const e of t)n[e]===it&&(n[e]=0, s[i++]=e);
    for(;r<i;){
      const t=s[r++], c=n[t]+1;
      if(!(c>e))for(let e=4*t, r=e+4;e<r;++e){
        const t=o[e];
        t>=0&&n[t]===it&&(n[t]=c, s[i++]=t)}}
    return n}

  analyze(){
    const t=this, e=t.n, n=j(e)[w](-1), s=j(e), o=j(e)[w](-1), r=Q(e), i=Q(e), c=j(e), f=j(e), l=j(e), u=j(e), p=j(e)[w](-1);
    let d=0;
    for(let m=0;m<e;++m){
      if(n[m]>=0||t.l[m])continue;
      let e=1;
      c[0]=m, n[m]=s[m]=d++;
      const w=[m];
      for(;e;){
        const f=c[e-1];
        if(4===i[f]){
          --e;
          const i=o[f];
          i<0?r[f]>1&&(t.b[f]=1):(s[i]=ft(s[i], s[f]), o[i]>=0&&s[f]>=n[i]&&(t.b[i]=1));
          continue}
        const l=t[b](f, i[f]++);
        l<0||(n[l]<0?(o[l]=f, ++r[f], n[l]=s[l]=d++, w[h](l), c[e++]=l):l!==o[f]&&(s[f]=ft(s[f], n[l])))
      }
      let g=m;
      for(const t of w)f[t]=it;
      if(w[a]>4)for(let e=0;e<5;++e){
        t[y]([g], it, u);
        let e=-1;
        for(const t of w)l[t]+=u[t], f[t]=ft(f[t], u[t]), f[t]>e&&(g=t, e=f[t])
      }
      let k=0, x=it;
      for(const t of w)k=lt(k, l[t]), x=ft(x, l[t]);
      for(const e of w){
        let n=t.d[e];
        for(let s=0;s<4;++s){
          const o=t[b](e, s);
          if(!(o<0))for(let s=0;s<4;++s){
            const r=t[b](o, s);
            r>=0&&p[r]!==e&&(p[r]=e, ++n)}}
        t.g[e]=w[a], t.m[e]=n, t.a[e]=.72*(k===x?.5:(k-l[e])/(k-x))+.28*ft(1, n/13)
      }}}

  S(e, n, s, o=!1, r=null){
    const i=this, c=r?.map(()=>0), {free:f, seed:l, seen:u, B:p, queue:h}=i.I, d=i.h, y=h[a], b=1n|i.N[i.w-1];
    u[w](0n), p[w](1);
    for(let t=0;t<d;++t)f[t]=i.k^(e[t]|n&i.k), n>>=i.A, l[t]=0===t||t===d-1?f[t]:f[t]&b, h[t]=t;
    let g=0, k=d;
    for(;g!==k;){
      const t=h[g];
      g=(g+1)%y, p[t]=0;
      let e=l[t]|u[t];
      if(e!==u[t]){
        for(;;){
          const n=(e|e<<1n|e>>1n)&f[t];
          if(n===e)break;
          e=n}
        u[t]=e;
        for(let n=t-1;n<=t+1;n+=2)if(n>=0&&n<d){
          const t=e&f[n]&~l[n];
          if(!t)continue;
          l[n]|=t, p[n]||(p[n]=1, h[k]=n, k=(k+1)%y)}}}
    let x=0, v=0, N=0n;
    for(let t=d-1;t>=0;--t){
      const n=i.v[t]&~(e[t]|u[t]);
      x+=yt(n);
      const f=n&s[t];
      if(f&&(v+=yt(f), r))for(let e=0;e<r[a];e++)c[e]+=yt(f&r[e].rows[t]);
      o&&(N=N<<i.A|n)}
    const q=r?.[a]?t.max(...r.map(t=>t[m]))-t.max(...r.map((t, e)=>t[m]-c[e])):v;
    return[x, v, N, q]}

  horizon(t){
    if(this.u)return 25;
    const{x:e, y:n, w:s, h:o, l:r, d:i, b:c}=this;
    let f=0, l=0;
    for(let u=lt(1, n[t]-6);u<=ft(o-2, n[t]+6);++u)for(let n=lt(1, e[t]-6);n<=ft(s-2, e[t]+6);++n){
      const t=u*s+n;
      ++f, l+=r[t]?2:.52*(4-i[t])+.8*c[t]}
    const u=.48*this.$+.83*l/lt(1, f);
    return 25-13*ft(1, 2.7*u)}

  directed(t, e, n=52){
    const s=this, o=s.z??={}, r=o[e]??=j(5*s.n), i=o.queue??=j(5*s.n);
    r[w](it);
    let c=0, f=0;
    for(const e of t)for(let t=0;t<5;++t){
      const n=5*e+t;
      r[n]=0, i[f++]=n}
    for(;c<f;){
      const t=i[c++], e=t%5, o=r[t]+1;
      if(4===e||o>n)continue;
      const l=s[b](at(t/5), rt[e]);
      if(!(l<0))for(let t=0;t<5;++t){
        const n=5*l+t;
        e!==rt[t]&&r[n]===it&&(r[n]=o, i[f++]=n)}}
    return r}}

class qt{

  constructor(t){
    const n=this, {map:s, P:o, rules:r}=t, i=s.n, c=s.T??={q:j(i), L:[], wing:[], trace:e.from({length:4}, ()=>Q(i)),
      cut:e.from({length:4}, ()=>Q(i)), O:Q(i)};
    n.q=c.q, n.q[w](it), n.U=[], n[g]=c[g], n.cut=c.cut, n.O=c.O, n.O[w](0), n._=[et(), et(), et(), et()], n.j=[0n,0n,
      0n, 0n];
    for(let t=0;t<4;++t)n[g][t][w](0), n.cut[t][w](0);
    const f=[...t[k]][l](([, t])=>"wing"===t[x]), p=f[v](0, 3).map(([t, e], n)=>[t, e.D, s[y]([t], 30, c[N][n]??=j(i))]);
    for(let e=0;e<o[a];++e){
      const d=o[e], m=t.cell(d), w=d[N];
      n.O[m]=1;
      const k=lt(d.stun, d[q]), x=lt(0, w-k), v=s[y]([m], it, c.L[e]??=j(i)), I=f.some(([t, e])=>e.D<=1&&v[t]<=(w?2:1)),
        S=p[l](([t])=>v[t]!==it).map(([t, e, n])=>[lt(1, e, k+pt(v[t], x)), n]);
      for(let t=0;t<i;++t){
        let e=v[t]===it?it:k+pt(v[t], x);
        for(const[n, s]of S)s[t]!==it&&(e=ft(e, n+pt(s[t], r[A][1])));
        v[t]=e, n.q[t]=ft(n.q[t], e)}
      n.U[h](v);
      let P=[[m, dt(d), s.ink(d[J]), k, d[J][a]]];
      for(let e=0;e<2;++e){
        let o=P;
        const c=nt(), f=e<w||1===e&&I;
        for(let l=0;l<2;++l){
          const a=2*e+l, p=nt();
          for(const h of o){
            const[o, m, w, y, k]=h;
            if(n[g][a][o]=1, c.set(`${o}/${m}/${y}/${w[u](16)}`, h), !(e<y||l>=(f?2:1)))for(let c=0;c<4;++c){
              const f=s[b](o, c);
              if(f<0||c===rt[m])continue;
              n[g][a][f]=1, n.cut[a][f]=1, n._[a].add(f*i+o);
              const l=s.bit(f);
              let h;
              n.j[a]|=l, h=w&l?[f, 4, 0n, e+1+r[C], 0]:t[K][f]===d[z]||k>=t[$]?[f, c, 0n, y, 0]:[f, c, w|l, y, k+1],
                p.set(`${f}/${h[1]}/${h[3]}/${h[2][u](16)}`, h)
            }}
          if(o=[...p.values()], 1===l)for(const[t, e]of c)p.has(t)||o[h](e)
        }
        P=o}}}}

class At{

  constructor(n, o, r, i, c){
    const u=this;
    u.s=n, u.me=o, u.map=r, u.w=r.w, u[I]=i, u[S]=c, u.C=o[z], u[P]=n[P], u[$]=u[P][$], u.J=n.config.maxTurns-n[f],u.Y=n[f]/n.config.maxTurns,
      u.P=n[T][l](t=>t[z]!==o[z]), u.G=gt(u.P, t=>t[m]??0), u.leading=(o[m]??0)-(u.G?.[m]??0), u.F=u.P[v]().sort((t,
      e)=>e[E]-t[E]), u.K=u.cell(o), u.V=r.horizon(u.K), u.H=(25-u.V)/13, u.Q=lt(1, ft(u.J, t.round(1.36*u.V)));
    const d=r.W??={ rows:[], owner:Z(r.n), own:[], X:e(r.h)[w](0n), Z:e(r.h)[w](0n), from:-1}, {rows:g, owner:q, own:A,
      X:C, Z:O}=d;
    d.tt??=e.from({length:n[T][a]}, ()=>e(r.h)[w](0n)), u.st=u.P.map(t=>({score:t[m], rows:d.tt[t[z]]}));
    let R=!d.it;
    for(let t=0;t<r.h;++t){
      const e=n[K][t];
      if(e===g[t])continue;
      g[t]=e;
      for(const e of d.tt)e[t]=0n;
      let s=0n, o=0n;
      for(let n=0;n<r.w;++n){
        const i=e[p](n), c=46===i?-1:i-48;
        q[t*r.w+n]=c, c===u.C?s|=r.N[n]:c>=0&&(o|=r.N[n], d.tt[c][t]|=r.N[n])
      }
      R||=s!==C[t], C[t]=s, O[t]=o}
    if(R){
      A[a]=0;
      for(let t=0;t<r.h;++t)for(const e of bt(C[t]))A[h](t*r.w+e);
      d.it=r[y](A, it, d.it), d.nt=null;
      const t=A[l](t=>{
        for(let e=0;e<4;e++){
          const n=r[b](t, e);
          if(n>=0&&q[n]!==u.C)return!0}
        return!1});
      d.ot=r[y](t, it, d.ot)}
    d.from!==u.K&&(d.et=r[y]([u.K], 48, d.et), d.from=u.K), u[K]=q, u.own=A, u.X=C, u.Z=O, u.it=d.it, u.ht=u.it[u.K],
      u.et=d.et, u.rt=(r.ct??=j(r.h))[w](it);
    for(const t of n.pendingSlashes??[])if(t.by!==o.playerId){
      const e=lt(1, t[f]-n[f]);
      for(let n=lt(0, t.rows[0]);n<=ft(r.h-1, t.rows[1]);++n)u.rt[n]=ft(u.rt[n], e)
    }
    u.ft=nt();
    for(let t=0;t<u.P[a];++t)for(const[e, n]of u.P[t][J]){
      const s=n*r.w+e, o=u.ft.get(s);
      o?o[h](t):u.ft.set(s, [t])}
    u[k]=nt();
    const V=[...n[k], ...n.upcomingItems??[]];
    for(let t=0;t<V[a];++t){
      const{type:e, turn:o, x:i, y:c}=V[t], l=lt(0, (o??n[f])-n[f]);
      if(l>ft(u.J, 10))continue;
      const a="megabomb"===e||"saber"===e?2:1, p={lt:[], bit:1n<<s(t), i:t, kind:e, D:l, ut:it};
      for(let t=c;t<ft(r.h, c+a);++t)for(let e=i;e<ft(r.w, i+a);++e){
        const n=t*r.w+e;
        r.l[n]||(u[k].set(n, p), p.lt[h](n))}}
    u.dt=new qt(u), u.caution=ft(1.45, .6+3*lt(...u.P.map(t=>(1+(t[S]?.breaks??0))/(10+.12*u.s[f])), 0)+.12*(u.me[S]?.broken??0));
    for(const[t, e]of u[k])e.ut=ft(e.ut, u.dt.q[t]);
    if(u.pt=null, u.mt=u.F[l](t=>t[E]>o[E])[a]<=u[P][D], u.mt)for(const[t, e]of u[k]){
      if("hourglass"!==e[x])continue;
      const n=lt(1, e.D, e.ut), s=lt(1, e.D, pt(u.et[t], o[N]));
      n>7||s<n||(!u.pt||n<u.pt[f])&&(u.pt={turn:n, bit:e.bit})
    }
    const B=u.F[u[P][D]]?.[E]??-1;
    u.yt=0;
    for(const t of u.F[v](0, u[P][D]))t[E]>B&&(u.yt|=1<<u.P.indexOf(t));
    u.bt=it, u.gt=it;
    for(const[t, e]of o[J])u.bt=ft(u.bt, u.rt[e]), u.gt=ft(u.gt, u.dt.q[e*r.w+t]);
    const[Y, F]=o[J][0]??[o.x, o.y];
    u.wt=F*r.w+Y, u.kt={p:u.K, At:dt(o), vt:"", trail:r.ink(o[J]), xt:o[J][a], Nt:0n, turn:1, t:0, wing:o[N], Mt:ft(u.bt,
      u.gt), It:0, ut:u.gt, Bt:u.bt, items:0n, $t:0, Rt:0, Et:0, St:0, zt:0, Pt:0, deep:0, a:r.a[u.K], Tt:0, qt:0, Lt:0},
      u.Ot=nt(), u.Ut=nt(), u._t=(r.jt??=tt(r.n))[w](NaN)}

  cell(t){
    return t.y*this.w+t.x}

  Dt(t){
    const e=this;
    if(!o.isNaN(e._t[t]))return e._t[t];
    const n=pt(e.et[t], e.me[N]), s=e.dt.q[t], r=ft(1, lt(-1, (ft(40, s)-ft(40, n))/18)), i=e.map.d[t]/4, c=e.map.u?i:ft(1,
      e.map.m[t]/13), f=1.25-.6*e.Y;
    return e._t[t]=f*(1.1*e.map.a[t]+.25*(i+c)+.35*r-.32*e.map.b[t]-.4*(i<=.25))
  }

  Ct(e, n, s){
    const o=this, r=lt(0, o.J-n), i=o[P];
    if("wing"===e){
      const[t, e]=i[A];
      return 4*lt(0, ft(r, (t+e)/2)-lt(0, s-n))}
    if("hourglass"===e){
      let t=0;
      const e=ft(r, (i[O][0]+i[O][1])/2);
      for(const s of o.F[v](0, i[D]))t+=lt(0, e-lt(0, lt(s[q], s.stun)-n))*(1.25+.5*(s===o.G)+.035*ft(20, s[J][a]));
      return t}
    if("saber"===e){
      const e=i[R]>0?lt(i[R], t.ceil(2500/o[I].tick)):0, n=o.map.n-(o.s.obstacles?.[a]??0);
      return r<e?0:i.saberRows*(n-o.own[a]+.75*(o.G?.[E]??0))/o.map.h
    }
    if(!o.Ut.has(e)){
      const n="bomb"===e?o.F[v](0, 1):o.F, s="bomb"===e?i.bombSize[0]+i.bombSize[1]>>1:i.megaBombSize, r=s-1>>1;
      o.Jt??=o.F.map(t=>{
        const e=[];
        for(let n=0;n<o.map.n;++n)o[K][n]===t[z]&&e[h](n);
        return e});
      let c=0;
      for(let e=0;e<n[a];++e){
        const i=o.Jt[e], f=n[e]===o.G?1:.53, l=lt(1, t.ceil(i[a]/8));
        let u=0, p=0;
        for(let t=l>>1;t<i[a];t+=l){
          const e=o.map.x[i[t]]-r, n=o.map.y[i[t]]-r;
          for(let t=lt(0, n);t<ft(o.map.h, n+s);++t)for(let n=lt(0, e);n<ft(o.w, e+s);++n){
            const e=t*o.w+n, s=o[K][e];
            s>=0&&s!==o.C&&!o.dt.O[e]&&(u+=f)}
          ++p}
        c+=u/lt(1, p)}
      o.Ut.set(e, c)}
    return o.Ut.get(e)}

  move(t, e, n=!0){
    const s=this, o=s[S];
    15&o.nodes++||s.Yt();
    const{p:i, turn:c, t:f}=t, l=s.map;
    if(e===rt[t.At]||c>s.J)return null;
    const u=l[b](i, e);
    if(u<0)return null;
    const p=l.bit(u);
    if(t[J]&p)return null;
    const h=s.rt[l.y[u]], d=h>=c&&(s[K][u]===s.C||r(t.Nt&p));
    if(!d&&t.xt>=s[$])return null;
    if(t[J]&&t.Bt<c)return null;
    const m=s.dt, w=2*(c-1)+f, y=1===c, v=c<=2&&(m[g][w][u]||m._[w].has(i*l.n+u));
    if(y&&(m.O[u]||v&&n))return null;
    const q=d?0n:t[J]|p, I=d&&t[J], T=I?t.Nt|t[J]:t.Nt, E=0===f&&c<=t[N]?1:0, D=q?ft(t.Bt, h>=c?h:it):it;
    if(q&&D<=c-E)return null;
    let R=m.q[u], B=c<=2&&r(t[J]&m.j[w]);
    if(t.Tt&&c<=t.Lt&&R>=t.qt){
      R=it;
      for(let e=0;e<s.P[a];++e){
        const n=m.U[e][u];
        R=ft(R, t.Tt&1<<e?lt(n, t.Lt+1):n)}}
    const Y=q?ft(t.ut, R):it, F=I?t.ut:ft(Y, D), M=ft(t.Mt, F-c);
    let U=t.It, X=t.zt;
    if(v&&(U+=y?2.5:.55), B&&(U+=y?.65:.25), I&&(U+=.13*lt(0, c+1-F), h===c&&(U+=.25)), q){
      const t=ft(12, lt(0, c+2-F));
      X+=t*(E?.52:1), U+=.034*t}
    let{items:_, $t:G, wing:H, Rt:L, Et:j, Tt:Q, qt:Z, Lt:W}=t;
    const tt=s[k].get(u);
    if(!s.Gt&&tt&&!(_&tt.bit)&&(tt.D<c||tt.D===c&&!E)){
      const t=tt.values??=[];
      G+=("wing"===tt[x]?s.Ft(tt, c, H):t[c]??=s.Ft(tt, c, H))/(1+.026*(c-1)), _|=tt.bit, "wing"===tt[x]&&(H=lt(H, c+s[P][A][0])),
        "hourglass"===tt[x]&&tt.ut>c&&s.yt&&(Q=s.yt, Z=c, W=c+s[P][O][0])
    }
    const et=s.ft.get(u);
    if(et)for(const t of et)if(!(L&1<<t)){
      const e=s.P[t];
      s.Kt??=s.P.map((t, e)=>{
        let n=it;
        for(let o=0;o<l.n;o++)s[K][o]===t[z]&&(n=ft(n, s.dt.U[e][o]));
        return n}), j+=(c<=s.Kt[t]?1:1/(1+c-s.Kt[t]))*(s[P][V]+.65*e[J][a]+.55*s[P][C])/(1+.52*(c-1)), L|=1<<t
    }
    const nt=t.vt+e;
    o.depth=lt(o.depth, nt[a]);
    const st=t.St+(4!==t.At&&t.At!==e), ot=I?lt(t.Pt, t.xt+1):t.Pt, ct=q?lt(t.deep, ft(16, s.it[u])):t.deep, ut=q?lt(t.a,
      l.a[u]):t.a;
    return{p:u, At:e, vt:nt, trail:q, Nt:T, turn:c+!E, t:E, wing:H, xt:d?0:t.xt+1, Mt:M, It:U, zt:X, ut:Y, Bt:D, items:_,
      $t:G, Rt:L, Et:j, St:st, Pt:ot, deep:ct, a:ut, Tt:Q, qt:Z, Lt:W}
  }

  gain(t){
    const e=this;
    return t?(e.Ot.has(t)||(e.Yt(), e.Ot.set(t, e.map.S(e.X, t, e.Z, e[I].strategy, e.st))), e.Ot.get(t)):[0, 0, 0n]
  }

  walk(t, e){
    for(let n=0;n<e[a];++n)if(!(t=this[B](t, o(e[n]))))return null;
    return t}

  Vt(t, e){
    const n=this;
    if(!t||t[a]>(n.me[N]?2:1))return!1;
    let s=n.kt;
    for(let r=0;r<t[a];++r){
      const i=o(t[r]);
      if(!o.isInteger(i)||i<0||i>3||!(s=n[B](s, i, e)))return!1
    }
    return!(s[J]&&s.Bt<=1||e&&1===t[a]&&n.dt.cut[1][s.p])}

  Ht(t, e, n){
    const s=this;
    if(!t[J]||!s.own[a]||(s.Qt??0)>=12)return null;
    s.Qt=(s.Qt??0)+1, s.Yt();
    const o=s.map, r=o.Wt??={marks:W(o.n), parent:Z(o.n), queue:j(o.n), epoch:0}, {marks:i, parent:c, queue:l}=r, u=++r.epoch;
    i[t.p]=u, l[0]=t.p;
    let p=0, d=1, m=0;
    for(;p<d&&p<5*e;){
      const e=d;
      if(++m+t.xt>s[$]+1||ht(t)+s.Xt(t, m)>s.J)break;
      for(;p<e;){
        63&p||s.Yt();
        const e=l[p++];
        for(let r=0;r<4;r++){
          const p=o[b](e, r);
          if(p<0||i[p]===u||e===t.p&&r===rt[t.At])continue;
          const w=o.bit(p);
          if(!(t[J]&w||1===t[f]&&1===m&&(s.dt.O[p]||n&&s.dt[g][t.t][p])))if(i[p]=u, c[p]=r, s[K][p]===s.C||t.Nt&w){
            const e=[];
            for(let n=p;n!==t.p;){
              const t=c[n];
              e[h](t), n=o[b](n, rt[t])}
            let r=t;
            for(let t=e[a]-1;r&&t>=0;t--)r=s[B](r, e[t], n);
            if(r&&!r[J])return r}else l[d++]=p}}}
    return null}

  Zt(t, e=144, n=!0){
    const s=this;
    if(!s.map.u&&t.xt>=3){
      const o=s.Ht(t, e, n);
      return o&&o.Mt>=1?o:s.ts(t, -1, e, n)??o}
    return s.ts(t, -1, e, n)}

  frontier(){
    const t=this;
    if(t.kt[J]||0!==t.ht)return[];
    if(t.ss)return t.ss;
    const e=new xt, n=et(), s=[];
    for(e[h](0, t.kt);e[a]&&n.size<95&&s[a]<28;){
      const o=e.pop(), r=5*o.p+o.At;
      if(n.has(r))continue;
      if(n.add(r), o.vt[a]>10)continue;
      const i=[];
      let c=0;
      for(let e=0;e<4;++e){
        const n=t.map[b](o.p, e);
        n>=0&&e!==rt[o.At]&&t[K][n]!==t.C&&(i[h](e), c+=t.Dt(n))
      }
      i[a]&&s[h]([c/i[a]+.13*ft(10, t.dt.q[o.p])+.2*i[a]-.3*ht(o)-2*o.It, o, i]);
      for(let s=0;s<4;++s){
        const r=t.map[b](o.p, s);
        if(r<0||t[K][r]!==t.C||n.has(5*r+s))continue;
        const i=t[B](o, s);
        i&&e[h](i.vt[a]+4*i.It+.35*t.map.b[r], i)}}
    return t.ss=s.sort((t, e)=>e[0]-t[0])}

  is(t){
    const e=this, n=e.map, s=n.ns??={marks:W(n.n), back:Z(n.n), queue:j(n.n), epoch:0}, {marks:o, back:r, queue:i}=s,
      c=++s.epoch;
    let f=0, l=1, u=0;
    const p=[];
    for(o[e.K]=c, i[0]=e.K;f<l&&u<=ft(26, e.J);){
      const t=l;
      for(;f<t;){
        63&f||e.Yt();
        const t=i[f++], s=t===e.K?e.kt.At:r[t], d=[];
        let m=0;
        for(let f=0;f<4;f++){
          if(f===rt[s])continue;
          let u=n[b](t, f);
          if(u<0)continue;
          if(e[K][u]===e.C){
            o[u]!==c&&(o[u]=c, r[u]=f, i[l++]=u);
            continue}
          d[h](f);
          let a=0, p=0;
          for(;u>=0&&e[K][u]!==e.C&&p<13;)a+=e[K][u]===e.G?.[z]?1.6:1, p++, u=n[b](u, f);
          u>=0&&e[K][u]===e.C&&p>=3&&(a+=12), m=lt(m, a)}
        d[a]&&u>=3&&p[h]({p:t, exits:d, score:m+.28*ft(35, e.dt.q[t])-.95*pt(u, e.me[N])})
      }
      u++}
    const d=[];
    p.sort((t, e)=>e[m]-t[m]);
    for(const{p:s, exits:o, score:i}of p){
      if(t[v](0, 3).concat(d).some(([, t])=>ut(n.x[s]-n.x[t.p])+ut(n.y[s]-n.y[t.p])<4))continue;
      const c=[];
      for(let t=s;t!==e.K;){
        const e=r[t];
        c[h](e), t=n[b](t, rt[e])}
      const f=e.walk(e.kt, c.reverse().join(""));
      if(f&&d[h]([i, f, o]), 3===d[a])break}
    return[...t[v](0, 3), ...d, ...t[v](3)]}

  *os(t){
    const e=this, n=[];
    for(const[, s, o]of t)for(const t of o){
      let o=s.p, r=0, i=it;
      do{
        if(o=e.map[b](o, t), r++, o<0)break;
        i=ft(i, e.dt.q[o])}while(e[K][o]!==e.C&&r<=e[$]);
      if(o<0||e[K][o]!==e.C||r<3||r>e[$]+1)continue;
      const c=ht(s)+e.Xt(s, r);
      c>e.J||i+4<c||n[h]({start:s, dir:t, es:r, r:r/(1+ht(s))})
    }
    for(const t of kt(n, 8, t=>t.r)){
      let n=t.start;
      for(let s=0;n&&s<t.es;s++)n=e[B](n, t.dir);
      n?.Nt&&!n[J]&&(yield n)}}

  *hs(e){
    const n=this, s=n.map, o=t.min(22, t.floor(t.min(s.w, s.h)/3));
    if(o<8||n.J<10)return;
    const r=s.w+1, i=s.rs??=new Float32Array(r*(s.h+1));
    for(let t=0;t<s.h;t++){
      let e=0;
      for(let o=0;o<s.w;o++){
        const c=t*s.w+o, f=(t+1)*r+o+1;
        s.l[c]||n[K][c]===n.C||(e+=1+(n[K][c]===n.G?.[z]?.72:0)), i[f]=i[f-r]+e
      }}
    const c=[];
    for(const[, t, f]of e[v](0, 7))for(const e of f)for(const f of[(e+1)%4, (e+3)%4])for(const l of[4, 7, 10, 14, o]){
      let u=t.p;
      for(let t=0;t<l&&u>=0;t++)u=s[b](u, e);
      if(u<0)break;
      let a=u;
      for(let p=1;p<=o&&(a=s[b](a, f), !(a<0));p++){
        if(4!==p&&8!==p&&12!==p&&16!==p&&p!==o)continue;
        const d=2*l+p, m=ht(t)+n.Xt(t, d);
        if(m>n.J||d>n[$])continue;
        const w=ft(s.x[a], s.x[t.p]), y=lt(s.x[a], s.x[t.p])+1, g=ft(s.y[a], s.y[t.p]), k=lt(s.y[a], s.y[t.p])+1, x=i[k*r+y]-i[g*r+y]-i[k*r+w]+i[g*r+w],
          v=lt(0, m-ft(n.dt.q[u], n.dt.q[a], n.dt.q[s[b](t.p, e)])), N=x/(4+m)**.68-.25*n.caution*v;
        c[h]({start:t, dir:e, cs:f, depth:l, width:p, r:N})
      }}
    const f=et();
    for(const t of kt(c, 14, t=>t.r)){
      let e=t.start;
      for(const[s, o]of[[t.dir, t.depth], [t.cs, t[Y]], [rt[t.dir], t.depth], [rt[t.cs], t[Y]]]){
        for(let t=0;t<o&&(e=n[B](e, s), e&&!e.Nt);t++);
        if(!e||e.Nt)break}
      !e?.Nt||e[J]||f.has(e.Nt)||(f.add(e.Nt), yield e)}}

  *fs(e){
    const n=this, s=lt(2, t.round(n.V/4)), o=ft(15, s+at(ft(50, n.dt.q[n.K])/7)), r=[[o, o], [s, s], [s+3, s-1], [s+2,
      s+2], [s-2, s+3], [s-2, s+1], [s-3, s-3], [s+5, s]];
    (n.J<8||n.dt.q[n.K]<8)&&r.unshift([2, 3], [3, 4]);
    for(const[t, s]of r)for(const[, o, r]of e[v](0, 5))for(const e of r)for(const r of[(e+1)%4, (e+3)%4]){
      let i=o;
      for(const[o, c]of[[e, lt(2, t)], [r, lt(2, s)], [rt[e], lt(2, t)+1], [rt[r], lt(2, s)]]){
        for(let t=0;t<c&&(i=n[B](i, o), i&&!i.Nt);++t);
        if(!i||i.Nt)break}
      i?.Nt&&!i[J]&&(yield i)}}

  *beam(t, n=r.V+8, s=5){
    const r=this, i=r.map, c=e.from({length:3 }, ()=>new vt(2)), f=e.from({length:3}, ()=>new vt(2));
    let l=t.map(t=>({f:t, wt:r.wt, area:0}));
    const u=ft(n, r.J+ft(r.J, r.me[N]), r[$]+1), p=t=>t<.61*r.V?0:t<.9*r.V?1:2, w=i.ls??={us:j(8*i.n), index:j(8*i.n),
      epoch:0};
    for(let t=0;t<u&&l[a];++t){
      r.Yt();
      const n=e.from({length:3}, ()=>new vt(s)), y=[], b=++w.epoch;
      for(const{f:t, wt:e, area:n}of l)for(let s=0;s<4;++s){
        const f=r[B](t, s);
        if(!f)continue;
        const l=f.p, u=r.it[l], d=t[J]?e:t.p, g=n+(i.x[t.p]-i.x[d])*(i.y[l]-i.y[d])-(i.y[t.p]-i.y[d])*(i.x[l]-i.x[d]),
          k=f[J]?f.xt+u:f.Pt, x=p(k), v=ht(f)+r.Xt(f, u);
        if(f[J]&&(k>r[$]+1||v>r.J||f.Bt<v))continue;
        const N=lt(0, v-f.ut), q=.43*ut(g)+.8*f.xt+1.5*f.deep+3*r.Dt(l)+.55*f.$t+.64*f.Et-.22*v-1.8*f.It-.48*N-.23*(1-r.H)*f.St;
        if(!f[J]){
          f.Nt&&c[x].offer(f, q);
          continue}
        const A=8*l+2*s+o(g>=0), C={f, wt:d, area:g, score:q, as:x};
        w.us[A]!==b?(w.us[A]=b, w[z][A]=y[a], y[h](C)):q>y[w[z][A]][m]&&(y[w[z][A]]=C)
      }
      for(const t of y)n[t.as].offer(t, t[m]);
      l=[];
      const g=et(), k=[0, 0, 0];
      for(const t of n)for(const{f:e}of t[d]){
        const t=e.f, n=8*((i.x[t.p]>>2)+i.w*(i.y[t.p]>>2))+2*o(t.vt[0])+o(e[E]>=0), s=8*e.as*i.n+n;
        k[e.as]>=2&&g.has(s)||(g.add(s), ++k[e.as], l[h](e))
      }
      if(t%3==1)for(const t of n){
        const e=t[d][0]?.f;
        e&&f[e.as].offer(e.f, e[m])}
      for(const t of c){
        for(const{f:e}of t[d])yield e;
        t[d][a]=0}
      if(t%6==4||t+1===u)for(const t of f){
        const e=t[d][0]?.f;
        if(t[d][a]=0, !e)continue;
        const n=r.Zt(e, i.u?28:45);
        n?.Nt&&!n[J]&&(yield n)}}}

  ds(){
    const t=this, e=t.map;
    if(e.u||!e.b[t.K]&&e.d[t.K]>2)return[];
    const n=[];
    for(let s=0;s<e.n;++s){
      const o=t.et[s];
      o<2||o>18||e.d[s]<3||o+t.it[s]>ft(t[$]-t.kt.xt+1, t.J+ft(t.J, t.me[N]))||n[h](s)
    }
    const s=new Jt(t), o=[];
    for(const r of kt(n, 3, n=>(e.m[n]+4*t.Dt(n))/(3+t.et[n])-.1*t.it[n])){
      const e=s.guide(t.kt, r, 100);
      if(!e)continue;
      const n=e[J]?t.Zt(e, 110):e;
      n?.Nt&&!n[J]?o[h](n):!e[J]&&e.vt&&o[h](e)}
    return o}

  *pursue(t=3){
    const e=this, n=nt();
    for(const[t, s]of e[k]){
      const o=e.et[t];
      if(o>("saber"===s[x]?40:24)||e.it[t]===it)continue;
      const r=lt(1, s.D, pt(o, e.me[N])), i=e.Ft(s, r, e.me[N])/(r+.35*e.it[t]+3)-.08*lt(0, r-e.dt.q[t]);
      i>lt(.1, n.get(s.i)?.r??0)&&n.set(s.i, {cell:t, item:s, r:i})
    }
    for(const[t, s]of e.ft){
      const o=e.et[t], r=s[0];
      if(o>5||e.it[t]===it)continue;
      const i=(e[P][V]+.65*e.P[r][J][a])/(o+.34*e.it[t]+2), c=-r-1;
      i>(n.get(c)?.r??0)&&n.set(c, {cell:t, index:r, r:i})
    }
    for(const s of kt(n.values(), t, t=>t.r)){
      const{cell:t, item:n, index:o}=s;
      if(t===e.K)continue;
      const r=e.w>=55&&n&&("saber"===n[x]||"megabomb"===n[x]||"wing"===n[x]&&e.me[N]<2), i=e.et[t]>7;
      let c=e.ts(e.kt, t, r&&i?320:e.map.u?56:88, !0, !1, n);
      if(c&&(n?c[k]&n.bit:c.Rt&1<<o))if(c[J]){
        const t=r?e.Ht(c, 250, !0)??e.Zt(c, 160):e.Zt(c, 80);
        if(t)if(r&&t.Mt>=2&&e.J>ht(t)+1&&c.$t>=35){
          const e=ft(65, .55*c.$t)/(1+.055*ht(t));
          yield{...t, ps:null, $t:t.$t+e}}else yield t;
        1===ht(c)&&c.$t&&c.ut>1&&c.Bt>1&&(yield c)}else yield c
    }}

  ys(t, e){
    const n=this;
    if(t[J]||!t.Nt||!n[k].size||e+2>=n.J)return 0;
    if(!n.bs){
      const t=[];
      for(const e of new Set(n[k].values())){
        if("saber"!==e[x]&&"wing"!==e[x]&&"hourglass"!==e[x])continue;
        const s=ft(...e.lt.map(t=>n.et[t]));
        if(s>42||s<3)continue;
        const o=n.Ct(e[x], lt(1, e.D, pt(s, n.me[N])), n.me[N]);
        o>0&&t[h]({item:e, gs:o, es:s})}
      const e=n.map.ws??=nt();
      n.bs=kt(t, 3, t=>t.gs/(4+t.es));
      for(const t of n.bs){
        const s=t.item.lt.join(",");
        e.has(s)||(e.size>=20&&e[F](e.keys()[b]()[M]), e.set(s, n.map[y](t.item.lt, 48))), t.ks=e.get(s)
      }}
    let s=0;
    for(const{item:o, gs:r, es:i, ks:c}of n.bs){
      if(t[k]&o.bit)continue;
      const f=c[t.p], l=e+n.Xt(t, f);
      if(f>=i||f>(n.w>=55?22:12)||l>n.J)continue;
      const u=o.ut>=l?1:.35;
      s=lt(s, .5*r*u*ft(1, (i-f)/10)/(1+.13*f))}
    return s}

  evaluate(e, n){
    const s=this;
    if(!e)return-it;
    if(!n&&e.ps)return e.ps[0];
    const o=ht(e), r=e[J]?s.Xt(e, s.it[e.p]):0;
    if(o+r>s.J||e[J]&&e.Bt<o+r)return-it;
    const[i, c, , l=c]=n??s.gain(e.Nt), u=o+r, p=lt(0, s.Q-u), h=e.Pt||e.xt, d=s.Dt(e.p)-s.Dt(s.K), m=e.zt+.43*r*lt(0,
      u-e.ut), w=(s.w>=55?s.caution:1)*(1+.45*(s.leading>0&&s.Y>.75)), y=s.pt, g=y&&h&&!(e[k]&y.bit)&&u>=y[f]&&o-pt(h,
      s.me[N])<=y[f]?.1+.012*ft(12, h):0, x=lt(0, 1-s.own[a]/36), v=t.exp(-w*(.092*e.It+.011*m+.026*lt(0, -e.Mt)+g));
    let q=0;
    for(let t=0;t<4;++t){
      const n=s.map[b](e.p, t);
      n>=0&&t!==rt[e.At]&&s[K][n]!==s.C&&!(e.Nt&s.map.bit(n))&&(q+=.45+.55*ft(1, lt(0, s.dt.q[n]-u)/10))
    }
    const A=lt(0, 1-ut(h-s.V)/s.V), z=lt(0, e.a-s.kt.a), $=ft(9, e.deep)*(.42-.16*s.H)+(4.5+8*(1-s.Y))*z+2.65*d+.8*q,
      I=ft(10, p)*(.24+.19*q)*ft(1, (s.J-u)/8), S=(1-v)*(.74*s[P][V]+.44*ft(s[P][C], s.J-o)+.22*s.kt.xt), T=i+.18*c+(.82+.45*s.Y)*l,
      E=(2.7+5*(1-s.H)*(1-x))*A, D=1/(1+((s.w>=55?.011:.024)+.03*x)*u), O=(.12+.18*x)*o+.185*r+(.11-.075*s.H)*e.St,R=(v*(D*(T+$+E+s.ys(e,
      u))+I)+(.75+.25*v)*e.$t+v*e.Et-S-O)/s.Q;
    return e.As=v, n||(e.ps=[R, v]), R}

  Ft(e, n, s){
    const o=this, r=lt(e.D, e.ut)-n, i=r>=1?1:0===r?.78:lt(e.ut<=2?.22:.48, .65+.09*r), c=lt(0, 1-ut(r)/7);
    let f=0;
    if("saber"===e[x]){
      const e=o[P][R]>0?lt(o[P][R], t.ceil(2500/o[I].tick)):0;
      if(o.J-n<e)return 0;
      f=o.w*o[P].saberRows*.6 }else if("hourglass"===e[x])o.mt&&(f=.9*ft(o.J-n, o[P][O][1])+.45*o.kt.xt);else if("megabomb"===e[x]||
      "bomb"===e[x]&&o.own[a]>=(o.F[1]?.[E]??0)){
      const t="megabomb"===e[x]?o[P].megaBombSize:o[P].bombSize[0];
      f=ft(o.own[a], .62*t*t)}
    return i*(o.Ct(e[x], n, s)+c*f*.68)}

  Yt(){
    const t=this;
    if(!t[S].vs&&(t[S].nodes>=t[I].maxNodes||i.now()>=t[S][U]))throw ct
  }

  Xt(t, e){
    return pt(e+t.t, lt(0, t[N]-t[f]+1))-t.t}

  ts(t, e, n, s=!0, o=!1, i=null){
    const l=this;
    l.Yt();
    const u=t=>e<0?!t[J]&&l[K][t.p]===l.C:i?r(t[k]&i.bit):t.p===e;
    if(u(t))return t;
    const p=l.map, d=e<0?l.it:null;
    let w=null;
    if(e<0){
      if(!p.u||d[t.p]<=2){
        const t=p.W;
        w=t.nt??=p.directed(l.own, "home")}}else if(!p.u)if(i){
      const t=p.xs??=nt(), e=i.lt.join(",");
      w=t.get(e), w||(w=p.directed(i.lt, "pickup", 48)[v](), t.size>=24&&t[F](t.keys()[b]()[M]), t.set(e, w))
    }else w=p.directed([e], "goal", 48);
    const y=t=>w?w[5*t.p+t.At]:d?d[t.p]:ut(p.x[t.p]-p.x[e])+ut(p.y[t.p]-p.y[e]), g=y(t);
    if(g===it)return null;
    const x=new xt, N=nt();
    for(x[h](g, t);x[a]&&n-- >0;){
      const e=x.pop();
      if(u(e))return e;
      if(!(e.vt[a]-t.vt[a]>=48))for(let n=0;n<4;++n){
        const r=l[B](e, n, s);
        if(!r||o&&e[J]&&!r[J])continue;
        const d=u(r)?0:y(r);
        if(d===it||ht(r)+l.Xt(r, d)>l.J)continue;
        if(r[J]&&r.xt+l.it[r.p]>l[$]+1)continue;
        const w=2*(5*r.p+r.At)+r.t, b=r.vt[a]-t.vt[a]+2.2*r.It+.055*(r.zt-t.zt)+.08*r.St;
        let g=N.get(w);
        g||N.set(w, g=[]);
        const v=g.find(t=>t[J]===r[J]&&t[f]===r[f]&&t[k]===r[k]), q={trail:r[J], turn:r[f], items:r[k], score:b};
        if(v){
          if(v[m]<=b)continue;
          c.assign(v, q)}else if(g[a]<3)g[h](q);else{
          const t=g.reduce((t, e)=>t[m]>e[m]?t:e);
          if(t[m]<=b)continue;
          c.assign(t, q)}
        const A=i?lt(0, i.D-ht(r)-l.Xt(r, d)):0;
        x[h](b+1.13*d+A+(p.b[r.p]?.12:0), r)}}
    return null}}

class Jt{

  constructor(t){
    const e=this;
    e.c=t, e.map=t.map, e.kt=t.kt, e.es=ft(t.J+ft(t.J, t.me[N]), t[$]+1)
  }

  step(t, e){
    return this.c[B](t, e)}

  replay(t){
    let e=this.kt;
    for(let n=0;n<t[a];++n)if(!(e=this.step(e, o(t[n]))))return null;
    return e }

  distance(t, e){
    const n=this;
    return ut(n.map.x[t]-n.map.x[e])+ut(n.map.y[t]-n.map.y[e])
  }

  guide(t, e, n, s=null, o=!1){
    return this.c.ts(t, e, n, !0, o)}

  value(t, e){
    return t?[this.c.evaluate(t, e), t.ps?.[1]??t.As??0]:[-it, 0]
  }

  *Ns(){
    const t=this.c;
    if(this.kt[J]||t.ht)return;
    const e=t.is(t.frontier());
    yield*t.os(e), yield*t.hs(e), yield*t.fs(e), yield*t.beam([this.kt, ...e[v](0, 5).map(t=>t[1])], t.V+8, t[I].deeper?8:6)
  }

  close(t, e=60){
    const n=t[J]?this.c.Zt(t, e):t;
    return n?.Nt&&!n[J]?n:null}

  *returns(e=n.close(n.kt, 132)){
    const n=this, s=n.c;
    if(e&&(yield e), !(!n.kt[J]||s.bt<=1||n.kt.xt>=s[$]))for(let o=0;o<4;++o){
      let r=n.kt;
      const i=lt(3, ft(7, t.round((s.V-n.kt.xt)/3)));
      for(let t=1;t<=i&&(r=n.step(r, o), r);++t){
        if(!r[J]||1===t||3===t||t===i){
          const s=n.close(r, 1===t?45:28);
          s&&s.vt!==e?.vt&&(yield s)}
        if(!r[J])break}}}

  score(t){
    return this.c.evaluate(t)}

  *Ms(){
    const t=this, e=t.c, n=t.map, s=n.core(), o=s[e.K];
    if(o<1||o===it||e.Y>.65)return;
    const r=n[y]([e.K], it, n.Is??=j(n.n)), i=lt(o+1, at(ft(n.w, n.h)/4)), c=et();
    for(const f of[.68, 1, .47]){
      const l=i*f;
      let u=-1/0, a=-1;
      for(let t=0;t<n.n;++t){
        if(s[t]>=o||r[t]<3||e[K][t]===e.C||c.has(t)||pt(r[t]+e.it[t]+2, e.me[N])>e.J)continue;
        const i=1.7*(o-s[t])-2.05*ut(l-r[t])+n.a[t]+.08*ft(20, e.dt.q[t]);
        i>u&&(u=i, a=t)}
      if(a<0)continue;
      c.add(a);
      const p=t.guide(t.kt, a, 100, null, !0);
      if(p?.[J])for(const e of[(p.At+1)%4, (p.At+3)%4]){
        let n=p;
        const s=lt(3, at(.65*l));
        for(let o=1;o<=s;++o){
          const r=t.step(n, e);
          if(!r)break;
          if(n=r, 3===o||o===s||!n[J]){
            const e=t.close(n, 85);
            e&&(yield e)}
          if(!n[J])break}}}}}
const Ct=5, Kt=36, zt=28, $t=6;

class It{

  constructor(n, s, o){
    const r=this;
    r.w=n, r.h=s, r.C=o, r.Bs=null, r.$s=t.ceil(n/8), r.Rs=j(r.$s*t.ceil(s/8)), r.Es=j(n*s), r.Ss=nt(), r.zs=[], r.Ps=0,
      r.Ts=j(ft(n*s, 384)), r.I={ink:e(s), free:e(s), outside:e(s), unknown:e(s), seed:e(s), seen:e(s), B:Q(s), queue:j(s+1)},
      r.qs=nt(), r.heap=new xt, r.Ls=nt(), r.ts=null, r.Os=0
  }

  observe(t){
    const e=this, n=t[K], s=e.Bs;
    if(!s)return void(e.Bs=n[v]());
    const o=48+e.C;
    let r=!1;
    for(let i=0;i<e.h;++i){
      const c=n[i], l=s[i];
      if(c===l)continue;
      s[i]=c;
      const u=(i>>3)*e.$s;
      for(let n=0;n<e.w;++n){
        const s=l[p](n), a=c[p](n);
        if(s===a)continue;
        e.Rs[u+(n>>3)]=t[f]+1;
        const h=i*e.w+n;
        a===o?(e.Ss[F](h), e.Es[h]=0, r=!0):s===o&&(e.Ss.set(h, t[f]), e.Es[h]=0, r=!0)
      }}
    r&&e.qs.clear()}

  groupLosses(t){
    const e=this, {Ss:n, Ts:s, Es:o}=e, r=t.map, c=t.s[f];
    if(n.size<5)return;
    let l=512;
    for(const[t, f]of n){
      if(l<5||i.now()>=e[U])break;
      if(n[F](t), --l, c-f>Kt)continue;
      let u=1, p=f;
      s[0]=t;
      for(let t=0;t<u&&l&&u<s[a]&&(31&~t||!(i.now()>=e[U]));++t){
        const e=s[t];
        for(let t=0;t<4&&l&&u<s[a];++t){
          const o=r[b](e, t), i=n.get(o);
          void 0!==i&&(n[F](o), --l, c-i>Kt||(s[u++]=o, p=lt(p, i)))
        }}
      if(u<5)continue;
      const d=++e.Ps;
      let m=r.w, w=r.h, y=0, g=0;
      for(let t=0;t<u;++t){
        const e=s[t];
        o[e]=d, m=ft(m, r.x[e]), y=lt(y, r.x[e]), w=ft(w, r.y[e]), g=lt(g, r.y[e])
      }
      e.zs[h]({id:d, age:p, lt:s[v](0, u), Us:{x0:m, x1:y, y0:w, y1:g}, _s:-1}), e.Os=c
    }
    e.zs[a]>12&&(e.zs.sort((t, e)=>(e[E]??e.lt[a])-(t[E]??t.lt[a])||e.age-t.age), e.zs[a]=12)
  }

  refresh(t, n){
    const s=this, {x0:o, x1:r, y0:i, y1:f}=n.Us, l=t.map;
    let u=0;
    for(let t=lt(0, i-1)>>3;t<=ft(l.h-1, f+1)>>3;++t)for(let e=lt(0, o-1)>>3;e<=ft(l.w-1, r+1)>>3;++e)u=lt(u, s.Rs[t*s.$s+e]);
    if(n._s===u)return;
    const p=n.rows??=e(f-i+1), d=n.live??=[];
    d[a]=0, p[w](0n);
    let m=0, y=0, g=r, k=o, x=f, v=i, N=!0;
    for(const e of n.lt){
      if(s.Es[e]!==n.id)continue;
      const o=l.x[e], r=l.y[e];
      if(d[h](e), p[r-i]|=l.N[o], ++m, y+=t[K][e]>=0, N)for(let o=0;o<4;++o){
        const r=l[b](e, o);
        if(r<0||t[K][r]!==t.C&&s.Es[r]!==n.id){
          N=!1;
          break}}
      g=ft(g, o), k=lt(k, o), x=ft(x, r), v=lt(v, r)}
    c.assign(n, {_s:u, area:m, js:y, J:g, right:k, top:x, bottom:v, Ds:N})
  }

  rank(e, n){
    const s=[];
    for(const o of this.zs){
      if(i.now()>=this[U])break;
      if(this.refresh(e, o), o[E]<5)continue;
      let r=0, c=-1;
      const f=t.ceil(o.live[a]/36);
      for(let t=0;t<o.live[a];t+=f){
        const s=o.live[t], i=e.it[s], f=e.et[s]+i;
        if(f>n||e.kt.xt+i>e[$]+1)continue;
        const l=lt(1, pt(f, e.me[N]));
        if(e.rt[e.map.y[s]]<=l)continue;
        const u=1/(1+.08*lt(0, l+1-e.dt.q[s])), a=(ft(o[E], 72)+.6*ft(o.js, 72))*u/(l+3+.12*i);
        a>r&&(r=a, c=s)}
      c>=0&&s[h]({Cs:o, point:c, r})}
    return s.sort((t, e)=>e.r-t.r)[v](0, 3)}

  ideas(t, e, n){
    const s=t.map, o=[];
    for(const{Cs:r, point:i, r:c}of e){
      const e=s.x[i], f=s.y[i], l=et(), u=lt(r.J, e-7), a=ft(r.right, e+7), p=lt(r.top, f-7), d=ft(r.bottom, f+7), m=[[u,
        p], [a, p], [a, d], [u, d]].map(([e, o])=>{
        let i=-1, c=it;
        for(let f=lt(p, o-2);f<=ft(d, o+2);++f)for(let l=lt(u, e-2);l<=ft(a, e+2);++l){
          const u=f*s.w+l;
          if(this.Es[u]!==r.id||t.et[u]+t.it[u]>n)continue;
          const a=3*(ut(e-l)+ut(o-f))+.04*t.et[u];
          a<c&&(i=u, c=a)}
        return i}), w=(e, i=e)=>{
        if(e<0||i<0)return;
        const f=ut(s.x[e]-s.x[i])+ut(s.y[e]-s.y[i]), u=t.et[e]+f+t.it[i];
        if(u>n)return;
        const a=e*s.n+i;
        if(l.has(a))return;
        l.add(a);
        const p=pt(u, t.me[N]), d=ft(t.dt.q[e], t.dt.q[i])-p, m=ft(6, lt(t.it[e], t.it[i])), w=f?(f+1)*(m+.35):3+.62*m*m,
          y=r.Ds?r[E]:ft(r[E], w), b=(y+.28*r.js*y/r[E])/((p+3)*(1+.1*lt(0, 1-d)));
        o[h]({Cs:r, Js:e, Ys:i, score:b+.1*c})};
      w(i);
      for(let e=0;e<4;++e){
        const n=s[b](t.K, e);
        this.Es[n]===r.id&&e!==rt[t.kt.At]&&w(n)}
      for(let t=0;t<4;++t)w(m[t]), w(m[t], m[(t+1)%4]), w(m[t], m[(t+3)%4])
    }
    return o.sort((t, e)=>e[m]-t[m])[v](0, 6)}

  search(t, e, n, s, o){
    const r=this;
    if(!e||e.Nt||e.p===n)return e;
    const{heap:c, Ls:f}=r, l=t.map, p=n<0?e=>t.it[e]:t=>ut(l.x[t]-l.x[n])+ut(l.y[t]-l.y[n]);
    c.o[a]=0, c.e=0, f.clear(), c[h](p(e.p), e);
    let d=58;
    for(;c[a]&&d--&&r.Gs<480&&(7&r.Gs||!(i.now()>=r[U]));){
      ++r.Gs;
      const e=c.pop();
      if(e.Nt||e.p===n)return e;
      if(!(e.vt[a]+p(e.p)>s))for(let r=0;r<4;++r){
        const i=l[b](e.p, r);
        if(i<0||l.x[i]<o.x0||l.x[i]>o.x1||l.y[i]<o.y0||l.y[i]>o.y1)continue;
        const d=t[B](e, r);
        if(!d)continue;
        if(n>=0&&d.Nt)continue;
        d[N]=e[N];
        const m=t.it[i], w=d.vt[a], y=pt(w+m, t.me[N]);
        if(w+m>s||d.xt+m>t[$]+1||d[J]&&d.ut+5<y)continue;
        const g=d.Nt?0:p(i);
        if(w+g>s)continue;
        const k=`${i}/${r}/${d[J][u](16)}`, x=w+1.6*d.It+(d[J]?.03*d.xt:0);
        x>=(f.get(k)??it)||(f.set(k, x), c[h](x+1.1*g, d))
      }}
    return null}

  capture(t, e){
    const n=this;
    if(n.qs.has(e))return n.qs.get(e);
    const c=t.map, f=c.h, {ink:l, free:p, outside:d, unknown:m, seed:w, seen:y, B:g, queue:k}=n.I;
    let x=c.k, v=c.k, N=e;
    for(let e=0;e<f;++e){
      if(!(15&e)&&i.now()>=n[U])return null;
      l[e]=N&c.k, N>>=c.A;
      const o=t.X[e]|l[e];
      p[e]=c.k^o, x&=p[e];
      const r=o?(o&-o)-1n:c.k, f=o?c.k^(1n<<s(o[u](2)[a]))-1n:c.k;
      d[e]=x|r|f}
    let q=0;
    for(let t=f-1;t>=0;--t)if(v&=p[t], d[t]|=v, m[t]=p[t]&~d[t], q+=yt(m[t]), q>1440)return null;
    let A=0, J=0;
    for(let t=0;t<f;++t){
      const e=d[t];
      w[t]=m[t]&(e<<1n|e>>1n|(d[t-1]??0n)|(d[t+1]??0n)), y[t]=0n, g[t]=o(r(w[t])), w[t]&&(k[J++]=t)
    }
    const C=k[a];
    let K=0;
    for(;A!==J;){
      if(K++>=512||1==(15&K)&&i.now()>=n[U])return null;
      const t=k[A];
      A=(A+1)%C, g[t]=0;
      let e=w[t]|y[t];
      for(;;){
        const n=(e|e<<1n|e>>1n)&m[t];
        if(n===e)break;
        e=n}
      y[t]=e;
      for(let n=t-1;n<=t+1;n+=2){
        if(n<0||n>=f)continue;
        const t=e&m[n]&~w[n];
        t&&(w[n]|=t, g[n]||(g[n]=1, k[J]=n, J=(J+1)%C))}}
    const z=[];
    let $=0;
    for(let e=0;e<f;++e){
      const n=c.v[e]&~t.X[e]&(l[e]|m[e]&~y[e]);
      if(!n)continue;
      const s=yt(n);
      z[h]([e, n, s]), $+=s}
    n.qs.size>=20&&n.qs[F](n.qs.keys()[b]()[M]);
    const I={area:$, rows:z};
    return n.qs.set(e, I), I}

  value(t, e, n, s){
    if(!n?.Nt||n[J]||i.now()>=this[U])return 0;
    const o=this.capture(t, n.Nt);
    if(!o?.[E])return 0;
    const r=ht(n), {y0:c}=s.Us;
    let f=o[E], l=0, u=0, a=0;
    for(let e=0;e<t.map.h;++e)if(t.rt[e]<r&&t.X[e])return 0;
    for(const[e, n, i]of o.rows){
      if(t.rt[e]<r)return 0;
      if(t.rt[e]<=ft(r+1, t.J)){
        f-=i;
        continue}
      l+=yt(n&t.Z[e]);
      const o=n&(s.rows[e-c]??0n);
      u+=yt(o);
      for(const n of bt(o))a+=t.dt.q[e*t.w+n]<=r+2}
    if(u<5)return 0;
    const[p, h]=e[M](n, [f-.22*a, l]);
    return h>=.56?p+.1*u*h/t.Q:0}

  select(t, e){
    const n=this, s=n.ts;
    n.ts=null;
    const r=t.s[f], c=ft(zt, t.J+ft(t.J, t.me[N]));
    if(c<2||n.Ss.size<5&&!n.zs[a])return null;
    if(n[U]=ft(t[S][U], i.now()+ft(4, .17*t[I].maxMs)), n.Gs=0, i.now()>=n[U])return null;
    n.zs=n.zs[l](t=>r-t.age<=Kt&&(void 0===t[E]||t[E]>=5)), n.groupLosses(t);
    const u=s?.[f]===r-1&&s.end===t.K&&s.At===t.kt.At&&n.zs.includes(s.Cs);
    if(!u&&(r<n.Os||!n.zs[a]))return null;
    const p=new Jt(t), h=t.me[N]?2:1, d=e?.Nt?p[M](e)[0]:e?t.evaluate(e):0;
    if(u&&s.vt[a]<=c){
      n.refresh(t, s.Cs);
      let e=t.kt;
      for(const t of s.vt)if(e=p.step(e, o(t)), !e||e.Nt)break;
      if(e?.vt&&n[M](t, p, e, s.Cs)>lt(.12, 1.02*d+.02)&&t.Vt(e.vt[v](0, h), !0)&&i.now()<n[U])return{f:e, Cs:s.Cs}
    }
    if(r<n.Os||i.now()>=n[U])return null;
    n.Os=r+3;
    const m=n.rank(t, c);
    if(!m[a])return null;
    let w=null, y=lt(.12, 1.08*d+.08);
    const b=et();
    for(const{Cs:s, Js:o, Ys:r}of n.ideas(t, m, c)){
      if(i.now()>=n[U]||n.Gs>=480)break;
      const{x:f, y:l}=t.map, u={x0:ft(f[t.K], f[o], f[r])-5, x1:lt(f[t.K], f[o], f[r])+5, y0:ft(l[t.K], l[o], l[r])-5,
        y1:lt(l[t.K], l[o], l[r])+5};
      let a=n.search(t, t.kt, o, c, u);
      a=n.search(t, a, r, c, u), a=n.search(t, a, -1, c, u);
      const d=a?.vt+"/"+s.id;
      if(!a?.vt||a.vt===e?.vt||b.has(d))continue;
      b.add(d);
      const m=n[M](t, p, a, s);
      m>y&&t.Vt(a.vt[v](0, h), !0)&&(y=m, w={f:a, Cs:s})}
    return i.now()<n[U]?w:null}}

class St{

  constructor(t={}){
    const e=this;
    e[I]={mode:st, maxNodes:1e4, tick:200, ...t}, e.plan="", e.Fs=-it, e[X]=-1, e[_]=-1, e.Ks=[], e[G]="stay", e[x]="stay",
      e.map=null}

  Vs(t){
    let e=0;
    for(const n of this.Ks)e+=n===t;
    return e}

  save(t, e, n=!0){
    this.Hs={ f:t, score:e, strict:n}}

  base(t, e){
    const n=this, s=t.me[N]?2:1, o=et(), i=n.Hs?.f;
    let c=null, l=null;
    const u=(r, i=0)=>{
      if(!r?.vt||o.has(r.vt))return;
      if(o.add(r.vt), !t.Vt(r.vt[v](0, s), !0))return;
      let f=e[m](r)+i;
      if(t.kt[J]&&l?.Nt&&!l[J]&&r!==l){
        const e=ht(r)-ht(l), n=r.$t-l.$t;
        e>0&&n<8&&(f-=(.55+.65*(t.own[a]<30))*e/t.Q)}
      r.Nt||r.$t||r.Et||(f-=.075*n.Vs(r.p)), f>(c?.[m]??-it)&&(c={f:r, score:f}, n.save(r, f))
    };
    l=n.plan&&t.walk(t.kt, n.plan), l&&!l[J]&&u(l, t.kt[J]?.11:.045);
    const p=r(t.kt[J]||t.ht), h=t.kt[J]&&(t.bt<=1||t.kt.xt>=t[$]), d=p?t.Zt(t.kt, 120):null;
    if(p&&(u(d), d&&c?.f===d&&(h||ht(d)+1>=t.gt||ht(d)+1>=t.J)))return n[x]="emergency", d;
    const w=l===c?.f&&l?.Nt&&l.vt[a]>=3&&l.ps?.[1]>=.76&&t.s[f]-n.Fs<(t.kt[J]?4:3)&&(!t.kt[J]||t.bt>ht(l));
    for(const e of t.pursue(w?1:3))u(e);
    if(w)return c.f;
    if(n.Fs=t.s[f], p){
      if(!h){
        for(const t of e.returns(d))u(t);
        if(!t.kt[J]||!c||c[m]<.85||t.kt.xt<.62*t.V)for(const e of t.beam([t.kt], lt(6, t.V+6-t.kt.xt), 4))u(e);
        if(!c)for(const e of t.ds())u(e)}}else{
      const n=t.frontier();
      for(const[, t]of n[v](0, 6))u(t, -.12);
      if(t.H>.25)for(const e of t.ds())u(e);
      for(const t of e.Ns())u(t);
      if(t[I].strategy)for(const t of e.Ms())u(t)}
    const y=t[k].get(t.K);
    return 1===y?.D&&!p&&t.dt.q[t.K]>1&&t.Ft(y, 1, t.me[N])/t.Q>(c?.[m]??0)+.22?(n.Qs=!0, null):c&&(c[m]>0||p)?c.f:i
  }

  Ws(t, e){
    const n=t.kt[J]||t.ht;
    for(const s of[!0, !1]){
      const o=[];
      for(let n=0;n<4;++n){
        const r=t[B](t.kt, n, s);
        if(r&&(t.Vt(r.vt, s)&&o[h](r), 2===e))for(let e=0;e<4;++e){
          const n=t[B](r, e, s);
          n&&t.Vt(n.vt, s)&&o[h](n)}}
      if(!o[a])continue;
      if(!s&&!n&&t.dt.q[t.K]>1)return null;
      const i=gt(o, e=>3*r(e.Nt)-.65*ft(24, t.it[e.p])-3.2*e.It+.25*ft(10, t.dt.q[e.p])+.4*t.Dt(e.p)+.28*e.Et-(n?0:.9*ft(35,
        t.map.W.ot[e.p]))-.27*this.Vs(e.p)+.1*e.vt[a]);
      return this.save(i, -it, s), i}
    return null}

  choose(t){
    return this.base(t, new Jt(t))}

  Xs(t, e, n){
    const s=this;
    !1!==s[I][H]&&(s[H]&&!n&&s[H].C===e[z]&&s[H].w===t[Y]&&s[H].h===t.height||(s[H]=new It(t[Y], t.height, e[z])), s[H].observe(t))
  }

  decide(t, e, n=i.now()){
    const s=this, r=t[T].find(t=>t.playerId===e), c=s[I].tick, l=ft(40, s[I].maxMs??40, lt(2, .2*c)), u=s[S]={nodes:0,
      depth:0, stop:!1, vs:!0, deadline:n+l};
    if(s[x]=s[G]="stay", s.Hs=null, s.Qs=!1, !r)return[];
    const p=t[f], d=p<=s[X];
    let m=r.y*t[Y]+r.x;
    if((d||s[X]+1!==p||m!==s[_]||r.stun||r[q])&&(s.plan="", s.Fs=-it), d&&(s.Ks[a]=0), s[X]=p, r.stun||r[q]||p>=t.config.maxTurns)return s.Xs(t,
      r, d), [];
    if(s.Ks[h](m), s.Ks[a]>12&&s.Ks.shift(), !s.map||d||s.map.w!==t[Y]||s.map.h!==t.height){
      const e=[...new Set(t.obstacles.map(e=>e.y*t[Y]+e.x))];
      s.map=new Nt(t[Y], t.height, e)}
    const w={...s[I], maxMs:l}, y=new At(t, r, s.map, w, u), g=r[N]?2:1;
    y.Gt=!0;
    const k=s.Ws(y, g);
    y.Gt=!1, u.nodes=u.depth=0, u.vs=!1;
    const A=u[U];
    let J;
    u[U]-=ft(4, .2*l);
    try{
      y.Yt(), J=s.choose(y), y.Yt()}catch(t){
      if(t!==ct)throw t;
      u.stop=!0, J=s.Hs?.f}
    const C=!s.Hs||J!==s.Hs.f||s.Hs.strict;
    let K;
    u.searchNodes=u.nodes, u[U]=A, u.vs=!0, s.Xs(t, r, d), !s[H]||u.stop||s.Qs||"emergency"===s[x]||J?.Et||(K=s[H].select(y,
      J));
    const z=J;
    K&&(J=K.f), J||s.Qs||(J=k);
    let $=J?.vt[v](0, g);
    if($&&!y.Vt($, !!K||C)&&(J=k, $=k?.vt[v](0, g), K=null), s[_]=m, s.plan="", !$)return[];
    K?s[x]=s[G]="recovery":J===k?s[x]="fallback":"emergency"===s[x]?s[G]="retreat":(s[G]=J.Et?"attack":J.$t?"item":J.Nt?"expand":"frontier",
      s[x]="frontier"===s[G]?"frontier":"planned");
    const P=J.vt[v]($[a]);
    K||J===k||(s.plan=P), K&&z?.vt.startsWith($)&&(s.plan=z.vt[v]($[a]));
    const E=[];
    for(const t of $)m=y.map[b](m, o(t)), E[h](ot[t]);
    return s[_]=m, K&&P&&(s[H].ts={vt:P, turn:p, end:m, At:o($.at(-1)), Cs:K.Cs}), E
  }}

async function Pt(){
  const{API_URL:t, GAME_ID:e, PLAYER_ID:n, PLAYER_TOKEN:s}=process.env;
  if(!(t&&e&&n&&s))throw Error("Missing API_URL, GAME_ID, PLAYER_ID or PLAYER_TOKEN");
  const o=`${t.replace(/\/+$/, "")}/game/${encodeURIComponent(e)}`, r=encodeURIComponent(n), i=new St;
  let c=-1;
  async function l(t, e){
    const n={signal:AbortSignal.timeout(3e3)};
    e&&(n.method="POST", n.body=JSON[L](e), n.headers={"content-type":"application/json", "x-player-token":s});
    const r=await fetch(o+t, n);
    if(!r.ok)throw await(r.body?.cancel()), Error(`HTTP ${r.status} ${t}`);
    return r.json()}
  for(console.log(`Territory planner ready (${i[I].mode})`);;){
    let t=70;
    try{
      const e=await l("/status");
      if("finished"===e.status)return;
      const s=e.tickInterval??500;
      if(t=ft(100, lt(18, s/10)), i[I].tick=s, "playing"===e.status&&e.currentTurn!==c){
        const t=await l("/state"), e=t.currentTurn??t[f];
        if(e!==c){
          c=e;
          const s=i.decide(t, n);
          s[a]&&await l(`/player/${r}/move`, 1===s[a]?{direction:s[0]}:{ directions:s})
        }}}catch(e){
      console.error(e.message), t=lt(t, 120)}
    await new Promise(e=>setTimeout(e, t))}}

function Tt(){
  const t=require("node:readline").createInterface({input:process.stdin}), e=nt();
  t.on("line", t=>{
    try{
      const n=JSON.parse(t), s=n.me;
      e.has(s)&&!n.reset||e.set(s, new St(n.profile));
      const c=e.get(s), f=process.cpuUsage(), l=i.now(), u=n.state[T].find(t=>t.playerId===s), p=c.plan, h=c[G], d=c[_],
        m=c.decide(n.state, s, l), w=i.now()-l, y=process.cpuUsage(f), b={directions:m, ms:w, cpuMs:(y.user+y.system)/1e3,
        peakRssBytes:1024*process.resourceUsage().maxRSS, nodes:c[S].searchNodes??0, depth:c[S].depth, budgetStops:o(c[S].stop)};
      if(n.telemetry){
        const t="expand"===h&&d===u.y*n.state[Y]+u.x&&!u.stun&&!u[q], e=m.map(t=>ot.indexOf(t)).join("")+c.plan, s=t&&
          e===p;
        b.plan={expansion:t, started:"expand"===c[G]&&r(m[a])&&!s, switchedToItem:"item"===c[G]&&t&&!s}
      }
      n[g]&&(b.decision={tactic:c[x], objective:c[G], remaining:[..."recovery"===c[x]?c[H].ts?.vt??"":c.plan].map(t=>ot[o(t)])}),
        process.stdout.write(JSON[L](b)+"\n")}catch(t){
      process.stdout.write(JSON[L]({error:t.stack??String(t)})+"\n")
    }})}
module.exports={Bot:St, Context:At, Terrain:Nt, Planner:Jt, TerritoryRecovery:It, DIR:ot}, require.main===module&&(process.argv.includes("--worker")?Tt():Pt().catch(t=>{
  console.error(t.message), process.exitCode=1}));
