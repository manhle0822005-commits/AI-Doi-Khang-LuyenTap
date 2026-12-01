// Hai Trinh | 40x40 | 500 luot. Thu tu san: ITEM_ORDER. Moc dem nguoc: FIRST_DROP_REMAINING.
"use strict";
const ITEM_ORDER = ["saber", "hourglass", "wing", "megabomb", "bomb"];
const FIRST_DROP_REMAINING = 350;
const t="500 turns / item priority",s=["up","right","down","left"],i=[2,3,0,1,-1],n=1e6,o=Symbol("search budget"),
   {min:e,max:r,abs:h,floor:c}=Math,f=(t,s)=>t<=2*s?t+1>>1:t-s,l=t=>t.t?t.turn:t.turn-1,u=t=>{const i=s.indexOf(t.lastDir);return i<0?4:i},a=Array.from({length:16},(t,s)=>[0,1,2,3].filter(t=>s&1<<t)),
   y=t=>t<58?t-48:t-87,w=t=>{if(!t)return 0;let s=0;const i=t.toString(16);for(let t=0;t<i.length;++t)s+=a[y(i.charCodeAt(t))].length;return s};
function*p(t){const s=t.toString(16);for(let t=s.length-1,i=0;t>=0;--t,i+=4)for(const n of a[y(s.charCodeAt(t))])yield i+n}
function d(t,s){let i,n=-1/0;for(const o of t){const t=s(o);t>n&&(i=o,n=t)}return i}
function m(t,s,i){const n=[],o=[];for(const r of t){const t=i(r);if(n.length===s&&t<=o[s-1])continue;let h=e(s-1,n.length);for(;h>0&&t>o[h-1];--h)n[h]=n[h-1],o[h]=o[h-1];n[h]=r,
   o[h]=t}return n}
class g{

 constructor(){
  this.data=[],this.serial=0}

 get length(){
  return this.data.length}

 static before(t,s){
  return t.priority<s.priority||t.priority===s.priority&&t.id<s.id}

 push(t,s){
  const i={priority:t,id:this.serial++,node:s},n=this.data;
  let o=n.length;
  for(n.push(i);o>0;){const t=o-1>>1;if(!g.before(i,n[t]))break;n[o]=n[t],o=t}
  n[o]=i}

 pop(){
  const t=this.data,s=t[0],i=t.pop();
  if(t.length){let s=0;for(let n=1;n<t.length&&(n+1<t.length&&g.before(t[n+1],t[n])&&++n,g.before(t[n],i));n=2*s+1)t[s]=t[n],s=n;t[s]=i}
  return s.node}}
class b{

 constructor(t){
  this.limit=t,this.entries=[]}

 offer(t,s){
  const i=this.entries;
  let n=e(i.length,this.limit-1);
  if(!(i.length===this.limit&&s<=i[n].score)){for(;n>0&&s>i[n-1].score;)i[n]=i[n-1],--n;i[n]={node:t,score:s}}}}
class Terrain{

 constructor(t,s,i){
  this.w=t,this.h=s,this.n=t*s;
  const n=this.n;
  this.o=new Uint8Array(n);
  for(const t of i)this.o[t]=1;
  this.open=!i.length,this.step=new Int32Array(4*n).fill(-1),this.x=new Int16Array(n),this.y=new Int16Array(n),this.l=new Float64Array(n),this.u=new Uint8Array(n),this.m=new Uint8Array(n),
   this.A=new Uint8Array(n),this.I=new Int32Array(n),this.queue=new Int32Array(n),this.k=(1n<<BigInt(t))-1n,this.M=BigInt(t),this.v=Array(s).fill(this.k),this.S=Array.from({length:t},
   (t,s)=>1n<<BigInt(s)),this.N=n<=6500?Array.from({length:n},(t,s)=>1n<<BigInt(s)):null,this.B={free:Array(s),seed:Array(s),seen:Array(s),active:new Uint8Array(s),queue:new Int32Array(s+1)};
  for(const s of i)this.v[c(s/t)]^=this.S[s%t];
  let o=0;
  for(let i=0;i<n;++i){const e=this.x[i]=i%t,r=this.y[i]=c(i/t);if(this.o[i])continue;const f=[r?i-t:-1,e+1<t?i+1:-1,r+1<s?i+t:-1,e?i-1:-1];for(let t=0;t<4;++t)f[t]>=0&&!this.o[f[t]]&&
   (this.step[4*i+t]=f[t],++this.u[i]);this.u[i]>0&&this.u[i]<=2&&++o,this.open&&(this.m[i]=this.u[i],this.I[i]=n,this.l[i]=1-.5*(h(2*e-t+1)/t+h(2*r-s+1)/s))}
  this.$=e(1,2*i.length/n+o/r(1,n-i.length)),this.open||this.analyze()}

 next(t,s){
  return this.step[4*t+s]}

 bit(t){
  return this.N?this.N[t]:1n<<BigInt(t)}

 core(){
  if(this.U)return this.U;
  const t=[];
  this.R=0n;
  for(let s=0;s<this.n;++s)4*this.x[s]<this.w||4*this.x[s]>=3*this.w||4*this.y[s]<this.h||4*this.y[s]>=3*this.h||this.u[s]<2||(t.push(s),this.R|=this.bit(s));
  return this.U=this.distances(t)}

 ink(t){
  let s=0n;
  for(const[i,n]of t)s|=this.bit(n*this.w+i);
  return s}

 distances(t,s=n,i=new Int32Array(this.n)){
  i.fill(n);
  const o=this.queue,e=this.step;
  let r=0,h=0;
  for(const s of t)i[s]===n&&(i[s]=0,o[h++]=s);
  for(;r<h;){const t=o[r++],c=i[t]+1;if(!(c>s))for(let s=4*t,r=s+4;s<r;++s){const t=e[s];t>=0&&i[t]===n&&(i[t]=c,o[h++]=t)}}
  return i}

 analyze(){
  const t=this.n,s=new Int32Array(t).fill(-1),i=new Int32Array(t),o=new Int32Array(t).fill(-1),h=new Uint8Array(t),c=new Uint8Array(t),f=new Int32Array(t),l=new Int32Array(t),u=new Int32Array(t),
   a=new Int32Array(t),y=new Int32Array(t).fill(-1);
  let w=0;
  for(let p=0;p<t;++p){if(s[p]>=0||this.o[p])continue;let t=1;f[0]=p,s[p]=i[p]=w++;const d=[p];for(;t;){const n=f[t-1];if(4===c[n]){--t;const r=o[n];r<0?h[n]>1&&(this.A[n]=1):(i[r]=e(i[r],
   i[n]),o[r]>=0&&i[n]>=s[r]&&(this.A[r]=1));continue}const r=this.next(n,c[n]++);r<0||(s[r]<0?(o[r]=n,++h[n],s[r]=i[r]=w++,d.push(r),f[t++]=r):r!==o[n]&&(i[n]=e(i[n],s[r])))}let m=p;
   for(const t of d)l[t]=n;if(d.length>4)for(let t=0;t<5;++t){this.distances([m],n,a);let t=-1;for(const s of d)u[s]+=a[s],l[s]=e(l[s],a[s]),l[s]>t&&(m=s,t=l[s])}let g=0,b=n;for(const t of d)g=r(g,
   u[t]),b=e(b,u[t]);for(const t of d){let s=this.u[t];for(let i=0;i<4;++i){const n=this.next(t,i);if(!(n<0))for(let i=0;i<4;++i){const o=this.next(n,i);o>=0&&y[o]!==t&&(y[o]=t,++s)}}this.I[t]=d.length,
   this.m[t]=s,this.l[t]=.72*(g===b?.5:(g-u[t])/(g-b))+.28*e(1,s/13)}}}

 floodGain(t,s,i,n=!1){
  const{free:o,seed:e,seen:r,active:h,queue:c}=this.B,f=this.h,l=c.length,u=1n|this.S[this.w-1];
  r.fill(0n),h.fill(1);
  for(let i=0;i<f;++i)o[i]=this.k^(t[i]|s&this.k),s>>=this.M,e[i]=0===i||i===f-1?o[i]:o[i]&u,c[i]=i;
  let a=0,y=f;
  for(;a!==y;){const t=c[a];a=(a+1)%l,h[t]=0;let s=e[t]|r[t];if(s!==r[t]){for(;;){const i=(s|s<<1n|s>>1n)&o[t];if(i===s)break;s=i}r[t]=s;for(let i=t-1;i<=t+1;i+=2)if(i>=0&&i<f){const t=s&o[i]&~e[i];
   if(!t)continue;e[i]|=t,h[i]||(h[i]=1,c[y]=i,y=(y+1)%l)}}}
  let p=0,d=0,m=0n;
  for(let s=f-1;s>=0;--s){const o=this.v[s]&~(t[s]|r[s]);p+=w(o),d+=w(o&i[s]),n&&(m=m<<this.M|o)}
  return[p,d,m]}

 horizon(t){
  if(this.open)return 25;
  const{x:s,y:i,w:n,h:o,o:h,u:c,A:f}=this;
  let l=0,u=0;
  for(let a=r(1,i[t]-6);a<=e(o-2,i[t]+6);++a)for(let i=r(1,s[t]-6);i<=e(n-2,s[t]+6);++i){const t=a*n+i;++l,u+=h[t]?2:.52*(4-c[t])+.8*f[t]}
  const a=.48*this.$+.83*u/r(1,l);
  return 25-13*e(1,2.7*a)}

 directed(t,s,o=52){
  const e=this.O??={},r=e[s]??=new Int32Array(5*this.n),h=e.queue??=new Int32Array(5*this.n);
  r.fill(n);
  let f=0,l=0;
  for(const s of t)for(let t=0;t<5;++t){const i=5*s+t;r[i]=0,h[l++]=i}
  for(;f<l;){const t=h[f++],s=t%5,e=r[t]+1;if(4===s||e>o)continue;const u=this.next(c(t/5),i[s]);if(!(u<0))for(let t=0;t<5;++t){const o=5*u+t;s!==i[t]&&r[o]===n&&(r[o]=e,h[l++]=o)}}
  return r}}
class A{

 constructor(t){
  const{map:s,P:o,rules:h}=t,c=s.n,l=s.threatWork??={T:new Int32Array(c),layers:[],wing:[],trace:Array.from({length:4},()=>new Uint8Array(c)),cut:Array.from({length:4},()=>new Uint8Array(c)),
   L:new Uint8Array(c)};
  this.T=l.T,this.T.fill(n),this._=[],this.trace=l.trace,this.cut=l.cut,this.L=l.L,this.L.fill(0),this.j=[new Set,new Set,new Set,new Set],this.C=[0n,0n,0n,0n];
  for(let t=0;t<4;++t)this.trace[t].fill(0),this.cut[t].fill(0);
  const a=[...t.items].filter(([,t])=>"wing"===t.kind),y=a.slice(0,3).map(([t,i],n)=>[t,i.delay,s.distances([t],30,l.wing[n]??=new Int32Array(c))]);
  for(let w=0;w<o.length;++w){const p=o[w],d=t.cell(p),m=p.wing;this.L[d]=1;const g=r(p.stun,p.freeze),b=r(0,m-g),A=s.distances([d],n,l.layers[w]??=new Int32Array(c)),I=a.some(([t,
   s])=>s.delay<=1&&A[t]<=(m?2:1)),k=y.filter(([t])=>A[t]!==n).map(([t,s,i])=>[r(1,s,g+f(A[t],b)),i]);for(let t=0;t<c;++t){let s=A[t]===n?n:g+f(A[t],b);for(const[i,o]of k)o[t]!==n&&
   (s=e(s,i+f(o[t],h.wingTurns[1])));A[t]=s,this.T[t]=e(this.T[t],s)}this._.push(A);let M=[[d,u(p),s.ink(p.trail),g,p.trail.length]];for(let n=0;n<2;++n){let o=M;const e=new Map,r=n<m||
   1===n&&I;for(let f=0;f<2;++f){const l=2*n+f,u=new Map;for(const a of o){const[o,y,w,d,m]=a;if(this.trace[l][o]=1,e.set(`${o}/${y}/${d}/${w.toString(16)}`,a),!(n<d||f>=(r?2:1)))for(let e=0;
   e<4;++e){const r=s.next(o,e);if(r<0||e===i[y])continue;this.trace[l][r]=1,this.cut[l][r]=1,this.j[l].add(r*c+o);const f=s.bit(r);let a;this.C[l]|=f,a=w&f?[r,4,0n,n+1+h.stunTurns,
   0]:t.owner[r]===p.index||m>=t.maxTrail?[r,e,0n,d,0]:[r,e,w|f,d,m+1],u.set(`${r}/${a[1]}/${a[3]}/${a[2].toString(16)}`,a)}}if(o=[...u.values()],1===f)for(const[t,s]of e)u.has(t)||
   o.push(s)}M=o}}}}
class Context{

 constructor(t,s,i,o,h){
  this.s=t,this.me=s,this.map=i,this.w=i.w,this.options=o,this.stats=h,this.D=s.index,this.rules=t.rules,this.maxTrail=this.rules.maxTrail,this.left=t.config.maxTurns-t.turn,this.q=t.turn/t.config.maxTurns,
   this.P=t.players.filter(t=>t.index!==s.index),this.J=d(this.P,t=>t.score??0),this.leading=(s.score??0)-(this.J?.score??0),this.Y=this.P.slice().sort((t,s)=>s.area-t.area),this.G=this.cell(s),
   this.F=i.horizon(this.G),this.K=(25-this.F)/13,this.H=r(1,e(this.left,Math.round(1.36*this.F)));
  const c=i.V??={rows:[],owner:new Int8Array(i.n),own:[],W:Array(i.h).fill(0n),X:Array(i.h).fill(0n),from:-1},{rows:l,owner:a,own:y,W:w,X:m}=c;
  let g=!1,b=!c.Z;
  for(let s=0;s<i.h;++s){const n=t.owner[s];if(n===l[s])continue;g=!0,l[s]=n;let o=0n,e=0n;for(let t=0;t<i.w;++t){const r=n.charCodeAt(t),h=46===r?-1:r-48;a[s*i.w+t]=h,h===this.D?o|=i.S[t]:h>=0&&
   (e|=i.S[t])}b||=o!==w[s],w[s]=o,m[s]=e}
  if(g&&(c.version=(c.version??0)+1),b){y.length=0;for(let t=0;t<i.h;++t)for(const s of p(w[t]))y.push(t*i.w+s);c.Z=i.distances(y,n,c.Z),c.tt=null;const t=y.filter(t=>{for(let s=0;
   s<4;s++){const n=i.next(t,s);if(n>=0&&a[n]!==this.D)return!0}return!1});c.st=i.distances(t,n,c.st)}
  c.from!==this.G&&(c.it=i.distances([this.G],48,c.it),c.from=this.G),this.owner=a,this.own=y,this.W=w,this.X=m,this.Z=c.Z,this.nt=this.Z[this.G],this.it=c.it,this.ot=(i.et??=new Int32Array(i.h)).fill(n);
  for(const n of t.pendingSlashes??[])if(n.by!==s.playerId){const s=r(1,n.turn-t.turn);for(let t=r(0,n.rows[0]);t<=e(i.h-1,n.rows[1]);++t)this.ot[t]=e(this.ot[t],s)}
  this.rt=new Map;
  for(let t=0;t<this.P.length;++t)for(const[s,n]of this.P[t].trail){const o=n*i.w+s,e=this.rt.get(o);e?e.push(t):this.rt.set(o,[t])}
  this.items=new Map;
  const I=500!==t.config.maxTurns||this.left<=FIRST_DROP_REMAINING?[...t.items,...t.upcomingItems??[]]:[];
  for(let s=0;s<I.length;++s){const{type:o,turn:h,x:c,y:f}=I[s],l=r(0,(h??t.turn)-t.turn);if(l>e(this.left,14))continue;const u="megabomb"===o||"saber"===o?2:1,a={cells:[],bit:1n<<BigInt(s),
   i:s,kind:o,delay:l,ht:n};for(let t=f;t<e(i.h,f+u);++t)for(let s=c;s<e(i.w,c+u);++s){const n=t*i.w+s;i.o[n]||(a.cells.push(n),this.items.set(n,a))}}
  const k=[...this.items].filter(([,t])=>"saber"===t.kind||"wing"===t.kind||"hourglass"===t.kind).map(([t])=>t),M=k.join(",");
  i.ct!==M&&(i.ct=M,i.ft=i.distances(k,48,i.ft)),this.lt=new A(this);
  for(const[t,s]of this.items)s.ht=e(s.ht,this.lt.T[t]);
  if(this.ut=null,this.yt=this.Y.filter(t=>t.area>s.area).length<=this.rules.freezeTargets,this.yt)for(const[t,i]of this.items){if("hourglass"!==i.kind)continue;const n=r(1,i.delay,
   i.ht),o=r(1,i.delay,f(this.it[t],s.wing));n>7||o<n||(!this.ut||n<this.ut.turn)&&(this.ut={turn:n,bit:i.bit})}
  const v=this.Y[this.rules.freezeTargets]?.area??-1;
  this.wt=0;
  for(const t of this.Y.slice(0,this.rules.freezeTargets))t.area>v&&(this.wt|=1<<this.P.indexOf(t));
  this.dt=n,this.gt=n;
  for(const[t,n]of s.trail)this.dt=e(this.dt,this.ot[n]),this.gt=e(this.gt,this.lt.T[n*i.w+t]);
  const[x,S]=s.trail[0]??[s.x,s.y];
  this.origin=S*i.w+x,this.root={p:this.G,bt:u(s),path:"",trail:i.ink(s.trail),At:s.trail.length,It:0n,turn:1,t:0,wing:s.wing,margin:e(this.dt,this.gt),kt:0,ht:this.gt,Mt:this.dt,
   items:0n,vt:0,xt:0,St:0,Nt:0,Bt:0,$t:0,deep:0,l:i.l[this.G],Ut:0,Rt:0,Et:0},this.root.arc=0;
  let N=this.origin;
  for(const[t,n]of s.trail)this.root.arc+=(i.x[N]-i.x[this.origin])*(n-i.y[this.origin])-(i.y[N]-i.y[this.origin])*(t-i.x[this.origin]),N=n*this.w+t;
  this.zt=Array.from({length:8},()=>[]),this.modelOpponents(),this.Ot=new Map,this.Pt=new Map,this.Tt=(i.Lt??=new Float64Array(i.n)).fill(NaN)}

 modelOpponents(){
  const t=this.map,s=t.memory??=new Map;
  this._t=new Map,this.jt=this.P.map((i,o)=>{const h=s.get(i.index),c=this.cell(i),l=u(i),a=this.s.turn-(h?.turn??this.s.turn),y=a>0?.88*h.rate+.12*r(-4,e(5,(i.score-h.score)/a)):0,
   w=1===a&&c!==h.G?.75*h.Ct+.25*(l===h.dir):h?.Ct??.5;let p=h?.Z,d=h?.Dt;if(!p||h.version!==t.V.version){const s=[];d=0n;for(let n=t.h-1;n>=0;--n){let o=0n;for(let e=0;e<t.w;++e)this.owner[n*t.w+e]===i.index&&
   (s.push(n*t.w+e),o|=t.S[e]);d=d<<t.M|o}p=t.distances(s,n,p)}const m=t.ink(i.trail),g=r(i.freeze,i.stun),b=g+f(p[c],r(0,i.wing-g)),A=i.score+y*this.H+(b<this.H?.65*i.trail.length:0),
   I={ship:i,G:c,dir:l,Ct:w,Z:p,Dt:d,rate:y,score:i.score,turn:this.s.turn,version:t.V.version,qt:A,ink:m,wait:g,wing:i.wing,index:o};s.set(i.index,I);let k=-1/0;for(const[t,s]of this.items){const i=r(1,
   s.delay,this.lt._[o][t]),n=("wing"===s.kind||"hourglass"===s.kind?15:11)/(i+1);i<=10&&n>k&&(k=n,I.goal=t)}let M={...I},v=n;const x=[];for(let s=1;s<=7&&v===n;++s)for(let n=0;n<(M.wing>=s?2:1);
   ++n){if(s<=M.wait)continue;const n=this.reaction(M,this.G,this.root.trail,s);if(!(n<0))if(M.G=t.next(M.G,n),M.dir=n,this.zt[s].push([M.G,o]),this.owner[M.G]===i.index){if(M.ink){v=s;
   break}}else M.ink|=t.bit(M.G),x.push([M.G,s])}I.close=v;for(const[t,s]of x)if(s<v&&!this.rt.has(t)){const i=this._t.get(t)??[];i.push({i:o,start:s,end:e(v,8)}),this._t.set(t,i)}return I}),
   this.Jt=Math.max(0,...this.jt.map(t=>t.qt));
  const i=t.Yt,o=this.me.score??0,h=i&&this.s.turn>i.turn?.88*i.rate+.12*r(-4,e(5,(o-i.score)/(this.s.turn-i.turn))):0;
  t.Yt={turn:this.s.turn,score:o,rate:h},this.leading=o+h*this.H-this.Jt,this.J=d(this.jt,t=>t.qt)?.ship}

 reaction(t,s,n,o){
  const{map:e}=this,r=(t,s)=>h(e.x[t]-e.x[s])+h(e.y[t]-e.y[s]),c=t.ink&&(t.ship.trail.length+o>=8||this.it[t.G]<=5||t.Z[t.G]+t.ship.trail.length+o>=this.maxTrail-2);
  let f=-1,l=-1/0;
  for(let o=0;o<4;++o){const h=e.next(t.G,o);if(h<0||o===i[t.dir]||t.ink&e.bit(h))continue;let u=(o===t.dir)*(.65+t.Ct)+.22*e.u[h];n&e.bit(h)&&(u+=12),c?u-=2.8*t.Z[h]:null!=t.goal?u-=1.7*r(h,
   t.goal):u+=.6*(this.owner[h]!==t.ship.index)+.09*(n?-r(h,s):e.l[h]),u>l&&(l=u,f=o)}
  return f}

 relative(t){
  return this.jt.length?this.Jt-Math.max(...this.jt.map(s=>s.qt-w(t&s.Dt))):0}

 tactical(t){
  if(!t.vt&&!t.St&&this.lt.T[this.G]>6&&this.gt>5)return 0;
  const s=this.jt.map(t=>({...t})),i=this.map;
  let n=this.G,o=this.root.trail,h=0,c=0,f=this.me.wing,l=0n;
  for(let u=1;u<=e(4,this.left);++u){this.checkBudget();const e=u<=f?2:1,a=s.map(t=>u<=t.wing);for(let y=0;y<2;++y){const p=n,d=y<e&&h<t.path.length;if(d&&(n=i.next(n,Number(t.path[h++]))),
   n<0)return c-8;const m=s.map((t,s)=>{const n=u<=t.wait||y>0&&!a[s]?-1:this.reaction(t,p,o,u);return{dir:n,to:n<0?t.G:i.next(t.G,n)}}),g=new Set;for(let t=0;t<s.length;++t){let t=!1;
   for(let i=0;i<m.length;++i)for(let n=0;n<i;++n){const o=g.has(i)?s[i].G:m[i].to,e=g.has(n)?s[n].G:m[n].to;(o===e||o===s[n].G&&e===s[i].G)&&(g.has(i)&&g.has(n)||(t=!0),g.add(i),
   g.add(n))}if(!t)break}for(let e=0;e<s.length;++e){const h=s[e];if(g.has(e)){if(h.ink=0n,h.dir=4,h.wait=r(h.wait,u+(this.rules.collisionStunTurns??1)),n===h.G)return c-8;continue}const{to:a,
   dir:y}=m[e];if(a===n||a===p&&h.G===n)return c-8-.4*w(o);if(y>=0&&o&i.bit(a))return c-this.rules.breakBonus-3;if(d&&h.ink&i.bit(n)&&(c+=t.St?2:6,h.ink=0n,h.wait=u+this.rules.stunTurns),
   y<0)continue;h.G=a,h.dir=u>h.wait?y:4,u>h.wait&&(h.ink=this.owner[a]===h.ship.index?0n:h.ink|i.bit(a));const b=this.items.get(a);if(b&&!(l&b.bit)&&b.delay<u&&(l|=b.bit,t.items&b.bit&&
   (c-=.65*this.itemValue(b,u,f)),"wing"===b.kind&&(h.wing=u+this.rules.wingTurns[0]),"hourglass"===b.kind&&this.yt))return c-3}if(d){o=this.owner[n]===this.D?0n:o|i.bit(n);const t=this.items.get(n);
   if(t&&!(l&t.bit)&&t.delay<u&&(l|=t.bit,"wing"===t.kind&&(f=u+this.rules.wingTurns[0]),"hourglass"===t.kind))for(const t of s)this.wt&1<<t.index&&(t.wait=u+this.rules.freezeTurns[0])}}}
  return c}

 secondCycle(t,s){
  if(!s||t.trail||this.left-l(t)<3)return 0;
  const n=this.map,o=this.W.map((t,i)=>t|s>>BigInt(i*n.w)&n.k);
  let e=0;
  for(let h=0;h<4;++h)for(const c of[(h+1)%4,(h+3)%4]){this.checkBudget();let f={...t,It:s},u=!1;const a=this.K>.4?2:3;for(const[y,w]of[[h,a],[c,a],[i[h],a+1],[i[c],a]]){for(let i=0;
   i<w;++i){const i=f;if(f=this.move(f,y),!f)break;if(f.trail&&(u=!0),i.trail&&!f.trail){const[h,,c]=n.floodGain(o,i.trail,this.X,!0),u=l(f)-l(t),a=(h+this.relative(c|s)-this.relative(s))*Math.exp(-.12*(f.kt-t.kt)-.015*(f.Bt-t.Bt))/(1+.16*u);
   e=r(e,a);break}}if(!f||u&&!f.trail)break}}
  return e}

 cell(t){
  return t.y*this.w+t.x}

 control(t){
  if(!Number.isNaN(this.Tt[t]))return this.Tt[t];
  const s=f(this.it[t],this.me.wing),i=this.lt.T[t],n=e(1,r(-1,(e(40,i)-e(40,s))/18)),o=this.map.u[t]/4,h=this.map.open?o:e(1,this.map.m[t]/13),c=1.25-.6*this.q;
  return this.Tt[t]=c*(1.1*this.map.l[t]+.25*(o+h)+.35*n-.32*this.map.A[t]-.4*(o<=.25))}

 itemBase(t,s,i){
  const n=r(0,this.left-s),o=this.rules;
  if("wing"===t){const[t,h]=o.wingTurns;return 4*r(0,e(n,(t+h)/2)-r(0,i-s))}
  if("hourglass"===t){let t=0;const i=e(n,(o.freezeTurns[0]+o.freezeTurns[1])/2);for(const n of this.Y.slice(0,o.freezeTargets))t+=r(0,i-r(0,r(n.freeze,n.stun)-s))*(1.25+.5*(n===this.J)+.035*e(20,
   n.trail.length));return t}
  if("saber"===t)return n<(o.saberDelayTurns>0?r(o.saberDelayTurns,Math.ceil(2500/(this.options.tick??200))):0)?0:.8*this.w*o.saberRows*(1-this.own.length/this.map.n);
  if(!this.Pt.has(t)){const s="bomb"===t?this.Y.slice(0,1):this.Y,i="bomb"===t?o.bombSize[0]+o.bombSize[1]>>1:o.megaBombSize,n=i-1>>1;this.Gt??=this.Y.map(t=>{const s=[];for(let i=0;
   i<this.map.n;++i)this.owner[i]===t.index&&s.push(i);return s});let h=0;for(let t=0;t<s.length;++t){const o=this.Gt[t],c=s[t]===this.J?1:.53,f=r(1,Math.ceil(o.length/8));let l=0,
   u=0;for(let t=f>>1;t<o.length;t+=f){const s=this.map.x[o[t]]-n,h=this.map.y[o[t]]-n;for(let t=r(0,h);t<e(this.map.h,h+i);++t)for(let n=r(0,s);n<e(this.w,s+i);++n){const s=t*this.w+n,
   i=this.owner[s];i>=0&&i!==this.D&&!this.lt.L[s]&&(l+=c)}++u}h+=l/r(1,u)}this.Pt.set(t,h)}
  return this.Pt.get(t)}

 move(t,s,o=!0){
  const h=this.stats;
  15&h.nodes++||this.checkBudget();
  const{p:c,turn:f,t:l}=t,u=this.map;
  if(s===i[t.bt]||f>this.left)return null;
  const a=u.next(c,s);
  if(a<0)return null;
  const y=u.bit(a);
  if(t.trail&y)return null;
  const w=this.ot[u.y[a]],p=w>=f&&(this.owner[a]===this.D||Boolean(t.It&y));
  if(!p&&t.At>=this.maxTrail)return null;
  if(t.trail&&t.Mt<f)return null;
  const d=this.lt,m=2*(f-1)+l,g=1===f,b=f<=2&&(d.trace[m][a]||d.j[m].has(c*u.n+a));
  if(g&&(d.L[a]||b&&o))return null;
  const A=p?0n:t.trail|y,I=p&&t.trail,k=I?t.It|t.trail:t.It,M=0===l&&f<=t.wing?1:0,v=A?e(t.Mt,w>=f?w:n):n;
  if(A&&v<=f-M)return null;
  let x=d.T[a],S=f<=2&&Boolean(t.trail&d.C[m]);
  if(t.Ut&&x>=t.Rt){x=n;for(let s=0;s<this.P.length;++s){const i=d._[s][a];x=e(x,t.Ut&1<<s&&i>t.Rt?i+r(0,t.Et-r(t.Rt,this.jt[s].wait)):i)}}
  const N=A?e(t.ht,x):n,B=I?t.ht:e(N,v),$=e(t.margin,B-f);
  let U=t.kt,R=t.Bt;
  if(b&&(U+=g?2.5:.55),S&&(U+=g?.65:.25),I&&(U+=.13*r(0,f+1-B),w===f&&(U+=.25)),A){const t=e(12,r(0,f+2-B));R+=t*(M?.52:1),U+=.034*t}
  let{items:E,vt:z,wing:O,xt:P,St:T,Ut:L,Rt:_,Et:j}=t;
  const C=this.items.get(a);
  if(!this.Ft&&C&&!(E&C.bit)&&(C.delay<f||C.delay===f&&!M)){const t=C.values??=[];z+=(this.noItemBonus?0:"wing"===C.kind?this.itemValue(C,f,O):t[f]??=this.itemValue(C,f,O))/(1+.026*(f-1)),
   E|=C.bit,"wing"===C.kind&&r(C.ht,C.delay)>=f&&(O=r(O,f+this.rules.wingTurns[0])),"hourglass"===C.kind&&C.ht>f&&this.wt&&(L=this.wt,_=f,j=f+this.rules.freezeTurns[0])}
  if(f<=7&&t.trail)for(const[s,i]of this.zt[f])if(!(t.Ut&1<<i&&f<=t.Et)&&t.trail&u.bit(s)){U+=.75;break}
  for(const t of this._t.get(a)??[])t.start>=f||f>t.end||P&1<<t.i||(T+=.48*this.rules.breakBonus/(1+.14*f),P|=1<<t.i);
  const D=this.rt.get(a);
  if(D)for(const t of D)if(!(P&1<<t)){const s=this.P[t];if(f>this.jt[t].close)continue;T+=(this.rules.breakBonus+.65*s.trail.length+.55*this.rules.stunTurns)/(1+.52*(f-1)),P|=1<<t}
  const q=t.path+s;
  h.depth=r(h.depth,q.length);
  const J=t.Nt+(4!==t.bt&&t.bt!==s),Y=I?r(t.$t,t.At+1):t.$t,G=A?r(t.deep,e(16,this.Z[a])):t.deep,F=A?r(t.l,u.l[a]):t.l,K=t.trail?t.anchor??this.origin:c;
  return{anchor:K,arc:t.arc+(A||I?(u.x[c]-u.x[K])*(u.y[a]-u.y[c])-(u.y[c]-u.y[K])*(u.x[a]-u.x[c]):0),p:a,bt:s,path:q,trail:A,It:k,turn:f+!M,t:M,wing:O,At:p?0:t.At+1,margin:$,kt:U,
   Bt:R,ht:N,Mt:v,items:E,vt:z,xt:P,St:T,Nt:J,$t:Y,deep:G,l:F,Ut:L,Rt:_,Et:j}}

 gain(t){
  return t?(this.Ot.has(t)||(this.checkBudget(),this.Ot.set(t,this.map.floodGain(this.W,t,this.X,!0))),this.Ot.get(t)):[0,0,0n]}

 walk(t,s){
  for(let i=0;i<s.length;++i)if(!(t=this.move(t,Number(s[i]))))return null;
  return t}

 legal(t,s){
  if(!t||t.length>(this.me.wing?2:1))return!1;
  let i=this.root;
  for(let n=0;n<t.length;++n){const o=Number(t[n]);if(!Number.isInteger(o)||o<0||o>3||!(i=this.move(i,o,s)))return!1}
  return!(i.trail&&i.Mt<=1||s&&1===t.length&&this.lt.cut[1][i.p])}

 returnPath(t,s=144,i=!0){
  return this.route(t,-1,s,i)}

 frontier(){
  if(this.root.trail||0!==this.nt)return[];
  if(this.Kt)return this.Kt;
  const t=new g,s=new Set,n=[];
  for(t.push(0,this.root);t.length&&s.size<95&&n.length<28;){const o=t.pop(),r=5*o.p+o.bt;if(s.has(r))continue;if(s.add(r),o.path.length>10)continue;const h=[];let c=0;for(let t=0;
   t<4;++t){const s=this.map.next(o.p,t);s>=0&&t!==i[o.bt]&&this.owner[s]!==this.D&&(h.push(t),c+=this.control(s))}h.length&&n.push([c/h.length+.13*e(10,this.lt.T[o.p])+.2*h.length-.3*l(o)-2*o.kt,
   o,h]);for(let i=0;i<4;++i){const n=this.map.next(o.p,i);if(n<0||this.owner[n]!==this.D||s.has(5*n+i))continue;const e=this.move(o,i);e&&t.push(e.path.length+4*e.kt+.35*this.map.A[n],
   e)}}
  return this.Kt=n.sort((t,s)=>s[0]-t[0])}

 *sweep(t){
  const s=r(2,Math.round(this.F/4)),n=[[e(14,s+c(this.lt.T[this.G]/5),s+c(this.left/12)),s],[s,s],[s+3,s-1],[s+2,s+2],[s-2,s+3],[s-2,s+1],[s-3,s-3],[s+5,s]];
  (this.left<8||this.lt.T[this.G]<8)&&n.unshift([2,3],[3,4]);
  for(const[,s,i]of t.slice(0,6))for(const t of i){let i=s.p,n=0;for(;n++<e(24,this.maxTrail)&&(i=this.map.next(i,t),!(i<0));)if(this.owner[i]===this.D){if(n>=3&&this.lt.T[s.p]>l(s)+this.etaSteps(s,
   n)-2){let i=s;for(let s=0;s<n&&i;s++)i=this.move(i,t);i?.It&&!i.trail&&(yield i)}break}}
  for(const[s,o]of n)for(const[,n,e]of t.slice(0,5))for(const t of e)for(const e of[(t+1)%4,(t+3)%4]){let h=n;for(const[n,c]of[[t,r(2,s)],[e,r(2,o)],[i[t],r(2,s)+1],[i[e],r(2,o)]]){for(let t=0;
   t<c&&(h=this.move(h,n),h&&!h.It);++t);if(!h||h.It)break}h?.It&&!h.trail&&(yield h)}}

 *beam(t,s=this.F+8,i=5){
  const n=this.map,o=Array.from({length:3},()=>new b(2)),c=Array.from({length:3},()=>new b(2));
  let f=t.map(t=>({node:t,origin:this.origin,area:0}));
  const u=e(s,this.left+e(this.left,this.me.wing),this.maxTrail+1),a=t=>t<.61*this.F?0:t<.9*this.F?1:2,y=n.Ht??={mark:new Int32Array(8*n.n),index:new Int32Array(8*n.n),epoch:0};
  for(let t=0;t<u&&f.length;++t){this.checkBudget();const s=Array.from({length:3},()=>new b(i)),e=[],w=++y.epoch;for(const{node:t,origin:s,area:i}of f)for(let c=0;c<4;++c){const f=this.move(t,
   c);if(!f)continue;const u=f.p,p=this.Z[u],d=t.trail?s:t.p,m=i+(n.x[t.p]-n.x[d])*(n.y[u]-n.y[d])-(n.y[t.p]-n.y[d])*(n.x[u]-n.x[d]),g=f.trail?f.At+p:f.$t,b=a(g),A=l(f)+this.etaSteps(f,
   p);if(f.trail&&(g>this.maxTrail+1||A>this.left||f.Mt<A))continue;const I=r(0,A-f.ht),k=.43*h(m)+.8*f.At+1.5*f.deep+3*this.control(u)+.55*f.vt+.64*f.St-.22*A-1.8*f.kt-.48*I-.23*(1-this.K)*f.Nt;
   if(!f.trail){f.It&&o[b].offer(f,k);continue}const M=8*u+2*c+Number(m>=0),v={node:f,origin:d,area:m,score:k,band:b};y.mark[M]!==w?(y.mark[M]=w,y.index[M]=e.length,e.push(v)):k>e[y.index[M]].score&&
   (e[y.index[M]]=v)}for(const t of e)s[t.band].offer(t,t.score);f=[];const p=new Set,d=[0,0,0];for(const t of s)for(const{node:s}of t.entries){const t=s.node,i=8*((n.x[t.p]>>2)+n.w*(n.y[t.p]>>2))+2*Number(t.path[0])+Number(s.area>=0),
   o=8*s.band*n.n+i;d[s.band]>=2&&p.has(o)||(p.add(o),++d[s.band],f.push(s))}if(t%3==1)for(const t of s){const s=t.entries[0]?.node;s&&c[s.band].offer(s.node,s.score)}for(const t of o){for(const{node:s}of t.entries)yield s;
   t.entries.length=0}if(t%6==4||t+1===u)for(const t of c){const s=t.entries[0]?.node;if(t.entries.length=0,!s)continue;const i=this.returnPath(s,n.open?28:45);i?.It&&!i.trail&&(yield i)}}}

 escape(){
  const t=this.map;
  if(t.open||!t.A[this.G]&&t.u[this.G]>2)return[];
  const s=[];
  for(let i=0;i<t.n;++i){const n=this.it[i];n<2||n>18||t.u[i]<3||n+this.Z[i]>e(this.maxTrail-this.root.At+1,this.left+e(this.left,this.me.wing))||s.push(i)}
  const i=new Planner(this),n=[];
  for(const o of m(s,3,s=>(t.m[s]+4*this.control(s))/(3+this.it[s])-.1*this.Z[s])){const t=i.guide(this.root,o,100);if(!t)continue;const s=t.trail?this.returnPath(t,110):t;s?.It&&
   !s.trail?n.push(s):!t.trail&&t.path&&n.push(t)}
  return n}

 *pursue(t=3){
  const s=new Map;
  for(const[t,i]of this.rt){const o=this.it[t],e=i[0];if(o>5||this.Z[t]===n)continue;const r=(this.rules.breakBonus+.65*this.P[e].trail.length)/(o+.34*this.Z[t]+2),h=-e-1;r>(s.get(h)?.priority??0)&&
   s.set(h,{cell:t,index:e,priority:r})}
  for(const[t,i]of this._t)for(const{i:n,start:o,end:e}of i){const i=f(this.it[t],this.me.wing);if(i<=o||i>e)continue;const r=.62*this.rules.breakBonus/(i+.34*this.Z[t]+1),h=-1-n;
   r>(s.get(h)?.priority??0)&&s.set(h,{cell:t,index:n,priority:r})}
  for(const i of m(s.values(),t,t=>t.priority)){const{cell:t,item:s,index:n}=i;if(t===this.G)continue;let o=this.route(this.root,t,this.map.open?56:88,!0,!1,s);if(o&&(s?o.items&s.bit:o.xt&1<<n))if(o.trail){const t=this.returnPath(o,
   80);t&&(yield t),1===l(o)&&o.vt&&o.ht>1&&o.Mt>1&&(yield o)}else yield o}}

 evaluate(t,s){
  if(!t)return-n;
  if(!s&&t.Vt)return t.Vt[0];
  const o=l(t),c=t.trail?this.etaSteps(t,this.Z[t.p]):0;
  if(o+c>this.left||t.trail&&t.Mt<o+c)return-n;
  const[u,a]=s??this.gain(t.It),y=o+c,w=r(0,this.H-y),p=t.$t||t.At,d=this.control(t.p)-this.control(this.G),m=t.Bt+.43*c*r(0,y-t.ht),g=1+.3*(this.leading>0&&this.q>.75),b=this.ut,
   A=b&&p&&!(t.items&b.bit)&&y>=b.turn&&o-f(p,this.me.wing)<=b.turn?.1+.012*e(12,p):0,I=r(0,1-this.own.length/36),k=Math.exp(-g*(.092*t.kt+.011*m+.026*r(0,-t.margin)+A));
  let M=0;
  for(let s=0;s<4;++s){const n=this.map.next(t.p,s);n>=0&&s!==i[t.bt]&&this.owner[n]!==this.D&&!(t.It&this.map.bit(n))&&(M+=.45+.55*e(1,r(0,this.lt.T[n]-y)/10))}
  const v=r(0,1-h(p-this.F)/this.F),x=r(0,t.l-this.root.l),S=e(9,t.deep)*(.42-.16*this.K)+(4.5+8*(1-this.q))*x+2.65*d+.8*M+(u>0?.9*(e(24,this.map.ft[this.G])-e(24,this.map.ft[t.p])):0),
   N=e(10,w)*(.24+.19*M)*e(1,(this.left-y)/8),B=(1-k)*(.74*this.rules.breakBonus+.44*e(this.rules.stunTurns,this.left-o)+.22*this.root.At),$=u+(null!=s?.[2]?this.relative(s[2])+.12*a:.56*a),
   U=(2.7+5*(1-this.K)*(1-I))*v,R=1/(1+(.024+.044*I)*y),E=(.12+.18*I)*o+.185*c+(.11-.075*this.K)*t.Nt,z=(k*(R*($+S+U)+N)+(.75+.25*k)*t.vt+k*t.St-B-E)/this.H;
  const center = (pos) => Math.abs(this.map.x[pos]-(this.map.w-1)/2)+Math.abs(this.map.y[pos]-(this.map.h-1)/2);
  const pressure = this.q < .30 && t.It ? Math.min(10,center(this.G)-center(t.p))*.65 : 0;
  const rate = (z*this.H + k*pressure)/(this.H*.55+.45*Math.max(3,y));
  return t.Qt=k,s||(t.Vt=[rate,k]),rate}

 itemValue(t,s,i){
  const n=r(t.delay,t.ht)-s,o=n>=1?1:0===n?.72:r(.12,.56+.12*n),c=r(0,1-h(n)/7);
  let f=0;
  if("hourglass"===t.kind)this.yt&&(f=.9*e(this.left-s,this.rules.freezeTurns[1])+.45*this.root.At);else if("megabomb"===t.kind||"bomb"===t.kind&&this.own.length>=(this.Y[1]?.area??0)){const s="megabomb"===t.kind?this.rules.megaBombSize:this.rules.bombSize[0];
   f=e(this.own.length,.62*s*s)}
  return"wing"===t.kind&&(f=2*e(this.left-s,this.rules.wingTurns[0])),"saber"===t.kind&&(f=.45*this.w*this.rules.saberRows*e(1,this.own.length/this.map.n*3)),o*(this.itemBase(t.kind,
   s,i)+c*f*.68)}

 checkBudget(){
  if(!this.stats.Wt&&(this.stats.nodes>=this.options.maxNodes||performance.now()>=this.stats.deadline))throw o}

 etaSteps(t,s){
  return f(s+t.t,r(0,t.wing-t.turn+1))-t.t}

 route(t,s,i,o=!0,e=!1,c=null){
  this.checkBudget();
  const f=t=>s<0?!t.trail&&this.owner[t.p]===this.D:c?Boolean(t.items&c.bit):t.p===s;
  if(f(t))return t;
  const u=this.map,a=s<0?this.Z:null;
  let y=null;
  if(s<0){if(!u.open||a[t.p]<=2){const t=u.V;y=t.tt??=u.directed(this.own,"home")}}else if(!u.open)if(c){const t=u.Xt??=new Map,s=c.cells.join(",");y=t.get(s),y||(y=u.directed(c.cells,
   "pickup",48).slice(),t.size>=24&&t.delete(t.keys().next().value),t.set(s,y))}else y=u.directed([s],"goal",48);
  const w=t=>y?y[5*t.p+t.bt]:a?a[t.p]:h(u.x[t.p]-u.x[s])+h(u.y[t.p]-u.y[s]),p=w(t);
  if(p===n)return null;
  const d=new g,m=new Map;
  for(d.push(p,t);d.length&&i-- >0;){const s=d.pop();if(f(s))return s;if(!(s.path.length-t.path.length>=48))for(let i=0;i<4;++i){const h=this.move(s,i,o);if(!h||e&&s.trail&&!h.trail)continue;
   const a=f(h)?0:w(h);if(a===n||l(h)+this.etaSteps(h,a)>this.left)continue;if(h.trail&&h.At+this.Z[h.p]>this.maxTrail+1)continue;const y=2*(5*h.p+h.bt)+h.t,p=h.path.length-t.path.length+2.2*h.kt+.055*(h.Bt-t.Bt)+.08*h.Nt;
   let g=m.get(y);g||m.set(y,g=[]);const b=g.find(t=>t.trail===h.trail&&t.turn===h.turn&&t.items===h.items),A={trail:h.trail,turn:h.turn,items:h.items,score:p};if(b){if(b.score<=p)continue;
   Object.assign(b,A)}else if(g.length<3)g.push(A);else{const t=g.reduce((t,s)=>t.score>s.score?t:s);if(t.score<=p)continue;Object.assign(t,A)}const I=c?r(0,c.delay-l(h)-this.etaSteps(h,
   a)):0;d.push(p+1.13*a+I+(u.A[h.p]?.12:0),h)}}
  return null}}
class Planner{

 constructor(t){
  this.c=t,this.map=t.map,this.root=t.root}

 step(t,s){
  return this.c.move(t,s)}

 replay(t){
  return this.c.walk(this.root,t)}

 distance(t,s){
  return h(this.map.x[t]-this.map.x[s])+h(this.map.y[t]-this.map.y[s])}

 score(t){
  return this.c.evaluate(t)}

 guide(t,s,i,n=null,o=!1){
  return this.c.route(t,s,i,!0,o)}

 value(t,s){
  return t?[this.c.evaluate(t,s),t.Vt?.[1]??t.Qt??0]:[-n,0]}

 *propose(){
  const t=this.c;
  if(this.root.trail||t.nt)return;
  const s=t.frontier();
  yield*t.sweep(s),yield*t.beam([this.root,...s.slice(0,5).map(t=>t[1])],t.F+8,t.options.deeper?8:6)}

 close(t,s=60){
  const i=t.trail?this.c.returnPath(t,s):t;
  return i?.It&&!i.trail?i:null}

 *returns(t=this.close(this.root,132)){
  const s=this.c;
  if(t&&(yield t),!(!this.root.trail||s.dt<=1||this.root.At>=s.maxTrail))for(let i=0;i<4;++i){let n=this.root;const o=r(3,e(7,Math.round((s.F-this.root.At)/3)));for(let s=1;s<=o&&
   (n=this.step(n,i),n);++s){if(!n.trail||1===s||3===s||s===o){const i=this.close(n,1===s?45:28);i&&i.path!==t?.path&&(yield i)}if(!n.trail)break}}}

 *inward(){
  const t=this.c,s=this.map,i=s.core(),o=i[t.G];
  if(o<1||o===n||t.q>.65)return;
  const l=s.distances([t.G],n,s.Zt??=new Int32Array(s.n)),u=r(o+1,c(e(s.w,s.h)/4)),a=new Set;
  for(const n of[.68,1,.47]){const y=u*n;let w=-1/0,p=-1;for(let n=0;n<s.n;++n){if(i[n]>=o||l[n]<3||t.owner[n]===t.D||a.has(n)||f(l[n]+t.Z[n]+2,t.me.wing)>t.left)continue;const r=1.7*(o-i[n])-2.05*h(y-l[n])+s.l[n]+.08*e(20,
   t.lt.T[n]);r>w&&(w=r,p=n)}if(p<0)continue;a.add(p);const d=this.guide(this.root,p,100,null,!0);if(d?.trail)for(const t of[(d.bt+1)%4,(d.bt+3)%4]){let s=d;const i=r(3,c(.65*y));
   for(let n=1;n<=i;++n){const o=this.step(s,t);if(!o)break;if(s=o,3===n||n===i||!s.trail){const t=this.close(s,85);t&&(yield t)}if(!s.trail)break}}}}}
const I=5,k=36,M=28,v=4;
class TerritoryRecovery{

 constructor(t,s,i){
  this.w=t,this.h=s,this.D=i,this.ts=null,this.tileWidth=Math.ceil(t/8),this.ss=new Int32Array(this.tileWidth*Math.ceil(s/8)),this.ns=new Int32Array(t*s),this.pending=new Map,this.regions=[],
   this.regionId=0,this.component=new Int32Array(e(t*s,384)),this.heap=new g,this.es=new Map,this.route=null,this.retryAt=0}

 observe(t){
  const s=t.owner,i=this.ts;
  if(!i)return void(this.ts=s.slice());
  const n=48+this.D;
  for(let o=0;o<this.h;++o){const e=s[o],r=i[o];if(e===r)continue;i[o]=e;const h=(o>>3)*this.tileWidth;for(let s=0;s<this.w;++s){const i=r.charCodeAt(s),c=e.charCodeAt(s);if(i===c)continue;
   this.ss[h+(s>>3)]=t.turn+1;const f=o*this.w+s;c===n?(this.pending.delete(f),this.ns[f]=0):i===n&&(this.pending.set(f,t.turn),this.ns[f]=0)}}}

 groupLosses(t){
  const{pending:s,component:i,ns:n}=this,o=t.map,h=t.s.turn;
  if(s.size<5)return;
  let c=512;
  for(const[t,f]of s){if(c<5||performance.now()>=this.deadline)break;if(s.delete(t),--c,h-f>k)continue;let l=1,u=f;i[0]=t;for(let t=0;t<l&&c&&l<i.length&&(31&~t||!(performance.now()>=this.deadline));
   ++t){const n=i[t];for(let t=0;t<4&&c&&l<i.length;++t){const e=o.next(n,t),f=s.get(e);void 0!==f&&(s.delete(e),--c,h-f>k||(i[l++]=e,u=r(u,f)))}}if(l<5)continue;const a=++this.regionId;
   let y=o.w,w=o.h,p=0,d=0;for(let t=0;t<l;++t){const s=i[t];n[s]=a,y=e(y,o.x[s]),p=r(p,o.x[s]),w=e(w,o.y[s]),d=r(d,o.y[s])}this.regions.push({id:a,age:u,cells:i.slice(0,l),bounds:{x0:y,
   x1:p,y0:w,y1:d},version:-1}),this.retryAt=h}
  this.regions.length>12&&(this.regions.sort((t,s)=>(s.area??s.cells.length)-(t.area??t.cells.length)||s.age-t.age),this.regions.length=12)}

 refresh(t,s){
  const{x0:i,x1:n,y0:o,y1:h}=s.bounds,c=t.map;
  let f=0;
  for(let t=r(0,o-1)>>3;t<=e(c.h-1,h+1)>>3;++t)for(let s=r(0,i-1)>>3;s<=e(c.w-1,n+1)>>3;++s)f=r(f,this.ss[t*this.tileWidth+s]);
  if(s.version===f)return;
  const l=s.rows??=Array(h-o+1),u=s.live??=[];
  u.length=0,l.fill(0n);
  let a=0,y=0,w=n,p=i,d=h,m=o,g=!0;
  for(const i of s.cells){if(this.ns[i]!==s.id)continue;const n=c.x[i],h=c.y[i];if(u.push(i),l[h-o]|=c.S[n],++a,y+=t.owner[i]>=0,g)for(let n=0;n<4;++n){const o=c.next(i,n);if(o<0||
   t.owner[o]!==t.D&&this.ns[o]!==s.id){g=!1;break}}w=e(w,n),p=r(p,n),d=e(d,h),m=r(m,h)}
  Object.assign(s,{version:f,area:a,rs:y,left:w,right:p,top:d,bottom:m,hs:g})}

 rank(t,s){
  const i=[];
  for(const n of this.regions){if(performance.now()>=this.deadline)break;if(this.refresh(t,n),n.area<5)continue;let o=0,h=-1;const c=Math.ceil(n.live.length/36);for(let i=0;i<n.live.length;
   i+=c){const c=n.live[i],l=t.Z[c],u=t.it[c]+l;if(u>s||t.root.At+l>t.maxTrail+1)continue;const a=r(1,f(u,t.me.wing));if(t.ot[t.map.y[c]]<=a)continue;const y=1/(1+.08*r(0,a+1-t.lt.T[c])),
   w=(e(n.area,72)+.6*e(n.rs,72))*(t.owner[c]===t.J?.index?1.3:1)*y/(a+3+.12*l);w>o&&(o=w,h=c)}h>=0&&i.push({region:n,point:h,priority:o})}
  return i.sort((t,s)=>s.priority-t.priority).slice(0,3)}

 ideas(t,s,o){
  const c=t.map,l=[];
  for(const{region:u,point:a,priority:y}of s){const s=c.x[a],w=c.y[a],p=new Set,d=r(u.left,s-7),m=e(u.right,s+7),g=r(u.top,w-7),b=e(u.bottom,w+7),A=[[d,g],[m,g],[m,b],[d,b]].map(([s,
   i])=>{let f=-1,l=n;for(let n=r(g,i-2);n<=e(b,i+2);++n)for(let a=r(d,s-2);a<=e(m,s+2);++a){const e=n*c.w+a;if(this.ns[e]!==u.id||t.it[e]+t.Z[e]>o)continue;const r=3*(h(s-a)+h(i-n))+.04*t.it[e];
   r<l&&(f=e,l=r)}return f}),I=(s,i=s)=>{if(s<0||i<0)return;const n=h(c.x[s]-c.x[i])+h(c.y[s]-c.y[i]),a=t.it[s]+n+t.Z[i];if(a>o)return;const w=s*c.n+i;if(p.has(w))return;p.add(w);
   const d=f(a,t.me.wing),m=e(t.lt.T[s],t.lt.T[i])-d,g=e(6,r(t.Z[s],t.Z[i])),b=n?(n+1)*(g+.35):3+.62*g*g,A=u.hs?u.area:e(u.area,b),I=(A+.28*u.rs*A/u.area)/((d+3)*(1+.1*r(0,1-m)));
   l.push({region:u,first:s,cs:i,score:I+.1*y})};I(a);for(let s=0;s<4;++s){const n=c.next(t.G,s);this.ns[n]===u.id&&s!==i[t.root.bt]&&I(n)}for(let t=0;t<4;++t)I(A[t]),I(A[t],A[(t+1)%4]),
   I(A[t],A[(t+3)%4])}
  return l.sort((t,s)=>s.score-t.score).slice(0,4)}

 search(t,s,i,o,e){
  if(!s||s.It||s.p===i)return s;
  const{heap:r,es:c}=this,l=t.map,u=i<0?s=>t.Z[s]:t=>h(l.x[t]-l.x[i])+h(l.y[t]-l.y[i]);
  r.data.length=0,r.serial=0,c.clear(),r.push(u(s.p),s);
  let a=58;
  for(;r.length&&a--&&this.fs<480&&(7&this.fs||!(performance.now()>=this.deadline));){++this.fs;const s=r.pop();if(s.It||s.p===i)return s;if(!(s.path.length+u(s.p)>o))for(let h=0;
   h<4;++h){const a=l.next(s.p,h);if(a<0||l.x[a]<e.x0||l.x[a]>e.x1||l.y[a]<e.y0||l.y[a]>e.y1)continue;const y=t.move(s,h);if(!y)continue;if(i>=0&&y.It)continue;y.wing=s.wing;const w=t.Z[a],
   p=y.path.length,d=f(p+w,t.me.wing);if(p+w>o||y.At+w>t.maxTrail+1||y.trail&&y.ht+5<d)continue;const m=y.It?0:u(a);if(p+m>o)continue;const g=`${a}/${h}/${y.trail.toString(16)}`,b=p+1.6*y.kt+(y.trail?.03*y.At:0);
   b>=(c.get(g)??n)||(c.set(g,b),r.push(b+1.1*m,y))}}
  return null}

 capture(t,s){
  if(performance.now()>=this.deadline)return null;
  const[i,,n]=t.gain(s),o=[];
  let e=n;
  for(let s=0;e;++s,e>>=t.map.M){const i=e&t.map.k;i&&o.push([s,i,w(i)])}
  return{area:i,rows:o,land:n}}

 value(t,s,i,n){
  if(!i?.It||i.trail||performance.now()>=this.deadline)return 0;
  const o=this.capture(t,i.It);
  if(!o?.area)return 0;
  const r=l(i),{y0:h}=n.bounds;
  let c=o.area,f=0,u=0,a=0,y=o.land;
  for(let s=0;s<t.map.h;++s)if(t.ot[s]<r&&t.W[s])return 0;
  for(const[s,i,l]of o.rows){if(t.ot[s]<r)return 0;if(t.ot[s]<=e(r+1,t.left)){c-=l,y&=~(i<<BigInt(s*t.w));continue}f+=w(i&t.X[s]);const o=i&(n.rows[s-h]??0n);u+=w(o);for(const i of p(o))a+=t.lt.T[s*t.w+i]<=r+2}
  if(u<5)return 0;
  const[d,m]=s.value(i,[c-.22*a,f,y]);
  return m>=.56?d+.1*u*m/t.H:0}

 select(t,s){
  const i=this.route;
  this.route=null;
  const n=t.s.turn,o=e(M,t.left+e(t.left,t.me.wing));
  if(o<2||this.pending.size<5&&!this.regions.length)return null;
  if(this.deadline=e(t.stats.deadline,performance.now()+e(4,.17*t.options.maxMs)),this.fs=0,performance.now()>=this.deadline)return null;
  this.regions=this.regions.filter(t=>n-t.age<=k&&(void 0===t.area||t.area>=5)),this.groupLosses(t);
  const c=i?.turn===n-1&&i.end===t.G&&i.bt===t.root.bt&&this.regions.includes(i.region);
  if(!c&&(n<this.retryAt||!this.regions.length))return null;
  const f=new Planner(t),l=t.me.wing?2:1,u=s?.It?f.value(s,t.gain(s.It))[0]:s?t.evaluate(s):0;
  if(c&&i.path.length<=o){this.refresh(t,i.region);let s=t.root;for(const t of i.path)if(s=f.step(s,Number(t)),!s||s.It)break;if(s?.path&&this.value(t,f,s,i.region)>r(.12,1.02*u+.02)&&
   t.legal(s.path.slice(0,l),!0)&&performance.now()<this.deadline)return{node:s,region:i.region}}
  if(n<this.retryAt||performance.now()>=this.deadline)return null;
  this.retryAt=n+3;
  const a=this.rank(t,o);
  if(!a.length)return null;
  let y=null,w=r(.12,1.08*u+.08),p=null,d=-1/0;
  const m=new Set;
  for(const{region:i,first:n,cs:c}of this.ideas(t,a,o)){if(performance.now()>=this.deadline||this.fs>=480)break;const{x:f,y:l}=t.map,u={x0:e(f[t.G],f[n],f[c])-5,x1:r(f[t.G],f[n],
   f[c])+5,y0:e(l[t.G],l[n],l[c])-5,y1:r(l[t.G],l[n],l[c])+5};let a=this.search(t,t.root,n,o,u);a=this.search(t,a,c,o,u),a=this.search(t,a,-1,o,u);const y=a?.path+"/"+i.id;if(!a?.path||
   a.path===s?.path||m.has(y))continue;m.add(y);const w=t.evaluate(a,[r(a.$t,.5*h(a.arc)),0]);w>d&&(d=w,p={node:a,region:i})}
  return p&&this.value(t,f,p.node,p.region)>w&&t.legal(p.node.path.slice(0,l),!0)&&(y=p),performance.now()<this.deadline?y:null}}
class Bot{

 constructor(s={}){
  this.options={mode:t,maxNodes:1e4,tick:200,...s},this.plan="",this.ls=-n,this.lastTurn=-1,this.expected=-1,this.us=[],this.objective="stay",this.kind="stay",this.map=null}

 visitCount(t){
  let s=0;
  for(const i of this.us)s+=i===t;
  return s}

 save(t,s,i=!0){
  this.ys={node:t,score:s,strict:i}}

 *shoreLoops(board) {
   const {map, owner, root} = board, mine = board.D;
   if (root.trail || board.s.turn % 3 === 2) return;
   const queue = [{p:root.p, path:"", facing:root.bt}], visited = new Set([root.p]);
   const exits = [];
   for (let k=0;k<queue.length && k<260;k++) {
     const port = queue[k];
     for (let dir=0;dir<4;dir++) {
       if ((port.facing^2) === dir) continue;
       const q = map.next(port.p,dir);
       if (q<0) continue;
       if (owner[q]!==mine) {
         exits.push({port,dir,weight:Math.min(24,board.lt.T[q])-.8*port.path.length});
       } else if (!visited.has(q) && port.path.length<17) {
         visited.add(q);
         queue.push({p:q,path:port.path+dir,facing:dir});
       }
     }
   }
   exits.sort((a,b)=>b.weight-a.weight);
   const top=[], unique=new Set();
   const offer=(path,estimate)=>{
     if(top.length===8 && top[7].estimate>=estimate || unique.has(path))return;
     top.push({path,estimate});unique.add(path);top.sort((a,b)=>b.estimate-a.estimate);
     if(top.length>8)top.pop();
   };
   for(const {port,dir} of exits.slice(0,18)) {
     let tip=port.p,arm=port.path,armEta=1e6;
     for(let depth=1;depth<=12;depth++) {
       tip=map.next(tip,dir);
       if(tip<0||owner[tip]===mine)break;
       arm+=dir;
       armEta=Math.min(armEta,board.lt.T[tip],board.ot[map.y[tip]]);
       for(const side of [(dir+1)%4,(dir+3)%4]){
         let corner=tip,sidePath=arm,eta=armEta;
         for(let width=1;width<=14;width++){
           corner=map.next(corner,side);if(corner<0)break;
           sidePath+=side;
           eta=Math.min(eta,board.lt.T[corner],board.ot[map.y[corner]]);
           let p=corner,path=sidePath,backEta=eta;
           for(let back=0;back<=depth+5;back++){
             const ticks=f(path.length,board.me.wing);
             if(ticks>board.left)break;
             if(owner[p]===mine){
               const area=(width+1)*(depth+back+1)/2;
               const risk=1+Math.max(0,ticks+1-backEta)*.22;
               offer(path,area/((ticks+4)*risk));break;
             }
             p=map.next(p,dir^2);if(p<0)break;
             path+=(dir^2);
             backEta=Math.min(backEta,board.lt.T[p],board.ot[map.y[p]]);
           }
           if(owner[corner]===mine)break;
         }
       }
       if(depth%4===0)board.checkBudget();
     }
   }
   for(const {path} of top){
     const n=board.walk(root,path);
     if(n?.It&&!n.trail)yield n;
   }
 }

 *beachheads(t){
  const s=t.map;
  if(t.root.trail||t.left<8)return;
  const i=[];
  for(const s of new Set(t.items.values())){const n=ITEM_ORDER.indexOf(s.kind);if(n<0)continue;const o=d(s.cells,s=>-t.it[s]),e=t.it[o];e<3||e>32||t.Z[o]<1||s.ht+3<f(e,t.me.wing)||
   i.push({rank:n,ws:e,cell:o})}
  const n=i.sort((t,s)=>t.rank-s.rank||t.ws-s.ws)[0];
  if(!n)return;
  const o=s.distances([n.cell],48,s.stagingDistance??=new Int32Array(s.n)),e=t.frontier().filter(([,t])=>o[t.p]<=n.ws).sort((t,s)=>o[t[1].p]-o[s[1].p]||t[1].path.length-s[1].path.length);
  for(const[,s,i]of e.slice(0,4))for(const e of i){let i=s;for(let r=1;r<=7&&(i=t.move(i,e),!(!i||!i.trail||i.margin<2||o[i.p]>o[s.p]));r++)if(2===r||4===r||7===r)for(const s of[(e+1)%4,
   (e+3)%4]){let e=i;for(let i=0;i<3&&e?.trail;i++)e=t.move(e,s);if(!e||e.margin<2)continue;const r=e.trail?t.returnPath(e,48):e;if(r?.It&&r.margin>=2){const s=n.ws-Math.min(o[i.p],
   o[e.p]);s>1&&(yield[r,(1.7*s+5)/t.H])}}}}

 // Xet hang truoc, thoi gian den sau. Chi chon khi tim duoc ca duong ve.
 hunt(board){
   const candidates = [];
   const fromMe = board.it, position = board.G, mine = board.D;
   const bestCell = d, turnsForSteps = f, arrivalTurn = l;
   for (const item of new Set(board.items.values())) {
     const rank = ITEM_ORDER.indexOf(item.kind);
     if (rank < 0 || !item.cells.length) continue;
     const cell = bestCell(item.cells, p => -fromMe[p]);
     const eta = Math.max(1, item.delay, turnsForSteps(fromMe[cell], board.me.wing));
     // Doi thu o xa co the re huong. Chi cho tranh sat gio neu con loi ve.
     const highValue = rank < 2;
     if (item.kind === "saber" && board.rules.saberDelayTurns > 0 &&
         eta + Math.max(board.rules.saberDelayTurns, Math.ceil(2500 / board.options.tick)) > board.left) continue;
     if (item.kind === "bomb" && eta > 6) continue;
     const rivalEta = item.ht + (highValue && item.ht >= 3 ? Math.min(4, Math.floor(item.ht / 3)) : 0);
     if (fromMe[cell] === n || eta > board.left || rivalEta < eta) continue;
     candidates.push({item, cell, rank, eta, rivalEta, key: item.kind + "/" + item.cells[0]});
   }
   candidates.sort((a,b) => a.rank-b.rank || a.eta-b.eta || a.cell-b.cell);
   for (const {item, cell, key, rivalEta} of candidates) {
     if (item.delay === 1 && item.cells.includes(position) && !board.root.trail &&
         board.owner[position] === mine && board.lt.T[position] > 1) {
       this.holdForItem = true;
       return null;
     }
     const lead = board.me.score - (board.J?.score ?? 0);
     const cushion = item.kind === "saber" || item.kind === "hourglass"
        ? (board.left < 60 && lead > 25 ? 1 : -4) : item.kind === "wing" ? -1 : 1;
     if (this.target === key && this.plan) {
       let node = board.root, pickedAt = 0;
       for (const direction of this.plan) {
         node = board.move(node, Number(direction));
         if (!node) break;
         if (!pickedAt && (node.items & item.bit)) pickedAt = arrivalTurn(node);
       }
       if (node && !node.trail && pickedAt && pickedAt <= rivalEta && node.margin >= cushion) return node;
     }
     const pickup = board.route(board.root, cell, 140, true, false, item);
     if (!pickup || !(pickup.items & item.bit) || arrivalTurn(pickup) > rivalEta || pickup.margin < Math.min(1, cushion)) continue;
     const bank = pickup.trail ? board.returnPath(pickup,130) : pickup;
     if (!bank || bank.trail || bank.margin < cushion || arrivalTurn(bank) > board.left) continue;
     this.target = key;
     return bank;
   }
   return null;
 }

 base(t,s){
  const i=t.me.wing?2:1,c=new Set,f=this.ys?.node;
  let u=null,a=null;
  const y=(s,o=0)=>{if(!s?.path||c.has(s.path))return;if(c.add(s.path),!t.legal(s.path.slice(0,i),!0))return;const e=s.It?r(s.$t-1,.5*h(s.arc)+.5*s.$t):0,f=t.evaluate(s,s.It&&(!t.map.open||
   s.$t>12)?t.gain(s.It):[e,0]);if(f<=-n)return;let y=f+o;if(t.root.trail&&a?.It&&!a.trail&&s!==a){const i=l(s)-l(a),n=s.vt-a.vt;i>0&&n<8&&(y-=(.55+.65*(t.own.length<30))*i/t.H)}s.It||
   s.vt||s.St||(y-=.075*this.visitCount(s.p)),this.ps.offer({node:s,bias:y-f},y),y>(u?.score??-n)&&(u={node:s,score:y},this.save(s,y))},w=Boolean(t.root.trail||t.nt),p=t.root.trail&&
   (t.dt<=1||t.root.At>=t.maxTrail),d=w?t.returnPath(t.root,120):null;
  if(this.banking&&this.target)for(const s of t.items.values())if(this.target===s.kind+"/"+s.cells[0]){this.banking=!1;break}
  const reserve = t.left < 65 && t.leading > 20 ? 2 : t.root.At <= 7 ? -2 : 0;
  const nearPrize = t.items.size && Array.from(t.items).some(([pos,item]) =>
   ITEM_ORDER.indexOf(item.kind) < 2 && t.it[pos] <= (t.me.wing ? 4 : 2) && item.ht >= 2);
  if(d&&d.path&&(p||l(d)+1>=e(t.dt,t.left)||(!nearPrize&&(this.banking||l(d)+reserve>=t.gt))))return this.kind="emergency",this.save(d,n),d;
  if(t.items.size&&(!w||d)){const s=t.options.maxNodes,i=t.stats.deadline,h=performance.now();t.options.maxNodes=e(s,t.stats.nodes+3600),t.stats.deadline=h+.72*r(0,i-h);let c=null;
   try{c=this.hunt(t)}catch(t){if(t!==o)throw t}finally{t.options.maxNodes=s,t.stats.deadline=i}if(this.holdForItem)return null;if(c)return this.kind="priority",this.save(c,n),c}
  this.target&&(this.plan=""),this.target=null,t.noItemBonus=!0,a=this.plan&&t.walk(t.root,this.plan),a&&!a.trail&&y(a,t.root.trail?.11:.045),w&&y(d);
  const m=a===u?.node&&a?.It&&a.path.length>=3&&a.Qt>=.76&&t.s.turn-this.ls<(t.root.trail?4:3)&&(!t.root.trail||t.dt>l(a));
  for(const s of t.pursue(m?1:3))y(s);
  if(m)return u.node;
  if(this.ls=t.s.turn,w){if(!p){for(const t of s.returns(d))y(t);if(!t.root.trail||!u||u.score<.85||t.root.At<.62*t.F)for(const s of t.beam([t.root],r(6,t.F+6-t.root.At),4))y(s);
   if(!u)for(const s of t.escape())y(s)}}else{const i=t.frontier();for(const[,t]of i.slice(0,6))y(t,-.12);if(t.K>.25)for(const s of t.escape())y(s);for(const[s,i]of this.beachheads(t))y(s,
   i);if(t.s.turn<150)for(const node of s.inward())y(node,.3);
   for(const node of this.shoreLoops(t))y(node);for(const t of s.propose())y(t);if(t.options.strategy)for(const t of s.inward())y(t)}
  return u&&(u.score>0||w)?u.node:f}

 fallback(t,s){
  const i=t.root.trail||t.nt;
  for(const o of[!0,!1]){const r=[];for(let i=0;i<4;++i){const n=t.move(t.root,i,o);if(n&&(t.legal(n.path,o)&&r.push(n),2===s))for(let s=0;s<4;++s){const i=t.move(n,s,o);i&&t.legal(i.path,
   o)&&r.push(i)}}if(!r.length)continue;if(!o&&!i&&t.lt.T[t.G]>1)return null;const h=d(r,s=>3*Boolean(s.It)-.65*e(24,t.Z[s.p])-3.2*s.kt+.25*e(10,t.lt.T[s.p])+.4*t.control(s.p)+.28*s.St-(i?0:.95*e(32,
   t.map.V.st[s.p])+.24*e(30,t.map.ft[s.p]))-.27*this.visitCount(s.p)+.1*s.path.length);return this.save(h,-n,o),h}
  return null}

 choose(t){
  return this.base(t,new Planner(t))}

 observeRecovery(t,s,i){
  !1!==this.options.recovery&&(this.recovery&&!i&&this.recovery.D===s.index&&this.recovery.w===t.width&&this.recovery.h===t.height||(this.recovery=new TerritoryRecovery(t.width,t.height,
   s.index)),this.recovery.observe(t))}

 decide(t,i,h=performance.now()){
  const f=t.players.find(t=>t.playerId===i),l=this.options.tick,u=e(40,this.options.maxMs??40,r(2,.2*l)),a=this.stats={nodes:0,depth:0,stop:!1,Wt:!0,deadline:h+u};
  if(this.kind=this.objective="stay",this.ys=null,this.ps=new b(4),this.holdForItem=!1,!f)return[];
  const y=t.turn,w=y<=this.lastTurn,p=f.stats?.items??0;
  this.banking=!w&&f.trail.length>0&&(this.banking||p>(this.pickCount??p)),this.pickCount=p,w&&(this.target=null);
  let d=f.y*t.width+f.x;
  if((w||this.lastTurn+1!==y||d!==this.expected||f.stun||f.freeze)&&(this.plan="",this.ls=-n),w&&(this.us.length=0),this.lastTurn=y,f.stun||f.freeze||y>=t.config.maxTurns)return this.observeRecovery(t,
   f,w),[];
  if(this.us.push(d),this.us.length>12&&this.us.shift(),!this.map||w||this.map.w!==t.width||this.map.h!==t.height){const s=[...new Set(t.obstacles.map(s=>s.y*t.width+s.x))];this.map=new Terrain(t.width,
   t.height,s)}
  const m={...this.options,maxMs:u},g=new Context(t,f,this.map,m,a),A=f.wing?2:1;
  g.Ft=!0;
  const I=this.fallback(g,A),k=this.ys?.strict??!0;
  g.Ft=!1,a.nodes=a.depth=0,a.Wt=!1;
  const M=a.deadline;
  a.deadline-=e(14,.42*u);
  const v=m.maxNodes;
  let x;
  m.maxNodes=c(.8*v);
  try{g.checkBudget(),x=this.choose(g),g.checkBudget()}catch(t){if(t!==o)throw t;a.stop=!0,x=this.ys?.node}
  if(a.deadline=M-e(4,.14*u),m.maxNodes=v,!this.holdForItem&&"emergency"!==this.kind&&"priority"!==this.kind){let t=-1/0;for(const{node:s}of this.ps.entries)try{g.checkBudget();const i=s.node,
   n=g.gain(i.It),o=g.evaluate(i,n)+s.bias+(g.tactical(i)+.55*i.Qt*g.secondCycle(i,n[2]))/g.H;a.refined=(a.refined??0)+1,o>t&&(t=o,x=i)}catch(t){if(t!==o)throw t;a.stop=!0;break}}
  const S=x!==I||k;
  let N;
  a.searchNodes=a.nodes,a.deadline=M,a.Wt=!0,this.observeRecovery(t,f,w),this.recovery&&performance.now()<M-1&&!this.holdForItem&&"emergency"!==this.kind&&"priority"!==this.kind&&
   !x?.St&&(N=this.recovery.select(g,x));
  const B=x;
  N&&(x=N.node),x||this.holdForItem||(x=I);
  let $=x?.path.slice(0,A);
  if($&&!g.legal($,!!N||S)&&(x=I,$=I?.path.slice(0,A),$&&!g.legal($,k)&&($=""),N=null),this.expected=d,this.plan="",!$)return[];
  N?this.kind=this.objective="recovery":x===I?this.kind="fallback":"emergency"===this.kind?this.objective="retreat":"priority"===this.kind?this.objective="item":(this.objective=x.St?"attack":x.vt?"item":x.It?"expand":"frontier",
   this.kind="frontier"===this.objective?"frontier":"planned");
  const U=x.path.slice($.length);
  N||x===I||(this.plan=U),N&&B?.path.startsWith($)&&(this.plan=B.path.slice($.length));
  const R=[];
  for(const t of $)d=g.map.next(d,Number(t)),R.push(s[t]);
  return this.expected=d,N&&U&&(this.recovery.route={path:U,turn:y,end:d,bt:Number($.at(-1)),region:N.region}),R}}
async function x(){const{API_URL:t,GAME_ID:s,PLAYER_ID:i,PLAYER_TOKEN:n}=process.env;if(!(t&&s&&i&&n))throw Error("Missing API_URL, GAME_ID, PLAYER_ID or PLAYER_TOKEN");const o=`${t.replace(/\/+$/,
   "")}/game/${encodeURIComponent(s)}`,h=encodeURIComponent(i),c=new Bot;let f=-1;async function l(t,s){const i={signal:AbortSignal.timeout(3e3)};s&&(i.method="POST",i.body=JSON.stringify(s),
   i.headers={"content-type":"application/json","x-player-token":n});const e=await fetch(o+t,i);if(!e.ok)throw await(e.body?.cancel()),Error(`HTTP ${e.status} ${t}`);return e.json()}for(console.log(`Territory planner ready (${c.options.mode})`);
   ;){let t=70;try{const s=await l("/status");if("finished"===s.status)return;const n=s.tickInterval??500;if(t=e(100,r(18,n/10)),c.options.tick=n,"playing"===s.status&&s.currentTurn!==f){const t=await l("/state"),
   s=t.currentTurn??t.turn;if(s!==f){f=s;const n=c.decide(t,i);n.length&&await l(`/player/${h}/move`,1===n.length?{direction:n[0]}:{directions:n})}}}catch(s){console.error(s.message),
   t=r(t,120)}await new Promise(s=>setTimeout(s,t))}}
function S(){const t=require("node:readline").createInterface({input:process.stdin}),i=new Map;t.on("line",t=>{try{const n=JSON.parse(t),o=n.me;i.has(o)&&!n.reset||i.set(o,new Bot(n.profile));
   const e=i.get(o),r=process.cpuUsage(),h=performance.now(),c=n.state.players.find(t=>t.playerId===o),f=e.plan,l=e.objective,u=e.expected,a=e.decide(n.state,o,h),y=performance.now()-h,
   w=process.cpuUsage(r),p={directions:a,ms:y,cpuMs:(w.user+w.system)/1e3,peakRssBytes:1024*process.resourceUsage().maxRSS,nodes:e.stats.searchNodes??0,depth:e.stats.depth,budgetStops:Number(e.stats.stop)};
   if(n.telemetry){const t="expand"===l&&u===c.y*n.state.width+c.x&&!c.stun&&!c.freeze,i=a.map(t=>s.indexOf(t)).join("")+e.plan,o=t&&i===f;p.plan={expansion:t,started:"expand"===e.objective&&
   Boolean(a.length)&&!o,switchedToItem:"item"===e.objective&&t&&!o}}n.trace&&(p.decision={tactic:e.kind,objective:e.objective,remaining:[..."recovery"===e.kind?e.recovery.route?.path??"":e.plan].map(t=>s[Number(t)])}),
   process.stdout.write(JSON.stringify(p)+"\n")}catch(t){process.stdout.write(JSON.stringify({error:t.stack??String(t)})+"\n")}})}
module.exports={Bot,Context,Terrain,Planner,TerritoryRecovery,DIR:s},require.main===module&&(process.argv.includes("--worker")?S():x().catch(t=>{console.error(t.message),process.exitCode=1}));
