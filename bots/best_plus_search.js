"use strict";
const DEFAULT_MODE="optimized";
const DIR=["up","right","down","left"];
const OPP=[2,3,0,1,-1];
const INF=1e6;
const STOP=Symbol("search budget");
const{min,max,abs,floor}=Math;
const stepTurn=(T,t)=>(T<=2*t?(T+1)>>1:T-t);
const finish=(T)=>(T.phase?T.turn:T.turn-1);
const heading=(T)=>{
const t=DIR.indexOf(T.lastDir);
return t<0?4:t;};
const hexBits=Array.from({length:16},(T,t)=>[0,1,2,3].filter((e)=>t&(1<<e)),);
const hexIndex=(T)=>(T<58?T-48:T-87);
const bitCount=(T)=>{
if(!T)return 0;
let t=0;
const e=T.toString(16);
for(let s=0;s<e.length;++s)t+=hexBits[hexIndex(e.charCodeAt(s))].length;
return t;};

function*bits(T){
const t=T.toString(16);
for(let e=t.length-1,s=0;e>=0;--e,s+=4){
for(const n of hexBits[hexIndex(t.charCodeAt(e))])yield s+n;}}

function bestOf(T,t){
let e,s=-Infinity;
for(const n of T){
const o=t(n);
if(o>s){
e=n;
s=o;}}
return e;}

function largest(T,t,e){
const s=[],n=[];
for(const o of T){
const i=e(o);
if(s.length===t&&i<=n[t-1])continue;
let c=min(t-1,s.length);
for(;c>0&&i>n[c-1];--c){
s[c]=s[c-1];
n[c]=n[c-1];}
s[c]=o;
n[c]=i;}
return s;}

// Search switches can also be passed as new Bot({search:{pareto:false}}).
const SEARCH_FLAGS = ["pareto","temporal","safeReturn","anytime"];
function searchOptions(overrides) {
  const disabled=new Set((process.env.PLUS_SEARCH_OFF||"").split(","));
  return Object.fromEntries(SEARCH_FLAGS.map(key=>[key,overrides?.[key]??!disabled.has(key)]));
}

function dominates(a,b) {
  const x=a.node,y=b.node;
  return x.p===y.p && x.facing===y.facing && x.phase===y.phase && x.turn===y.turn &&
    x.wing===y.wing && x.frozen===y.frozen && x.frozenAt===y.frozenAt && x.frozenUntil===y.frozenUntil &&
    (x.trail & y.trail)===x.trail && (x.items & y.items)===y.items &&
    (x.captured & y.captured)===y.captured && x.victims===y.victims &&
    Math.abs(a.area)>=Math.abs(b.area) && finish(x)<=finish(y) &&
    x.margin>=y.margin && x.exposure<=y.exposure && x.danger<=y.danger &&
    x.enemyEta>=y.enemyEta && x.slashEta>=y.slashEta && a.score>=b.score;
}

// Keep distinct geometries and objective extremes in each original length band.
function paretoLane(entries,width) {
  const front=[];
  for(const entry of entries) {
    if(front.some(other=>dominates(other,entry)))continue;
    for(let i=front.length-1;i>=0;i--)if(dominates(entry,front[i]))front.splice(i,1);
    front.push(entry);
  }
  if(front.length<=width)return front.sort((a,b)=>b.score-a.score);
  const picked=[];
  function take(metric) {
    if(picked.length>=width)return;
    const next=bestOf(front,metric);
    if(next&&!picked.includes(next))picked.push(next);
  }
  take(e=>e.score);take(e=>abs(e.area));take(e=>e.node.margin);
  take(e=>e.node.loot);take(e=>-finish(e.node));
  while(picked.length<width) {
    let choice=null,best=-1;
    for(const e of front) {
      if(picked.includes(e))continue;
      let nearest=INF;
      for(const s of picked) {
        const a=e.node,b=s.node;
        const diff=bitCount(a.trail^b.trail)+bitCount(a.items^b.items);
        nearest=min(nearest,diff);
      }
      if(nearest>best||nearest===best&&e.score>choice.score){best=nearest;choice=e;}
    }
    picked.push(choice);
  }
  return picked;
}

class Heap{

constructor(){this.data=[],this.serial=0}

get length(){return this.data.length}

static before(r,i){return r.priority<i.priority||r.priority===i.priority&&r.id<i.id}

push(e,s){const t={priority:e,id:this.serial++,node:s},i=this.data;let o=i.length;for(i.push(t);o>0;){const e=o-1>>1;if(!Heap.before(t,i[e]))break
;i[o]=i[e],o=e}i[o]=t}

pop(){const e=this.data,t=e[0],o=e.pop();if(e.length){let t=0;for(let l=1;l<e.length&&(l+1<e.length&&Heap.before(e[l+1],e[l])&&++l,
Heap.before(e[l],o));l=2*t+1)e[t]=e[l],t=l;e[t]=o}return t.node}}

class TopK{

constructor(s){this.limit=s,this.entries=[]}

offer(e,i){const s=this.entries;let t=min(s.length,this.limit-1);if(!(s.length===this.limit&&i<=s[t].score)){for(;t>0&&i>s[t-1].score;)s[t]=s[t-1],--t
;s[t]={node:e,score:i}}}}

class Terrain{

constructor(t,e,i,s=!1){this.w=t,this.h=e,this.n=t*e;const n=this.n;this.blocked=new Uint8Array(n);for(const t of i)this.blocked[t]=1
;this.open=!i.length,this.step=new Int32Array(4*n).fill(-1),this.x=new Int16Array(n),this.y=new Int16Array(n),this.central=new Float64Array(n),
this.degree=new Uint8Array(n),this.local=new Uint8Array(n),this.choke=new Uint8Array(n),this.components=new Int32Array(n),this.queue=new Int32Array(n),
this.full=(1n<<BigInt(t))-1n,this.rowWidth=BigInt(t),this.playable=Array(e).fill(this.full),this.rowBits=Array.from({length:t},(t,e)=>1n<<BigInt(e)),
this.inkBits=n<=6500?Array.from({length:n},(t,e)=>1n<<BigInt(e)):null,this.flood={free:Array(e),seed:Array(e),seen:Array(e),active:new Uint8Array(e),
queue:new Int32Array(e+1)};for(const e of i)this.playable[floor(e/t)]^=this.rowBits[e%t];let r=0;for(let i=0;i<n;++i){const s=this.x[i]=i%t,h=this.y[i]=floor(i/t)
;if(this.blocked[i])continue;const o=[h?i-t:-1,s+1<t?i+1:-1,h+1<e?i+t:-1,s?i-1:-1];for(let t=0;t<4;++t)o[t]>=0&&!this.blocked[o[t]]&&(this.step[4*i+t]=o[t],
++this.degree[i]);this.degree[i]>0&&this.degree[i]<=2&&++r,this.open&&(this.local[i]=this.degree[i],this.components[i]=n,
this.central[i]=1-.5*(abs(2*s-t+1)/t+abs(2*h-e+1)/e))}if(this.complexity=min(1,2*i.length/n+r/max(1,n-i.length)),!this.open&&(this.prep=this.analyze(),!s)){
for(const t of this.prep);this.prep=null}}

next(e,s){return this.step[4*e+s]}

bit(i){return this.inkBits?this.inkBits[i]:1n<<BigInt(i)}

core(){if(this.coreDistance)return this.coreDistance;const s=[];this.coreMask=0n
;for(let t=0;t<this.n;++t)4*this.x[t]<this.w||4*this.x[t]>=3*this.w||4*this.y[t]<this.h||4*this.y[t]>=3*this.h||this.degree[t]<2||(s.push(t),
this.coreMask|=this.bit(t));return this.coreDistance=this.distances(s)}

ink(t){let s=0n;for(const[i,n]of t)s|=this.bit(n*this.w+i);return s}

distances(t,s=INF,e=new Int32Array(this.n)){e.fill(INF);const n=this.queue,o=this.step;let r=0,c=0;for(const s of t)e[s]===INF&&(e[s]=0,n[c++]=s)
;for(;r<c;){const t=n[r++],f=e[t]+1;if(!(f>s))for(let s=4*t,r=s+4;s<r;++s){const t=o[s];t>=0&&e[t]===INF&&(e[t]=f,n[c++]=t)}}return e}

*analyze(){let t=0
;const n=this.n,e=new Int32Array(n).fill(-1),o=new Int32Array(n),i=new Int32Array(n).fill(-1),r=new Uint8Array(n),l=new Uint8Array(n),s=new Int32Array(n),c=new Int32Array(n),f=new Int32Array(n),a=new Int32Array(n),h=new Int32Array(n).fill(-1)
;let y=0;for(let I=0;I<n;++I){if(e[I]>=0||this.blocked[I])continue;let n=1;s[0]=I,e[I]=o[I]=y++;const w=[I];for(;n;){255&++t||(yield);const c=s[n-1];if(4===l[c]){--n
;const t=i[c];t<0?r[c]>1&&(this.choke[c]=1):(o[t]=min(o[t],o[c]),i[t]>=0&&o[c]>=e[t]&&(this.choke[t]=1));continue}const f=this.next(c,l[c]++);f<0||(e[f]<0?(i[f]=c,
++r[c],e[f]=o[f]=y++,w.push(f),s[n++]=f):f!==i[c]&&(o[c]=min(o[c],e[f])))}let A=I;for(const t of w)c[t]=INF;if(w.length>4)for(let t=0;t<5;++t){yield,
this.distances([A],INF,a);let t=-1;for(const n of w)f[n]+=a[n],c[n]=min(c[n],a[n]),c[n]>t&&(A=n,t=c[n])}let d=0,m=INF;for(const t of w)d=max(d,f[t]),m=min(m,f[t])
;for(const n of w){255&++t||(yield);let e=this.degree[n];for(let t=0;t<4;++t){const o=this.next(n,t);if(!(o<0))for(let t=0;t<4;++t){const i=this.next(o,t)
;i>=0&&h[i]!==n&&(h[i]=n,++e)}}this.components[n]=w.length,this.local[n]=e,this.central[n]=.72*(d===m?.5:(d-f[n])/(d-m))+.28*min(1,e/13)}}}

floodGain(t,e,s,n=false,rivals=null){
const losses=rivals?.map(()=>0);
const{free:o,seed:i,seen:c,active:h,queue:a}=this.flood;
const f=this.h,u=a.length,d=1n|this.rowBits[this.w-1];
c.fill(0n);
h.fill(1);
for(let g=0;g<f;++g){
o[g]=this.full^(t[g]|(e&this.full));
e>>=this.rowWidth;
i[g]=g===0||g===f-1?o[g]:o[g]&d;
a[g]=g;}
let r=0,l=f;
while(r!==l){
const g=a[r];
r=(r+1)%u;
h[g]=0;
let m=i[g]|c[g];
if(m===c[g])continue;
while(true){
const y=(m|(m<<1n)|(m>>1n))&o[g];
if(y===m)break;
m=y;}
c[g]=m;
for(let y=g-1;y<=g+1;y+=2)if(y>=0&&y<f){
const k=m&o[y]&~i[y];
if(!k)continue;
i[y]|=k;
if(!h[y]){h[y]=1;a[l]=y;l=(l+1)%u;}}}
let p=0,b=0,w=0n;
for(let g=f-1;g>=0;--g){
const m=this.playable[g]&~(t[g]|c[g]);
p+=bitCount(m);
const enemy=m&s[g];
if(enemy){
b+=bitCount(enemy);
if(rivals)for(let j=0;j<rivals.length;j++)losses[j]+=bitCount(enemy&rivals[j].rows[g]);}
if(n)w=(w<<this.rowWidth)|m;}
const denied=rivals?.length?Math.max(...rivals.map((r)=>r.score))-Math.max(...rivals.map((r,j)=>r.score-losses[j])):b;
return[p,b,w,denied];}

horizon(e){if(this.open)return 25;const{x:o,y:t,w:n,h:i,blocked:r,degree:s,choke:c}=this;let l=0,m=0
;for(let h=max(1,t[e]-6);h<=min(i-2,t[e]+6);++h)for(let t=max(1,o[e]-6);t<=min(n-2,o[e]+6);++t){const e=h*n+t;++l,m+=r[e]?2:.52*(4-s[e])+.8*c[e]}
const h=.48*this.complexity+.83*m/max(1,l);return 25-13*min(1,2.7*h)}

directed(t,n,o=52){const r=this.directionWork??={},e=r[n]??=new Int32Array(5*this.n),s=r.queue??=new Int32Array(5*this.n);e.fill(INF);let i=0,c=0
;for(const n of t)for(let t=0;t<5;++t){const o=5*n+t;e[o]=0,s[c++]=o}for(;i<c;){const t=s[i++],n=t%5,r=e[t]+1;if(4===n||r>o)continue
;const f=this.next(floor(t/5),OPP[n]);if(!(f<0))for(let t=0;t<5;++t){const o=5*f+t;n!==OPP[t]&&e[o]===INF&&(e[o]=r,s[c++]=o)}}return e}}

class Threat{

constructor(t){const{map:e,enemies:n,rules:s}=t,i=e.n,r=e.threatWork??={eta:new Int32Array(i),layers:[],wing:[],trace:Array.from({length:4
},()=>new Uint8Array(i)),cut:Array.from({length:4},()=>new Uint8Array(i)),positions:new Uint8Array(i)};this.eta=r.eta,this.eta.fill(INF),this.byEnemy=[],
this.trace=r.trace,this.cut=r.cut,this.positions=r.positions,this.positions.fill(0),this.edges=[new Set,new Set,new Set,new Set],this.cutMask=[0n,0n,0n,0n]
;for(let t=0;t<4;++t)this.trace[t].fill(0),this.cut[t].fill(0)
;const a=[...t.items].filter(([,t])=>"wing"===t.kind),o=a.slice(0,3).map(([t,n],s)=>[t,n.delay,e.distances([t],30,r.wing[s]??=new Int32Array(i))])
;for(let l=0;l<n.length;++l){const c=n[l],h=t.cell(c),f=c.wing;this.positions[h]=1
;const u=max(c.stun,c.freeze),w=max(0,f-u),m=e.distances([h],INF,r.layers[l]??=new Int32Array(i)),y=a.some(([t,e])=>e.delay<=1&&m[t]<=(f?2:1)),p=o.filter(([t])=>m[t]!==INF).map(([t,e,n])=>[max(1,e,u+stepTurn(m[t],w)),n])
;for(let t=0;t<i;++t){let e=m[t]===INF?INF:u+stepTurn(m[t],w);for(const[n,i]of p)i[t]!==INF&&(e=min(e,n+stepTurn(i[t],s.wingTurns[1])));m[t]=e,
this.eta[t]=min(this.eta[t],e)}this.byEnemy.push(m);let g=[[h,heading(c),e.ink(c.trail),u,c.trail.length]];for(let n=0;n<2;++n){let r=g
;const a=new Map,o=n<f||1===n&&y;for(let l=0;l<2;++l){const h=2*n+l,f=new Map;for(const u of r){const[r,w,m,y,p]=u;if(this.trace[h][r]=1,
a.set(`${r}/${w}/${y}/${m.toString(16)}`,u),!(n<y||l>=(o?2:1)))for(let a=0;a<4;++a){const o=e.next(r,a);if(o<0||a===OPP[w])continue;this.trace[h][o]=1,
this.cut[h][o]=1,this.edges[h].add(o*i+r);const l=e.bit(o);let u;this.cutMask[h]|=l,
u=m&l?[o,4,0n,n+1+s.stunTurns,0]:t.owner[o]===c.index||p>=t.maxTrail?[o,a,0n,y,0]:[o,a,m|l,y,p+1],f.set(`${o}/${u[1]}/${u[3]}/${u[2].toString(16)}`,u)}}
if(r=[...f.values()],1===l)for(const[t,e]of a)f.has(t)||r.push(e)}g=r}}}}

class Context{

constructor(t,e,s,i,r){this.s=t,this.me=e,this.map=s,this.w=s.w,this.options=i,this.search=i.search??searchOptions(),this.stats=r,this.mine=e.index,
this.rules=t.rules,this.maxTrail=this.rules.maxTrail,this.left=t.config.maxTurns-t.turn,this.progress=t.turn/t.config.maxTurns,
this.enemies=t.players.filter(t=>t.index!==e.index),this.leader=bestOf(this.enemies,t=>t.score??0),this.leading=(e.score??0)-(this.leader?.score??0),
this.areaOrder=this.enemies.slice().sort((t,e)=>e.area-t.area),this.pos=this.cell(e),this.targetSteps=s.horizon(this.pos),this.friction=(25-this.targetSteps)/13,
this.evaluationHorizon=max(1,min(this.left,Math.round(1.36*this.targetSteps)));const n=s.board??={rows:[],owner:new Int8Array(s.n),own:[],
ownRows:Array(s.h).fill(0n),enemyRows:Array(s.h).fill(0n),from:-1},{rows:h,owner:a,own:o,ownRows:l,enemyRows:m}=n;n.byOwner??=Array.from({length:t.players.length
},()=>Array(s.h).fill(0n)),this.rivalRows=this.enemies.map(t=>({score:t.score,rows:n.byOwner[t.index]}));let f=!n.home;for(let e=0;e<s.h;++e){const i=t.owner[e]
;if(i===h[e])continue;h[e]=i;for(const t of n.byOwner)t[e]=0n;let r=0n,o=0n;for(let t=0;t<s.w;++t){const h=i.charCodeAt(t),l=46===h?-1:h-48;a[e*s.w+t]=l,
l===this.mine?r|=s.rowBits[t]:l>=0&&(o|=s.rowBits[t],n.byOwner[l][e]|=s.rowBits[t])}f||=r!==l[e],l[e]=r,m[e]=o}if(f){o.length=0
;for(let t=0;t<s.h;++t)for(const e of bits(l[t]))o.push(t*s.w+e);n.home=s.distances(o,INF,n.home),n.directedHome=null;const t=o.filter(t=>{for(let e=0;e<4;e++){
const i=s.next(t,e);if(i>=0&&a[i]!==this.mine)return!0}return!1});n.toCoast=s.distances(t,INF,n.toCoast)}
n.from!==this.pos&&(n.fromMe=s.distances([this.pos],48,n.fromMe),n.from=this.pos),this.owner=a,this.own=o,this.ownRows=l,this.enemyRows=m,this.home=n.home,
this.homeDirect=this.home[this.pos],this.fromMe=n.fromMe,this.slashes=(s.slashWork??=new Int32Array(s.h)).fill(INF)
;for(const i of t.pendingSlashes??[])if(i.by!==e.playerId){const e=max(1,i.turn-t.turn)
;for(let t=max(0,i.rows[0]);t<=min(s.h-1,i.rows[1]);++t)this.slashes[t]=min(this.slashes[t],e),this.slashTimes??=new Map,
this.slashTimes.has(t)||this.slashTimes.set(t,new Set),this.slashTimes.get(t).add(e)}this.enemyTrail=new Map
;for(let t=0;t<this.enemies.length;++t)for(const[e,i]of this.enemies[t].trail){const r=i*s.w+e,n=this.enemyTrail.get(r);n?n.push(t):this.enemyTrail.set(r,[t])}
this.items=new Map;const c=[...t.items,...t.upcomingItems??[]];for(let e=0;e<c.length;++e){const{type:i,turn:r,x:n,y:h}=c[e],a=max(0,(r??t.turn)-t.turn)
;if(a>min(this.left,10))continue;const o="megabomb"===i||"saber"===i?2:1,l={cells:[],bit:1n<<BigInt(e),i:e,kind:i,delay:a,enemyEta:INF}
;for(let t=h;t<min(s.h,h+o);++t)for(let e=n;e<min(s.w,n+o);++e){const i=t*s.w+e;s.blocked[i]||(this.items.set(i,l),l.cells.push(i))}}this.threat=new Threat(this)
;for(const[t,e]of this.items)e.enemyEta=min(e.enemyEta,this.threat.eta[t]);if(this.freezeRace=null,
this.mayFreeze=this.areaOrder.filter(t=>t.area>e.area).length<=this.rules.freezeTargets,this.mayFreeze)for(const[t,s]of this.items){if("hourglass"!==s.kind)continue
;const i=max(1,s.delay,s.enemyEta),r=max(1,s.delay,stepTurn(this.fromMe[t],e.wing));i>7||r<i||(!this.freezeRace||i<this.freezeRace.turn)&&(this.freezeRace={turn:i,
bit:s.bit})}const w=this.areaOrder[this.rules.freezeTargets]?.area??-1;this.freezeMask=0
;for(const t of this.areaOrder.slice(0,this.rules.freezeTargets))t.area>w&&(this.freezeMask|=1<<this.enemies.indexOf(t));this.trailSlash=INF,this.trailEta=INF
;for(const[t,i]of e.trail)this.trailSlash=min(this.trailSlash,this.slashes[i]),this.trailEta=min(this.trailEta,this.threat.eta[i*s.w+t])
;const[p,d]=e.trail[0]??[e.x,e.y];this.origin=d*s.w+p,this.root={p:this.pos,facing:heading(e),path:"",trail:s.ink(e.trail),inkLength:e.trail.length,captured:0n,
turn:1,phase:0,wing:e.wing,margin:min(this.trailSlash,this.trailEta),danger:0,enemyEta:this.trailEta,slashEta:this.trailSlash,items:0n,loot:0,victims:0,combat:0,
bends:0,exposure:0,voyage:0,deep:0,central:s.central[this.pos],frozen:0,frozenAt:0,frozenUntil:0},this.gainCache=new Map,this.itemCache=new Map,
this.controlCache=(s.controlWork??=new Float64Array(s.n)).fill(NaN)}

cell(l){return l.y*this.w+l.x}

control(t){if(!Number.isNaN(this.controlCache[t]))return this.controlCache[t]
;const e=stepTurn(this.fromMe[t],this.me.wing),i=this.threat.eta[t],s=min(1,max(-1,(min(40,i)-min(40,e))/18)),h=this.map.degree[t]/4,r=this.map.open?h:min(1,this.map.local[t]/13),a=1.25-.6*this.progress
;return this.controlCache[t]=a*(1.1*this.map.central[t]+.25*(h+r)+.35*s-.32*this.map.choke[t]-.4*(h<=.25))}

itemBase(kind,turn,wing){
const left=max(0,this.left-turn);
const r=this.rules;
if(kind==="wing"){
const[lo,hi]=r.wingTurns;
return 4*max(0,min(left,(lo+hi)/2)-max(0,wing-turn));}
if(kind==="hourglass"){
let benefit=0;
const duration=min(left,(r.freezeTurns[0]+r.freezeTurns[1])/2);
for(const enemy of this.areaOrder.slice(0,r.freezeTargets)){
const active=max(0,duration-max(0,max(enemy.freeze,enemy.stun)-turn),);
benefit+=active*(1.25+0.5*(enemy===this.leader)+0.035*min(20,enemy.trail.length));}
return benefit;}
if(kind==="saber"){
const delay=r.saberDelayTurns>0?max(r.saberDelayTurns,Math.ceil(2500/this.options.tick)):0;
const playable=this.map.n-(this.s.obstacles?.length??0);
return left<delay?0:(r.saberRows*(playable-this.own.length+0.75*(this.leader?.area??0)))/this.map.h;}
if(!this.itemCache.has(kind)){
const enemies=kind==="bomb"?this.areaOrder.slice(0,1):this.areaOrder;
const size=kind==="bomb"?(r.bombSize[0]+r.bombSize[1])>>1:r.megaBombSize;
const offset=(size-1)>>1;
this.enemyCells??=this.areaOrder.map((enemy)=>{
const cells=[];
for(let p=0;p<this.map.n;++p)if(this.owner[p]===enemy.index)cells.push(p);
return cells;});
let gain=0;
for(let i=0;i<enemies.length;++i){
const cells=this.enemyCells[i],weight=enemies[i]===this.leader?1:0.53;
const stride=max(1,Math.ceil(cells.length/8));
let total=0,samples=0;
for(let j=stride>>1;j<cells.length;j+=stride){const x=this.map.x[cells[j]]-offset,y=this.map.y[cells[j]]-offset;for(let row=max(0,y);row<min(this.map.h,y+size);++row){for(let col=max(0,x);col<min(this.w,x+size);++col){const p=row*this.w+col,owner=this.owner[p];if(owner>=0&&owner!==this.mine&&!this.threat.positions[p])total+=weight;}}
++samples;}
gain+=total/max(1,samples);}
this.itemCache.set(kind,gain);}
return this.itemCache.get(kind);}

// The first four half-turn slots have explicit enemy head/edge forecasts.
// Beyond that, the exposed trail remains usable only until its interception ETA.
safeSlot(before,after) {
  const t=before.turn, layer=2*(t-1)+before.phase;
  if(layer<4&&(this.threat.trace[layer][after.p]||
      this.threat.edges[layer].has(before.p*this.map.n+after.p)||
      (before.trail&this.threat.cutMask[layer])))return false;
  if(this.slashTimes?.get(this.map.y[after.p])?.has(t))return false;
  return (!before.trail||before.enemyEta>t)&&(!after.trail||
    (after.enemyEta>t && after.slashEta>t));
}

waitSlot(node) {
  if(node.trail||this.owner[node.p]!==this.mine||node.turn>this.left||this.slashes[this.map.y[node.p]]<=node.turn)return null;
  const phase=!node.phase && node.turn<=node.wing?1:0;
  const next={...node,turn:node.turn+(phase?0:1),phase,path:node.path+"4"};
  if(!this.safeSlot(node,next))return null;
  const item=this.items.get(node.p);
  if(!phase && item?.delay===node.turn && !(node.items&item.bit)) {
    next.items|=item.bit;
    next.loot+=this.itemValue(item,node.turn,node.wing)/(1+.026*(node.turn-1));
    if(item.kind==="wing")next.wing=max(next.wing,node.turn+this.rules.wingTurns[0]);
    if(item.kind==="hourglass"&&item.enemyEta>node.turn&&this.freezeMask){
      next.frozen=this.freezeMask;next.frozenAt=node.turn;next.frozenUntil=node.turn+this.rules.freezeTurns[0];
    }
  }
  return next;
}

certify(node,inherited) {
  const verify=path=>{
    let cur=node;
    for(const d of path) {
      const next=this.move(cur,Number(d));
      if(!next||!this.safeSlot(cur,next))return null;
      cur=next;
      if(!cur.trail)return cur;
    }
    return null;
  };
  if(inherited){const closed=verify(inherited);if(closed)return closed;}
  const route=this.returnPath(node,48);
  return route&&verify(route.path.slice(node.path.length));
}

move(t,e,n=!0){const i=this.stats;if(15&i.nodes++||this.checkBudget(),4===e)return this.waitSlot(t);const{p:s,turn:a,phase:r}=t,l=this.map
;if(e===OPP[t.facing]||a>this.left)return null;const o=l.next(s,e);if(o<0)return null;const h=l.bit(o);if(t.trail&h)return null
;const m=this.slashes[l.y[o]],c=m>=a&&(this.owner[o]===this.mine||Boolean(t.captured&h));if(!c&&t.inkLength>=this.maxTrail)return null
;if(t.trail&&t.slashEta<a)return null;const u=this.threat,f=2*(a-1)+r,g=1===a,d=a<=2&&(u.trace[f][o]||u.edges[f].has(s*l.n+o))
;if(g&&(u.positions[o]||d&&n))return null
;const p=c?0n:t.trail|h,k=c&&t.trail,y=k?t.captured|t.trail:t.captured,b=0===r&&a<=t.wing?1:0,z=p?min(t.slashEta,m>=a?m:INF):INF;if(p&&z<=a-b)return null
;let x=u.eta[o],E=a<=2&&Boolean(t.trail&u.cutMask[f]);if(t.frozen&&a<=t.frozenUntil&&x>=t.frozenAt){x=INF;for(let e=0;e<this.enemies.length;++e){
const n=u.byEnemy[e][o];x=min(x,t.frozen&1<<e?max(n,t.frozenUntil+1):n)}}const v=p?min(t.enemyEta,x):INF,w=k?t.enemyEta:min(v,z),F=min(t.margin,w-a)
;let I=t.danger,N=t.exposure;if(d&&(I+=g?2.5:.55),E&&(I+=g?.65:.25),k&&(I+=.13*max(0,a+1-w),m===a&&(I+=.25)),p){const t=min(12,max(0,a+2-w));N+=t*(b?.52:1),I+=.034*t
}let{items:T,loot:B,wing:L,victims:U,combat:A,frozen:M,frozenAt:P,frozenUntil:V}=t;const H=this.items.get(o)
;if(!this.fastFallback&&H&&!(T&H.bit)&&(H.delay<a||H.delay===a&&!b)){const t=H.values??=[],e=void 0
;B+=("wing"===H.kind?this.itemValue(H,a,L):t[a]??=this.itemValue(H,a,L))/(1+.026*(a-1)),T|=H.bit,"wing"===H.kind&&(L=max(L,a+this.rules.wingTurns[0])),
"hourglass"===H.kind&&H.enemyEta>a&&this.freezeMask&&(M=this.freezeMask,P=a,V=a+this.rules.freezeTurns[0])}const O=this.enemyTrail.get(o)
;if(O)for(const t of O)if(!(U&1<<t)){const e=this.enemies[t];this.bankEta??=this.enemies.map((t,e)=>{let n=INF
;for(let i=0;i<l.n;i++)this.owner[i]===t.index&&(n=min(n,this.threat.byEnemy[e][i]));return n});const n=void 0,i=void 0
;A+=(a<=this.bankEta[t]?1:1/(1+a-this.bankEta[t]))*(this.rules.breakBonus+.65*e.trail.length+.55*this.rules.stunTurns)/(1+.52*(a-1)),U|=1<<t}const S=t.path+e
;i.depth=max(i.depth,S.length)
;const j=t.bends+(4!==t.facing&&t.facing!==e),q=k?max(t.voyage,t.inkLength+1):t.voyage,C=p?max(t.deep,min(16,this.home[o])):t.deep,D=p?max(t.central,l.central[o]):t.central
;return{p:o,facing:e,path:S,trail:p,captured:y,turn:a+!b,phase:b,wing:L,inkLength:c?0:t.inkLength+1,margin:F,danger:I,exposure:N,enemyEta:v,slashEta:z,items:T,
loot:B,victims:U,combat:A,bends:j,voyage:q,deep:C,central:D,frozen:M,frozenAt:P,frozenUntil:V}}

gain(s){
return s?(this.gainCache.has(s)||(this.checkBudget(),this.gainCache.set(s,this.map.floodGain(this.ownRows,s,this.enemyRows,this.options.strategy,this.rivalRows))),
this.gainCache.get(s)):[0,0,0n]}

walk(e,l){for(let r=0;r<l.length;++r)if(!(e=this.move(e,Number(l[r]))))return null;return e}

legal(t,e){if(!t||t.length>(this.me.wing?2:1))return!1;if("4"===t[0]&&t.length>1&&"4"!==t[1])return!1;let r=this.root;for(let l=0;l<t.length;++l){
const n=Number(t[l]);if(!Number.isInteger(n)||n<0||n>4||!(r=this.move(r,n,e)))return!1}return!(r.trail&&r.slashEta<=1||e&&1===t.length&&this.threat.cut[1][r.p])}

bankAroundTrail(t,e,n){if(!t.trail||!this.own.length||(this.bankProbes??0)>=12)return null;this.bankProbes=(this.bankProbes??0)+1,this.checkBudget()
;const r=this.map,s=r.bankWork??={marks:new Uint32Array(r.n),parent:new Int8Array(r.n),queue:new Int32Array(r.n),epoch:0},{marks:i,parent:a,queue:h}=s,o=++s.epoch
;i[t.p]=o,h[0]=t.p;let l=0,c=1,u=0;for(;l<c&&l<5*e;){const e=c;if(++u+t.inkLength>this.maxTrail+1||finish(t)+this.etaSteps(t,u)>this.left)break;for(;l<e;){
63&l||this.checkBudget();const e=h[l++];for(let s=0;s<4;s++){const l=r.next(e,s);if(l<0||i[l]===o||e===t.p&&s===OPP[t.facing])continue;const f=r.bit(l)
;if(!(t.trail&f||1===t.turn&&1===u&&(this.threat.positions[l]||n&&this.threat.trace[t.phase][l])))if(i[l]=o,a[l]=s,this.owner[l]===this.mine||t.captured&f){
const e=[];for(let n=l;n!==t.p;){const t=a[n];e.push(t),n=r.next(n,OPP[t])}let s=t;for(let t=e.length-1;s&&t>=0;t--){const r=this.move(s,e[t],n)
;s=!r||this.search.temporal&&!this.safeSlot(s,r)?null:r}if(s&&!s.trail)return s}else h[c++]=l}}}return null}

returnPath(node,limit=144,strict=true){
if(!this.map.open&&node.inkLength>=3){
const bank=this.bankAroundTrail(node,limit,strict);
if(bank&&bank.margin>=1)return bank;
return this.route(node,-1,limit,strict)??bank;}
return this.route(node,-1,limit,strict);}

frontier(){if(this.root.trail||0!==this.homeDirect)return[];if(this.frontierCache)return this.frontierCache;const t=new Heap,e=new Set,n=[]
;for(t.push(0,this.root);t.length&&e.size<95&&n.length<28;){const h=t.pop(),i=5*h.p+h.facing;if(e.has(i))continue;if(e.add(i),h.path.length>10)continue;const s=[]
;let o=0;for(let t=0;t<4;++t){const e=this.map.next(h.p,t);e>=0&&t!==OPP[h.facing]&&this.owner[e]!==this.mine&&(s.push(t),o+=this.control(e))}
s.length&&n.push([o/s.length+.13*min(10,this.threat.eta[h.p])+.2*s.length-.3*finish(h)-2*h.danger,h,s]);for(let n=0;n<4;++n){const i=this.map.next(h.p,n)
;if(i<0||this.owner[i]!==this.mine||e.has(5*i+n))continue;const s=this.move(h,n);s&&t.push(s.path.length+4*s.danger+.35*this.map.choke[i],s)}}
return this.frontierCache=n.sort((t,e)=>e[0]-t[0])}

coastPorts(nearby){
const map=this.map;
const work=(map.portWork??={marks:new Uint32Array(map.n),back:new Int8Array(map.n),queue:new Int32Array(map.n),epoch:0,});
const{marks,back,queue}=work,stamp=++work.epoch;
let head=0,end=1,steps=0;
const candidates=[];
marks[this.pos]=stamp;
queue[0]=this.pos;
while(head<end&&steps<=min(26,this.left)){
const boundary=end;
while(head<boundary){
if((head&63)===0)this.checkBudget();
const p=queue[head++],last=p===this.pos?this.root.facing:back[p];
const exits=[];
let best=0;
for(let dir=0;dir<4;dir++){if(dir===OPP[last])continue;let q=map.next(p,dir);if(q<0)continue;if(this.owner[q]===this.mine){if(marks[q]!==stamp){marks[q]=stamp;back[q]=dir;queue[end++]=q;}
continue;}exits.push(dir);let gain=0,dist=0;while(q>=0&&this.owner[q]!==this.mine&&dist<13){gain+=this.owner[q]===this.leader?.index?1.6:1;dist++;q=map.next(q,dir);}if(q>=0&&this.owner[q]===this.mine&&dist>=3)gain+=12;best=max(best,gain);}
if(exits.length&&steps>=3)candidates.push({p,exits,score:best+0.28*min(35,this.threat.eta[p])-0.95*stepTurn(steps,this.me.wing),});}
steps++;}
const ports=[];
candidates.sort((a,b)=>b.score-a.score);
for(const{p,exits,score}of candidates){
if(nearby.slice(0,3).concat(ports).some(([,n])=>abs(map.x[p]-map.x[n.p])+abs(map.y[p]-map.y[n.p])<4,))
continue;
const path=[];
for(let q=p;q!==this.pos;){
const dir=back[q];
path.push(dir);
q=map.next(q,OPP[dir]);}
const start=this.walk(this.root,path.reverse().join(""));
if(start)ports.push([score,start,exits]);
if(ports.length===3)break;}
return[...nearby.slice(0,3),...ports,...nearby.slice(3)];}

*bridges(frontier){
const candidates=[];
for(const[,start,exits]of frontier){
for(const dir of exits){
let p=start.p,steps=0,eta=INF;
do{p=this.map.next(p,dir);steps++;if(p<0)break;eta=min(eta,this.threat.eta[p]);}while(this.owner[p]!==this.mine&&steps<=this.maxTrail);
if(p<0||this.owner[p]!==this.mine||steps<3||steps>this.maxTrail+1)
continue;
const arrival=finish(start)+this.etaSteps(start,steps);
if(arrival>this.left||eta+4<arrival)continue;
candidates.push({start,dir,steps,priority:steps/(1+finish(start)),});}}
for(const choice of largest(candidates,8,(c)=>c.priority)){
let n=choice.start;
for(let k=0;n&&k<choice.steps;k++)n=this.move(n,choice.dir);
if(n?.captured&&!n.trail)yield n;}
const pairs=[];
for(const{start,dir,steps}of candidates){
let landing=start.p;
for(let i=0;i<steps;i++)landing=this.map.next(landing,dir);
for(const side of[(dir+1)%4,(dir+3)%4]){
let from=start.p,to=landing;
for(let span=1;span<40;span++){from=this.map.next(from,side);to=this.map.next(to,side);if(from<0||to<0||this.owner[from]!==this.mine||this.owner[to]!==this.mine)
break;const duration=finish(start)+this.etaSteps(start,steps*2+span);if(duration>this.left)break;if(span>=5&&span%4===0)pairs.push({start,dir,steps,side,span,priority:(span*steps)/(3+duration),});}}}
for(const pair of largest(pairs,4,(p)=>p.priority)){
const{start,dir,steps,side,span}=pair;
let node=start;
for(const[d,length]of[[dir,steps],[side,span],[OPP[dir],steps],]){
for(let k=0;node&&k<length;k++)node=this.move(node,d);
if(!node)break;}
if(node?.captured&&!node.trail)yield node;}}

*wideLoops(frontier){
const map=this.map,radius=Math.min(22,Math.floor(Math.min(map.w,map.h)/3));
if(radius<8||this.left<10)return;
const stride=map.w+1;
const land=(map.harvestTable??=new Float32Array(stride*(map.h+1)));
for(let y=0;y<map.h;y++){
let sum=0;
for(let x=0;x<map.w;x++){
const p=y*map.w+x,k=(y+1)*stride+x+1;
if(!map.blocked[p]&&this.owner[p]!==this.mine)sum+=1+(this.owner[p]===this.leader?.index?0.72:0);
land[k]=land[k-stride]+sum;}}
const choices=[];
for(const[,start,dirs]of frontier.slice(0,7)){
for(const dir of dirs)for(const side of[(dir+1)%4,(dir+3)%4]){
for(const depth of[4,7,10,14,radius]){let outer=start.p;for(let k=0;k<depth&&outer>=0;k++)outer=map.next(outer,dir);if(outer<0)break;let corner=outer;for(let width=1;width<=radius;width++){corner=map.next(corner,side);if(corner<0)break;if(width!==4&&width!==8&&width!==12&&width!==16&&width!==radius)
continue;const steps=depth*2+width;const t=finish(start)+this.etaSteps(start,steps);if(t>this.left||steps>this.maxTrail)continue;const x0=min(map.x[corner],map.x[start.p]),x1=max(map.x[corner],map.x[start.p])+1;const y0=min(map.y[corner],map.y[start.p]),y1=max(map.y[corner],map.y[start.p])+1;const gain=land[y1*stride+x1]-land[y0*stride+x1]-land[y1*stride+x0]+land[y0*stride+x0];const risk=max(0,t-min(this.threat.eta[outer],this.threat.eta[corner],this.threat.eta[map.next(start.p,dir)],),);const priority=gain/(3+t)**0.85-0.23*risk;choices.push({start,dir,side,depth,width,priority});}}}}
const used=new Set();
for(const trip of largest(choices,14,(x)=>x.priority)){
let n=trip.start;
for(const[dir,count]of[[trip.dir,trip.depth],[trip.side,trip.width],[OPP[trip.dir],trip.depth],[OPP[trip.side],trip.width],]){
for(let i=0;i<count;i++){n=this.move(n,dir);if(!n||n.captured)break;}
if(!n||n.captured)break;}
if(n?.captured&&!n.trail&&!used.has(n.captured)){
used.add(n.captured);
yield n;}}}

*sweep(t){const o=max(2,Math.round(this.targetSteps/4)),s=[[o,o],[o+3,o-1],[o+2,o+2],[o-2,o+3],[o-2,o+1],[o-3,o-3],[o+5,o]]
;(this.left<8||this.threat.eta[this.pos]<8)&&s.unshift([2,3],[3,4])
;for(const[o,e]of s)for(const[,s,a]of t.slice(0,5))for(const t of a)for(const a of[(t+1)%4,(t+3)%4]){let r=s
;for(const[s,f]of[[t,max(2,o)],[a,max(2,e)],[OPP[t],max(2,o)+1],[OPP[a],max(2,e)]]){for(let t=0;t<f&&(r=this.move(r,s),r&&!r.captured);++t);if(!r||r.captured)break}
r?.captured&&!r.trail&&(yield r)}}

*beam(seeds,depthLimit=this.targetSteps+8,width=5){
const map=this.map;
const best=Array.from({length:3},()=>new TopK(2));
const probe=Array.from({length:3},()=>new TopK(2));
let active=seeds.map((node)=>({node,origin:this.origin,area:0}));
const steps=min(depthLimit,this.left+min(this.left,this.me.wing),this.maxTrail+1,);
const lane=(length)=>length<this.targetSteps*0.61?0:length<this.targetSteps*0.9?1:2;
const sectors=(map.beamWork??={mark:new Int32Array(8*map.n),index:new Int32Array(8*map.n),epoch:0,});
for(let depth=0;depth<steps&&active.length;++depth){
this.checkBudget();
const alternatives=[[],[],[]];
const groups=Array.from({length:3},()=>new TopK(width));
const choices=[],epoch=++sectors.epoch;
for(const{node,origin,area,withdraw}of active)for(let dir=0;dir<4;++dir){
const next=this.move(node,dir);
if(!next)continue;
const to=next.p,home=this.home[to];
const start=node.trail?origin:node.p;
const arc=area+(map.x[node.p]-map.x[start])*(map.y[to]-map.y[start])-(map.y[node.p]-map.y[start])*(map.x[to]-map.x[start]);
const size=next.trail?next.inkLength+home:next.voyage;
const band=lane(size);
const time=finish(next)+this.etaSteps(next,home);
if(next.trail&&(size>this.maxTrail+1||time>this.left||next.slashEta<time))
continue;
const danger=max(0,time-next.enemyEta);
const score=0.43*abs(arc)+0.8*next.inkLength+1.5*next.deep+3*this.control(to)+0.55*next.loot+0.64*next.combat-0.22*time-1.8*next.danger-0.48*danger-(1-this.friction)*0.23*next.bends;
if(!next.trail){if(next.captured)best[band].offer(next,score);
continue;}
const key=8*to+2*dir+Number(arc>=0);
const entry={node:next,origin:start,area:arc,score,band};
if(this.search.pareto){entry.inherited=withdraw?.[0]===String(dir)?withdraw.slice(1):null;alternatives[band].push(entry);continue;}
entry.inherited=withdraw?.[0]===String(dir)?withdraw.slice(1):null;
if(sectors.mark[key]!==epoch){sectors.mark[key]=epoch;sectors.index[key]=choices.length;choices.push(entry);}else if(score>choices[sectors.index[key]].score)choices[sectors.index[key]]=entry;}
if(this.search.pareto)for(let b=0;b<3;b++)choices.push(...paretoLane(alternatives[b],width));
for(const entry of choices)groups[entry.band].offer(entry,entry.score);
active=[];
const used=new Set();
const retained=[0,0,0];
for(const group of groups)for(const{node:entry}of group.entries){
const node=entry.node;
const key=((map.x[node.p]>>2)+map.w*(map.y[node.p]>>2))*8+2*Number(node.path[0])+Number(entry.area>=0);
const sector=entry.band*8*map.n+key;
if(!this.search.pareto&&retained[entry.band]>=2&&used.has(sector))continue;
if(this.search.safeReturn && depth>=2){
 const closed=this.certify(node,entry.inherited);
 if(!closed)continue;
 entry.withdraw=closed.path.slice(node.path.length);
 yield closed;
}
used.add(sector);
++retained[entry.band];
active.push(entry);}
if(!this.search.safeReturn&&depth%3===1)for(const group of groups){
const entry=group.entries[0]?.node;
if(entry)probe[entry.band].offer(entry.node,entry.score);}
for(const band of best){
for(const{node}of band.entries)yield node;
band.entries.length=0;}
if(!this.search.safeReturn&&(depth%6===4||depth+1===steps))for(const band of probe){
const entry=band.entries[0]?.node;
band.entries.length=0;
if(!entry)continue;
const closed=this.returnPath(entry,map.open?28:45);
if(closed?.captured&&!closed.trail)yield closed;}}}

escape(){const t=this.map;if(t.open||!t.choke[this.pos]&&t.degree[this.pos]>2)return[];const s=[];for(let e=0;e<t.n;++e){const i=this.fromMe[e]
;i<2||i>18||t.degree[e]<3||i+this.home[e]>min(this.maxTrail-this.root.inkLength+1,this.left+min(this.left,this.me.wing))||s.push(e)}const e=new Planner(this),i=[]
;for(const o of largest(s,3,s=>(t.local[s]+4*this.control(s))/(3+this.fromMe[s])-.1*this.home[s])){const t=e.guide(this.root,o,100);if(!t)continue
;const s=t.trail?this.returnPath(t,110):t;s?.captured&&!s.trail?i.push(s):!t.trail&&t.path&&i.push(t)}return i}

*pursue(t=3){const i=new Map;for(const[t,e]of this.items){const s=this.fromMe[t];if(s>("saber"===e.kind?40:24)||this.home[t]===INF)continue
;const o=max(1,e.delay,stepTurn(s,this.me.wing)),n=void 0,r=this.itemValue(e,o,this.me.wing)/(o+.35*this.home[t]+3)-.08*max(0,o-this.threat.eta[t])
;r>max(.1,i.get(e.i)?.priority??0)&&i.set(e.i,{cell:t,item:e,priority:r})}for(const[t,e]of this.enemyTrail){const s=this.fromMe[t],o=e[0]
;if(s>5||this.home[t]===INF)continue;const n=(this.rules.breakBonus+.65*this.enemies[o].trail.length)/(s+.34*this.home[t]+2),r=-o-1
;n>(i.get(r)?.priority??0)&&i.set(r,{cell:t,index:o,priority:n})}for(const e of largest(i.values(),t,t=>t.priority)){const{cell:t,item:i,index:s}=e
;if(t===this.pos)continue;let o=this.route(this.root,t,this.map.open?56:88,!0,!1,i);if(o&&(i?o.items&i.bit:o.victims&1<<s))if(o.trail){const t=this.returnPath(o,80)
;t&&(yield t),1===finish(o)&&o.loot&&o.enemyEta>1&&o.slashEta>1&&(yield o)}else yield o}}

setupValue(node,duration){
if(node.trail||!node.captured||!this.items.size||duration+2>=this.left)
return 0;
if(!this.staging){
const targets=[];
for(const item of new Set(this.items.values())){
if(item.kind!=="saber"&&item.kind!=="wing"&&item.kind!=="hourglass")
continue;
const steps=min(...item.cells.map((q)=>this.fromMe[q]));
if(steps>42||steps<3)continue;
const worth=this.itemBase(item.kind,max(1,item.delay,stepTurn(steps,this.me.wing)),this.me.wing,);
if(worth>0)targets.push({item,worth,steps});}
const cache=(this.map.stagingFields??=new Map());
this.staging=largest(targets,3,(x)=>x.worth/(4+x.steps));
for(const target of this.staging){
const key=target.item.cells.join(",");
if(!cache.has(key)){if(cache.size>=20)cache.delete(cache.keys().next().value);cache.set(key,this.map.distances(target.item.cells,48));}
target.field=cache.get(key);}}
let best=0;
for(const{item,worth,steps,field}of this.staging){
if(node.items&item.bit)continue;
const remaining=field[node.p],eta=duration+this.etaSteps(node,remaining);
if(remaining>=steps||remaining>12||eta>this.left)continue;
const race=item.enemyEta>=eta?1:0.35;
best=max(best,(0.5*worth*race*min(1,(steps-remaining)/10))/(1+0.13*remaining),);}
return best;}

evaluate(node,capture){
if(!node)return-INF;
if(!capture&&node.metrics)return node.metrics[0];
const turns=finish(node);
const returnTurns=node.trail?this.etaSteps(node,this.home[node.p]):0;
if(turns+returnTurns>this.left||(node.trail&&node.slashEta<turns+returnTurns))
return-INF;
const[area,stolen,,denied=stolen]=capture??this.gain(node.captured);
const duration=turns+returnTurns;
const remaining=max(0,this.evaluationHorizon-duration);
const steps=node.voyage||node.inkLength;
const flank=this.control(node.p)-this.control(this.pos);
const exposure=node.exposure+0.43*returnTurns*max(0,duration-node.enemyEta);
const pressure=1+0.3*(this.leading>0&&this.progress>0.75);
const freeze=this.freezeRace;
const freezeRisk=freeze&&steps&&!(node.items&freeze.bit)&&duration>=freeze.turn&&turns-stepTurn(steps,this.me.wing)<=freeze.turn?0.1+0.012*min(12,steps):0;
const fragile=max(0,1-this.own.length/36);
const probability=Math.exp(-pressure*(0.092*node.danger+0.011*exposure+0.026*max(0,-node.margin)+freezeRisk),);
let exits=0;
for(let dir=0;dir<4;++dir){
const to=this.map.next(node.p,dir);
if(to>=0&&dir!==OPP[node.facing]&&this.owner[to]!==this.mine&&!(node.captured&this.map.bit(to))){
exits+=0.45+0.55*min(1,max(0,this.threat.eta[to]-duration)/10);}}
const closeness=max(0,1-abs(steps-this.targetSteps)/this.targetSteps,);
const inward=max(0,node.central-this.root.central);
const foothold=min(9,node.deep)*(0.42-0.16*this.friction)+(4.5+8*(1-this.progress))*inward+2.65*flank+0.8*exits;
const nextVoyage=min(10,remaining)*(0.24+0.19*exits)*min(1,(this.left-duration)/8);
const expectedLoss=(1-probability)*(this.rules.breakBonus*0.74+0.44*min(this.rules.stunTurns,this.left-turns)+0.22*this.root.inkLength);
const territory=area+0.18*stolen+0.82*denied;
const lengthValue=(2.7+5*(1-this.friction)*(1-fragile))*closeness;
const discount=1/(1+(0.024+0.044*fragile)*duration);
const travelCost=(0.12+0.18*fragile)*turns+0.185*returnTurns+(0.11-0.075*this.friction)*node.bends;
const projected=probability*(discount*(territory+foothold+lengthValue+this.setupValue(node,duration))+nextVoyage)+(0.75+0.25*probability)*node.loot+probability*node.combat-expectedLoss-travelCost;
const score=projected/this.evaluationHorizon;
node.probability=probability;
if(!capture)node.metrics=[score,probability];
return score;}

itemValue(item,turn,wing){
const rival=max(item.delay,item.enemyEta);
const lead=rival-turn;
const race=lead>=1?1:lead===0?0.78:max(item.enemyEta<=2?0.22:0.48,0.65+0.09*lead);
const contested=max(0,1-abs(lead)/7);
let denial=0;
if(item.kind==="saber"){
const delay=this.rules.saberDelayTurns>0?max(this.rules.saberDelayTurns,Math.ceil(2500/this.options.tick)):0;
if(this.left-turn<delay)return 0;
denial=this.w*this.rules.saberRows*0.6;}else if(item.kind==="hourglass"){
if(this.mayFreeze)denial=0.9*min(this.left-turn,this.rules.freezeTurns[1])+0.45*this.root.inkLength;}else if(item.kind==="megabomb"||(item.kind==="bomb"&&this.own.length>=(this.areaOrder[1]?.area??0))){
const size=item.kind==="megabomb"?this.rules.megaBombSize:this.rules.bombSize[0];
denial=min(this.own.length,0.62*size*size);}
return(race*(this.itemBase(item.kind,turn,wing)+contested*denial*0.68));}

checkBudget(){if(!this.stats.uncapped){if(this.stats.cpuStart){const s=process.cpuUsage(this.stats.cpuStart)
;if(s.user+s.system>=this.stats.cpuLimit)throw STOP}if(this.stats.nodes>=this.options.maxNodes||performance.now()>=this.stats.deadline)throw STOP}}

etaSteps(e,s){return stepTurn(s+e.phase,max(0,e.wing-e.turn+1))-e.phase}

route(start,goal,limit,strict=true,stayExposed=false,pickup=null){
this.checkBudget();
const arrived=(node)=>goal<0?!node.trail&&this.owner[node.p]===this.mine:pickup?Boolean(node.items&pickup.bit):node.p===goal;
if(arrived(start))return start;
const map=this.map;
const home=goal<0?this.home:null;
let directed=null;
if(goal<0){
if(!map.open||home[start.p]<=2){
const board=map.board;
directed=board.directedHome??=map.directed(this.own,"home");}}else if(!map.open){
if(pickup){
const cache=(map.pickupRoutes??=new Map());
const key=pickup.cells.join(",");
directed=cache.get(key);
if(!directed){directed=map.directed(pickup.cells,"pickup",48).slice();if(cache.size>=24)cache.delete(cache.keys().next().value);cache.set(key,directed);}}else directed=map.directed([goal],"goal",48);}
const heuristic=(node)=>directed?directed[5*node.p+node.facing]:home?home[node.p]:abs(map.x[node.p]-map.x[goal])+abs(map.y[node.p]-map.y[goal]);
const distance=heuristic(start);
if(distance===INF)return null;
const heap=new Heap(),seen=new Map();
heap.push(distance,start);
while(heap.length&&limit-->0){
const node=heap.pop();
if(arrived(node))return node;
if(node.path.length-start.path.length>=48)continue;
const temporal=this.search.temporal;
const canWait=temporal&&!node.phase&&!node.trail&&(node.turn<=2||pickup?.delay>=node.turn);
for(let dir=0;dir<(canWait?5:4);++dir){
let child=this.move(node,dir,strict);
if(dir===4&&child?.phase)child=this.move(child,4,strict);
if(temporal&&child&&!this.safeSlot(node,child))continue;
if(!child||(stayExposed&&node.trail&&!child.trail))continue;
const left=arrived(child)?0:heuristic(child);
if(left===INF||finish(child)+this.etaSteps(child,left)>this.left)
continue;
if(child.trail&&child.inkLength+this.home[child.p]>this.maxTrail+1)
continue;
const spatial=(5*child.p+child.facing)*2+child.phase;
const key=temporal?`${spatial}/${child.turn}/${child.wing}/${child.frozen}/${child.frozenUntil}/${child.enemyEta}/${child.slashEta}`:spatial;
const score=(temporal?finish(child)-finish(start):child.path.length-start.path.length)+2.2*child.danger+0.055*(child.exposure-start.exposure)+0.08*child.bends;
let states=seen.get(key);
if(!states)seen.set(key,(states=[]));
const existing=states.find((s)=>s.trail===child.trail&&s.turn===child.turn&&s.items===child.items&&(!temporal||s.captured===child.captured),);
const entry={captured:child.captured,trail:child.trail,turn:child.turn,items:child.items,score,};
if(existing){if(existing.score<=score)continue;Object.assign(existing,entry);}else{if(states.length<3)states.push(entry);else{const worst=states.reduce((a,b)=>(a.score>b.score?a:b));if(worst.score<=score)continue;Object.assign(worst,entry);}}
const spawnWait=pickup?max(0,pickup.delay-finish(child)-this.etaSteps(child,left)):0;
heap.push(score+1.13*(temporal?this.etaSteps(child,left):left)+spawnWait+(map.choke[child.p]?0.12:0),child,);}}
return null;}}

class Planner{

constructor(t){this.c=t,this.map=t.map,this.root=t.root,this.steps=min(t.left+min(t.left,t.me.wing),t.maxTrail+1)}

step(e,s){return this.c.move(e,s)}

replay(e){let r=this.root;for(let t=0;t<e.length;++t)if(!(r=this.step(r,Number(e[t]))))return null;return r}

distance(s,a){return abs(this.map.x[s]-this.map.x[a])+abs(this.map.y[s]-this.map.y[a])}

guide(e,l,r,u=null,s=!1){return this.c.route(e,l,r,!0,s)}

value(e,r){if(!e)return[-INF,0];const t=void 0;return[this.c.evaluate(e,r),e.metrics?.[1]??e.probability??0]}

*propose(){
const c=this.c;
if(this.root.trail||c.homeDirect)return;
if(c.search.anytime){
 const ports=c.frontier();
 yield* c.beam([c.root,...ports.slice(0,2).map(e=>e[1])],4,2);
}
const frontier=c.coastPorts(c.frontier());
yield*c.bridges(frontier);
yield*c.wideLoops(frontier);
yield*c.sweep(frontier);
yield*c.beam([this.root,...frontier.slice(0,5).map((entry)=>entry[1])],c.targetSteps+8,c.options.deeper?8:6,);}

close(r,t=60){const l=r.trail?this.c.returnPath(r,t):r;return l?.captured&&!l.trail?l:null}

*returns(t=this.close(this.root,132)){const i=this.c;if(t&&(yield t),
!(!this.root.trail||i.trailSlash<=1||this.root.inkLength>=i.maxTrail))for(let s=0;s<4;++s){let o=this.root
;const r=max(3,min(7,Math.round((i.targetSteps-this.root.inkLength)/3)));for(let i=1;i<=r&&(o=this.step(o,s),o);++i){if(!o.trail||1===i||3===i||i===r){
const s=this.close(o,1===i?45:28);s&&s.path!==t?.path&&(yield s)}if(!o.trail)break}}}

score(e){return this.c.evaluate(e)}

*inward(){const t=this.c,o=this.map,n=o.core(),e=n[t.pos];if(e<1||e===INF||t.progress>.65)return
;const s=o.distances([t.pos],INF,o.reachWork??=new Int32Array(o.n)),i=max(e+1,floor(min(o.w,o.h)/4)),r=new Set;for(const a of[.68,1,.47]){const c=i*a;let f=-1/0,l=-1
;for(let i=0;i<o.n;++i){if(n[i]>=e||s[i]<3||t.owner[i]===t.mine||r.has(i)||stepTurn(s[i]+t.home[i]+2,t.me.wing)>t.left)continue
;const a=1.7*(e-n[i])-2.05*abs(c-s[i])+o.central[i]+.08*min(20,t.threat.eta[i]);a>f&&(f=a,l=i)}if(l<0)continue;r.add(l);const h=this.guide(this.root,l,100,null,!0)
;if(h?.trail)for(const t of[(h.facing+1)%4,(h.facing+3)%4]){let o=h;const n=max(3,floor(.65*c));for(let e=1;e<=n;++e){const s=this.step(o,t);if(!s)break;if(o=s,
3===e||e===n||!o.trail){const t=this.close(o,85);t&&(yield t)}if(!o.trail)break}}}}}
const RECOVERY_MIN_AREA=5;
const RECOVERY_MAX_AGE=36;
const RECOVERY_MAX_STEPS=28;
const RECOVERY_TOP_K=6;

class TerritoryRecovery{

constructor(t,e,i){this.w=t,this.h=e,this.mine=i,this.ownerRows=null,this.tileWidth=Math.ceil(t/8),
this.dirtyTiles=new Int32Array(this.tileWidth*Math.ceil(e/8)),this.membership=new Int32Array(t*e),this.pending=new Map,this.regions=[],this.regionId=0,
this.component=new Int32Array(min(t*e,384)),this.flood={ink:Array(e),free:Array(e),outside:Array(e),unknown:Array(e),seed:Array(e),seen:Array(e),
active:new Uint8Array(e),queue:new Int32Array(e+1)},this.captures=new Map,this.heap=new Heap,this.visited=new Map,this.route=null,this.retryAt=0}

observe(t){const e=t.owner,s=this.ownerRows;if(!s)return void(this.ownerRows=e.slice());const i=48+this.mine;let n=!1;for(let o=0;o<this.h;++o){
const h=e[o],r=s[o];if(h===r)continue;s[o]=h;const c=(o>>3)*this.tileWidth;for(let e=0;e<this.w;++e){const s=r.charCodeAt(e),l=h.charCodeAt(e);if(s===l)continue
;this.dirtyTiles[c+(e>>3)]=t.turn+1;const d=o*this.w+e;l===i?(this.pending.delete(d),this.membership[d]=0,n=!0):s===i&&(this.pending.set(d,t.turn),
this.membership[d]=0,n=!0)}}n&&this.captures.clear()}

groupLosses(e){const{pending:t,component:n,membership:s}=this,i=e.map,o=e.s.turn;if(t.size<RECOVERY_MIN_AREA)return;let r=512;for(const[e,l]of t){
if(r<RECOVERY_MIN_AREA||performance.now()>=this.deadline)break;if(t.delete(e),--r,o-l>RECOVERY_MAX_AGE)continue;let h=1,a=l;n[0]=e
;for(let e=0;e<h&&r&&h<n.length&&(31&~e||!(performance.now()>=this.deadline));++e){const s=n[e];for(let e=0;e<4&&r&&h<n.length;++e){const l=i.next(s,e),g=t.get(l)
;void 0!==g&&(t.delete(l),--r,o-g>RECOVERY_MAX_AGE||(n[h++]=l,a=max(a,g)))}}if(h<RECOVERY_MIN_AREA)continue;const g=++this.regionId;let c=i.w,E=i.h,R=0,d=0
;for(let e=0;e<h;++e){const t=n[e];s[t]=g,c=min(c,i.x[t]),R=max(R,i.x[t]),E=min(E,i.y[t]),d=max(d,i.y[t])}this.regions.push({id:g,age:a,cells:n.slice(0,h),bounds:{
x0:c,x1:R,y0:E,y1:d},version:-1}),this.retryAt=o}this.regions.length>12&&(this.regions.sort((e,t)=>(t.area??t.cells.length)-(e.area??e.cells.length)||t.age-e.age),
this.regions.length=12)}

refresh(e,i){const{x0:t,x1:s,y0:n,y1:o}=i.bounds,r=e.map;let l=0
;for(let e=max(0,n-1)>>3;e<=min(r.h-1,o+1)>>3;++e)for(let i=max(0,t-1)>>3;i<=min(r.w-1,s+1)>>3;++i)l=max(l,this.dirtyTiles[e*this.tileWidth+i])
;if(i.version===l)return;const m=i.rows??=Array(o-n+1),a=i.live??=[];a.length=0,m.fill(0n);let f=0,h=0,c=s,x=t,d=o,b=n,p=!0;for(const t of i.cells){
if(this.membership[t]!==i.id)continue;const s=r.x[t],o=r.y[t];if(a.push(t),m[o-n]|=r.rowBits[s],++f,h+=e.owner[t]>=0,p)for(let s=0;s<4;++s){const n=r.next(t,s)
;if(n<0||e.owner[n]!==e.mine&&this.membership[n]!==i.id){p=!1;break}}c=min(c,s),x=max(x,s),d=min(d,o),b=max(b,o)}Object.assign(i,{version:l,area:f,stolen:h,left:c,
right:x,top:d,bottom:b,enclosed:p})}

rank(e,i){const t=[];for(const n of this.regions){if(performance.now()>=this.deadline)break;if(this.refresh(e,n),n.area<RECOVERY_MIN_AREA)continue
;let o=0,r=-1;const s=Math.ceil(n.live.length/36);for(let t=0;t<n.live.length;t+=s){const s=n.live[t],a=e.home[s],l=e.fromMe[s]+a
;if(l>i||e.root.inkLength+a>e.maxTrail+1)continue;const c=max(1,stepTurn(l,e.me.wing));if(e.slashes[e.map.y[s]]<=c)continue
;const h=1/(1+.08*max(0,c+1-e.threat.eta[s])),f=(min(n.area,72)+.6*min(n.stolen,72))*h/(c+3+.12*a);f>o&&(o=f,r=s)}r>=0&&t.push({region:n,point:r,priority:o})}
return t.sort((e,i)=>i.priority-e.priority).slice(0,3)}

ideas(e,t,o){const r=e.map,n=[];for(const{region:s,point:i,priority:m}of t){
const t=r.x[i],a=r.y[i],c=new Set,f=max(s.left,t-7),h=min(s.right,t+7),l=max(s.top,a-7),p=min(s.bottom,a+7),x=[[f,l],[h,l],[h,p],[f,p]].map(([t,n])=>{let i=-1,m=INF
;for(let a=max(l,n-2);a<=min(p,n+2);++a)for(let c=max(f,t-2);c<=min(h,t+2);++c){const f=a*r.w+c;if(this.membership[f]!==s.id||e.fromMe[f]+e.home[f]>o)continue
;const h=3*(abs(t-c)+abs(n-a))+.04*e.fromMe[f];h<m&&(i=f,m=h)}return i}),d=(t,i=t)=>{if(t<0||i<0)return
;const a=abs(r.x[t]-r.x[i])+abs(r.y[t]-r.y[i]),f=e.fromMe[t]+a+e.home[i];if(f>o)return;const h=t*r.n+i;if(c.has(h))return;c.add(h)
;const l=stepTurn(f,e.me.wing),p=min(e.threat.eta[t],e.threat.eta[i])-l,x=min(6,max(e.home[t],e.home[i])),d=a?(a+1)*(x+.35):3+.62*x*x,u=s.enclosed?s.area:min(s.area,d),b=(u+.28*s.stolen*u/s.area)/((l+3)*(1+.1*max(0,1-p)))
;n.push({region:s,first:t,second:i,score:b+.1*m})};d(i);for(let t=0;t<4;++t){const o=r.next(e.pos,t);this.membership[o]===s.id&&t!==OPP[e.root.facing]&&d(o)}
for(let e=0;e<4;++e)d(x[e]),d(x[e],x[(e+1)%4]),d(x[e],x[(e+3)%4])}return n.sort((e,t)=>t.score-e.score).slice(0,RECOVERY_TOP_K)}

search(e,t,n,i,a){if(!t||t.captured||t.p===n)return t;const{heap:r,visited:s}=this,o=e.map,p=n<0?t=>e.home[t]:e=>abs(o.x[e]-o.x[n])+abs(o.y[e]-o.y[n])
;r.data.length=0,r.serial=0,s.clear(),r.push(p(t.p),t);let c=58;for(;r.length&&c--&&this.expanded<480&&(7&this.expanded||!(performance.now()>=this.deadline));){
++this.expanded;const t=r.pop();if(t.captured||t.p===n)return t;if(!(t.path.length+p(t.p)>i))for(let c=0;c<4;++c){const h=o.next(t.p,c)
;if(h<0||o.x[h]<a.x0||o.x[h]>a.x1||o.y[h]<a.y0||o.y[h]>a.y1)continue;const l=e.move(t,c);if(!l)continue;if(n>=0&&l.captured)continue;l.wing=t.wing
;const d=e.home[h],u=l.path.length,g=stepTurn(u+d,e.me.wing);if(u+d>i||l.inkLength+d>e.maxTrail+1||l.trail&&l.enemyEta+5<g)continue;const f=l.captured?0:p(h)
;if(u+f>i)continue;const x=`${h}/${c}/${l.trail.toString(16)}`,m=u+1.6*l.danger+(l.trail?.03*l.inkLength:0);m>=(s.get(x)??INF)||(s.set(x,m),r.push(m+1.1*f,l))}}
return null}

capture(t,e){if(this.captures.has(e))return this.captures.get(e)
;const n=t.map,l=n.h,{ink:o,free:s,outside:r,unknown:u,seed:i,seen:c,active:f,queue:a}=this.flood;let h=n.full,p=n.full,d=e;for(let e=0;e<l;++e){
if(!(15&e)&&performance.now()>=this.deadline)return null;o[e]=d&n.full,d>>=n.rowWidth;const l=t.ownRows[e]|o[e];s[e]=n.full^l,h&=s[e]
;const u=l?(l&-l)-1n:n.full,i=l?n.full^(1n<<BigInt(l.toString(2).length))-1n:n.full;r[e]=h|u|i}let w=0;for(let t=l-1;t>=0;--t)if(p&=s[t],r[t]|=p,u[t]=s[t]&~r[t],
w+=bitCount(u[t]),w>1440)return null;let b=0,g=0;for(let t=0;t<l;++t){const e=r[t];i[t]=u[t]&(e<<1n|e>>1n|(r[t-1]??0n)|(r[t+1]??0n)),c[t]=0n,
f[t]=Number(Boolean(i[t])),i[t]&&(a[g++]=t)}const k=a.length;let m=0;for(;b!==g;){if(m++>=512||1==(15&m)&&performance.now()>=this.deadline)return null;const t=a[b]
;b=(b+1)%k,f[t]=0;let e=i[t]|c[t];for(;;){const n=(e|e<<1n|e>>1n)&u[t];if(n===e)break;e=n}c[t]=e;for(let n=t-1;n<=t+1;n+=2){if(n<0||n>=l)continue
;const t=e&u[n]&~i[n];t&&(i[n]|=t,f[n]||(f[n]=1,a[g]=n,g=(g+1)%k))}}const v=[];let y=0;for(let e=0;e<l;++e){const l=n.playable[e]&~t.ownRows[e]&(o[e]|u[e]&~c[e])
;if(!l)continue;const s=bitCount(l);v.push([e,l,s]),y+=s}this.captures.size>=20&&this.captures.delete(this.captures.keys().next().value);const B={area:y,rows:v}
;return this.captures.set(e,B),B}

value(t,e,r,n){if(!r?.captured||r.trail||performance.now()>=this.deadline)return 0;const o=this.capture(t,r.captured);if(!o?.area)return 0
;const s=finish(r),{y0:a}=n.bounds;let i=o.area,u=0,f=0,l=0;for(let e=0;e<t.map.h;++e)if(t.slashes[e]<s&&t.ownRows[e])return 0;for(const[e,r,c]of o.rows){
if(t.slashes[e]<s)return 0;if(t.slashes[e]<=min(s+1,t.left)){i-=c;continue}u+=bitCount(r&t.enemyRows[e]);const o=r&(n.rows[e-a]??0n);f+=bitCount(o)
;for(const r of bits(o))l+=t.threat.eta[e*t.w+r]<=s+2}if(f<RECOVERY_MIN_AREA)return 0;const[c,h]=e.value(r,[i-.22*l,u]);return h>=.56?c+.1*f*h/t.evaluationHorizon:0}


select(e,n){const t=this.route;this.route=null;const i=e.s.turn,s=min(RECOVERY_MAX_STEPS,e.left+min(e.left,e.me.wing))
;if(s<2||this.pending.size<RECOVERY_MIN_AREA&&!this.regions.length)return null;if(this.deadline=min(e.stats.deadline,performance.now()+min(4,.17*e.options.maxMs)),
this.expanded=0,performance.now()>=this.deadline)return null
;this.regions=this.regions.filter(e=>i-e.age<=RECOVERY_MAX_AGE&&(void 0===e.area||e.area>=RECOVERY_MIN_AREA)),this.groupLosses(e)
;const r=t?.turn===i-1&&t.end===e.pos&&t.facing===e.root.facing&&this.regions.includes(t.region);if(!r&&(i<this.retryAt||!this.regions.length))return null
;const o=new Planner(e),a=e.me.wing?2:1,l=n?.captured?o.value(n)[0]:n?e.evaluate(n):0;if(r&&t.path.length<=s){this.refresh(e,t.region);let n=e.root
;for(const e of t.path)if(n=o.step(n,Number(e)),!n||n.captured)break
;if(n?.path&&this.value(e,o,n,t.region)>max(.12,1.02*l+.02)&&e.legal(n.path.slice(0,a),!0)&&performance.now()<this.deadline)return{node:n,region:t.region}}
if(i<this.retryAt||performance.now()>=this.deadline)return null;this.retryAt=i+3;const h=this.rank(e,s);if(!h.length)return null;let d=null,c=max(.12,1.08*l+.08)
;const p=new Set;for(const{region:t,first:i,second:r}of this.ideas(e,h,s)){if(performance.now()>=this.deadline||this.expanded>=480)break;const{x:l,y:h}=e.map,u={
x0:min(l[e.pos],l[i],l[r])-5,x1:max(l[e.pos],l[i],l[r])+5,y0:min(h[e.pos],h[i],h[r])-5,y1:max(h[e.pos],h[i],h[r])+5};let f=this.search(e,e.root,i,s,u)
;f=this.search(e,f,r,s,u),f=this.search(e,f,-1,s,u);const g=f?.path+"/"+t.id;if(!f?.path||f.path===n?.path||p.has(g))continue;p.add(g);const m=this.value(e,o,f,t)
;m>c&&e.legal(f.path.slice(0,a),!0)&&(c=m,d={node:f,region:t})}return performance.now()<this.deadline?d:null}}

class Bot{

constructor(s={}){this.options={mode:DEFAULT_MODE,maxNodes:1e4,tick:200,...s,search:searchOptions(s.search)},this.plan="",this.planScanned=-INF,
this.lastTurn=-1,this.expected=-1,this.visits=[],this.objective="stay",this.kind="stay",this.map=null}

visitCount(s){let t=0;for(const i of this.visits)t+=i===s;return t}

save(s,c,e=!0){this.checkpoint={node:s,score:c,strict:e}}

base(t,o){const r=t.me.wing?2:1,e=new Set,n=this.checkpoint?.node;let i=null,s=null;const a=(n,a=0)=>{if(!n?.path||e.has(n.path))return
;if(t.search.safeReturn&&n.trail&&(!(n=t.certify(n))||e.has(n.path)))return;if(e.add(n.path),!t.legal(n.path.slice(0,r),!0))return;let l=o.score(n)+a
;if(t.root.trail&&s?.captured&&!s.trail&&n!==s){const o=finish(n)-finish(s),r=n.loot-s.loot;o>0&&r<8&&(l-=(.55+.65*(t.own.length<30))*o/t.evaluationHorizon)}
n.captured||n.loot||n.combat||(l-=.075*this.visitCount(n.p)),l>(i?.score??-INF)&&(i={node:n,score:l},this.save(n,l))};s=this.plan&&t.walk(t.root,this.plan),
s&&!s.trail&&a(s,t.root.trail?.11:.045)
;const l=Boolean(t.root.trail||t.homeDirect),c=t.root.trail&&(t.trailSlash<=1||t.root.inkLength>=t.maxTrail),f=l?t.returnPath(t.root,120):null;if(l&&(a(f),
c&&f&&i?.node===f&&1===finish(f)))return this.kind="emergency",f
;const h=void 0,p=s===i?.node&&s?.captured&&s.path.length>=3&&s.metrics?.[1]>=.76&&t.s.turn-this.planScanned<(t.root.trail?4:3)&&(!t.root.trail||t.trailSlash>finish(s))
;for(const o of t.pursue(p?1:3))a(o);if(p)return i.node;if(this.planScanned=t.s.turn,l){if(!c){for(const t of o.returns(f))a(t)
;if(!t.root.trail||!i||i.score<.85||t.root.inkLength<.62*t.targetSteps)for(const o of t.beam([t.root],max(6,t.targetSteps+6-t.root.inkLength),4))a(o)
;if(!i)for(const o of t.escape())a(o)}}else{const r=t.frontier();for(const[,t]of r.slice(0,6))a(t,-.12);if(t.friction>.25)for(const o of t.escape())a(o)
;for(const t of o.propose())a(t);if(t.options.strategy)for(const t of o.inward())a(t)}const u=t.items.get(t.pos)
;return 1===u?.delay&&!l&&t.threat.eta[t.pos]>1&&t.itemValue(u,1,t.me.wing)/t.evaluationHorizon>(i?.score??0)+.22?(this.holdForItem=!0,
null):i&&(i.score>0||l)?i.node:n}

fallback(t,o){const e=t.root.trail||t.homeDirect;for(const n of[!0,!1]){const a=[];for(let e=0;e<4;++e){const r=t.move(t.root,e,n)
;if(r&&(t.legal(r.path,n)&&a.push(r),2===o))for(let o=0;o<4;++o){const e=t.move(r,o,n);e&&t.legal(e.path,n)&&a.push(e)}}if(!a.length)continue
;if(!n&&!e&&t.threat.eta[t.pos]>1)return null
;const r=bestOf(a,o=>3*Boolean(o.captured)-.65*min(24,t.home[o.p])-3.2*o.danger+.25*min(10,t.threat.eta[o.p])+.4*t.control(o.p)+.28*o.combat-(e?0:.9*min(35,t.map.board.toCoast[o.p]))-.27*this.visitCount(o.p)+.1*o.path.length)
;return this.save(r,-INF,n),r}return null}

choose(e){return this.base(e,new Planner(e))}

observeRecovery(e,r,i){
!1!==this.options.recovery&&(this.recovery&&!i&&this.recovery.mine===r.index&&this.recovery.w===e.width&&this.recovery.h===e.height||(this.recovery=new TerritoryRecovery(e.width,e.height,r.index)),
this.recovery.observe(e))}

decide(state,playerId,started=performance.now()){
const me=state.players.find((player)=>player.playerId===playerId);
const cpuStart=process.cpuUsage();
const tick=this.options.tick;
const budget=min(40,this.options.maxMs??40,max(2,tick*0.2));
const stats=(this.stats={nodes:0,depth:0,stop:false,uncapped:true,deadline:started+budget,});
this.kind=this.objective="stay";
this.checkpoint=null;
this.holdForItem=false;
if(!me)return[];
const turn=state.turn;
const reset=turn<=this.lastTurn;
let pos=me.y*state.width+me.x;
if(reset||this.lastTurn+1!==turn||pos!==this.expected||me.stun||me.freeze){
this.plan="";
this.planScanned=-INF;}
if(reset)this.visits.length=0;
this.lastTurn=turn;
if(me.stun||me.freeze||turn>=state.config.maxTurns){
this.observeRecovery(state,me,reset);
return[];}
this.visits.push(pos);
if(this.visits.length>12)this.visits.shift();
if(!this.map||reset||this.map.w!==state.width||this.map.h!==state.height){
const blocked=[...new Set(state.obstacles.map((o)=>o.y*state.width+o.x)),];
this.map=new Terrain(state.width,state.height,blocked,true);}
if(this.map.prep){
 while(performance.now()-started<budget*.35){
  if(this.map.prep.next().done){this.map.prep=null;break;}
 }
 if(this.map.prep){
  stats.stop=true;
  const head=heading(me),ink=this.map.ink(me.trail);
  const choices=DIR.map((_,d)=>d).filter(d=>{
    const q=this.map.next(pos,d);
    if(q<0||d===OPP[head]||(ink&this.map.bit(q)))return false;
    return state.players.every(p=>p===me||abs(this.map.x[q]-p.x)+abs(this.map.y[q]-p.y)>(p.stun||p.freeze?0:p.wing?2:1));
  });
  const dir=bestOf(choices,d=>{const q=this.map.next(pos,d);return state.owner[this.map.y[q]][this.map.x[q]]===String(me.index)?1:0;});
  this.expected=dir==null?pos:this.map.next(pos,dir);
  return dir==null?[]:[DIR[dir]];
 }
}
const options={...this.options,maxMs:budget};
const c=new Context(state,me,this.map,options,stats);
const speed=me.wing?2:1;
c.fastFallback=true;
const fallback=this.fallback(c,speed);
c.fastFallback=false;
stats.nodes=stats.depth=0;
stats.uncapped=false;
const deadline=stats.deadline;
stats.deadline-=min(4,budget*0.2);
{
 stats.cpuStart=cpuStart;
 stats.cpuLimit=max(0,stats.deadline-started)*340;
}
let node;
try{
c.checkBudget();
node=this.choose(c);
c.checkBudget();}catch(error){
if(error!==STOP)throw error;
stats.stop=true;
node=this.checkpoint?.node;}
const strict=this.checkpoint&&node===this.checkpoint.node?this.checkpoint.strict:true;
stats.searchNodes=stats.nodes;
stats.deadline=deadline;
stats.uncapped=true;
this.observeRecovery(state,me,reset);
let recovered;
if(this.recovery&&!stats.stop&&!this.holdForItem&&this.kind!=="emergency"&&!node?.combat){
stats.uncapped=false;
try {recovered=this.recovery.select(c,node);}catch(error){if(error!==STOP)throw error;stats.stop=true;}
finally{stats.uncapped=true;}}
const previous=node;
if(recovered)node=recovered.node;
if(!node&&!this.holdForItem)node=fallback;
let action=node?.path.slice(0,speed);
if(action&&!c.legal(action,recovered?true:strict)){
node=fallback;
action=fallback?.path.slice(0,speed);
recovered=null;}
this.expected=pos;
this.plan="";
if(!action)return[];
if(recovered)this.kind=this.objective="recovery";else if(node===fallback)this.kind="fallback";else if(this.kind==="emergency")this.objective="retreat";else{
this.objective=node.combat?"attack":node.loot?"item":node.captured?"expand":"frontier";
this.kind=this.objective==="frontier"?"frontier":"planned";}
const rest=node.path.slice(action.length);
if(!recovered&&node!==fallback)this.plan=rest;
if(recovered&&previous?.path.startsWith(action))this.plan=previous.path.slice(action.length);
const result=[];
for(const dir of action){
if(dir==="4")continue;
pos=c.map.next(pos,Number(dir));
result.push(DIR[dir]);}
this.expected=pos;
if(recovered&&rest)this.recovery.route={path:rest,turn,end:pos,facing:Number(action.at(-1)),region:recovered.region,};
return result;}}

async function live(){const{API_URL:t,GAME_ID:n,PLAYER_ID:e,PLAYER_TOKEN:o}=process.env;if(!(t&&n&&e&&o))throw Error("Missing API_URL, GAME_ID, PLAYER_ID or PLAYER_TOKEN")
;const r=`${t.replace(/\/+$/,"")}/game/${encodeURIComponent(n)}`,i=encodeURIComponent(e),s=new Bot;let a=-1;async function c(t,n){const e={signal:AbortSignal.timeout(3e3)}
;n&&(e.method="POST",e.body=JSON.stringify(n),e.headers={"content-type":"application/json","x-player-token":o});const i=await fetch(r+t,e);if(!i.ok)throw await(i.body?.cancel()),
Error(`HTTP ${i.status} ${t}`);return i.json()}for(console.log(`Territory planner ready (${s.options.mode})`);;){let t=70;try{const n=await c("/status")
;if("finished"===n.status)return;const o=n.tickInterval??500;if(t=min(100,max(18,o/10)),s.options.tick=o,"playing"===n.status&&n.currentTurn!==a){
const t=await c("/state"),n=t.currentTurn??t.turn;if(n!==a){a=n;const o=s.decide(t,e);o.length&&await c(`/player/${i}/move`,1===o.length?{direction:o[0]}:{directions:o})}}
}catch(n){console.error(n.message),t=max(t,120)}await new Promise(n=>setTimeout(n,t))}}

function worker(){const e=require("node:readline").createInterface({input:process.stdin}),t=new Map;e.on("line",e=>{try{const s=JSON.parse(e),r=s.me
;t.has(r)&&!s.reset||t.set(r,new Bot(s.profile))
;const n=t.get(r),o=process.cpuUsage(),a=performance.now(),c=s.state.players.find(e=>e.playerId===r),i=n.plan,p=n.objective,d=n.expected,u=n.decide(s.state,r,a),m=performance.now()-a,l=process.cpuUsage(o),f={
directions:u,ms:m,cpuMs:(l.user+l.system)/1e3,peakRssBytes:1024*process.resourceUsage().maxRSS,nodes:n.stats.searchNodes??0,depth:n.stats.depth,budgetStops:Number(n.stats.stop)}
;if(s.telemetry){const e="expand"===p&&d===c.y*s.state.width+c.x&&!c.stun&&!c.freeze,t=u.map(e=>DIR.indexOf(e)).join("")+n.plan,r=e&&t===i;f.plan={expansion:e,
started:"expand"===n.objective&&Boolean(u.length)&&!r,switchedToItem:"item"===n.objective&&e&&!r}}s.trace&&(f.decision={tactic:n.kind,objective:n.objective,
remaining:[..."recovery"===n.kind?n.recovery.route?.path??"":n.plan].map(e=>"4"===e?"wait":DIR[Number(e)])}),process.stdout.write(JSON.stringify(f)+"\n")}catch(e){
process.stdout.write(JSON.stringify({error:e.stack??String(e)})+"\n")}})}
module.exports={Bot,Context,Terrain,Planner,TerritoryRecovery,DIR,paretoLane};
if(require.main===module){
if(process.argv.includes("--worker"))worker();else live().catch((T)=>{
console.error(T.message);
process.exitCode=1;});}
