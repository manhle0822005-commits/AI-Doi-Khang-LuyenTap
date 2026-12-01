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

class Heap{

constructor(){
this.data=[];
this.serial=0;}

get length(){
return this.data.length;}

static before(t,e){
return(t.priority<e.priority||(t.priority===e.priority&&t.id<e.id));}

push(t,e){
const s={priority:t,id:this.serial++,node:e},n=this.data;
let o=n.length;
n.push(s);
while(o>0){
const i=(o-1)>>1;
if(!Heap.before(s,n[i]))break;
n[o]=n[i];
o=i;}
n[o]=s;}

pop(){
const t=this.data,e=t[0],s=t.pop();
if(t.length){
let n=0;
for(let o=1;o<t.length;o=2*n+1){
if(o+1<t.length&&Heap.before(t[o+1],t[o]))++o;
if(!Heap.before(t[o],s))break;
t[n]=t[o];
n=o;}
t[n]=s;}
return e.node;}}

class TopK{

constructor(limit){
this.limit=limit;
this.entries=[];}

offer(node,score){
const entries=this.entries;
let i=min(entries.length,this.limit-1);
if(entries.length===this.limit&&score<=entries[i].score)return;
while(i>0&&score>entries[i-1].score){
entries[i]=entries[i-1];
--i;}
entries[i]={node,score};}}

class Terrain{

constructor(t,e,s){
this.w=t;
this.h=e;
this.n=t*e;
const n=this.n;
this.blocked=new Uint8Array(n);
for(const i of s)this.blocked[i]=1;
this.open=!s.length;
this.step=new Int32Array(n*4).fill(-1);
this.x=new Int16Array(n);
this.y=new Int16Array(n);
this.central=new Float64Array(n);
this.degree=new Uint8Array(n);
this.local=new Uint8Array(n);
this.choke=new Uint8Array(n);
this.components=new Int32Array(n);
this.queue=new Int32Array(n);
this.full=(1n<<BigInt(t))-1n;
this.rowWidth=BigInt(t);
this.playable=Array(e).fill(this.full);
this.rowBits=Array.from({length:t},(i,c)=>1n<<BigInt(c));
this.inkBits=n<=6500?Array.from({length:n},(i,c)=>1n<<BigInt(c)):null;
this.flood={free:Array(e),seed:Array(e),seen:Array(e),active:new Uint8Array(e),queue:new Int32Array(e+1),};
for(const i of s)this.playable[floor(i/t)]^=this.rowBits[i%t];
let o=0;
for(let i=0;i<n;++i){
const c=(this.x[i]=i%t),h=(this.y[i]=floor(i/t));
if(this.blocked[i])continue;
const a=[h?i-t:-1,c+1<t?i+1:-1,h+1<e?i+t:-1,c?i-1:-1,];
for(let f=0;f<4;++f)if(a[f]>=0&&!this.blocked[a[f]]){
this.step[4*i+f]=a[f];
++this.degree[i];}
if(this.degree[i]>0&&this.degree[i]<=2)++o;
if(this.open){
this.local[i]=this.degree[i];
this.components[i]=n;
this.central[i]=1-0.5*(abs(2*c-t+1)/t+abs(2*h-e+1)/e);}}
this.complexity=min(1,(2*s.length)/n+o/max(1,n-s.length));
if(!this.open)this.analyze();}

next(t,e){
return this.step[4*t+e];}

bit(t){
return this.inkBits?this.inkBits[t]:1n<<BigInt(t);}

core(){
if(this.coreDistance)return this.coreDistance;
const t=[];
this.coreMask=0n;
for(let e=0;e<this.n;++e){
if(4*this.x[e]<this.w||4*this.x[e]>=3*this.w||4*this.y[e]<this.h||4*this.y[e]>=3*this.h||this.degree[e]<2)
continue;
t.push(e);
this.coreMask|=this.bit(e);}
return(this.coreDistance=this.distances(t));}

ink(t){
let e=0n;
for(const[s,n]of t)e|=this.bit(n*this.w+s);
return e;}

distances(t,e=INF,s=new Int32Array(this.n)){
s.fill(INF);
const n=this.queue,o=this.step;
let i=0,c=0;
for(const h of t)if(s[h]===INF){
s[h]=0;
n[c++]=h;}
while(i<c){
const h=n[i++],a=s[h]+1;
if(a>e)continue;
for(let f=4*h,u=f+4;f<u;++f){
const d=o[f];
if(d>=0&&s[d]===INF){s[d]=a;n[c++]=d;}}}
return s;}

analyze(){
const t=this.n,e=new Int32Array(t).fill(-1),s=new Int32Array(t);
const n=new Int32Array(t).fill(-1),o=new Uint8Array(t),i=new Uint8Array(t);
const c=new Int32Array(t),h=new Int32Array(t),a=new Int32Array(t);
const f=new Int32Array(t),u=new Int32Array(t).fill(-1);
let d=0;
for(let r=0;r<t;++r){
if(e[r]>=0||this.blocked[r])continue;
let l=1;
c[0]=r;
e[r]=s[r]=d++;
const p=[r];
while(l){
const m=c[l-1];
if(i[m]===4){
--l;const k=n[m];if(k<0){if(o[m]>1)this.choke[m]=1;}else{s[k]=min(s[k],s[m]);if(n[k]>=0&&s[m]>=e[k])this.choke[k]=1;}
continue;}
const y=this.next(m,i[m]++);
if(y<0)continue;
if(e[y]<0){n[y]=m;
++o[m];e[y]=s[y]=d++;p.push(y);c[l++]=y;}else if(y!==n[m])s[m]=min(s[m],e[y]);}
let b=r;
for(const m of p)h[m]=INF;
if(p.length>4)for(let m=0;m<5;++m){
this.distances([b],INF,f);
let y=-1;
for(const k of p){a[k]+=f[k];h[k]=min(h[k],f[k]);if(h[k]>y){b=k;y=h[k];}}}
let w=0,g=INF;
for(const m of p){
w=max(w,a[m]);
g=min(g,a[m]);}
for(const m of p){
let y=this.degree[m];
for(let k=0;k<4;++k){const v=this.next(m,k);if(v<0)continue;for(let I=0;I<4;++I){const x=this.next(v,I);if(x>=0&&u[x]!==m){u[x]=m;
++y;}}}
this.components[m]=p.length;
this.local[m]=y;
this.central[m]=0.72*(w===g?0.5:(w-a[m])/(w-g))+0.28*min(1,y/13);}}}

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

horizon(pos){
if(this.open)return 25;
const{x,y,w,h,blocked,degree,choke}=this;
let cells=0,friction=0;
for(let row=max(1,y[pos]-6);row<=min(h-2,y[pos]+6);++row){
for(let col=max(1,x[pos]-6);col<=min(w-2,x[pos]+6);++col){
const p=row*w+col;
++cells;
friction+=blocked[p]?2:0.52*(4-degree[p])+0.8*choke[p];}}
const density=0.48*this.complexity+(0.83*friction)/max(1,cells);
return 25-13*min(1,density*2.7);}

directed(goals,slot,limit=52){
const work=(this.directionWork??={});
const d=(work[slot]??=new Int32Array(5*this.n));
const q=(work.queue??=new Int32Array(5*this.n));
d.fill(INF);
let read=0,end=0;
for(const goal of goals)for(let dir=0;dir<5;++dir){
const state=5*goal+dir;
d[state]=0;
q[end++]=state;}
while(read<end){
const state=q[read++],dir=state%5,cost=d[state]+1;
if(dir===4||cost>limit)continue;
const prev=this.next(floor(state/5),OPP[dir]);
if(prev<0)continue;
for(let facing=0;facing<5;++facing){
const key=5*prev+facing;
if(dir===OPP[facing]||d[key]!==INF)continue;
d[key]=cost;
q[end++]=key;}}
return d;}}

class Threat{

constructor(t){
const{map:e,enemies:s,rules:n}=t,o=e.n;
const i=(e.threatWork??={eta:new Int32Array(o),layers:[],wing:[],trace:Array.from({length:4},()=>new Uint8Array(o)),cut:Array.from({length:4},()=>new Uint8Array(o)),positions:new Uint8Array(o),});
this.eta=i.eta;
this.eta.fill(INF);
this.byEnemy=[];
this.trace=i.trace;
this.cut=i.cut;
this.positions=i.positions;
this.positions.fill(0);
this.edges=[new Set(),new Set(),new Set(),new Set()];
this.cutMask=[0n,0n,0n,0n];
for(let a=0;a<4;++a){
this.trace[a].fill(0);
this.cut[a].fill(0);}
const c=[...t.items].filter(([,a])=>a.kind==="wing");
const h=c.slice(0,3).map(([a,f],u)=>[a,f.delay,e.distances([a],30,(i.wing[u]??=new Int32Array(o))),]);
for(let a=0;a<s.length;++a){
const f=s[a],u=t.cell(f),d=f.wing;
this.positions[u]=1;
const r=max(f.stun,f.freeze),l=max(0,d-r);
const p=e.distances([u],INF,(i.layers[a]??=new Int32Array(o)));
const b=c.some(([m,y])=>y.delay<=1&&p[m]<=(d?2:1));
const w=h.filter(([m])=>p[m]!==INF).map(([m,y,k])=>[max(1,y,r+stepTurn(p[m],l)),k]);
for(let m=0;m<o;++m){
let y=p[m]===INF?INF:r+stepTurn(p[m],l);
for(const[k,v]of w)if(v[m]!==INF){y=min(y,k+stepTurn(v[m],n.wingTurns[1]));}
p[m]=y;
this.eta[m]=min(this.eta[m],y);}
this.byEnemy.push(p);
let g=[[u,heading(f),e.ink(f.trail),r,f.trail.length]];
for(let m=0;m<2;++m){
let y=g;
const k=new Map();
const v=m<d||(m===1&&b);
for(let I=0;I<2;++I){const x=2*m+I,A=new Map();for(const M of y){const[S,q,N,z,$]=M;this.trace[x][S]=1;k.set(`${S}/${q}/${z}/${N.toString(16)}`,M);if(m<z||I>=(v?2:1))continue;for(let B=0;B<4;++B){const E=e.next(S,B);if(E<0||B===OPP[q])continue;this.trace[x][E]=1;this.cut[x][E]=1;this.edges[x].add(E*o+S);const C=e.bit(E);this.cutMask[x]|=C;let R;if(N&C)R=[E,4,0n,m+1+n.stunTurns,0];else if(t.owner[E]===f.index||$>=t.maxTrail)R=[E,B,0n,z,0];else R=[E,B,N|C,z,$+1];A.set(`${E}/${R[1]}/${R[3]}/${R[2].toString(16)}`,R);}}y=[...A.values()];if(I===1){for(const[M,S]of k)if(!A.has(M))y.push(S);}}
g=y;}}}}

class Context{

constructor(state,me,map,options,stats){
this.s=state;
this.me=me;
this.map=map;
this.w=map.w;
this.options=options;
this.stats=stats;
this.mine=me.index;
this.rules=state.rules;
this.maxTrail=this.rules.maxTrail;
this.left=state.config.maxTurns-state.turn;
this.progress=state.turn/state.config.maxTurns;
this.enemies=state.players.filter((player)=>player.index!==me.index);
this.leader=bestOf(this.enemies,(player)=>player.score??0);
this.leading=(me.score??0)-(this.leader?.score??0);
this.areaOrder=this.enemies.slice().sort((a,b)=>b.area-a.area);
this.pos=this.cell(me);
this.targetSteps=map.horizon(this.pos);
this.friction=(25-this.targetSteps)/13;
this.evaluationHorizon=max(1,min(this.left,Math.round(1.36*this.targetSteps)),);
const board=(map.board??={rows:[],owner:new Int8Array(map.n),own:[],ownRows:Array(map.h).fill(0n),enemyRows:Array(map.h).fill(0n),from:-1,});
const{rows,owner,own,ownRows,enemyRows}=board;
board.byOwner??=Array.from({length:state.players.length},()=>Array(map.h).fill(0n),);
this.rivalRows=this.enemies.map((enemy)=>({score:enemy.score,rows:board.byOwner[enemy.index],}));
let homeChanged=!board.home;
for(let y=0;y<map.h;++y){
const row=state.owner[y];
if(row===rows[y])continue;
rows[y]=row;
for(const owned of board.byOwner)owned[y]=0n;
let mine=0n,others=0n;
for(let x=0;x<map.w;++x){
const code=row.charCodeAt(x);
const index=code===46?-1:code-48;
owner[y*map.w+x]=index;
if(index===this.mine)mine|=map.rowBits[x];else if(index>=0){others|=map.rowBits[x];board.byOwner[index][y]|=map.rowBits[x];}}
homeChanged||=mine!==ownRows[y];
ownRows[y]=mine;
enemyRows[y]=others;}
if(homeChanged){
own.length=0;
for(let y=0;y<map.h;++y)for(const x of bits(ownRows[y]))own.push(y*map.w+x);
board.home=map.distances(own,INF,board.home);
board.directedHome=null;
const coast=own.filter((p)=>{
for(let d=0;d<4;d++){const q=map.next(p,d);if(q>=0&&owner[q]!==this.mine)return true;}
return false;});
board.toCoast=map.distances(coast,INF,board.toCoast);}
if(board.from!==this.pos){
board.fromMe=map.distances([this.pos],48,board.fromMe);
board.from=this.pos;}
this.owner=owner;
this.own=own;
this.ownRows=ownRows;
this.enemyRows=enemyRows;
this.home=board.home;
this.homeDirect=this.home[this.pos];
this.fromMe=board.fromMe;
this.slashes=(map.slashWork??=new Int32Array(map.h)).fill(INF);
for(const slash of state.pendingSlashes??[])if(slash.by!==me.playerId){
const delay=max(1,slash.turn-state.turn);
for(let y=max(0,slash.rows[0]);y<=min(map.h-1,slash.rows[1]);
++y){
this.slashes[y]=min(this.slashes[y],delay);}}
this.enemyTrail=new Map();
for(let i=0;i<this.enemies.length;++i){
for(const[x,y]of this.enemies[i].trail){
const cell=y*map.w+x;
const owners=this.enemyTrail.get(cell);
if(owners)owners.push(i);else this.enemyTrail.set(cell,[i]);}}
this.items=new Map();
const items=[...state.items,...(state.upcomingItems??[])];
for(let i=0;i<items.length;++i){
const{type,turn,x,y}=items[i];
const delay=max(0,(turn??state.turn)-state.turn);
if(delay>min(this.left,10))continue;
const size=type==="megabomb"||type==="saber"?2:1;
const item={cells:[],bit:1n<<BigInt(i),i,kind:type,delay,enemyEta:INF,};
for(let row=y;row<min(map.h,y+size);++row){
for(let col=x;col<min(map.w,x+size);++col){const cell=row*map.w+col;if(!map.blocked[cell]){this.items.set(cell,item);item.cells.push(cell);}}}}
this.threat=new Threat(this);
for(const[cell,item]of this.items)item.enemyEta=min(item.enemyEta,this.threat.eta[cell]);
this.freezeRace=null;
this.mayFreeze=this.areaOrder.filter((p)=>p.area>me.area).length<=this.rules.freezeTargets;
if(this.mayFreeze)for(const[cell,item]of this.items){
if(item.kind!=="hourglass")continue;
const rival=max(1,item.delay,item.enemyEta);
const ownEta=max(1,item.delay,stepTurn(this.fromMe[cell],me.wing));
if(rival>7||ownEta<rival)continue;
if(!this.freezeRace||rival<this.freezeRace.turn)this.freezeRace={turn:rival,bit:item.bit};}
const cutoff=this.areaOrder[this.rules.freezeTargets]?.area??-1;
this.freezeMask=0;
for(const p of this.areaOrder.slice(0,this.rules.freezeTargets)){
if(p.area>cutoff)this.freezeMask|=1<<this.enemies.indexOf(p);}
this.trailSlash=INF;
this.trailEta=INF;
for(const[x,y]of me.trail){
this.trailSlash=min(this.trailSlash,this.slashes[y]);
this.trailEta=min(this.trailEta,this.threat.eta[y*map.w+x]);}
const[firstX,firstY]=me.trail[0]??[me.x,me.y];
this.origin=firstY*map.w+firstX;
this.root={p:this.pos,facing:heading(me),path:"",trail:map.ink(me.trail),inkLength:me.trail.length,captured:0n,turn:1,phase:0,wing:me.wing,margin:min(this.trailSlash,this.trailEta),danger:0,enemyEta:this.trailEta,slashEta:this.trailSlash,items:0n,loot:0,victims:0,combat:0,bends:0,exposure:0,voyage:0,deep:0,central:map.central[this.pos],frozen:0,frozenAt:0,frozenUntil:0,};
this.gainCache=new Map();
this.itemCache=new Map();
this.controlCache=(map.controlWork??=new Float64Array(map.n)).fill(NaN);}

cell(t){
return t.y*this.w+t.x;}

control(t){
if(!Number.isNaN(this.controlCache[t]))return this.controlCache[t];
const e=stepTurn(this.fromMe[t],this.me.wing),s=this.threat.eta[t];
const n=min(1,max(-1,(min(40,s)-min(40,e))/18));
const o=this.map.degree[t]/4;
const i=this.map.open?o:min(1,this.map.local[t]/13);
const c=1.25-0.6*this.progress;
return(this.controlCache[t]=c*(1.1*this.map.central[t]+0.25*(o+i)+0.35*n-0.32*this.map.choke[t]-0.4*(o<=0.25)));}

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

move(node,dir,strict=true){
const stats=this.stats;
if((stats.nodes++&15)===0)this.checkBudget();
const{p,turn,phase}=node,map=this.map;
if(dir===OPP[node.facing]||turn>this.left)return null;
const to=map.next(p,dir);
if(to<0)return null;
const bit=map.bit(to);
if(node.trail&bit)return null;
const slash=this.slashes[map.y[to]];
const own=slash>=turn&&(this.owner[to]===this.mine||Boolean(node.captured&bit));
if(!own&&node.inkLength>=this.maxTrail)return null;
if(node.trail&&node.slashEta<turn)return null;
const threat=this.threat,layer=2*(turn-1)+phase;
const immediate=turn===1;
const collision=turn<=2&&(threat.trace[layer][to]||threat.edges[layer].has(p*map.n+to));
if(immediate&&(threat.positions[to]||(collision&&strict)))
return null;
const trail=own?0n:node.trail|bit;
const closing=own&&node.trail;
const captured=closing?node.captured|node.trail:node.captured;
const nextPhase=phase===0&&turn<=node.wing?1:0;
const slashEta=trail?min(node.slashEta,slash>=turn?slash:INF):INF;
if(trail&&slashEta<=turn-nextPhase)return null;
let cellEta=threat.eta[to],cut=turn<=2&&Boolean(node.trail&threat.cutMask[layer]);
if(node.frozen&&turn<=node.frozenUntil&&cellEta>=node.frozenAt){
cellEta=INF;
for(let i=0;i<this.enemies.length;++i){
const eta=threat.byEnemy[i][to];
cellEta=min(cellEta,node.frozen&(1<<i)?max(eta,node.frozenUntil+1):eta,);}}
const enemyEta=trail?min(node.enemyEta,cellEta):INF;
const contact=closing?node.enemyEta:min(enemyEta,slashEta);
const margin=min(node.margin,contact-turn);
let danger=node.danger,exposure=node.exposure;
if(collision)danger+=immediate?2.5:0.55;
if(cut)danger+=immediate?0.65:0.25;
if(closing){
danger+=0.13*max(0,turn+1-contact);
if(slash===turn)danger+=0.25;}
if(trail){
const vulnerable=min(12,max(0,turn+2-contact));
exposure+=vulnerable*(nextPhase?0.52:1);
danger+=0.034*vulnerable;}
let{items,loot,wing,victims,combat,frozen,frozenAt,frozenUntil}=node;
const item=this.items.get(to);
if(!this.fastFallback&&item&&!(items&item.bit)&&(item.delay<turn||(item.delay===turn&&!nextPhase))){
const values=(item.values??=[]);
const value=item.kind==="wing"?this.itemValue(item,turn,wing):(values[turn]??=this.itemValue(item,turn,wing));
loot+=value/(1+0.026*(turn-1));
items|=item.bit;
if(item.kind==="wing")wing=max(wing,turn+this.rules.wingTurns[0]);
if(item.kind==="hourglass"&&item.enemyEta>turn&&this.freezeMask){
frozen=this.freezeMask;
frozenAt=turn;
frozenUntil=turn+this.rules.freezeTurns[0];}}
const victimsHere=this.enemyTrail.get(to);
if(victimsHere)for(const i of victimsHere)if(!(victims&(1<<i))){
const enemy=this.enemies[i];
this.bankEta??=this.enemies.map((e,i)=>{
let eta=INF;
for(let q=0;q<map.n;q++)if(this.owner[q]===e.index)eta=min(eta,this.threat.byEnemy[i][q]);
return eta;});
const confidence=turn<=this.bankEta[i]?1:1/(1+turn-this.bankEta[i]);
const reward=this.rules.breakBonus+0.65*enemy.trail.length+0.55*this.rules.stunTurns;
combat+=(confidence*reward)/(1+0.52*(turn-1));
victims|=1<<i;}
const path=node.path+dir;
stats.depth=max(stats.depth,path.length);
const bends=node.bends+(node.facing!==4&&node.facing!==dir);
const voyage=closing?max(node.voyage,node.inkLength+1):node.voyage;
const deep=trail?max(node.deep,min(16,this.home[to])):node.deep;
const central=trail?max(node.central,map.central[to]):node.central;
return{p:to,facing:dir,path,trail,captured,turn:turn+!nextPhase,phase:nextPhase,wing,inkLength:own?0:node.inkLength+1,margin,danger,exposure,enemyEta,slashEta,items,loot,victims,combat,bends,voyage,deep,central,frozen,frozenAt,frozenUntil,};}

gain(t){
if(!t)return[0,0,0n];
if(!this.gainCache.has(t)){
this.checkBudget();
this.gainCache.set(t,this.map.floodGain(this.ownRows,t,this.enemyRows,this.options.strategy,this.rivalRows,),);}
return this.gainCache.get(t);}

walk(t,e){
for(let s=0;s<e.length;++s){
t=this.move(t,Number(e[s]));
if(!t)return null;}
return t;}

legal(t,e){
if(!t||t.length>(this.me.wing?2:1))return false;
let s=this.root;
for(let n=0;n<t.length;++n){
const o=Number(t[n]);
if(!Number.isInteger(o)||o<0||o>3||!(s=this.move(s,o,e)))
return false;}
if(s.trail&&s.slashEta<=1)return false;
return!(e&&t.length===1&&this.threat.cut[1][s.p]);}

bankAroundTrail(node,limit,strict){
if(!node.trail||!this.own.length||(this.bankProbes??0)>=12)
return null;
this.bankProbes=(this.bankProbes??0)+1;
this.checkBudget();
const map=this.map;
const work=(map.bankWork??={marks:new Uint32Array(map.n),parent:new Int8Array(map.n),queue:new Int32Array(map.n),epoch:0,});
const{marks,parent,queue}=work;
const stamp=++work.epoch;
marks[node.p]=stamp;
queue[0]=node.p;
let head=0,end=1,steps=0;
while(head<end&&head<limit*5){
const last=end;
if(
++steps+node.inkLength>this.maxTrail+1||finish(node)+this.etaSteps(node,steps)>this.left)
break;
while(head<last){
if((head&63)===0)this.checkBudget();
const p=queue[head++];
for(let dir=0;dir<4;dir++){const q=map.next(p,dir);if(q<0||marks[q]===stamp||(p===node.p&&dir===OPP[node.facing]))
continue;const bit=map.bit(q);if(node.trail&bit)continue;if(node.turn===1&&steps===1&&(this.threat.positions[q]||(strict&&this.threat.trace[node.phase][q])))
continue;marks[q]=stamp;parent[q]=dir;if(this.owner[q]===this.mine||node.captured&bit){const path=[];for(let at=q;at!==node.p;){const d=parent[at];path.push(d);at=map.next(at,OPP[d]);}let bank=node;for(let i=path.length-1;bank&&i>=0;i--)bank=this.move(bank,path[i],strict);if(bank&&!bank.trail)return bank;}else queue[end++]=q;}}}
return null;}

returnPath(node,limit=144,strict=true){
if(!this.map.open&&node.inkLength>=3){
const bank=this.bankAroundTrail(node,limit,strict);
if(bank&&bank.margin>=1)return bank;
return this.route(node,-1,limit,strict)??bank;}
return this.route(node,-1,limit,strict);}

frontier(){
if(this.root.trail||this.homeDirect!==0)return[];
if(this.frontierCache)return this.frontierCache;
const t=new Heap(),e=new Set(),s=[];
t.push(0,this.root);
while(t.length&&e.size<95&&s.length<28){
const n=t.pop(),o=5*n.p+n.facing;
if(e.has(o))continue;
e.add(o);
if(n.path.length>10)continue;
const i=[];
let c=0;
for(let h=0;h<4;++h){
const a=this.map.next(n.p,h);
if(a>=0&&h!==OPP[n.facing]&&this.owner[a]!==this.mine){i.push(h);c+=this.control(a);}}
if(i.length)s.push([c/i.length+0.13*min(10,this.threat.eta[n.p])+0.2*i.length-0.3*finish(n)-2*n.danger,n,i,]);
for(let h=0;h<4;++h){
const a=this.map.next(n.p,h);
if(a<0||this.owner[a]!==this.mine||e.has(5*a+h))continue;
const f=this.move(n,h);
if(f)t.push(f.path.length+f.danger*4+0.35*this.map.choke[a],f);}}
return(this.frontierCache=s.sort((n,o)=>o[0]-n[0]));}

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

*sweep(frontier){
const base=max(2,Math.round(this.targetSteps/4));
const shapes=[[base,base],[base+3,base-1],[base+2,base+2],[base-2,base+3],[base-2,base+1],[base-3,base-3],[base+5,base],];
if(this.left<8||this.threat.eta[this.pos]<8)shapes.unshift([2,3],[3,4]);
for(const[depth,width]of shapes)for(const[,start,dirs]of frontier.slice(0,5)){
for(const dir of dirs)for(const side of[(dir+1)%4,(dir+3)%4]){
let node=start;
for(const[heading,steps]of[[dir,max(2,depth)],[side,max(2,width)],[OPP[dir],max(2,depth)+1],[OPP[side],max(2,width)],]){for(let i=0;i<steps;++i){node=this.move(node,heading);if(!node||node.captured)break;}if(!node||node.captured)break;}
if(node?.captured&&!node.trail)yield node;}}}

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
const groups=Array.from({length:3},()=>new TopK(width));
const choices=[],epoch=++sectors.epoch;
for(const{node,origin,area}of active)for(let dir=0;dir<4;++dir){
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
if(sectors.mark[key]!==epoch){sectors.mark[key]=epoch;sectors.index[key]=choices.length;choices.push(entry);}else if(score>choices[sectors.index[key]].score)choices[sectors.index[key]]=entry;}
for(const entry of choices)groups[entry.band].offer(entry,entry.score);
active=[];
const used=new Set();
const retained=[0,0,0];
for(const group of groups)for(const{node:entry}of group.entries){
const node=entry.node;
const key=((map.x[node.p]>>2)+map.w*(map.y[node.p]>>2))*8+2*Number(node.path[0])+Number(entry.area>=0);
const sector=entry.band*8*map.n+key;
if(retained[entry.band]>=2&&used.has(sector))continue;
used.add(sector);
++retained[entry.band];
active.push(entry);}
if(depth%3===1)for(const group of groups){
const entry=group.entries[0]?.node;
if(entry)probe[entry.band].offer(entry.node,entry.score);}
for(const band of best){
for(const{node}of band.entries)yield node;
band.entries.length=0;}
if(depth%6===4||depth+1===steps)for(const band of probe){
const entry=band.entries[0]?.node;
band.entries.length=0;
if(!entry)continue;
const closed=this.returnPath(entry,map.open?28:45);
if(closed?.captured&&!closed.trail)yield closed;}}}

escape(){
const t=this.map;
if(t.open||(!t.choke[this.pos]&&t.degree[this.pos]>2))return[];
const e=[];
for(let o=0;o<t.n;++o){
const i=this.fromMe[o];
if(i<2||i>18||t.degree[o]<3||i+this.home[o]>min(this.maxTrail-this.root.inkLength+1,this.left+min(this.left,this.me.wing),))
continue;
e.push(o);}
const s=new Planner(this),n=[];
for(const o of largest(e,3,(i)=>(t.local[i]+4*this.control(i))/(3+this.fromMe[i])-0.1*this.home[i],)){
const c=s.guide(this.root,o,100);
if(!c)continue;
const h=c.trail?this.returnPath(c,110):c;
if(h?.captured&&!h.trail){
n.push(h);}else if(!c.trail&&c.path)n.push(c);}
return n;}

*pursue(limit=3){
const targets=new Map();
for(const[cell,item]of this.items){
const steps=this.fromMe[cell];
if(steps>(item.kind==="saber"?40:24)||this.home[cell]===INF)
continue;
const eta=max(1,item.delay,stepTurn(steps,this.me.wing));
const value=this.itemValue(item,eta,this.me.wing);
const priority=value/(eta+0.35*this.home[cell]+3)-0.08*max(0,eta-this.threat.eta[cell]);
if(priority>max(0.1,targets.get(item.i)?.priority??0))targets.set(item.i,{cell,item,priority});}
for(const[cell,victims]of this.enemyTrail){
const steps=this.fromMe[cell],index=victims[0];
if(steps>5||this.home[cell]===INF)continue;
const priority=(this.rules.breakBonus+0.65*this.enemies[index].trail.length)/(steps+0.34*this.home[cell]+2);
const key=-index-1;
if(priority>(targets.get(key)?.priority??0))targets.set(key,{cell,index,priority});}
for(const target of largest(targets.values(),limit,(t)=>t.priority)){
const{cell,item,index}=target;
if(cell===this.pos)continue;
let node=this.route(this.root,cell,this.map.open?56:88,true,false,item,);
if(!node)continue;
if(item?!(node.items&item.bit):!(node.victims&(1<<index)))
continue;
if(node.trail){
const closed=this.returnPath(node,80);
if(closed)yield closed;
if(finish(node)===1&&node.loot&&node.enemyEta>1&&node.slashEta>1)
yield node;}else yield node;}}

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

checkBudget(){
if(!this.stats.uncapped&&(this.stats.nodes>=this.options.maxNodes||performance.now()>=this.stats.deadline))
throw STOP;}

etaSteps(node,steps){
return(stepTurn(steps+node.phase,max(0,node.wing-node.turn+1))-node.phase);}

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
for(let dir=0;dir<4;++dir){
const child=this.move(node,dir,strict);
if(!child||(stayExposed&&node.trail&&!child.trail))continue;
const left=arrived(child)?0:heuristic(child);
if(left===INF||finish(child)+this.etaSteps(child,left)>this.left)
continue;
if(child.trail&&child.inkLength+this.home[child.p]>this.maxTrail+1)
continue;
const key=(5*child.p+child.facing)*2+child.phase;
const score=child.path.length-start.path.length+2.2*child.danger+0.055*(child.exposure-start.exposure)+0.08*child.bends;
let states=seen.get(key);
if(!states)seen.set(key,(states=[]));
const existing=states.find((s)=>s.trail===child.trail&&s.turn===child.turn&&s.items===child.items,);
const entry={trail:child.trail,turn:child.turn,items:child.items,score,};
if(existing){if(existing.score<=score)continue;Object.assign(existing,entry);}else{if(states.length<3)states.push(entry);else{const worst=states.reduce((a,b)=>(a.score>b.score?a:b));if(worst.score<=score)continue;Object.assign(worst,entry);}}
const spawnWait=pickup?max(0,pickup.delay-finish(child)-this.etaSteps(child,left)):0;
heap.push(score+1.13*left+spawnWait+(map.choke[child.p]?0.12:0),child,);}}
return null;}}

class Planner{

constructor(t){
this.c=t;
this.map=t.map;
this.root=t.root;
this.steps=min(t.left+min(t.left,t.me.wing),t.maxTrail+1);}

step(node,dir){
return this.c.move(node,dir);}

replay(t){
let e=this.root;
for(let s=0;s<t.length;++s){
if(!(e=this.step(e,Number(t[s]))))return null;}
return e;}

distance(t,e){
return(abs(this.map.x[t]-this.map.x[e])+abs(this.map.y[t]-this.map.y[e]));}

guide(node,goal,limit,_distance=null,stayExposed=false){
return this.c.route(node,goal,limit,true,stayExposed);}

value(node,capture){
if(!node)return[-INF,0];
const score=this.c.evaluate(node,capture);
return[score,node.metrics?.[1]??node.probability??0];}

*propose(){
const c=this.c;
if(this.root.trail||c.homeDirect)return;
const frontier=c.coastPorts(c.frontier());
yield*c.bridges(frontier);
yield*c.wideLoops(frontier);
yield*c.sweep(frontier);
yield*c.beam([this.root,...frontier.slice(0,5).map((entry)=>entry[1])],c.targetSteps+8,c.options.deeper?8:6,);}

close(node,limit=60){
const closed=node.trail?this.c.returnPath(node,limit):node;
return closed?.captured&&!closed.trail?closed:null;}

*returns(direct=this.close(this.root,132)){
const c=this.c;
if(direct)yield direct;
if(!this.root.trail||c.trailSlash<=1||this.root.inkLength>=c.maxTrail)
return;
for(let dir=0;dir<4;++dir){
let node=this.root;
const extension=max(3,min(7,Math.round((c.targetSteps-this.root.inkLength)/3)),);
for(let step=1;step<=extension;++step){
node=this.step(node,dir);
if(!node)break;
if(!node.trail||step===1||step===3||step===extension){const closed=this.close(node,step===1?45:28);if(closed&&closed.path!==direct?.path)yield closed;}
if(!node.trail)break;}}}

score(node){
return this.c.evaluate(node);}

*inward(){
const t=this.c,e=this.map,s=e.core(),n=s[t.pos];
if(n<1||n===INF||t.progress>0.65)return;
const o=e.distances([t.pos],INF,(e.reachWork??=new Int32Array(e.n)));
const i=max(n+1,floor(min(e.w,e.h)/4));
const c=new Set();
for(const h of[0.68,1,0.47]){
const a=i*h;
let f=-Infinity,u=-1;
for(let l=0;l<e.n;++l){
if(s[l]>=n||o[l]<3||t.owner[l]===t.mine||c.has(l)||stepTurn(o[l]+t.home[l]+2,t.me.wing)>t.left)
continue;
const p=1.7*(n-s[l])-2.05*abs(a-o[l])+e.central[l]+0.08*min(20,t.threat.eta[l]);
if(p>f){f=p;u=l;}}
if(u<0)continue;
c.add(u);
const r=this.guide(this.root,u,100,null,true);
if(!r?.trail)continue;
for(const l of[(r.facing+1)%4,(r.facing+3)%4]){
let p=r;
const b=max(3,floor(a*0.65));
for(let w=1;w<=b;++w){const g=this.step(p,l);if(!g)break;p=g;if(w===3||w===b||!p.trail){const m=this.close(p,85);if(m)yield m;}if(!p.trail)break;}}}}}
const RECOVERY_MIN_AREA=5;
const RECOVERY_MAX_AGE=36;
const RECOVERY_MAX_STEPS=28;
const RECOVERY_TOP_K=6;

class TerritoryRecovery{

constructor(t,e,s){
this.w=t;
this.h=e;
this.mine=s;
this.ownerRows=null;
this.tileWidth=Math.ceil(t/8);
this.dirtyTiles=new Int32Array(this.tileWidth*Math.ceil(e/8));
this.membership=new Int32Array(t*e);
this.pending=new Map();
this.regions=[];
this.regionId=0;
this.component=new Int32Array(min(t*e,384));
this.flood={ink:Array(e),free:Array(e),outside:Array(e),unknown:Array(e),seed:Array(e),seen:Array(e),active:new Uint8Array(e),queue:new Int32Array(e+1),};
this.captures=new Map();
this.heap=new Heap();
this.visited=new Map();
this.route=null;
this.retryAt=0;}

observe(t){
const e=t.owner,s=this.ownerRows;
if(!s){
this.ownerRows=e.slice();
return;}
const n=48+this.mine;
let o=false;
for(let i=0;i<this.h;++i){
const c=e[i],h=s[i];
if(c===h)continue;
s[i]=c;
const a=(i>>3)*this.tileWidth;
for(let f=0;f<this.w;++f){
const u=h.charCodeAt(f),d=c.charCodeAt(f);
if(u===d)continue;
this.dirtyTiles[a+(f>>3)]=t.turn+1;
const r=i*this.w+f;
if(d===n){this.pending.delete(r);this.membership[r]=0;o=true;}else if(u===n){this.pending.set(r,t.turn);this.membership[r]=0;o=true;}}}
if(o)this.captures.clear();}

groupLosses(t){
const{pending:e,component:s,membership:n}=this,o=t.map,i=t.s.turn;
if(e.size<RECOVERY_MIN_AREA)return;
let c=512;
for(const[h,a]of e){
if(c<RECOVERY_MIN_AREA||performance.now()>=this.deadline)break;
e.delete(h);
--c;
if(i-a>RECOVERY_MAX_AGE)continue;
let f=1,u=a;
s[0]=h;
for(let w=0;w<f&&c&&f<s.length;++w){
if((w&31)===31&&performance.now()>=this.deadline)break;
const g=s[w];
for(let m=0;m<4&&c&&f<s.length;++m){const y=o.next(g,m),k=e.get(y);if(k===void 0)continue;e.delete(y);
--c;if(i-k>RECOVERY_MAX_AGE)continue;s[f++]=y;u=max(u,k);}}
if(f<RECOVERY_MIN_AREA)continue;
const d=++this.regionId;
let r=o.w,l=o.h,p=0,b=0;
for(let w=0;w<f;++w){
const g=s[w];
n[g]=d;
r=min(r,o.x[g]);
p=max(p,o.x[g]);
l=min(l,o.y[g]);
b=max(b,o.y[g]);}
this.regions.push({id:d,age:u,cells:s.slice(0,f),bounds:{x0:r,x1:p,y0:l,y1:b},version:-1,});
this.retryAt=i;}
if(this.regions.length>12){
this.regions.sort((h,a)=>(a.area??a.cells.length)-(h.area??h.cells.length)||a.age-h.age,);
this.regions.length=12;}}

refresh(t,e){
const{x0:s,x1:n,y0:o,y1:i}=e.bounds;
const c=t.map;
let h=0;
for(let g=max(0,o-1)>>3;g<=min(c.h-1,i+1)>>3;++g){
for(let m=max(0,s-1)>>3;m<=min(c.w-1,n+1)>>3;++m){
h=max(h,this.dirtyTiles[g*this.tileWidth+m]);}}
if(e.version===h)return;
const a=(e.rows??=Array(i-o+1));
const f=(e.live??=[]);
f.length=0;
a.fill(0n);
let u=0,d=0,r=n,l=s,p=i,b=o;
let w=true;
for(const g of e.cells){
if(this.membership[g]!==e.id)continue;
const m=c.x[g],y=c.y[g];
f.push(g);
a[y-o]|=c.rowBits[m];
++u;
d+=t.owner[g]>=0;
if(w)for(let k=0;k<4;++k){
const v=c.next(g,k);
if(v<0||(t.owner[v]!==t.mine&&this.membership[v]!==e.id)){w=false;
break;}}
r=min(r,m);
l=max(l,m);
p=min(p,y);
b=max(b,y);}
Object.assign(e,{version:h,area:u,stolen:d,left:r,right:l,top:p,bottom:b,enclosed:w,});}

rank(t,e){
const s=[];
for(const n of this.regions){
if(performance.now()>=this.deadline)break;
this.refresh(t,n);
if(n.area<RECOVERY_MIN_AREA)continue;
let o=0,i=-1;
const c=Math.ceil(n.live.length/36);
for(let h=0;h<n.live.length;h+=c){
const a=n.live[h];
const f=t.home[a],u=t.fromMe[a]+f;
if(u>e||t.root.inkLength+f>t.maxTrail+1)continue;
const d=max(1,stepTurn(u,t.me.wing));
if(t.slashes[t.map.y[a]]<=d)continue;
const r=1/(1+0.08*max(0,d+1-t.threat.eta[a]));
const l=((min(n.area,72)+0.6*min(n.stolen,72))*r)/(d+3+0.12*f);
if(l>o){o=l;i=a;}}
if(i>=0)s.push({region:n,point:i,priority:o});}
return s.sort((n,o)=>o.priority-n.priority).slice(0,3);}

ideas(t,e,s){
const n=t.map,o=[];
for(const{region:i,point:c,priority:h}of e){
const a=n.x[c],f=n.y[c],u=new Set();
const d=max(i.left,a-7),r=min(i.right,a+7);
const l=max(i.top,f-7),p=min(i.bottom,f+7);
const b=[[d,l],[r,l],[r,p],[d,p],].map(([g,m])=>{
let y=-1,k=INF;
for(let v=max(l,m-2);v<=min(p,m+2);++v){for(let I=max(d,g-2);I<=min(r,g+2);++I){const x=v*n.w+I;if(this.membership[x]!==i.id||t.fromMe[x]+t.home[x]>s)
continue;const A=3*(abs(g-I)+abs(m-v))+0.04*t.fromMe[x];if(A<k){y=x;k=A;}}}
return y;});
const w=(g,m=g)=>{
if(g<0||m<0)return;
const y=abs(n.x[g]-n.x[m])+abs(n.y[g]-n.y[m]);
const k=t.fromMe[g]+y+t.home[m];
if(k>s)return;
const v=g*n.n+m;
if(u.has(v))return;
u.add(v);
const I=stepTurn(k,t.me.wing);
const x=min(t.threat.eta[g],t.threat.eta[m])-I;
const A=min(6,max(t.home[g],t.home[m]));
const M=y?(y+1)*(A+0.35):3+0.62*A*A;
const S=i.enclosed?i.area:min(i.area,M);
const q=(S+(0.28*i.stolen*S)/i.area)/((I+3)*(1+0.1*max(0,1-x)));
o.push({region:i,first:g,second:m,score:q+0.1*h});};
w(c);
for(let g=0;g<4;++g){
const m=n.next(t.pos,g);
if(this.membership[m]===i.id&&g!==OPP[t.root.facing])w(m);}
for(let g=0;g<4;++g){
w(b[g]);
w(b[g],b[(g+1)%4]);
w(b[g],b[(g+3)%4]);}}
return o.sort((i,c)=>c.score-i.score).slice(0,RECOVERY_TOP_K);}

search(t,e,s,n,o){
if(!e||e.captured||e.p===s)return e;
const{heap:i,visited:c}=this,h=t.map;
const a=s<0?(u)=>t.home[u]:(u)=>abs(h.x[u]-h.x[s])+abs(h.y[u]-h.y[s]);
i.data.length=0;
i.serial=0;
c.clear();
i.push(a(e.p),e);
let f=58;
while(i.length&&f--&&this.expanded<480){
if((this.expanded&7)===0&&performance.now()>=this.deadline)
break;
++this.expanded;
const u=i.pop();
if(u.captured||u.p===s)return u;
if(u.path.length+a(u.p)>n)continue;
for(let d=0;d<4;++d){
const r=h.next(u.p,d);
if(r<0||h.x[r]<o.x0||h.x[r]>o.x1||h.y[r]<o.y0||h.y[r]>o.y1)
continue;
const l=t.move(u,d);
if(!l)continue;
if(s>=0&&l.captured)continue;
l.wing=u.wing;
const p=t.home[r],b=l.path.length;
const w=stepTurn(b+p,t.me.wing);
if(b+p>n||l.inkLength+p>t.maxTrail+1||(l.trail&&l.enemyEta+5<w))
continue;
const g=l.captured?0:a(r);
if(b+g>n)continue;
const m=`${r}/${d}/${l.trail.toString(16)}`;
const y=b+1.6*l.danger+(l.trail?0.03*l.inkLength:0);
if(y>=(c.get(m)??INF))continue;
c.set(m,y);
i.push(y+1.1*g,l);}}
return null;}

capture(t,e){
if(this.captures.has(e))return this.captures.get(e);
const s=t.map,n=s.h;
const{ink:o,free:i,outside:c,unknown:h,seed:a,seen:f,active:u,queue:d,}=this.flood;
let r=s.full,l=s.full,p=e;
for(let x=0;x<n;++x){
if((x&15)===0&&performance.now()>=this.deadline)return null;
o[x]=p&s.full;
p>>=s.rowWidth;
const A=t.ownRows[x]|o[x];
i[x]=s.full^A;
r&=i[x];
const M=A?(A&-A)-1n:s.full;
const S=A?s.full^((1n<<BigInt(A.toString(2).length))-1n):s.full;
c[x]=r|M|S;}
let b=0;
for(let x=n-1;x>=0;--x){
l&=i[x];
c[x]|=l;
h[x]=i[x]&~c[x];
b+=bitCount(h[x]);
if(b>1440)return null;}
let w=0,g=0;
for(let x=0;x<n;++x){
const A=c[x];
a[x]=h[x]&((A<<1n)|(A>>1n)|(c[x-1]??0n)|(c[x+1]??0n));
f[x]=0n;
u[x]=Number(Boolean(a[x]));
if(a[x])d[g++]=x;}
const m=d.length;
let y=0;
while(w!==g){
if(y++>=512||((y&15)===1&&performance.now()>=this.deadline))
return null;
const x=d[w];
w=(w+1)%m;
u[x]=0;
let A=a[x]|f[x];
for(;;){
const M=(A|(A<<1n)|(A>>1n))&h[x];
if(M===A)break;
A=M;}
f[x]=A;
for(let M=x-1;M<=x+1;M+=2){
if(M<0||M>=n)continue;
const S=A&h[M]&~a[M];
if(!S)continue;
a[M]|=S;
if(!u[M]){u[M]=1;d[g]=M;g=(g+1)%m;}}}
const k=[];
let v=0;
for(let x=0;x<n;++x){
const A=s.playable[x]&~t.ownRows[x]&(o[x]|(h[x]&~f[x]));
if(!A)continue;
const M=bitCount(A);
k.push([x,A,M]);
v+=M;}
if(this.captures.size>=20)this.captures.delete(this.captures.keys().next().value);
const I={area:v,rows:k};
this.captures.set(e,I);
return I;}

value(t,e,s,n){
if(!s?.captured||s.trail||performance.now()>=this.deadline)return 0;
const o=this.capture(t,s.captured);
if(!o?.area)return 0;
const i=finish(s),{y0:c}=n.bounds;
let h=o.area,a=0,f=0,u=0;
for(let l=0;l<t.map.h;++l)if(t.slashes[l]<i&&t.ownRows[l])return 0;
for(const[l,p,b]of o.rows){
if(t.slashes[l]<i)return 0;
if(t.slashes[l]<=min(i+1,t.left)){
h-=b;
continue;}
a+=bitCount(p&t.enemyRows[l]);
const w=p&(n.rows[l-c]??0n);
f+=bitCount(w);
for(const g of bits(w))u+=t.threat.eta[l*t.w+g]<=i+2;}
if(f<RECOVERY_MIN_AREA)return 0;
const[d,r]=e.value(s,[h-0.22*u,a]);
return r>=0.56?d+(0.1*f*r)/t.evaluationHorizon:0;}

select(t,e){
const s=this.route;
this.route=null;
const n=t.s.turn,o=min(RECOVERY_MAX_STEPS,t.left+min(t.left,t.me.wing));
if(o<2||(this.pending.size<RECOVERY_MIN_AREA&&!this.regions.length))
return null;
this.deadline=min(t.stats.deadline,performance.now()+min(4,t.options.maxMs*0.17),);
this.expanded=0;
if(performance.now()>=this.deadline)return null;
this.regions=this.regions.filter((l)=>n-l.age<=RECOVERY_MAX_AGE&&(l.area===void 0||l.area>=RECOVERY_MIN_AREA),);
this.groupLosses(t);
const i=s?.turn===n-1&&s.end===t.pos&&s.facing===t.root.facing&&this.regions.includes(s.region);
if(!i&&(n<this.retryAt||!this.regions.length))return null;
const c=new Planner(t),h=t.me.wing?2:1;
const a=e?.captured?c.value(e)[0]:e?t.evaluate(e):0;
if(i&&s.path.length<=o){
this.refresh(t,s.region);
let l=t.root;
for(const p of s.path){
l=c.step(l,Number(p));
if(!l||l.captured)break;}
if(l?.path&&this.value(t,c,l,s.region)>max(0.12,a*1.02+0.02)&&t.legal(l.path.slice(0,h),true)&&performance.now()<this.deadline){
return{node:l,region:s.region};}}
if(n<this.retryAt||performance.now()>=this.deadline)return null;
this.retryAt=n+3;
const f=this.rank(t,o);
if(!f.length)return null;
let u=null,d=max(0.12,a*1.08+0.08);
const r=new Set();
for(const{region:l,first:p,second:b}of this.ideas(t,f,o)){
if(performance.now()>=this.deadline||this.expanded>=480)break;
const{x:w,y:g}=t.map;
const m={x0:min(w[t.pos],w[p],w[b])-5,x1:max(w[t.pos],w[p],w[b])+5,y0:min(g[t.pos],g[p],g[b])-5,y1:max(g[t.pos],g[p],g[b])+5,};
let y=this.search(t,t.root,p,o,m);
y=this.search(t,y,b,o,m);
y=this.search(t,y,-1,o,m);
const k=y?.path+"/"+l.id;
if(!y?.path||y.path===e?.path||r.has(k))continue;
r.add(k);
const v=this.value(t,c,y,l);
if(v>d&&t.legal(y.path.slice(0,h),true)){
d=v;
u={node:y,region:l};}}
return performance.now()<this.deadline?u:null;}}

class Bot{

constructor(options={}){
this.options={mode:DEFAULT_MODE,maxNodes:10000,tick:200,...options,};
this.plan="";
this.planScanned=-INF;
this.lastTurn=-1;
this.expected=-1;
this.visits=[];
this.objective="stay";
this.kind="stay";
this.map=null;}

visitCount(t){
let e=0;
for(const s of this.visits)e+=s===t;
return e;}

save(node,score,strict=true){
this.checkpoint={node,score,strict};}

base(c,planner){
const speed=c.me.wing?2:1;
const seen=new Set();
const fallback=this.checkpoint?.node;
let best=null,previous=null;
const offer=(node,bias=0)=>{
if(!node?.path||seen.has(node.path))return;
seen.add(node.path);
if(!c.legal(node.path.slice(0,speed),true))return;
let score=planner.score(node)+bias;
if(c.root.trail&&previous?.captured&&!previous.trail&&node!==previous){
const delay=finish(node)-finish(previous);
const itemGain=node.loot-previous.loot;
if(delay>0&&itemGain<8){score-=((0.55+0.65*(c.own.length<30))*delay)/c.evaluationHorizon;}}
if(!node.captured&&!node.loot&&!node.combat)score-=0.075*this.visitCount(node.p);
if(score>(best?.score??-INF)){
best={node,score};
this.save(node,score);}};
previous=this.plan&&c.walk(c.root,this.plan);
if(previous&&!previous.trail)offer(previous,c.root.trail?0.11:0.045);
const exposed=Boolean(c.root.trail||c.homeDirect);
const forced=c.root.trail&&(c.trailSlash<=1||c.root.inkLength>=c.maxTrail);
const closed=exposed?c.returnPath(c.root,120):null;
if(exposed){
offer(closed);
if(forced&&closed&&best?.node===closed&&finish(closed)===1){
this.kind="emergency";
return closed;}}
const validPlan=previous===best?.node&&previous?.captured&&previous.path.length>=3;
const reuse=validPlan&&previous.metrics?.[1]>=0.76&&c.s.turn-this.planScanned<(c.root.trail?4:3)&&(!c.root.trail||c.trailSlash>finish(previous));
for(const node of c.pursue(reuse?1:3))offer(node);
if(reuse)return best.node;
this.planScanned=c.s.turn;
if(exposed){
if(!forced){
for(const node of planner.returns(closed))offer(node);
if(!c.root.trail||!best||best.score<0.85||c.root.inkLength<c.targetSteps*0.62){for(const node of c.beam([c.root],max(6,c.targetSteps+6-c.root.inkLength),4,))offer(node);}
if(!best)for(const node of c.escape())offer(node);}}else{
const frontier=c.frontier();
for(const[,node]of frontier.slice(0,6))offer(node,-0.12);
if(c.friction>0.25)for(const node of c.escape())offer(node);
for(const node of planner.propose())offer(node);
if(c.options.strategy)for(const node of planner.inward())offer(node);}
const item=c.items.get(c.pos);
if(item?.delay===1&&!exposed&&c.threat.eta[c.pos]>1&&c.itemValue(item,1,c.me.wing)/c.evaluationHorizon>(best?.score??0)+0.22){
this.holdForItem=true;
return null;}
if(best&&(best.score>0||exposed))return best.node;
return fallback;}

fallback(c,speed){
const exposed=c.root.trail||c.homeDirect;
for(const strict of[true,false]){
const candidates=[];
for(let dir=0;dir<4;++dir){
const first=c.move(c.root,dir,strict);
if(!first)continue;
if(c.legal(first.path,strict))candidates.push(first);
if(speed===2)for(let next=0;next<4;++next){const second=c.move(first,next,strict);if(second&&c.legal(second.path,strict))candidates.push(second);}}
if(!candidates.length)continue;
if(!strict&&!exposed&&c.threat.eta[c.pos]>1)return null;
const node=bestOf(candidates,(step)=>3*Boolean(step.captured)-0.65*min(24,c.home[step.p])-3.2*step.danger+0.25*min(10,c.threat.eta[step.p])+0.4*c.control(step.p)+0.28*step.combat-(exposed?0:0.9*min(35,c.map.board.toCoast[step.p]))-0.27*this.visitCount(step.p)+0.1*step.path.length,);
this.save(node,-INF,strict);
return node;}
return null;}

choose(c){
return this.base(c,new Planner(c));}

observeRecovery(t,e,s){
if(this.options.recovery===false)return;
if(!this.recovery||s||this.recovery.mine!==e.index||this.recovery.w!==t.width||this.recovery.h!==t.height){
this.recovery=new TerritoryRecovery(t.width,t.height,e.index);}
this.recovery.observe(t);}

decide(state,playerId,started=performance.now()){
const me=state.players.find((player)=>player.playerId===playerId);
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
this.map=new Terrain(state.width,state.height,blocked);}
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
recovered=this.recovery.select(c,node);}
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
pos=c.map.next(pos,Number(dir));
result.push(DIR[dir]);}
this.expected=pos;
if(recovered&&rest)this.recovery.route={path:rest,turn,end:pos,facing:Number(action.at(-1)),region:recovered.region,};
return result;}}

async function live(){
const{API_URL:T,GAME_ID:t,PLAYER_ID:e,PLAYER_TOKEN:s}=process.env;
if(!T||!t||!e||!s)
throw Error("Missing API_URL, GAME_ID, PLAYER_ID or PLAYER_TOKEN");
const n=`${T.replace(/\/+$/,"")}/game/${encodeURIComponent(t)}`;
const o=encodeURIComponent(e);
const i=new Bot();
let c=-1;

async function h(a,f){
const u={signal:AbortSignal.timeout(3e3)};
if(f){
u.method="POST";
u.body=JSON.stringify(f);
u.headers={"content-type":"application/json","x-player-token":s};}
const d=await fetch(n+a,u);
if(!d.ok){
await d.body?.cancel();
throw Error(`HTTP ${d.status} ${a}`);}
return d.json();}
console.log(`Territory planner ready (${i.options.mode})`);
while(true){
let a=70;
try{
const f=await h("/status");
if(f.status==="finished")return;
const u=f.tickInterval??500;
a=min(100,max(18,u/10));
i.options.tick=u;
if(f.status==="playing"&&f.currentTurn!==c){
const d=await h("/state");
const r=d.currentTurn??d.turn;
if(r!==c){c=r;const l=i.decide(d,e);if(l.length)await h(`/player/${o}/move`,l.length===1?{direction:l[0]}:{directions:l},);}}}catch(f){
console.error(f.message);
a=max(a,120);}
await new Promise((f)=>setTimeout(f,a));}}

function worker(){
const T=require("node:readline").createInterface({input:process.stdin});
const t=new Map();
T.on("line",(e)=>{
try{
const s=JSON.parse(e),n=s.me;
if(!t.has(n)||s.reset)t.set(n,new Bot(s.profile));
const o=t.get(n),i=process.cpuUsage(),c=performance.now();
const h=s.state.players.find((b)=>b.playerId===n);
const a=o.plan,f=o.objective,u=o.expected;
const d=o.decide(s.state,n,c);
const r=performance.now()-c,l=process.cpuUsage(i);
const p={directions:d,ms:r,cpuMs:(l.user+l.system)/1e3,peakRssBytes:process.resourceUsage().maxRSS*1024,nodes:o.stats.searchNodes??0,depth:o.stats.depth,budgetStops:Number(o.stats.stop),};
if(s.telemetry){
const b=f==="expand"&&u===h.y*s.state.width+h.x&&!h.stun&&!h.freeze;
const w=d.map((m)=>DIR.indexOf(m)).join("")+o.plan;
const g=b&&w===a;
p.plan={expansion:b,started:o.objective==="expand"&&Boolean(d.length)&&!g,switchedToItem:o.objective==="item"&&b&&!g,};}
if(s.trace)p.decision={tactic:o.kind,objective:o.objective,remaining:[...(o.kind==="recovery"?(o.recovery.route?.path??""):o.plan),].map((b)=>DIR[Number(b)]),};
process.stdout.write(JSON.stringify(p)+"\n");}catch(s){
process.stdout.write(JSON.stringify({error:s.stack??String(s)})+"\n",);}});}
module.exports={Bot,Context,Terrain,Planner,TerritoryRecovery,DIR};
if(require.main===module){
if(process.argv.includes("--worker"))worker();else live().catch((T)=>{
console.error(T.message);
process.exitCode=1;});}
