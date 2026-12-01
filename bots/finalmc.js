// Bot3 hybrid; source and results: tools/optimization-results/bot3-hybrid.
const learnedPolicy=(()=>{const MODEL={"version":1,"weights":[0,0.58471131,0.71523466,0.9851307,-0.18426753,0.10781989,-0.59354607,-0.07777738,0.27567244,-0.23919526,0.05571512,0.20737985,0.33653205,-0.29956313,-0.13708595,0.12875165,-0.00000371,0.18529898,0.22761162,-0.02347063,0.44312368,0.11839049,0.02244435,0.06216996,0.06909429,0.15320202,-0.08753274,-1.19735579,-0.17332995,-0.77538609,0.19761463,-0.51037261,0.78430506,0.0096043,0.08355589,0.4647767,0.14657689,-0.07744438,0.38165967,0.18448639,0.05025026,0,0.17236244,-0.25213433,0.74717586,-0.0621373,0.07401745,0.33476575,-0.00817054,0.04164792,0.63701914,-0.00027837,0.24711231,0.26605657,0.10984194,0.02038265,0.94782243,-0.11554563,-0.20041482,0,0.51378418,-0.01386132],"mean":[1,0.80823984,0.53978505,0.27133025,0.22466296,0.05128689,0.09238632,-0.04313189,-0.01117187,0.22143396,0.97291883,0.3746716,0.67523334,0.00358254,0.00188555,0.49763992,0.07351906,0.00312687,0.12268753,0.41541749,0.27717545,0.00254549,0.00037711,0.00028283,-0.0156029,0.16847365,0.71499953,0.36853022,0.01812404,0.14707269,0.04468747,0.18025832,0.1275272,0.0393608,0.01150184,0.00028283,0.01366158,0.02955595,0.10167846,0.02903743,0.00763647,0,-0.07072216,0.02451211,0.11898937,0.049967,0.00933346,0.00047139,-0.06119779,0.043509,0.13102032,0.0420477,0.01121901,0.00047139,0.02968873,0.02823607,0.07680442,0.01654568,0.00386537,0,-0.07958659,0.01211464],"scale":[0.05,0.39368541,0.33791974,0.44464609,0.41736017,0.22058228,0.09608758,0.43504417,0.41620631,0.32118551,0.07971881,0.16602307,0.52765048,0.05974701,0.05,0.83514617,0.09474495,0.05,0.26695404,0.33182875,0.44760387,0.05900663,0.05,0.05,0.55643749,0.37428636,0.45141467,0.48240615,0.05,0.35417836,0.2066168,0.38440247,0.12692655,0.53884786,0.10662807,0.05,0.28580688,0.47368622,0.1123469,0.50228632,0.08705258,0.05,0.20507443,0.44294825,0.11740808,0.54417538,0.09615792,0.05,0.29888257,0.48076714,0.12240589,0.53949744,0.10532398,0.05,0.28344478,0.47346814,0.08949944,0.45035903,0.06205184,0.05,0.20524839,0.39610069],"samples":2034};
const DIR=['up','right','down','left'];const DX=[0,1,0,-1];const DY=[-1,0,1,0];const TYPES=['bomb','megabomb','wing','hourglass','saber'];function v0(v1,me){const v2=v1.width;const v3=v1.height;
const key=(x,y)=>y*v2+x;const v4=new Set();for(const o of v1.obstacles??[]){for(let y=o.y;y<o.y+(o.h??1);y++){for(let x=o.x;x<o.x+(o.w??1);x++)v4.add(key(x,y))}}const home=[];for(let y=0;y<v3;y++){
for(let x=0;x<v2;x++)if(v1.owner[y][x]===String(me.index))home.push([x,y])}const rivals=v1.players.filter((p)=>p.index!==me.index);const v6=new Set(rivals.map((p)=>key(p.x,p.y)));const v7=new Set(me.trail.map(([x,y])=>key(x,y)));
const hostile=new Set(rivals.flatMap((p)=>p.trail.map(([x,y])=>key(x,y))));const slash=new Set();for(const attack of v1.pendingSlashes??[]){if(attack.by===me.playerId||attack.turn>v1.turn+1)continue;
for(let y=attack.rows[0];y<=attack.rows[1];y++)slash.add(y)}return{state:v1,me,width:v2,height:v3,key,blocked:v4,home,rivals,occupied:v6,trail:v7,hostile,slash}}function actions(ctx){
const{me,width:v2,height:v3,key,blocked:v4,occupied:v6,trail:v7}=ctx;const result=[{dirs:[],cells:[[me.x,me.y]]}];const heading=DIR.indexOf(me.lastDir);function f0(dirs,cells,x,y,last,ownTrail){
for(let dir=0;dir<4;dir++){if(last>=0&&dir===(last+2)%4)continue;const nx=x+DX[dir];const ny=y+DY[dir];const v8=key(nx,ny);if(nx<0||ny<0||nx>=v2||ny>=v3||v4.has(v8)||v6.has(v8)||ownTrail.has(v8))continue;
if(ctx.state.owner[ny][nx]!==String(me.index)&&ownTrail.size+1>(ctx.state.rules?.maxTrail??120))continue;const nextDirs=[...dirs,dir];const nextCells=[...cells,[nx,ny]];result.push({dirs:nextDirs,cells:nextCells});
if(!me.wing||nextDirs.length>=2)continue;const nextTrail=new Set(ownTrail);if(ctx.state.owner[ny][nx]===String(me.index))nextTrail.clear();else nextTrail.add(v8);f0(nextDirs,nextCells,nx,ny,dir,nextTrail)
}}f0([],[],me.x,me.y,heading,v7);return result}function nearest(points,x,y,otherwise){let v9=otherwise;for(const[px,py]of points)v9=Math.min(v9,Math.abs(px-x)+Math.abs(py-y));return v9
}function features(ctx,action){const{state:v1,me,width:v2,height:v3,key}=ctx;const[x,y]=action.cells.at(-1);const span=Math.max(v2,v3);const own=(px,py)=>v1.owner[py]?.[px]===String(me.index);
const moving=Number(action.dirs.length>0);const outside=Number(!own(me.x,me.y)||me.trail.length>0);const endHome=Number(own(x,y));const va=nearest(ctx.home,x,y,span*2);const previousHome=nearest(ctx.home,me.x,me.y,span*2);
let adjacentHome=0;let exits=0;for(let d=0;d<4;d++){const nx=x+DX[d];const ny=y+DY[d];if(nx<0||ny<0||nx>=v2||ny>=v3||ctx.blocked.has(key(nx,ny)))continue;exits++;adjacentHome+=Number(own(nx,ny))
}let rivalDistance=span*2;let activeDistance=span*2;let vb=0;for(const rival of ctx.rivals){const dist=Math.abs(x-rival.x)+Math.abs(y-rival.y);rivalDistance=Math.min(rivalDistance,dist);
if(!rival.stun&&!rival.freeze){activeDistance=Math.min(activeDistance,dist);vb=Math.max(vb,Number(dist<=(rival.wing?2:1)))}}const trailNear=nearest(me.trail,x,y,span*2);const trailLength=Math.min(1,me.trail.length/(v1.rules?.maxTrail??120));
const turnFraction=v1.turn/(v1.config?.maxTurns??600);const straight=Number(action.dirs[0]===DIR.indexOf(me.lastDir));const cuts=action.cells.reduce((n,[px,py])=>n+Number(ctx.hostile.has(key(px,py))),0);
const laser=Number(ctx.slash.has(y));const centerProgress=(Math.abs(me.x-v2/2)+Math.abs(me.y-v3/2)-Math.abs(x-v2/2)-Math.abs(y-v3/2))/2;const f=[1,moving,action.dirs.length/2,Number(action.dirs.length===2),
endHome,outside*endHome,outside*va/span,(previousHome-va)/2,outside*(previousHome-va)/2,adjacentHome/4,exits/4,rivalDistance/span,activeDistance/span,vb,outside*vb,trailNear/span,outside*trailLength,
outside*trailLength*endHome,turnFraction*endHome,turnFraction*moving,straight,cuts,laser,outside*laser,centerProgress,Number(v1.owner[y][x]!=='.'&&!endHome),outside*(1-endHome),Number(me.wing>0)*moving,
Math.min(1,ctx.home.length/(v2*v3))*endHome,Number(!moving&&outside),Number(!moving&&!outside),Number(action.dirs.length===2&&action.dirs[0]!==action.dirs[1])];for(const type of TYPES){
let v9=span*2;let vc=0;let hit=0;let pending=0;let lead=0;for(const vd of[...(v1.items??[]),...(v1.upcomingItems??[])]){if(vd.type!==type)continue;const size=type==='megabomb'||type==='saber'?2:1;
const dist=(px,py)=>Math.max(vd.x-px,0,px-vd.x-size+1)+Math.max(vd.y-py,0,py-vd.y-size+1);const d=dist(x,y);if(d<v9){v9=d;vc=(dist(me.x,me.y)-d)/2;pending=Math.max(0,(vd.turn??v1.turn)-v1.turn);
lead=Math.min(span,...ctx.rivals.map((r)=>dist(r.x,r.y)))-d}if((vd.turn??v1.turn)<=v1.turn){hit=Math.max(hit,Number(action.cells.some(([px,py])=>dist(px,py)===0)))}}f.push(1/(1+v9),vc,hit,Number(v9===0&&pending===1),
Math.max(-1,Math.min(1,lead/span)),outside*vc)}return f}function ve(f,model=MODEL){let result=0;for(let i=0;i<model.weights.length;i++){result+=model.weights[i]*((f[i]-model.mean[i])/model.scale[i])
}return result}function decide(v1,vf={}){const me=v1.players.find((p)=>p.playerId===(vf.playerId??process.env.PLAYER_ID));if(!me||me.freeze||me.stun||v1.turn>=(v1.config?.maxTurns??Infinity))return null;
const ctx=v0(v1,me);let winner=null;let vg=-Infinity;for(const action of actions(ctx)){const value=ve(features(ctx,action));if(value>vg){vg=value;winner=action}}if(!winner?.dirs.length)return null;
return winner.dirs.length===1?DIR[winner.dirs[0]]:winner.dirs.map((d)=>DIR[d])}return{context:v0,actions,features,score:ve}})();const API=process.env.API_URL;const GAME=process.env.GAME_ID;
const ME=process.env.PLAYER_ID;const TOKEN=process.env.PLAYER_TOKEN;const vh=['up','right','down','left'];const ITEM_POWER={megabomb:5,saber:4,bomb:3,hourglass:2,wing:1};const vi=30000;
const MAX_PLAYERS=10;const FREEZE_SHIFT=MAX_PLAYERS;const MAX_SEARCH_CELLS=262144;const CFG={mapSelection:{maxSide:30,obstacleRatio:0.05},nearbyItems:{steps:5,tieSteps:1,safetyMargin:3,openRisk:0.25,openReward:0.45,denseReward:0.35},
itemHunt:{steps:8,trials:3,returnMargin:6,timeShare:0.02,weight:0.95},deepCapture:{minDepth:3,maxDepth:12,margin:7,landWeight:0.24,beamWeight:2.0,itemWeight:0.55},timing:{defaultTick:500,decideShare:0.40,reserveShare:0.28,fastTick:80,
fastReserveShare:0.42,maxReserve:8,maxTick:60000,turnWindow:0.78,sendReserveShare:0.14,pollShare:0.20,minPoll:9,maxPoll:250,idlePoll:450,statusTimeout:450,maxBackoff:1000},search:{depths:[7,14,22,28,35,42],widths:[0.76,1,1.30,1.58,1.58,1.58],baseWidth:66,
normalHorizon:28,extendedBoard:2250,largeBoard:8000,largeHorizon:18,largeBeamWidth:30,minFloods:8,maxFloods:85,floodWork:82000,returnShare:0.26,directionShare:0.14},duel:{enabled:true,minTick:160,baseWidth:95,maxFloods:115,floodWork:105000,
wingValue:1.35,hourglassValue:1.60,bombValue:1.15},maze:{enabled:true,minTick:160,minObstacles:120,depths:[7,14,22,31,42,54],baseWidth:110,maxFloods:140,floodWork:260000,wingValue:1.75,hourglassValue:2.60,
bombValue:1.15,openFreeze:0.78,hazardRank:14},score:{endgame:13,tempo:{open:0.78,normal:0.70,end:0.30},enemyTile:{generous:2.3,normal:1.7},cutPremium:{open:9,normal:5.5},safety:{late:0.07,tight:0.48,near:0.80,safe:1,tightMargin:2,nearMargin:5},
headRisk:0.30,forecast:0.4,frontier:0.44,hunt:0.85,items:{openFreeze:0.72,homeFreeze:0.20,blast:0.78,shelter:0.20}},};const OUT_OF_TIME=Symbol('Hết ngân sách tìm đường');const vm={geometry:null,previousPlan:null,openPlan:null,lastDecisionError:'',warning:''};
function f1(vn){if(vn!==Infinity&&performance.now()>=vn)throw OUT_OF_TIME}
function f2(vn,v5){if((v5&63)===0)f1(vn)}
function f3(vo,offset,v8,x,y,v2,v3){vo[offset]=y>0?v8-v2:-1;vo[offset+1]=x+1<v2?v8+1:-1;vo[offset+2]=y+1<v3?v8+v2:-1;vo[offset+3]=x>0?v8-1:-1}
function f4(v2,v3,vn=Infinity,nearbyOnly=false){let grid=vm.geometry;if(grid?.width!==v2||grid.height!==v3){grid=vm.geometry={width:v2,height:v3,size:v2*v3,nearby:new Float64Array(4),memory:Object.create(null)}
}if(nearbyOnly||grid.next)return grid;const{size}=grid;const edges=[];const next=new Int32Array(size*4);const bitsA=new Int32Array(size);const bitsB=new Int32Array(size);for(let y=0;y<v3;y++){
f1(vn);for(let x=0;x<v2;x++){const v8=y*v2+x;const hash=Math.imul(v8+1,0x9e3779b1)>>>0;bitsA[v8]=1<<(hash>>>27);bitsB[v8]=1<<((hash>>>13)&31);f3(next,v8*4,v8,x,y,v2,v3);if(x===0||x+1===v2||y===0||y+1===v3)edges.push(v8)
}}return Object.assign(grid,{next,edges,bitsA,bitsB})}
function f5(vp,name,Type,length=vp.size){return vp.memory[name]??=new Type(length)}
function moveTime(vj,wing){return vj<=2*wing?vj:2*(vj-wing)-1}
function f6(vp,sources,name,withinHome=false){const v9=f5(vp,name,Int16Array).fill(vi);const vq=f5(vp,'distanceQueue',Int32Array);let end=0;for(const v8 of sources){v9[v8]=0;vq[end++]=v8
}for(let head=0;head<end;head++){f2(vp.stopAt,head);const v8=vq[head];if(v9[v8]>=vi-1)continue;for(let dir=0;dir<4;dir++){const vr=vp.next[v8*4+dir];if(vr<0||vp.blocked[vr]||v9[vr]!==vi)continue;
if(withinHome&&!vp.home[vr])continue;v9[vr]=v9[v8]+1;vq[end++]=vr}}return v9}
function enemyReach(vp,vs,radius,toEnemyHome){const v8=vs.y*vp.width+vs.x;const delay=Math.max(vs.stun,vs.freeze);const wing=Math.max(0,vs.wing-delay);const lastDir=vh.indexOf(vs.lastDir);
const headingX=lastDir===1?1:-Number(lastDir===3);const headingY=lastDir===2?1:-Number(lastDir===0);const{size,width:v2,next,blocked:v4,danger,likelyDanger:vt,firstCollision:vu,secondCollision:vv}=vp;
const mask=1<<vs.index;const vw=f5(vp,'arrival'+vs.index,Int16Array).fill(vi);const likely=f5(vp,'likely'+vs.index,Int16Array).fill(vi);vp.enemyArrival[vs.index]=vw;vp.enemyLikely[vs.index]=likely;
vu[v8]|=mask;vv[v8]|=mask;danger[v8]=vt[v8]=vw[v8]=likely[v8]=0;const va=toEnemyHome?.[v8]??vi;const vj=f5(vp,'reachSteps',Uint16Array,size*4).fill(0);const vq=f5(vp,'reachQueue',Int32Array,size*4);
let end=0;for(let dir=0;dir<4;dir++){if(lastDir>=0&&dir===(lastDir+2)%4)continue;const vo=next[v8*4+dir];if(vo<0||v4[vo])continue;const key=vo*4+dir;vj[key]=1;vq[end++]=key;if(delay>0)continue;
vu[vo]|=mask;vv[vo]|=mask;if(!wing)continue;for(let vx=0;vx<4;vx++){if(vx===(dir+2)%4)continue;const vy=next[vo*4+vx];if(vy>=0&&!v4[vy])vv[vy]|=mask}}for(let head=0;head<end;head++){
f2(vp.stopAt,head);const key=vq[head];const site=key>>2;const length=vj[key];const vz=delay*2+moveTime(length,wing);if(vz<vw[site]){vw[site]=vz;if(vz<danger[site])danger[site]=vz;let bias=0;
if(vz>2){const dx=site%v2-vs.x;const dy=Math.floor(site/v2)-vs.y;const forward=dx*headingX+dy*headingY;if(forward<0)bias=3;else if(forward===0&&lastDir>=0)bias=1;if(va<=7&&toEnemyHome[site]>=va)bias+=2
}likely[site]=vz+bias;if(likely[site]<vt[site])vt[site]=likely[site]}if(length>=radius)continue;const reverse=((key&3)+2)%4;for(let dir=0;dir<4;dir++){if(dir===reverse)continue;const vo=next[site*4+dir];
if(vo<0||v4[vo])continue;const nextKey=vo*4+dir;if(vj[nextKey])continue;vj[nextKey]=length+1;vq[end++]=nextKey}}}
function f7(vj){return 12/(1+vj*0.45)}
function f8(vj,type){return vj*8+(ITEM_POWER[type]??0)}
function f9(vd,turns){return Math.max(0,(ITEM_POWER[vd.type]??0)-2)*CFG.deepCapture.itemWeight*vd.value/(1+0.10*turns)}
function fa(v10,closeTime,weight){const capture=CFG.deepCapture;if(v10.collision||v10.headRisk||Math.min(v10.deadline,v10.slash??vi)<=closeTime+capture.margin)return 0;const depth=Math.max(0,Math.min(capture.maxDepth,v10.reach)-capture.minDepth+1);
return depth*weight+v10.loot}
function fb(v10){return!v10.collision&&!v10.headRisk&&Math.min(v10.deadline,v10.slash??vi)>v10.time+CFG.nearbyItems.safetyMargin}
function fc(v10,vg){return!vg||v10.wonCells>vg.wonCells||(v10.wonCells===vg.wonCells&&v10.time<vg.time)}
function fd(v10,vg,v12){if(!vg)return true;const power=Math.max(v10.power,v12)-Math.max(vg.power,v12);return(v10.wonCells-vg.wonCells||power||vg.time-v10.time)>0}
function fe(vd,v13,v14,goal){if(!vd||vd.wonCells!==v13.wonCells)return null;if(goal)return vd;if(!v14?.wonCells||vd===v14||vd.wonCells<v14.wonCells)return null;if(!v14.power)return vd.time<=v14.time?vd:null;
const pickupLimit=(v14.pickup>>3)+CFG.nearbyItems.tieSteps;return(vd.pickup>>3)<=pickupLimit&&vd.time<=v14.time+4?vd:null}
function ff(v10,used,me,v12){if(v12===undefined)return;const expected=(v10.pickup>>3)<=used?v10.pickup&7:0;return{acquiredPower:v12,expected,items:me.stats?.items}}
function fg(goal,me){return goal?Math.max(goal.acquiredPower,me.stats?.items>goal.items?goal.expected:0):0}
function fh(vf,v10,ve){if(!v10?.pickup||!fb(v10))return;if(!(vf[v10.pickup]?.score>=ve))vf[v10.pickup]={route:v10,score:ve}}
function fi(vg,vf){if(!vg?.pickup||!vf[vg.pickup])return vg;const nearest=vf.findIndex(Boolean)>>3;const limit=nearest+CFG.nearbyItems.tieSteps;if((vg.pickup>>3)>limit)return vg;for(let power=ITEM_POWER.megabomb;power>(vg.pickup&7);power--){
let winner;for(let vj=nearest;vj<=limit;vj++){const candidate=vf[vj*8+power];if(candidate&&(!winner||candidate.score>winner.score))winner=candidate}if(winner)return winner.route}return vg
}
function fj(vp,items,values,v15,land,v16){const vq=f5(vp,'itemQueue',Int32Array);const v9=f5(vp,'itemDistance',Int8Array);const visited=f5(vp,'itemVisited',Uint32Array).fill(0);const v17=f5(vp,'attraction',Float32Array).fill(0);
const nearestItem=f5(vp,'nearestItem',Int32Array).fill(-1);vp.attraction=v17;vp.nearestItem=nearestItem;const wideMask=items.length>32;vp.noItems=wideMask?0n:0;const ownArea=land[vp.me.index].length;
const largerRivals=v15.filter((vs)=>land[vs.index].length>ownArea).length;const blastTargets=(v5,mega)=>{let v13=0;let mask=0;for(let i=0;i<land.length;i++){const area=land[i].length;
if(i===v5||!area||(!mega&&area<v13))continue;if(!mega&&area>v13){v13=area;mask=0}mask|=1<<i}return mask};const bombMasks=v15.map((vs)=>blastTargets(vs.index,false));const megaMasks=v15.map((vs)=>blastTargets(vs.index,true));
return items.map((vd,v5)=>{f1(vp.stopAt);if(!vd||!fk(vp,vd.x,vd.y)||(vd.turn!=null&&!Number.isInteger(vd.turn))){throw new Error('Dữ liệu vật phẩm không hợp lệ.')}const span=vd.type==='saber'||vd.type==='megabomb'?2:1;
const ready=vd.turn==null?0:2*(vd.turn-vp.turn);const value=(values[vd.type]??6)*(vp.turnsLeft<=8&&(vd.type==='wing'||vd.type==='hourglass'||(vd.type==='saber'&&vp.turnsLeft<=4))?0.5:1);
let end=0;const stamp=v5+1;let v18=vi;let threatTime=vi;const sites=[];const blastMasks=vd.type==='bomb'?bombMasks:vd.type==='megabomb'?megaMasks:null;const blasts=blastMasks&&new Int16Array(land.length).fill(vi);
const disrupt=vd.type==='hourglass'||(vd.type==='saber'&&vp.instantSaber);for(let y=vd.y;y<Math.min(vp.height,vd.y+span);y++){for(let x=vd.x;x<Math.min(vp.width,vd.x+span);x++){const v8=y*vp.width+x;
vp.itemAt[v8]=v5;visited[v8]=stamp;v9[v8]=0;vq[end++]=v8;sites.push(v8);for(let i=0;i<v15.length;i++){const vs=v15[i];const vz=Math.max(ready,vp.enemyArrival[vs.index][v8]);v18=Math.min(v18,vz);
const larger=largerRivals-Number(land[vs.index].length>ownArea);if(disrupt&&(vd.type!=='hourglass'||larger<v16)){threatTime=Math.min(threatTime,vz)}let v1a=vz<=4?blastMasks?.[i]??0:0;
if(v1a)threatTime=Math.min(threatTime,vz);while(v1a){const bit=v1a&-v1a;const target=31-Math.clz32(bit);blasts[target]=Math.min(blasts[target],vz);v1a^=bit}}}}const radius=8;const boosted=vd.type==='wing'?v15.map((vs)=>vp.enemyArrival[vs.index])
.filter((vw)=>Math.max(ready,vw[sites[0]])<=2):[];for(let head=0;head<end;head++){const v8=vq[head];const vj=v9[v8];if(boosted.length&&vj<=vp.wingReach){for(const vw of boosted){vw[v8]=Math.min(vw[v8],2+vj);
vp.danger[v8]=Math.min(vp.danger[v8],vw[v8])}}const nearby=CFG.nearbyItems;const bonus=vj<nearby.steps?f7(vj)*nearby.denseReward:0;const ve=(value*(radius+1-vj)/24+bonus)*(v18<=2?0.75:1);
if(ve>v17[v8]){v17[v8]=ve;nearestItem[v8]=v5}if(vj===radius)continue;for(let dir=0;dir<4;dir++){const vo=vp.next[v8*4+dir];if(vo<0||vp.blocked[vo]||visited[vo]===stamp)continue;visited[vo]=stamp;
v9[vo]=vj+1;vq[end++]=vo}}return{type:vd.type,ready,value,sites,rivalTime:v18,threatTime,blasts,disrupt,bit:wideMask?1n<<BigInt(v5):1<<v5,freezesOnEntry:vd.turn==null&&vd.type==='hourglass'}
})}
function fl(vp,owner){const stride=vp.width+1;const prefix=f5(vp,'blastPrefix'+owner,Int32Array,stride*(vp.height+1));for(let y=0;y<vp.height;y++){f1(vp.stopAt);let count=0;for(let x=0;x<vp.width;x++){
count+=Number(vp.owner[y*vp.width+x]===owner);prefix[(y+1)*stride+x+1]=prefix[y*stride+x+1]+count}}return prefix}
function fm(vp,v8,size,owner=vp.me.index){const p=vp.blastPrefixes[owner];if(!p)return 0;const x=v8%vp.width;const y=(v8-x)/vp.width;const low=Math.floor((size-1)/2);const high=size-low-1;
const left=Math.max(0,x-high);const top=Math.max(0,y-high);const right=Math.min(vp.width,x+low+1);const bottom=Math.min(vp.height,y+low+1);const stride=vp.width+1;return(p[bottom*stride+right]-p[bottom*stride+left]-
p[top*stride+right]+p[top*stride+left])/vp.areas[owner]}
function fn(vp,vd,v8,before){const size=vd.type==='bomb'?vp.bombSize:vp.megaBombSize;let risk=0;for(let owner=0;owner<vd.blasts.length;owner++){if(vd.blasts[owner]>=before)continue;
const chance=fm(vp,v8,size,owner);risk=vd.type==='bomb'?Math.max(risk,chance):Math.min(1,risk+chance)}return risk}
function makeBoard(v1,me,vn=Infinity,tick=fo(v1.config?.tickInterval)){const vp=f4(v1.width,v1.height,vn);const{size,width:v2,next}=vp;const v4=f5(vp,'blocked',Uint8Array).fill(0);
const home=f5(vp,'home',Uint8Array);const owner=f5(vp,'owner',Int8Array);const land=Array.from({length:v1.players.length},()=>[]);const v1b=[];const danger=f5(vp,'danger',Int16Array).fill(vi);
const vt=f5(vp,'likelyDanger',Int16Array).fill(vi);const slash=f5(vp,'slash',Int16Array).fill(vi);const vu=f5(vp,'firstCollision',Uint16Array).fill(0);const vv=f5(vp,'secondCollision',Uint16Array).fill(0);
const theirTrail=f5(vp,'theirTrail',Uint16Array).fill(0);const cutUntil=new Int16Array(v1.players.length);const v1c=2*(v1.rules?.stunTurns??10)+2;const v1d=2*(v1.rules?.freezeTurns?.[0]??10)+2;
const v19=f5(vp,'itemAt',Int32Array).fill(-1);const v1e=f5(vp,'oldTrail',Uint8Array).fill(0);const v7=me.trail.map(([x,y])=>y*v2+x);const v1f=me.y*v2+me.x;const v15=v1.players.filter((v1g)=>v1g.playerId!==me.playerId);
const turnsLeft=Math.min(vi/2-1,(v1.config?.maxTurns??Infinity)-v1.turn);const routes=vp.memory.routes??={nodes:[],used:0};routes.used=0;const obstacles=v1.obstacles??[];for(let i=0;i<obstacles.length;i++){
f2(vn,i);const{x,y}=obstacles[i];if(!fk(v1,x,y))throw new Error('Vật cản ngoài bản đồ.');v4[y*v2+x]=1}let v8=0;for(const row of v1.owner){f1(vn);for(let x=0;x<v2;x++,v8++){const code=row.charCodeAt(x);
const v5=code-48;if(code!==46&&(v5<0||v5>=land.length))throw new Error('Mã owner không hợp lệ.');owner[v8]=code===46?-1:v5;if(owner[v8]>=0)land[v5].push(v8);home[v8]=Number(v5===me.index)
}}for(let i=0;i<land[me.index].length;i++){f2(vn,i);const v8=land[me.index][i];for(let dir=0;dir<4;dir++){const vo=next[v8*4+dir];if(vo>=0&&!v4[vo]&&!home[vo]){v1b.push(v8);break}}
}for(const v8 of v7)v1e[v8]=1;const ctx={...vp,blocked:v4,home,owner,danger,likelyDanger:vt,slash,firstCollision:vu,secondCollision:vv,theirTrail,cutUntil,itemAt:v19,oldTrail:v1e,trail:v7,start:v1f,turnsLeft,me,turn:v1.turn,stopAt:vn,
enemyArrival:[],enemyLikely:[],cutStopsThrough:v1c,freezeStopsThrough:v1d,routes,maxTrail:v1.rules?.maxTrail??120,breakBonus:v1.rules?.breakBonus??10};const openWater=!(v1.obstacles?.length);
const endgame=turnsLeft<=CFG.score.endgame;ctx.extendedSearch=size>=CFG.search.extendedBoard&&size<=CFG.search.largeBoard;ctx.tempo=ctx.extendedSearch?(endgame?0.34:0.82):CFG.score.tempo[endgame?'end':openWater?'open':'normal'];
if(v15.length>=3)ctx.tempo*=1+0.05*(v15.length-2);ctx.duelControl=CFG.duel.enabled&&v15.length===1&&tick>=CFG.duel.minTick;ctx.mazeControl=CFG.maze.enabled&&obstacles.length>=CFG.maze.minObstacles&&obstacles.length>=size*0.04;ctx.enemyTile=CFG.score.enemyTile[endgame||openWater?'generous':'normal'];ctx.cutPremium=CFG.score.cutPremium[openWater?'open':'normal'];
ctx.covesControl=obstacles.length>50&&obstacles.length<250&&v1.width<=35&&v1.height<=35;ctx.denseSearch=tick>=160&&obstacles.length>size*0.20&&!ctx.covesControl;if(ctx.covesControl){
ctx.enemyTile=Math.max(ctx.enemyTile,2.2);ctx.cutPremium=Math.max(ctx.cutPremium,8)}ctx.toHome=f6(ctx,land[me.index],'toHome');ctx.toEdge=f6(ctx,v1b,'toEdge',true);const radius=Math.min(130,Math.max(26,ctx.toHome[v1f]+8));
for(const vs of v15){const delay=Math.max(vs.stun,vs.freeze);const activeWing=Math.max(0,vs.wing-delay);const v1h=vs.trail.length?f6(ctx,land[vs.index],'enemyHome'):null;enemyReach(ctx,vs,radius+activeWing,v1h);
if(!v1h)continue;const from=vs.y*v2+vs.x;const v1i=Math.max(1,v1h[from]);cutUntil[vs.index]=Math.min(vi,delay*2+moveTime(v1i,activeWing));for(const[x,y]of vs.trail)theirTrail[y*v2+x]|=1<<vs.index
}for(const attack of v1.pendingSlashes??[]){f1(vn);if(!attack||!Array.isArray(attack.rows)||!Number.isInteger(attack.turn)||!fk(v1,0,attack.rows[0])||!fk(v1,0,attack.rows[1])||attack.rows[0]>attack.rows[1]){
throw new Error('Dữ liệu đòn quét không hợp lệ.')}if(attack.by===me.playerId)continue;const vz=2*(attack.turn-v1.turn)+1;for(let y=attack.rows[0];y<=attack.rows[1];y++){f1(vn);for(let x=0;x<v2;x++){
const v8=y*v2+x;slash[v8]=Math.min(slash[v8],vz)}}}const v1j=Math.max(0,...v15.map((vs)=>land[vs.index].length));const v16=v1.rules?.freezeTargets??2;ctx.freezeMask=v15.length<=v16
?v15.reduce((mask,vs)=>mask|(1<<vs.index),0):0;const tactics=ctx.mazeControl?CFG.maze:ctx.duelControl?CFG.duel:null;const v1k={wing:(me.wing>3?10:21)*(tactics?.wingValue??1),hourglass:(16+Math.min(v16,
v15.filter((vs)=>Math.max(vs.stun,vs.freeze)<4).length)*4)*(tactics?.hourglassValue??1),bomb:(8+Math.min(9,v1j*0.4))*(tactics?.bombValue??1),megabomb:12+Math.min(20,v15.reduce((sum,vs)=>sum+Math.min(7,land[vs.index].length*0.3),0)),
saber:15+Math.min(28,0.55*v2),};ctx.instantSaber=v1.rules?.saberDelayTurns===0;ctx.wingReach=2*(v1.rules?.wingTurns?.[1]??10);ctx.items=fj(ctx,[...(v1.items??[]),...(v1.upcomingItems??[])],v1k,
v15,land,v16);ctx.hazards=ctx.items.filter((vd)=>vd.threatTime<=4);ctx.ownArea=land[me.index].length;const blasts=ctx.hazards.filter((vd)=>vd.blasts);if(blasts.length){ctx.bombSize=v1.rules?.bombSize?.[1]??5;
ctx.megaBombSize=v1.rules?.megaBombSize??5;ctx.areas=land.map((cells)=>cells.length);ctx.blastPrefixes=ctx.areas.map((_,owner)=>blasts.some((vd)=>vd.blasts[owner]<vi)?fl(ctx,owner):null)
}return ctx}
function fp(a,b,v2){const ax=a%v2;const bx=b%v2;return ax*((b-bx)/v2)-bx*((a-ax)/v2)}
function startRoute(vp){const{start:v1f,trail:v7,home,danger,likelyDanger:vt,slash,width:v2,me}=vp;let anchor=v7[0]??v1f;if(v7.length){for(let dir=0;dir<4;dir++){const v8=vp.next[anchor*4+dir];
if(v8>=0&&home[v8]){anchor=v8;break}}}let v1m=0;let v11=vi;let v1n=vi;let previous=anchor;for(const v8 of v7){v1m+=fp(previous,v8,v2);v11=Math.min(v11,danger[v8],slash[v8]);v1n=Math.min(v1n,vt[v8],slash[v8]);
previous=v8}return{cell:v1f,dir:vh.indexOf(me.lastDir),parent:null,steps:0,firstDir:-1,secondDir:-1,seenA:0,seenB:0,length:v7.length,anchor,twiceArea:v1m,deadline:v11,likelyDeadline:v1n,headRisk:0,reach:0,loot:0,
picked:vp.noItems,pickedEarly:vp.noItems,pickup:0,power:0,openedAt:v7.length?0:vi,reward:0,hash:0x811c9dc5,attacks:0,stopped:0,stolen:0,time:0,closed:false}}
function fq(vp){const{routes}=vp;return routes.nodes[routes.used++]??={rank:0,selected:false}}
function fr(vp,v8,stopped){const halted=stopped|(stopped>>FREEZE_SHIFT);return vp.firstCollision[v8]||(vp.secondCollision[v8]&~halted)}
function fs(vp,v8){const freeze=vp.items[vp.itemAt[v8]]?.freezesOnEntry?vp.freezeMask:0;return vp.theirTrail[v8]|(freeze<<FREEZE_SHIFT)}
function ft(vp,v8,stopped,likely=false){if(!stopped)return(likely?vp.likelyDanger:vp.danger)[v8];const arrivals=likely?vp.enemyLikely:vp.enemyArrival;let vz=vi;for(let v5=0;v5<arrivals.length;v5++){
const vw=arrivals[v5]?.[v8]??vi;let v1s=vw;if(vw>1&&(stopped&(1<<v5)))v1s=Math.max(v1s,vp.cutStopsThrough+1);if(vw>1&&(stopped&(1<<(v5+FREEZE_SHIFT)))){v1s=Math.max(v1s,vp.freezeStopsThrough+1)
}vz=Math.min(vz,v1s)}return vz}
function collectItem(vp,v10,atEnd,fork=false){const v5=vp.itemAt[v10.cell];if(v5<0)return v10;const vd=vp.items[v5];if(v10.picked&vd.bit)return v10;const vz=Math.max(v10.time,vd.ready);
const arrivesAtSpawn=atEnd&&vd.ready===v10.time+(v10.time%2);if(vd.ready>=v10.time&&!arrivesAtSpawn)return v10;let v18=vd.rivalTime;if(v10.stopped&&v18<vz){v18=Math.max(vd.ready,Math.min(...vd.sites.map((v8)=>ft(vp,v8,v10.stopped))))
}const duel=vp.duelControl;let race=duel?Math.max(0.18,0.82-(vz-v18)*0.10):0.60;if(vz<v18)race=v18-vz<=4?(duel?1.45:1.25):1.05;if(vz===v18)race=duel?0.95:0.85;if(fork)v10=Object.assign(fq(vp),v10);
v10.picked|=vd.bit;if(vz<v18){v10.pickup||=f8(v10.steps,vd.type);v10.power=Math.max(v10.power,ITEM_POWER[vd.type]??0);v10.loot+=f9(vd,Math.ceil(vz/2))}if(vd.threatTime<=4&&vz<vd.threatTime)v10.pickedEarly|=vd.bit;
const nearby=CFG.nearbyItems;const bonus=v10.steps<=nearby.steps&&v10.deadline>fu(vp,v10)+nearby.safetyMargin?Math.min(vd.value*nearby.denseReward,f7(v10.steps)):0;v10.reward+=race*(vd.value+bonus)/(1+0.075*Math.ceil(vz/2));
return v10}
function fv(vp,v10,v8){if(!(v10.seenA&vp.bitsA[v8])||!(v10.seenB&vp.bitsB[v8]))return false;for(let v1t=v10;v1t.steps;v1t=v1t.parent){if(v1t.cell===v8)return true}return false}
function fw(a,b){if(a.steps!==b.steps)return false;while(a.steps){if(a.dir!==b.dir)return false;a=a.parent;b=b.parent}return true}
function advance(vp,v10,dir){if(v10.dir>=0&&dir===(v10.dir+2)%4)return null;const v8=vp.next[v10.cell*4+dir];if(v8<0||vp.blocked[v8]||vp.oldTrail[v8])return null;const vj=v10.steps+1;
const vz=moveTime(vj,vp.me.wing);if(vz>vp.turnsLeft*2)return null;const home=vp.home[v8]&&vp.slash[v8]>vz;const v1p=home&&v10.length>0;if(!v1p&&(v8===vp.start||fv(vp,v10,v8)))return null;
if(vz===1&&vp.firstCollision[v8])return null;const stopped=vz===1?fs(vp,v8):v10.stopped;if((vz===2||(vz===1&&!vp.me.wing))&&fr(vp,v8,stopped))return null;const length=v10.length+Number(!home);
if(length>vp.maxTrail)return null;const anchor=v10.length?v10.anchor:v10.cell;const v1m=length?v10.twiceArea+fp(v10.cell,v8,vp.width):0;let v11=v10.deadline;let v1n=v10.likelyDeadline;
if(vz===1&&stopped){v11=v1n=vi;for(const old of vp.trail){v11=Math.min(v11,ft(vp,old,stopped),vp.slash[old]);v1n=Math.min(v1n,ft(vp,old,stopped,true),vp.slash[old])}}const vw=ft(vp,v8,stopped);
const likelyArrival=ft(vp,v8,stopped,true);if(!home){v11=Math.min(v11,vw,vp.slash[v8]);v1n=Math.min(v1n,likelyArrival,vp.slash[v8])}const headRisk=v10.headRisk+(vz>2&&vz>=vw?1-CFG.score.forecast*Number(vz<likelyArrival):0);
let{attacks,reward}=v10;let v1a=vp.theirTrail[v8]&~attacks;while(v1a){const bit=v1a&-v1a;if(vz<=vp.cutUntil[31-Math.clz32(bit)]){attacks|=bit;reward+=(vp.breakBonus+vp.cutPremium)/(1+0.18*Math.ceil(vz/2))
}v1a^=bit}const v1t=fq(vp);v1t.cell=v8;v1t.dir=dir;v1t.parent=v10;v1t.steps=vj;v1t.firstDir=vj===1?dir:v10.firstDir;v1t.secondDir=vj===2?dir:v10.secondDir;v1t.seenA=v10.seenA|vp.bitsA[v8];
v1t.seenB=v10.seenB|vp.bitsB[v8];v1t.length=length;v1t.anchor=anchor;v1t.twiceArea=v1m;v1t.deadline=v11;v1t.likelyDeadline=v1n;v1t.headRisk=headRisk;v1t.picked=v10.picked;v1t.pickedEarly=v10.pickedEarly;
v1t.pickup=v10.pickup;v1t.power=v10.power;const v9=vp.toHome[v8];v1t.reach=!home&&v9<vi?Math.max(v10.reach,v9):v10.reach;v1t.loot=v10.loot;v1t.openedAt=home?v10.openedAt:Math.min(v10.openedAt,vz);
v1t.reward=reward;v1t.attacks=attacks;v1t.stopped=stopped;v1t.time=vz;v1t.closed=v1p;v1t.wonCells=0;v1t.hash=Math.imul(v10.hash^(dir+1),0x01000193)>>>0;v1t.stolen=v10.stolen+Number(!home&&vp.owner[v8]>=0&&vp.owner[v8]!==vp.me.index);
return collectItem(vp,v1t,vz%2===0||vj>=2*vp.me.wing)}
function fx(vp,v10){return v10.time!==1||!fr(vp,v10.cell,v10.stopped)||(v10.closed&&vp.me.wing&&fy(vp,v10)>=0)}
function fy(vp,v10){let vg=-1;let v1u=fr(vp,v10.cell,v10.stopped)?-Infinity:0;for(let dir=0;dir<4;dir++){if(dir===(v10.dir+2)%4)continue;const vo=vp.next[v10.cell*4+dir];if(vo<0||!vp.home[vo]||fr(vp,vo,v10.stopped))continue;
const vd=vp.items[vp.itemAt[vo]];const itemValue=vd&&vd.ready<=2&&!(v10.picked&vd.bit)?vd.value:0;const ve=itemValue+0.5*(vp.toEdge[v10.cell]-vp.toEdge[vo]);if(ve>v1u){vg=dir;v1u=ve
}}return vg}
function fu(vp,v10){return moveTime(v10.steps+vp.toHome[v10.cell],vp.me.wing)}
function fz(vp,v10,closeTime,checkBlast){let risk=0;for(const vd of vp.hazards){if(vd.threatTime>=closeTime||(v10.pickedEarly&vd.bit))continue;const soon=vd.threatTime<=2?1:0.65;if(vd.disrupt){
const{homeFreeze}=CFG.score.items;const openFreeze=vp.mazeControl?CFG.maze.openFreeze:CFG.score.items.openFreeze;risk=Math.max(risk,soon*(v10.openedAt<=vd.threatTime?openFreeze:homeFreeze))
}else if(checkBlast&&v10.closed){risk=Math.max(risk,soon*CFG.score.items.blast*fn(vp,vd,v10.cell,closeTime))}}return risk}
function f10(margin){const penalty=CFG.score.safety;return margin<=0?penalty.late:margin<=penalty.tightMargin?penalty.tight:margin<=penalty.nearMargin?penalty.near:penalty.safe}
function f11(margin){return margin>0?Math.max(0,6-margin)*0.065:0.40-margin*0.16}
function f12(vp,v10,gain,v1v=0){const turns=Math.ceil(v10.time/2);const v1l=1-fz(vp,v10,v10.time,true);if(v1l===1&&(v10.closed||!v10.length))gain+=fa(v10,v10.time,gain*CFG.deepCapture.landWeight);
if(vp.extendedSearch){const land=gain+v1v*CFG.score.frontier;const v1w=f11(v10.deadline-v10.time);const v1x=f11(v10.likelyDeadline-v10.time);const risk=v1w+CFG.score.forecast*(v1x-v1w);
return(land/(1+risk*3.8)+1.15*v10.reward/(1+v10.headRisk*0.65))*v1l/Math.pow(4+turns,vp.tempo)-3.2*risk-CFG.score.headRisk*v10.headRisk}const strict=f10(v10.deadline-v10.time);const expected=f10(v10.likelyDeadline-v10.time);
const safety=strict+CFG.score.forecast*(expected-strict);return(gain+1.15*v10.reward+v1v*CFG.score.frontier)*(safety*v1l)/Math.pow(turns+2,vp.tempo)-CFG.score.headRisk*v10.headRisk
}
function makeCaptureFlood(vp){const{size,home,edges,next,stopAt:vn}=vp;const v9=f5(vp,'floodDistance',Int32Array).fill(-1);const outward=f5(vp,'floodOutward',Int32Array).fill(-1);const vq=f5(vp,'floodQueue',Int32Array);
let end=0;for(const v8 of edges){if(home[v8])continue;v9[v8]=0;vq[end++]=v8}for(let head=0;head<end;head++){f2(vn,head);const v8=vq[head];for(let dir=0;dir<4;dir++){const vo=next[v8*4+dir];
if(vo<0||home[vo]||v9[vo]>=0)continue;v9[vo]=v9[v8]+1;outward[vo]=v8;vq[end++]=vo}}const tileValue=f5(vp,'floodValue',Float32Array).fill(0);let enclosed=0;let enclosedCells=0;for(let v8=0;v8<size;v8++){
f2(vn,v8);if(home[v8]||vp.blocked[v8])continue;tileValue[v8]=vp.owner[v8]<0?1:vp.enemyTile;if(v9[v8]<0){enclosed+=tileValue[v8];enclosedCells++}}return{distance:v9,outward,tileValue,enclosed,enclosedCells,queue:vq,
stack:f5(vp,'floodStack',Int32Array),sites:f5(vp,'floodSites',Int32Array),walls:f5(vp,'floodWalls',Uint32Array).fill(0),marks:f5(vp,'floodMarks',Int32Array).fill(0),stamp:0}}
function captureValue(vp,v10,flood){const{distance:v9,outward,tileValue,queue:vq,stack,walls,marks,sites}=flood;const stamp=++flood.stamp;let value=flood.enclosed;let wonCells=flood.enclosedCells;
let nearestWall=Infinity;let siteCount=0;let visited=0;function f13(v8){if(v9[v8]<0||walls[v8]===stamp)return;walls[v8]=stamp;sites[siteCount++]=v8;value+=tileValue[v8];wonCells+=Number(tileValue[v8]>0);
nearestWall=Math.min(nearestWall,v9[v8])}for(const v8 of vp.trail)f13(v8);for(let v1t=v10;v1t.steps;v1t=v1t.parent)f13(v1t.cell);for(let i=0;i<siteCount;i++){f2(vp.stopAt,i);const wall=sites[i];
for(let dir=0;dir<4;dir++){const seed=vp.next[wall*4+dir];if(seed<0||v9[seed]<=nearestWall||walls[seed]===stamp||Math.abs(marks[seed])===stamp)continue;let length=1;let top=1;let open=false;
vq[0]=seed;stack[0]=seed;marks[seed]=stamp;while(top&&!open){f2(vp.stopAt,visited++);const v8=stack[--top];const toward=outward[v8];for(let offset=4;offset>=0;offset--){const vo=offset?vp.next[v8*4+offset-1]:toward;
if(vo<0||(offset&&vo===toward)||v9[vo]<0||walls[vo]===stamp||marks[vo]===stamp)continue;if(marks[vo]===-stamp||v9[vo]<=nearestWall){open=true;break}marks[vo]=stamp;vq[length++]=vo;
stack[top++]=vo}}for(let i=0;i<length;i++){f2(vp.stopAt,visited++);if(open)marks[vq[i]]=-stamp;else{value+=tileValue[vq[i]];wonCells+=Number(tileValue[vq[i]]>0)}}}}v10.wonCells=wonCells;
return value}
function f14(vp,v8,flood){return vp.home[v8]||(flood&&(flood.distance[v8]<0||flood.walls[v8]===flood.stamp||flood.marks[v8]===flood.stamp))}
function f15(vp,v8,heading,vz,flood){if(vz+4>vp.turnsLeft*2)return 0;let vg=0;let openings=0;for(let dir=0;dir<4;dir++){if(heading>=0&&dir===((heading+2)&3))continue;const first=vp.next[v8*4+dir];
if(first<0||vp.blocked[first]||vp.danger[first]<=vz+4||vp.slash[first]<=vz+4||f14(vp,first,flood))continue;openings++;for(let turn=0;turn<4;turn++){if(turn===((dir+2)&3))continue;const vy=vp.next[first*4+turn];
if(vy<0||vp.blocked[vy]||vp.danger[vy]<=vz+4||vp.slash[vy]<=vz+4)continue;let gain=1+Number(vp.owner[first]>=0);if(!f14(vp,vy,flood)){for(let nextDir=0;nextDir<4;nextDir++){if(nextDir===((turn+2)&3))continue;
const home=vp.next[vy*4+nextDir];if(home>=0&&!vp.blocked[home]&&vp.slash[home]>vz+6&&f14(vp,home,flood)){gain+=1+Number(vp.owner[vy]>=0);break}}}vg=Math.max(vg,gain)}}return vg+0.33*openings
}
function f16(vp,root,vn,margin=0){const parent=f5(vp,'returnParent',Int32Array,vp.size*4).fill(-2);const vq=f5(vp,'returnQueue',Int32Array,vp.size*4);const depth=f5(vp,'returnDepth',Uint16Array,vp.size*4);
let end=0;for(let dir=0;dir<4;dir++){const v1t=advance(vp,root,dir);if(!v1t)continue;const key=v1t.cell*4+dir;parent[key]=-1;depth[key]=1;vq[end++]=key}for(let head=0;head<end;head++){
if((head&63)===0&&performance.now()>=vn)return null;const key=vq[head];const v8=key>>2;const vj=depth[key];const vz=moveTime(root.steps+vj,vp.me.wing);if(vz>vp.turnsLeft*2)break;if(vp.home[v8]&&vp.slash[v8]>vz){
const dirs=[];for(let cursor=key;cursor>=0;cursor=parent[cursor])dirs.push(cursor&3);let v10=root;for(let v5=dirs.length-1;v5>=0&&v10;v5--){if((v5&31)===0&&performance.now()>=vn)return null;
v10=advance(vp,v10,dirs[v5])}if(v10&&fx(vp,v10)&&(!margin||(v10.deadline>v10.time+margin&&!fz(vp,v10,v10.time,true))))return v10;continue}if(root.length+vj>vp.maxTrail)continue;for(let dir=0;dir<4;dir++){
if(dir===((key&3)+2)%4)continue;const vo=vp.next[v8*4+dir];if(vo<0||vp.blocked[vo]||vp.oldTrail[vo])continue;if(!root.steps&&vj===1&&vp.me.wing&&fr(vp,vo,fs(vp,v8)))continue;const nextKey=vo*4+dir;
if(parent[nextKey]!==-2)continue;parent[nextKey]=key;depth[nextKey]=vj+1;vq[end++]=nextKey}}return null}
function f17(vp,v10,first,vy,v1y){const firstHome=vp.home[first];const startsHome=vp.home[vp.start]&&!vp.trail.length;const threatened=vp.hazards.some((vd)=>{if(vd.threatTime!==1||(v10.pickedEarly&vd.bit))return false;
if(vd.disrupt)return!firstHome||(vy>=0&&!vp.home[vy]);if(vy<0)return false;if(firstHome&&!vp.home[vy])return fn(vp,vd,first,2)>=CFG.score.items.shelter;return vp.home[vy]&&(fn(vp,vd,vy,2)>=CFG.score.items.shelter||
(firstHome&&vd.blasts[vp.me.index]===1&&v1y.includes(vd)))});if(!threatened)return undefined;if(firstHome&&!fr(vp,first,v10.stopped))return vh[v10.firstDir];if(startsHome&&!fr(vp,vp.start,0))return null;
if(vp.trail.some((v8)=>vp.danger[v8]<=1))return undefined;const last=vh.indexOf(vp.me.lastDir);for(let dir=0;dir<4;dir++){if(last>=0&&dir===((last+2)&3))continue;const vo=vp.next[vp.start*4+dir];
if(vo>=0&&vp.home[vo]&&!vp.blocked[vo]&&!vp.oldTrail[vo]&&!fr(vp,vo,fs(vp,vo)))return vh[dir]}return undefined}
function f18(vp,v10,v1y,remember,v12){let vx=-1;if(vp.me.wing){vx=v10.steps>1?v10.secondDir:v10.closed?fy(vp,v10):-1}const first=vp.next[vp.start*4+v10.firstDir];const vy=vx<0?-1:vp.next[first*4+vx];
const shelter=f17(vp,v10,first,vy,v1y);if(shelter!==undefined)return shelter;const count=vx<0?1:2;if(remember&&v10.steps>count){const dirs=new Array(v10.steps-count);let committed=v10;
for(let i=dirs.length-1;i>=0;i--,committed=committed.parent){dirs[i]=committed.dir}vm.previousPlan={turn:vp.turn+1,cell:committed.cell,dir:committed.dir,dirs,goal:ff(v10,count,vp.me,v12)}
}return count===2?[vh[v10.firstDir],vh[vx]]:vh[v10.firstDir]}
function fk(v1,x,y){return Number.isInteger(x)&&Number.isInteger(y)&&x>=0&&y>=0&&x<v1.width&&y<v1.height}
function f19(v1,vn){if(!v1||!Number.isInteger(v1.width)||!Number.isInteger(v1.height)||v1.width<1||v1.height<1||!Number.isSafeInteger(v1.width*v1.height)||!Number.isInteger(v1.turn)||v1.turn<0){
throw new Error('Kích thước/lượt sai.')}if(!Array.isArray(v1.players)||!v1.players.length||!Array.isArray(v1.owner)||v1.owner.length!==v1.height||v1.owner.some((row)=>typeof row!=='string'||row.length!==v1.width)){
throw new Error('Thiếu owner/players.')}if(v1.players.length>MAX_PLAYERS){f1a(`Tối đa ${MAX_PLAYERS} người chơi với owner một chữ số mỗi ô; bỏ qua trạng thái này.`);return null}const warnings=[];
if(v1.players.length>4)warnings.push(`Có ${v1.players.length} người chơi, ngoài bộ luyện tập 4 chỗ.`);if(v1.width>200||v1.height>200)warnings.push(`Bản đồ ${v1.width}×${v1.height} lớn hơn 200×200.`);
if(v1.width*v1.height>MAX_SEARCH_CELLS){warnings.push(`Chỉ dùng nước dự phòng trên ${MAX_SEARCH_CELLS} ô.`)}f1a(warnings.join(' '));let seats=0;let me;for(const v1g of v1.players){
if(!v1g||typeof v1g.playerId!=='string'||!Number.isInteger(v1g.index)||v1g.index<0||v1g.index>=v1.players.length||(seats&(1<<v1g.index))||!fk(v1,v1g.x,v1g.y)||!Array.isArray(v1g.trail)||
(v1g.lastDir!=null&&!vh.includes(v1g.lastDir))||[v1g.wing,v1g.stun,v1g.freeze].some((turns)=>!Number.isInteger(turns)||turns<0)){throw new Error('Dữ liệu người chơi không hợp lệ.')
}seats|=1<<v1g.index;for(let i=0;i<v1g.trail.length;i++){f2(vn,i);const v8=v1g.trail[i];if(!Array.isArray(v8)||!fk(v1,v8[0],v8[1])){throw new Error('Trail ngoài map.')}}if(v1g.playerId===ME){
if(me)throw new Error('PLAYER_ID trùng trong bàn đấu.');me=v1g}}for(const group of[v1.obstacles,v1.items,v1.upcomingItems,v1.pendingSlashes]){if(group!=null&&!Array.isArray(group))throw new Error('Danh sách sai.')
}return me}
function f1a(message){if(message&&message!==vm.warning)console.warn(message);vm.warning=message}
function f1b(grid,v8,dir){if(grid.next)return grid.next[v8*4+dir];const x=v8%grid.width;f3(grid.nearby,0,v8,x,(v8-x)/grid.width,grid.width,grid.height);return grid.nearby[dir]}
function f1c(v1,me,v11){const grid=f4(v1.width,v1.height,v11,true);const v1f=me.y*v1.width+me.x;const myOwner=String(me.index);const ownerAt=(v8)=>v1.owner[Math.floor(v8/v1.width)][v8%v1.width];
const ownTrail=new Set(me.trail.map(([x,y])=>y*v1.width+x));const unsafe=new Set();for(const vs of v1.players){if(vs===me)continue;const from=vs.y*v1.width+vs.x;unsafe.add(from);if(vs.freeze||vs.stun)continue;
const last=vh.indexOf(vs.lastDir);for(let dir=0;dir<4;dir++){if(last>=0&&dir===((last+2)&3))continue;const first=f1b(grid,from,dir);if(first<0)continue;unsafe.add(first);if(!vs.wing)continue;
for(let vy=0;vy<4;vy++){if(vy===((dir+2)&3))continue;const v8=f1b(grid,first,vy);if(v8>=0)unsafe.add(v8)}}}const v4=new Set();for(let i=0;i<(v1.obstacles?.length??0);i++){if((i&127)===0&&performance.now()>=v11)return null;
const obstacle=v1.obstacles[i];if(!obstacle||!fk(v1,obstacle.x,obstacle.y))return null;const v8=obstacle.y*v1.width+obstacle.x;if(Math.abs(obstacle.x-me.x)+Math.abs(obstacle.y-me.y)<=2)v4.add(v8)
}const last=vh.indexOf(me.lastDir);let vg=null;let v1u=ownerAt(v1f)===myOwner&&!unsafe.has(v1f)?0:-Infinity;const rotation=(me.index+(Math.imul(v1f+1,0x9e3779b1)>>>30))&3;for(let i=0;i<4;i++){
const dir=(rotation+i)&3;if(last>=0&&dir===((last+2)&3))continue;const v8=f1b(grid,v1f,dir);if(v8<0||v4.has(v8)||ownTrail.has(v8)||unsafe.has(v8))continue;const owner=ownerAt(v8);const v5=owner.charCodeAt(0)-48;
if(owner!=='.'&&(v5<0||v5>=v1.players.length))continue;let ve=owner===myOwner?8:-5;for(let next=0;next<4;next++){const vo=f1b(grid,v8,next);if(vo>=0&&!v4.has(vo)&&ownerAt(vo)===myOwner)ve++
}for(const vs of v1.players){if(vs===me)continue;const x=v8%v1.width;const y=(v8-x)/v1.width;ve+=Math.min(8,Math.abs(vs.x-x)+Math.abs(vs.y-y))/8}if(ve>v1u){vg=vh[dir];v1u=ve}}return vg
}
function fo(value){return Number.isFinite(value)&&value>0?Math.min(value,CFG.timing.maxTick):CFG.timing.defaultTick}
function useOpenWater(v1){return false}
function decide(v1,vf){const started=performance.now();const v11=typeof vf?.deadline==='number'&&!Number.isNaN(vf.deadline)?vf.deadline:Infinity;const tick=fo(vf?.tickInterval??v1?.config?.tickInterval);
const timing=CFG.timing;const hardEnd=Math.min(v11,started+tick*timing.decideShare);const reserveShare=tick<=timing.fastTick?timing.fastReserveShare:timing.reserveShare;const reserve=Math.min(timing.maxReserve,Math.max(0,hardEnd-started)*reserveShare);
const vn=hardEnd-reserve;const vc={move:null,route:null};try{f1(vn);const me=f19(v1,vn);if(!me||me.stun||me.freeze||v1.turn>=(v1.config?.maxTurns??Infinity))return null;vc.move=f1c(v1,me,vn);
if(v1.width*v1.height>MAX_SEARCH_CELLS){vm.previousPlan=vm.openPlan=null;return vc.move}f1(vn);if(useOpenWater(v1)){vm.previousPlan=null;const move=planOpenWater(v1,me,tick,vn);vm.lastDecisionError='';
return move}vm.openPlan=null;const move=f1d(v1,me,vn,vc,tick);vm.lastDecisionError='';return move}catch(error){vm.previousPlan=vm.openPlan=null;if(error!==OUT_OF_TIME){const message=error instanceof Error?error.message:String(error);
if(message!==vm.lastDecisionError)console.error('Dùng nước dự phòng:',message);vm.lastDecisionError=message}const{board:vp,route:v10,urgentItems:v1y,move,acquiredPower:v12}=vc;return v10?f18(vp,v10,v1y,error===OUT_OF_TIME,v12):move
}}
function f1e(nodes,v2,directionShare){nodes.sort((a,b)=>b.rank-a.rank);const beam=[];const positions=new Map();const perDirection=[0,0,0,0];const quota=Math.floor(v2*directionShare);
function add(v1t){if(v1t.selected)return;const key=v1t.cell*4+v1t.dir;const variants=positions.get(key);if(variants){if(variants.length===3||variants.some((vr)=>vr.firstDir===v1t.firstDir&&
vr.anchor===v1t.anchor&&vr.seenA===v1t.seenA&&vr.seenB===v1t.seenB&&vr.stopped===v1t.stopped&&vr.reward===v1t.reward))return;variants.push(v1t)}else{positions.set(key,[v1t])}v1t.selected=true;
perDirection[v1t.firstDir]++;beam.push(v1t)}for(const v1t of nodes){if(perDirection[v1t.firstDir]<quota)add(v1t)}for(const v1t of nodes){if(beam.length>=v2)break;add(v1t)}return beam
}
function f1d(v1,me,vn,vc,tick){const priorContext=learnedPolicy.context(v1,me);const priors=new Map(learnedPolicy.actions(priorContext).map(a=>[a.dirs.join(','),learnedPolicy.score(learnedPolicy.features(priorContext,a))]));
const topPrior=Math.max(...priors.values());const{previousPlan}=vm;const vp=makeBoard(v1,me,vn,tick);const search=CFG.search;const itemHunt=CFG.itemHunt;const root=startRoute(vp);const outside=!vp.home[vp.start]||root.length>0;
const large=vp.size>search.largeBoard;const extended=vp.extendedSearch;const depths=vp.mazeControl?CFG.maze.depths:search.depths;const v1z=large?search.largeHorizon:extended?depths.at(-1):search.normalHorizon;
const horizon=Math.min(v1z,vp.turnsLeft*2);const capacity=vp.mazeControl?CFG.maze:vp.duelControl?CFG.duel:search;const vk=large?search.largeBeamWidth:vp.denseSearch&&!vp.mazeControl?76:capacity.baseWidth;
const closures=[];const v20=[];const v21=[];const floodLimit=Math.max(search.minFloods,Math.min(vp.denseSearch&&!vp.mazeControl?110:capacity.maxFloods,Math.floor(capacity.floodWork/vp.size)));
const rotation=((Math.imul(vp.start+1,0x9e3779b1)>>>30)+me.index)&3;const v22=new Map();let flood;const near=[null,null,null,null];const v1y=root.length?vp.hazards.filter((vd)=>vd.threatTime<=2&&(vd.disrupt||(vd.blasts[me.index]<=2&&
vp.ownArea<=(vd.type==='bomb'?vp.bombSize:vp.megaBombSize)**2))):[];vc.board=vp;vc.urgentItems=v1y;let vg=null;let v23=null;let v13=null;let v24=tick<160?5:12;let v1u=-Infinity;let earlyReturn=null;
let v25=-Infinity;let rescue=null;let v26=-Infinity;let v27=null;let v28=-Infinity;let beam=[root];const v29=previousPlan?.turn===vp.turn&&previousPlan.cell===vp.start&&previousPlan.dir===root.dir;
const goal=v29?previousPlan.goal:null;const v12=fg(goal,me);const v2a=goal?previousPlan.dirs.length:horizon;const v2b=(v10)=>v10.steps<=v2a&&fb(v10)&&!fz(vp,v10,v10.time,true);const plannedDir=v29?previousPlan.dirs[0]:root.dir;
function f1f(dir){return(dir-rotation+4)&3}function f1g(v10,incumbent){if(!incumbent||v10.firstDir===incumbent.firstDir)return false;const margin=v10.deadline-v10.time;const v2c=incumbent.deadline-incumbent.time;
const v2d=v1.players.length-1;if(v2d>=2&&Math.abs(margin-v2c)>=1){return margin>v2c}if(margin!==v2c)return margin>v2c;if(v10.time!==incumbent.time)return v10.time<incumbent.time;if(v10.firstDir===plannedDir||incumbent.firstDir===plannedDir)return v10.firstDir===plannedDir;
return f1f(v10.firstDir)<f1f(incumbent.firstDir)}function f1h(v10,ve){const key=v10.firstDir<0?'':v10.secondDir>=0&&me.wing?v10.firstDir+','+v10.secondDir:String(v10.firstDir);const v2e=priors.get(key);
if(v2e!==undefined)ve*=Math.exp(0.16*Math.max(-5,v2e-topPrior));if(v10.pickup&&(v10.closed||!v10.length)&&!fz(vp,v10,v10.time,true)){fh(v20,v10,ve)}const beatsItems=v1y.length&&v10.closed&&
v1y.every((vd)=>v10.time<=vd.threatTime||(v10.pickedEarly&vd.bit));if(beatsItems&&(ve>v25||(ve===v25&&f1g(v10,earlyReturn)))){earlyReturn=v10;v25=ve}if(ve>v1u||(ve===v1u&&f1g(v10,vg))){
vg=v10;v1u=ve}const v2f=fe(v23,v13,vg,goal);const scored=earlyReturn??v2f??vg;if(scored){vc.route=scored;vc.acquiredPower=scored===v23?v12:undefined}}function f1i(v10){f1(vn);flood??=makeCaptureFlood(vp);
const gain=captureValue(vp,v10,flood);if(v10.wonCells&&v2b(v10)){if(fc(v10,v13))v13=v10;if((v10.power||v12)&&fd(v10,v23,v12))v23=v10}return gain}function f1j(v10){const gain=f1i(v10);
const v1v=f15(vp,v10.cell,v10.dir,v10.time,flood);return f12(vp,v10,gain,v1v)}function f1k(limit){if(!closures.length||limit<=0)return 0;f1(vn);closures.sort((a,b)=>b.rank-a.rank);
v21.sort((a,b)=>b.estimatedCells-a.estimatedCells);let evaluated=0;function f1l(v10,onlyArea=false){const sameHash=v22.get(v10.hash);if(!sameHash)v22.set(v10.hash,[v10]);else{if(sameHash.some((vr)=>fw(v10,vr)))return;
sameHash.push(v10)}if(onlyArea){f1i(v10);v24--}else{f1h(v10,f1j(v10));evaluated++}}let directions=0;for(const v10 of closures){if(evaluated>=limit)break;const bit=1<<v10.firstDir;if(!(directions&bit))f1l(v10);
directions|=bit;if(directions===15||evaluated>=limit)break}for(let i=0;i<4&&evaluated<limit;i++){const v10=near[(i+rotation)&3];if(v10)f1l(v10)}for(const v10 of closures){if(evaluated>=limit)break;
f1l(v10)}const minimum=Math.max(0,v24-4);for(const v10 of v21){if(v24<=minimum||performance.now()>=vn-1)break;f1l(v10,true)}closures.length=0;v21.length=0;near.fill(null);return evaluated
}const waitItem=vp.items[vp.itemAt[vp.start]];if(!outside&&waitItem&&waitItem.ready>0&&waitItem.ready<=4&&waitItem.ready<=vp.turnsLeft*2&&!vp.firstCollision[vp.start]&&!vp.secondCollision[vp.start]){
const turns=waitItem.ready/2;const race=waitItem.ready<waitItem.rivalTime?1:0.8;v1u=race*waitItem.value/Math.pow(turns+2,vp.tempo);vc.move=null}function f1m(v10){if(!fx(vp,v10))return;
if(v10.time%2&&v10.steps<2*me.wing)v10=collectItem(vp,v10,true,true);if(!v10.closed){if((!v10.length&&v10.reward>0)||(vp.turnsLeft===1&&v10.reward>0)){f1h(v10,f12(vp,v10,0))}const endSteps=me.wing?2:1;
if(v10.steps>endSteps)return;const goal=outside?vp.toHome[v10.cell]:vp.toEdge[v10.cell];const v2g=fu(vp,v10);if(v10.length&&v10.attacks&&vp.toHome[v10.cell]<=3&&v10.deadline>v2g+2){
f1h(v10,CFG.score.hunt*f12(vp,v10,0))}if((vp.duelControl||vp.mazeControl)&&v10.length&&v10.picked!==vp.noItems&&vp.toHome[v10.cell]<=3&&v10.deadline>v2g+1){f1h(v10,0.86*f12(vp,v10,0))
}const risk=Math.max(0,v2g-v10.deadline+1);const v1v=v10.length?0:f15(vp,v10.cell,v10.dir,v10.time);const ve=v10.reward-goal-0.6*Math.min(12,risk)-0.2*v10.steps+CFG.score.frontier*v1v;
if((outside||!v10.length)&&ve>v28){v27=v10;v28=ve}return}if(v10.deadline<=v10.time){const ve=v10.reward-2*v10.time-0.5*(v10.time-v10.deadline);if(ve>v26){rescue=v10;v26=ve}return}const v2h=Math.abs(v10.twiceArea+fp(v10.cell,v10.anchor,vp.width))/2;
const v2i=v10.length+(vp.mazeControl?1.0:0.8)*v2h+0.5*v10.stolen;v10.rank=f12(vp,v10,v2i);closures.push(v10);if((v10.power||v12)&&v2b(v10)){v10.estimatedCells=v10.length+0.8*v2h;v21.push(v10)}const first=v10.firstDir;
if(!near[first]||v10.time<near[first].time||(v10.time===near[first].time&&v10.rank>near[first].rank)){near[first]=v10}}if(v29){let v10=root;for(const dir of previousPlan.dirs){v10=advance(vp,v10,dir);
if(!v10)break;f1m(v10);if(v10.closed)break}}if(outside){const now=performance.now();const v2j=now+Math.max(0,vn-now)*search.returnShare;const retreat=f16(vp,root,v2j);if(retreat){f1m(retreat);
if(!vc.route&&retreat.closed&&retreat.deadline>retreat.time&&!fz(vp,retreat,retreat.time,true)){vc.route=retreat}}}let stage=0;let v2k=0;let v2l=0;let v2m=performance.now();for(let depth=1;depth<=horizon&&beam.length;depth++){
f1(vn);const v2n=[];let pickup;let scanned=0;for(const v10 of beam){f2(vn,scanned++*4);for(let i=0;i<4;i++){const dir=(i+rotation)&3;const v1t=advance(vp,v10,dir);if(!v1t)continue;
f1m(v1t);if(v1t.closed)continue;const timeHome=fu(vp,v1t);if(v1t.length&&(timeHome>vp.turnsLeft*2||v1t.length+vp.toHome[v1t.cell]-1>vp.maxTrail))continue;const margin=v1t.deadline-timeHome+CFG.score.forecast*
Math.min(4,v1t.likelyDeadline-v1t.deadline);const area=Math.abs(v1t.twiceArea+fp(v1t.cell,v1t.anchor,vp.width))/2;const v1q=v1t.length?v1t.length+0.38*area+v1t.reward*1.1+0.5*v1t.stolen
-0.65*vp.toHome[v1t.cell]-1.4*Math.min(22,Math.max(0,4-margin)):v1t.reward*1.1-1.4*vp.toEdge[v1t.cell]-1.3*v1t.headRisk;const vd=vp.items[vp.nearestItem[v1t.cell]];const v17=vd&&(v1t.picked&vd.bit)?0:vp.attraction[v1t.cell];
const hazardRank=vp.mazeControl?CFG.maze.hazardRank:16;const hazardCost=v1t.length?hazardRank*fz(vp,v1t,timeHome,false)*(v1t.length>3?1.5:1):0;v1t.rank=v1q+v17-hazardCost+(hazardCost?0:fa(v1t,timeHome,CFG.deepCapture.beamWeight));
const collected=v1t.picked!==v10.picked?vp.items[vp.itemAt[v1t.cell]]:null;if(depth<=itemHunt.steps&&v2l<itemHunt.trials&&v1t.length&&!hazardCost&&collected&&collected.rivalTime>Math.max(v1t.time,collected.ready)&&
v1t.deadline>timeHome+itemHunt.returnMargin&&(!pickup||v1t.rank>pickup.rank))pickup=v1t;v1t.selected=false;v2n.push(v1t)}}if(pickup){const until=Math.min(vn,performance.now()+tick*itemHunt.timeShare);
const v2o=f16(vp,pickup,until,itemHunt.returnMargin);v2l++;if(v2o&&!v2o.headRisk&&v2o.steps<=2*itemHunt.steps){const vd=vp.items[vp.itemAt[pickup.cell]];const bonus=vd.value*itemHunt.weight/(3+Math.ceil(v2o.time/2))**vp.tempo;
f1h(v2o,f1j(v2o)+bonus)}}if(depth===horizon||!v2n.length||depth===depths[stage]){const now=performance.now();const layers=depth-(depths[stage-1]??0);const keepGoing=depth<horizon&&v2n.length&&
vn-now>Math.max(0.7,(now-v2m)/layers*3);const quota=keepGoing?Math.max(4,Math.ceil(floodLimit*(extended?0.14:0.20))):floodLimit;v2k+=f1k(Math.min(quota,floodLimit-v2k));if(!keepGoing)break;
stage++;v2m=performance.now()}beam=f1e(v2n,Math.round(vk*search.widths[stage]),search.directionShare)}const v2f=fe(v23,v13,vg,goal);const v10=earlyReturn??v2f??fi(vg,v20)??(v1u>-Infinity?null:rescue??v27);
vm.previousPlan=null;return v10?f18(vp,v10,v1y,true,v10===v23?v12:undefined):null}
class MatchClient{async request(path,timeoutMs=CFG.timing.statusTimeout,body){const vf={signal:AbortSignal.timeout(Math.max(1,Math.ceil(timeoutMs)))};if(body){vf.method='POST';vf.headers={'Content-Type':'application/json','x-player-token':TOKEN};
vf.body=JSON.stringify(body)}const res=await fetch(API+'/game/'+GAME+path,vf);if(res.ok)return res.json();if(body){console.log('Lệnh move bị từ chối:',res.status,await res.text());
return null}const error=Object.assign(new Error('GET '+path+' trả về '+res.status),{status:res.status});await res.body?.cancel();throw error}async readStateBefore(vn){for(let attempt=0;attempt<2;attempt++){
const left=vn-performance.now();if(left<2)return null;try{return await this.request('/state',attempt?left:left*0.65)}catch(error){if(attempt||(error.status>=400&&error.status<500&&error.status!==408))throw error
}}return null}async sendMove(move,turn,vn){const path='/player/'+ME+'/move';const body=Array.isArray(move)?{directions:move}:{direction:move};let left=vn-performance.now();if(left<2)return null;
try{return await this.request(path,left,body)}catch(error){const beforeConnect=['ECONNREFUSED','EAI_AGAIN','ENETUNREACH','EHOSTUNREACH','UND_ERR_CONNECT_TIMEOUT'];if(!beforeConnect.includes(error.cause?.code??error.code))throw error;
left=vn-performance.now();if(left<6)throw error;const status=await this.request('/status',left/2);left=vn-performance.now();return status.status==='playing'&&status.currentTurn===turn&&left>=2
?this.request(path,left,body):null}}async run(){const timing=CFG.timing;const sleep=(ms)=>new Promise((resolve)=>setTimeout(resolve,ms));const practice=GAME==='local';let previousStatus,previousStart,sawPlaying=false,lastTurn=-1,submittedTurn=0;
let tick=timing.defaultTick,errors=0,lastError='';for(;;){const polledAt=performance.now();try{const statusTimeout=previousStatus==='playing'?Math.min(timing.statusTimeout,Math.max(12,tick*0.35)):timing.statusTimeout;
const{status,currentTurn,tickInterval,startedAt}=await this.request('/status',statusTimeout);if(!Number.isInteger(currentTurn)||currentTurn<0||!['waiting','playing','paused','finished'].includes(status)){
throw new Error('Dữ liệu trạng thái trận không hợp lệ.')}tick=fo(tickInterval);if(status==='finished'&&(!practice||sawPlaying)){console.log('Trận đã kết thúc ở lượt',currentTurn);return
}const newStart=startedAt&&previousStart&&startedAt!==previousStart;if(status==='waiting'||(practice&&newStart)){if(status==='waiting'&&previousStatus!=='waiting'){console.log('Đang chờ bấm Bắt đầu trong bộ luyện tập.')
}sawPlaying=false;lastTurn=-1;submittedTurn=0;vm.previousPlan=vm.openPlan=null}else if(status==='finished'&&previousStatus!=='finished'){console.log('Trận luyện tập cũ đã xong. Đang chờ tạo và bắt đầu trận mới.')
}previousStart=startedAt??previousStart;previousStatus=status;const playing=status==='playing';if(playing)sawPlaying=true;if(playing&&currentTurn!==lastTurn&&currentTurn+1>submittedTurn){
const actionStop=polledAt+tick*timing.turnWindow;const thinkStop=actionStop-Math.max(4,tick*timing.sendReserveShare);const v1=await this.readStateBefore(thinkStop-Math.min(8,tick*0.08));
if(Number.isInteger(v1?.turn)&&v1.turn>=currentTurn&&v1.turn!==lastTurn&&v1.turn+1>submittedTurn){lastTurn=v1.turn;const move=decide(v1,{tickInterval:tick,deadline:thinkStop});const accepted=move&&await this.sendMove(move,lastTurn,actionStop);
if(accepted){if(Number.isInteger(accepted.turn))submittedTurn=accepted.turn;console.log('Lượt',accepted.turn??lastTurn+1,'đi',move)}}}errors=0;lastError='';const poll=status==='finished'?timing.idlePoll:Math.min(playing?timing.maxPoll:timing.idlePoll,
Math.max(timing.minPoll,tick*(playing?timing.pollShare:0.5)));await sleep(Math.max(1,poll-(performance.now()-polledAt)))}catch(error){const message=practice&&error.cause?.code==='ECONNREFUSED'
?'Không kết nối được bộ luyện tập. Kiểm tra máy chủ và cổng trong API_URL.':error.message;if(message!==lastError)console.log('Lỗi:',message);lastError=message;errors=Math.min(5,errors+1);
const base=previousStatus==='playing'?Math.max(5,tick*0.07):100;await sleep(Math.min(timing.maxBackoff,base*2**(errors-1)))}}}}if(require.main===module){if(API&&GAME&&ME&&TOKEN)new MatchClient().run();
else{console.error('Thiếu API_URL, GAME_ID, PLAYER_ID hoặc PLAYER_TOKEN.');process.exitCode=1}}else if(process.env.BOT_TEST_EXPORTS==='1'){module.exports={CFG,decide,useOpenWater,moveTime,makeBoard,enemyReach,startRoute,advance,collectItem,
makeCaptureFlood,captureValue,MatchClient}}else module.exports={decide};
