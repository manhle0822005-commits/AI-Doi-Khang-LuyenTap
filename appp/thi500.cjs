'use strict';
const fs=require('node:fs'),path=require('node:path'),Module=require('node:module');
const presets=require('./maps-4-anh-40.json');
function build(code){
  function edit(old,value){if(code.split(old).length!==2)throw Error('Server khong tuong thich: '+old);code=code.replace(old,()=>value);}
  edit('var Kn = {','xo.push(...'+JSON.stringify(presets)+');\nvar Kn = {');
  edit('maxTurns: e.maxTurns ?? Kn.maxTurns','maxTurns: /^anh40-[1-4]$/.test(e.preset) ? 500 : e.maxTurns ?? Kn.maxTurns');
  edit('this.state = p),','this.state = p),\n        (p.match500 = /^anh40-[1-4]$/.test(e.preset)),');
  edit('e.turn % i.everyTurns !== 0','(e.match500 ? (e.turn < 150 || (e.turn-150)%i.everyTurns !== 0) : e.turn % i.everyTurns !== 0)');
  edit('h = e.rules.itemWarnTurns ?? 2','h = e.match500 && e.turn === 150 ? 0 : e.rules.itemWarnTurns ?? 2');
  edit('e.use(yo.default.static(h, { index: !1 }))',`e.get("/assets/kit-B2C55_9C.js",(req,res)=>{
    const js=V$.default.readFileSync(G$.default.join(h,"assets","kit-B2C55_9C.js"),"utf8")
      .replace("maxTurns:300","maxTurns:500")
      .replace("me(o.value?.currentTurn??0),1),P(\\"span\\",V4,\\"trên \\"+me(o.value?.maxTurns??\\"\\"),1)", "me(Math.max(0,(o.value?.maxTurns??500)-(o.value?.currentTurn??0))),1),P(\\"span\\",V4,\\"lượt còn lại\\",1)");
    res.set("Cache-Control","no-store").type("application/javascript").send(js);
  }), e.use(yo.default.static(h, { index: !1 }))`);
  return code;
}
module.exports=build;
if(require.main===module){
  const file=path.join(__dirname,'server.js'), server=new Module(file,module);
  server.filename=file;server.paths=Module._nodeModulePaths(__dirname);process.argv[1]=file;
  server._compile(build(fs.readFileSync(file,'utf8')),file);
}
