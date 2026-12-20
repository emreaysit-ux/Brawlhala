'use strict';
/* Ledge Riot game server: serves the page, keeps the rooms and runs every online fight.
   Players only send button presses, so nobody can cheat by editing their own copy. */
const http=require('http'),fs=require('fs'),path=require('path'),zlib=require('zlib'),crypto=require('crypto');
const{WebSocketServer}=require('ws');

/* ---- the page, and the fight engine taken from that same page so the two always match ---- */
const raw=fs.readFileSync(path.join(__dirname,'index.html'),'utf8');
const a=raw.indexOf('/*SIM-START*/'),b=raw.indexOf('/*SIM-END*/');
if(a<0||b<0){console.error('index.html is not the online version of Ledge Riot');process.exit(1)}
const SIM=new Function(raw.slice(a,b)+';return SIM;')();
const html=Buffer.from(raw.replace('<html lang="en">','<html lang="en" data-online="1">')),gz=zlib.gzipSync(html,{level:9}),tag='"'+crypto.createHash('sha1').update(html).digest('hex').slice(0,16)+'"';

const rooms=new Map(),MAXROOMS=300,MAXCONN=800,perIp=new Map();
const server=http.createServer((q,r)=>{
  const u=(q.url||'/').split('?')[0];
  if(u==='/health'){r.writeHead(200,{'Content-Type':'application/json','Cache-Control':'no-store'});return r.end(JSON.stringify({ok:true,rooms:rooms.size,players:wss.clients.size}))}
  if(u==='/favicon.ico'){r.writeHead(204);return r.end()}
  if(u!=='/'&&u!=='/index.html'){r.writeHead(302,{Location:'/'});return r.end()}
  if(q.method!=='GET'&&q.method!=='HEAD'){r.writeHead(405);return r.end()}
  const h={'Content-Type':'text/html; charset=utf-8','Cache-Control':'no-cache',ETag:tag,Vary:'Accept-Encoding','X-Content-Type-Options':'nosniff'};
  if(q.headers['if-none-match']===tag){r.writeHead(304,h);return r.end()}
  const z=/\bgzip\b/.test(q.headers['accept-encoding']||'');if(z)h['Content-Encoding']='gzip';const body=z?gz:html;h['Content-Length']=body.length;
  r.writeHead(200,h);r.end(q.method==='HEAD'?undefined:body);
});
const wss=new WebSocketServer({server,path:'/play',maxPayload:2048,perMessageDeflate:false});

/* ---- helpers ---- */
const N=SIM.ROSTER.length,int=(v,lo,hi,d)=>Number.isInteger(v)&&v>=lo&&v<=hi?v:d,rnd=n=>crypto.randomInt(n);
const cleanName=v=>(typeof v==='string'?v:'').normalize('NFC').replace(/[\p{C}\p{Zl}\p{Zp}]/gu,'').replace(/\s+/g,' ').trim().slice(0,12).trim()||'Player';
const AB='BCDFGHJKLMNPQRSTVWXZ';
const newCode=()=>{let c;do{c='';for(let i=0;i<4;i++)c+=AB[rnd(AB.length)]}while(rooms.has(c));return c};
const send=(ws,o)=>{if(ws&&ws.readyState===1)ws.send(typeof o==='string'?o:JSON.stringify(o))};
const on=r=>r.pl.filter(p=>p.ws);
const all=(r,o)=>{const s=JSON.stringify(o);for(const p of r.pl)if(p.ws)send(p.ws,s)};
function tell(r){const pl=r.pl.map(p=>({id:p.id,n:p.name,c:p.c,on:!!p.ws,h:p.id===r.host?1:0}));
  const tr=tourView(r);for(const p of r.pl)if(p.ws)send(p.ws,{k:'room',code:r.code,you:p.id,pub:r.pub,pl,opt:r.opt,play:!!r.w,tr,auto:r.auto?Math.max(0,Math.ceil((r.auto-Date.now())/1000)):0})}

/* ---- rooms ---- */
function makeRoom(pub){const r={code:newCode(),pub:pub?1:0,pl:[],host:0,ids:1,opt:{stage:-1,stocks:3,cpu:0,lv:1,mode:0},tr:null,w:null,tick:0,acc:0,crit:[],auto:0,last:-1,born:Date.now(),idle:0};rooms.set(r.code,r);return r}
function enter(ws,r,m){
  const p={id:r.ids++,name:cleanName(m.name),c:int(m.c,0,N-1,0),ws,tok:crypto.randomBytes(12).toString('hex'),q:[],mask:0,ack:0,dry:0,slack:99,slot:-1,gone:0,away:0};
  if(!r.pl.some(x=>x.id===r.host))r.host=p.id;
  r.pl.push(p);ws.r=r;ws.p=p;send(ws,{k:'in',code:r.code,tok:p.tok,id:p.id});timer(r);tell(r)}
function timer(r){ // quick-match rooms start by themselves once two people are in
  if(!r.pub)return;const n=on(r).length;
  if(r.w||n<2)r.auto=0;else if(!r.auto)r.auto=Date.now()+(r.last<0?12000:20000);else if(n===5)r.auto=Math.min(r.auto,Date.now()+6000)}
function leave(p,r,quit){
  if(p.ws){p.ws.r=p.ws.p=null;p.ws=null}
  if(!r.pl.includes(p))return;
  const entrant=r.tr&&!r.tr.done&&r.tr.ent.some(e=>e.id===p.id);
  if(((r.w&&p.slot>=0)||entrant)&&!quit){p.gone=Date.now();p.mask=0;p.q.length=0;all(r,{k:'note',t:'drop',n:p.name})} // 15 seconds to come back
  else{if(r.w&&p.slot>=0){forfeit(r,p);all(r,{k:'note',t:'left',n:p.name})}r.pl.splice(r.pl.indexOf(p),1)}
  if(r.host===p.id||!r.pl.some(x=>x.id===r.host)){const h=on(r)[0]||r.pl[0];if(h)r.host=h.id}
  if(!r.pl.length){rooms.delete(r.code);return}
  timer(r);tell(r)}
function forfeit(r,p){const f=r.w.fs[p.slot];p.slot=-1;if(!f||f.out)return;f.stocks=0;f.st='dead';f.t=0;f.m=null;f.frz=0;f.stun=0}
/* ---- tournaments: eight places, people first and computers in the rest. One match at a time; everyone else watches. ---- */
const cap=r=>r.opt.mode===1?8:5;
function tourStart(r){
  const ps=on(r).slice(0,8);for(const p of r.pl.slice())if(!p.ws)r.pl.splice(r.pl.indexOf(p),1);
  if(r.w||!ps.length)return;
  const ent=ps.map(p=>({id:p.id,n:p.name,c:p.c,cpu:0})),used=new Set(ent.map(e=>e.c));let k=1;
  while(ent.length<8){let c;do c=rnd(N);while(used.has(c)&&used.size<N);used.add(c);ent.push({id:0,n:'CPU '+(k++),c,cpu:1})}
  for(let i=7;i>0;i--){const j=rnd(i+1);[ent[i],ent[j]]=[ent[j],ent[i]]}
  r.tr={ent,res:[[-1,-1,-1,-1],[-1,-1],[-1]],cur:null,next:Date.now()+7000,done:0,champ:-1,n:(r.tr?r.tr.n:0)+1};r.auto=0;tell(r)}
function tourView(r){const t=r.tr;if(!t)return null;return{ent:t.ent.map(e=>({n:e.n,c:e.c,cpu:e.cpu,id:e.id})),res:t.res,cur:t.cur,done:t.done,champ:t.champ,n:t.n,next:t.done||t.cur?0:Math.max(0,Math.ceil((t.next-Date.now())/1000))}}
const side=(t,rd,m,j)=>rd===0?m*2+j:t.res[rd-1][m*2+j];
function nextMatch(t){for(let rd=0;rd<3;rd++)for(let m=0;m<t.res[rd].length;m++)if(t.res[rd][m]<0){const a=side(t,rd,m,0),b=side(t,rd,m,1);if(a>=0&&b>=0)return{rd,m,a,b}}return null}
function tourWin(r,mt,e){const t=r.tr;t.res[mt.rd][mt.m]=e;t.cur=null;if(mt.rd===2){t.done=1;t.champ=e}t.next=Date.now()+(t.done?0:mt.live?9000:2600);tell(r)}
function tourTick(r,now){const t=r.tr;if(!t||t.done||r.w||t.cur||now<t.next)return;const mt=nextMatch(t);if(!mt)return;
  const here=e=>{const x=t.ent[e];return x.cpu?1:r.pl.some(p=>p.id===x.id)?2:0},ha=here(mt.a),hb=here(mt.b);
  if(ha<2&&hb<2){/* no person in it: a quick result so the bracket keeps moving */tourWin(r,mt,!ha&&hb?mt.b:!hb&&ha?mt.a:rnd(2)?mt.a:mt.b);return}
  if(!ha||!hb){tourWin(r,mt,ha?mt.a:mt.b);return} // walkover: the other person has left
  let stage=r.opt.stage;if(stage<0)do stage=rnd(5);while(stage===r.last);r.last=stage;
  const es=[t.ent[mt.a],t.ent[mt.b]],fighters=es.map(e=>e.cpu?{c:e.c,ai:r.opt.lv}:{c:e.c});
  for(const p of r.pl)p.slot=-1;
  es.forEach((e,i)=>{if(e.cpu)return;const p=r.pl.find(x=>x.id===e.id);p.slot=i;p.q.length=0;p.mask=0;p.ack=0;p.dry=0;p.slack=99});
  t.cur={rd:mt.rd,m:mt.m,a:mt.a,b:mt.b};
  r.cfg={stage,fighters,stocks:r.opt.stocks,seed:rnd(2**31-2)+1,count:190};r.names=es.map(e=>e.n);r.w=SIM.create(r.cfg);r.tick=0;r.acc=0;r.crit=[];r.mid=r.mid?r.mid+1:1;r.at=process.hrtime.bigint();
  for(const p of r.pl)if(p.ws)send(p.ws,{k:'begin',cfg:r.cfg,names:r.names,slot:p.slot,spec:p.slot<0?1:0,mid:r.mid,rd:mt.rd});
  tell(r)}
function start(r){
  if(r.opt.mode===1&&!r.pub){if(!r.tr||r.tr.done)tourStart(r);return}
  r.tr=null;
  const ps=on(r).slice(0,5);for(const p of r.pl.slice())if(!p.ws)r.pl.splice(r.pl.indexOf(p),1);
  if(r.w||!ps.length)return;
  const cpu=Math.min(r.opt.cpu,5-ps.length);if(ps.length+cpu<2)return;
  let stage=r.opt.stage;if(stage<0)do stage=rnd(5);while(stage===r.last);r.last=stage;
  const fighters=ps.map(p=>({c:p.c})),used=new Set(fighters.map(f=>f.c)),names=ps.map(p=>p.name);
  for(let i=0;i<cpu;i++){let c;do c=rnd(N);while(used.has(c)&&used.size<N);used.add(c);fighters.push({c,ai:r.opt.lv});names.push(cpu>1?'CPU '+(i+1):'CPU')}
  for(const p of r.pl)p.slot=-1;
  ps.forEach((p,i)=>{p.slot=i;p.q.length=0;p.mask=0;p.ack=0;p.dry=0;p.slack=99});
  r.cfg={stage,fighters,stocks:r.opt.stocks,seed:rnd(2**31-2)+1,count:190};r.names=names;r.w=SIM.create(r.cfg);r.tick=0;r.acc=0;r.crit=[];r.auto=0;r.mid=r.mid?r.mid+1:1;r.at=process.hrtime.bigint();
  for(const p of ps)send(p.ws,{k:'begin',cfg:r.cfg,names,slot:p.slot,mid:r.mid});
  tell(r)}
function finish(r){
  const w=r.w,left=w.fs[w.winner],t=r.tr&&r.tr.cur?r.tr:null;all(r,{k:'over',mid:r.mid,win:w.winner,names:r.names,st:SIM.save(w),lone:left?0:1,tour:t?{rd:t.cur.rd,champ:t.cur.rd===2?1:0}:0});
  if(t)tourWin(r,{rd:t.cur.rd,m:t.cur.m,live:1},w.winner===1?t.cur.b:t.cur.a);
  r.w=null;const now=Date.now();for(const p of r.pl.slice()){p.slot=-1;p.q.length=0;if(!p.ws&&!(r.tr&&!r.tr.done&&p.gone&&now-p.gone<15000))r.pl.splice(r.pl.indexOf(p),1)}
  if(!r.pl.length){rooms.delete(r.code);return}if(!r.pl.some(x=>x.id===r.host))r.host=r.pl[0].id;timer(r);tell(r)}

/* ---- the fight clock: 60 steps and 30 updates a second ---- */
function stepRoom(r){
  const w=r.w,inp=[0,0,0,0,0];
  for(const p of r.pl){if(p.slot<0)continue;
    if(p.q.length){p.dry=0;let m=p.q.shift();p.ack=(p.ack+1)&65535;
      if(p.q.length<p.slack)p.slack=p.q.length;
      if(p.q.length>14||(r.tick%90===89&&p.slack>2)){m|=p.q.shift();p.ack=(p.ack+1)&65535}
      p.mask=m}
    else if(++p.dry>24||p.away)p.mask=0;
    if(r.tick%90===89)p.slack=99;
    inp[p.slot]=p.mask}
  SIM.step(w,inp);r.tick++;
  for(const e of w.ev)if(e.k==='ko'||e.k==='go'||e.k==='end')r.crit.push(e);
  if(r.tick%2===0){const st=JSON.stringify(SIM.save(w)),cr=r.crit.length?JSON.stringify(r.crit):'0';r.crit=[];
    for(const p of r.pl){if((p.slot<0&&!r.tr)||!p.ws||p.ws.readyState!==1)continue;
      if(p.ws.bufferedAmount<65536)p.ws.send(`{"k":"s","a":${p.slot<0?0:p.ack},"n":${r.tick},"e":${cr},"d":${st}}`);
      else if(cr!=='0')p.ws.send(`{"k":"e","e":${cr}}`)}}
  if(w.phase==='end'&&w.pt>125)finish(r)}
const STEP=1e9/60;
setInterval(()=>{const now=process.hrtime.bigint();
  for(const r of rooms.values()){if(!r.w)continue;
    r.acc+=Number(now-r.at);r.at=now;if(r.acc>STEP*12)r.acc=STEP*12;
    try{while(r.w&&r.acc>=STEP){r.acc-=STEP;stepRoom(r)}}
    catch(e){console.error('room',r.code,e);r.w=null;all(r,{k:'err',m:'That match hit a problem and was stopped.',back:1});tell(r)}}},5);
setInterval(()=>{const now=Date.now();
  for(const r of [...rooms.values()]){
    for(const p of r.pl.slice())if(!p.ws&&p.gone&&now-p.gone>15000){if(r.w&&p.slot>=0)forfeit(r,p);r.pl.splice(r.pl.indexOf(p),1);all(r,{k:'note',t:'left',n:p.name});if(!r.pl.some(x=>x.id===r.host)&&r.pl.length)r.host=(on(r)[0]||r.pl[0]).id;tell(r)}
    if(!r.pl.length){rooms.delete(r.code);continue}
    if(r.auto&&now>=r.auto){r.auto=0;start(r)}
    if(r.tr){tourTick(r,now);const t=r.tr;if(t&&!t.cur&&!t.done){const s=Math.max(0,Math.ceil((t.next-now)/1000));if(s!==t.sec){t.sec=s;tell(r)}}}
  }},250);
setInterval(()=>{for(const ws of wss.clients){if(!ws.live){ws.terminate();continue}ws.live=false;try{ws.ping()}catch(e){}}},15000);

/* ---- messages ---- */
const ON={
  create(ws,m){if(ws.r)return;if(rooms.size>=MAXROOMS)return send(ws,{k:'err',m:'The server is full. Try again in a minute.'});enter(ws,makeRoom(0),m)},
  join(ws,m){if(ws.r)return;const r=rooms.get(String(m.code||'').toUpperCase().slice(0,4));if(!r)return send(ws,{k:'err',m:'No room has that code. Check it with your friend.'});if(r.pl.length>=cap(r))return send(ws,{k:'err',m:'That room is full.'});enter(ws,r,m)},
  quick(ws,m){if(ws.r)return;let b=null;for(const r of rooms.values())if(r.pub&&!r.w&&r.pl.length<5&&on(r).length&&(!b||r.born<b.born))b=r;if(!b){if(rooms.size>=MAXROOMS)return send(ws,{k:'err',m:'The server is full. Try again in a minute.'});b=makeRoom(1)}enter(ws,b,m)},
  re(ws,m){if(ws.r)return;const r=rooms.get(String(m.code||'')),p=r&&r.pl.find(x=>x.tok===m.tok);if(!p)return send(ws,{k:'lost'});
    if(p.ws){const o=p.ws;o.r=o.p=null;p.ws=null;try{o.close()}catch(e){}}
    p.ws=ws;p.gone=0;p.away=0;p.q.length=0;p.mask=0;ws.r=r;ws.p=p;send(ws,{k:'in',code:r.code,tok:p.tok,id:p.id,re:1});
    if(r.w&&p.slot>=0){p.ack=0;send(ws,{k:'begin',cfg:r.cfg,names:r.names,slot:p.slot,mid:r.mid,re:1,d:SIM.save(r.w)})}
    else if(r.w&&r.tr)send(ws,{k:'begin',cfg:r.cfg,names:r.names,slot:-1,spec:1,mid:r.mid,re:1,rd:r.tr.cur?r.tr.cur.rd:0,d:SIM.save(r.w)});all(r,{k:'note',t:'back',n:p.name});timer(r);tell(r)},
  set(ws,m){if(!ws.r)return;ws.p.c=int(m.c,0,N-1,ws.p.c);if(m.name!==undefined)ws.p.name=cleanName(m.name);tell(ws.r)},
  opt(ws,m){const r=ws.r;if(!r||r.pub||r.host!==ws.p.id||r.w)return;const o=r.opt;o.stage=int(m.stage,-1,4,o.stage);o.stocks=int(m.stocks,1,5,o.stocks);o.cpu=int(m.cpu,0,4,o.cpu);o.lv=int(m.lv,0,2,o.lv);if(!(r.tr&&!r.tr.done)){const md=int(m.mode,0,1,o.mode);if(md!==o.mode){o.mode=md;r.tr=null}}tell(r)},
  start(ws){const r=ws.r;if(!r||r.pub||r.host!==ws.p.id)return;start(r)},
  away(ws,m){if(ws.p){ws.p.away=m.v?1:0;ws.p.mask=0}},
  leave(ws){if(ws.r)leave(ws.p,ws.r,true)},
  p(ws,m){send(ws,{k:'p',t:typeof m.t==='number'?m.t:0})}
};
wss.on('connection',(ws,q)=>{
  const ip=String(q.headers['x-forwarded-for']||q.socket.remoteAddress||'').split(',')[0].trim(),n=(perIp.get(ip)||0)+1;
  if(wss.clients.size>MAXCONN||n>24){ws.close(1013);return}
  perIp.set(ip,n);ws.live=true;ws.r=ws.p=null;ws.bud=60;ws.bt=Date.now();try{ws._socket.setNoDelay(true)}catch(e){}
  ws.on('pong',()=>{ws.live=true});ws.on('error',()=>{});
  ws.on('message',(d,bin)=>{ws.live=true;
    if(bin){ // button presses: first sequence number, then one 16-bit mask per step
      const p=ws.p;if(!p||!ws.r||!ws.r.w||p.slot<0||d.length<4||d.length>260||d.length%2)return;
      const seq=d.readUInt16LE(0),want=(p.ack+p.q.length)&65535;let skip=(want-seq)&65535;if(skip>32767){p.ack=(p.ack+65536-skip)&65535;skip=0}
      for(let i=2+skip*2;i<d.length&&p.q.length<60;i+=2)p.q.push(d.readUInt16LE(i)&511);return}
    const now=Date.now();ws.bud=Math.min(60,ws.bud+(now-ws.bt)*.02);ws.bt=now;if(ws.bud<1)return;ws.bud--;
    let m;try{m=JSON.parse(d.toString())}catch(e){return}if(!m||typeof m!=='object'||typeof m.k!=='string'||!Object.prototype.hasOwnProperty.call(ON,m.k))return;
    try{ON[m.k](ws,m)}catch(e){console.error(m.k,e)}});
  ws.on('close',()=>{const c=(perIp.get(ip)||1)-1;c>0?perIp.set(ip,c):perIp.delete(ip);if(ws.r)leave(ws.p,ws.r,false)});
});
const PORT=process.env.PORT||10000;
server.listen(PORT,'0.0.0.0',()=>console.log('Ledge Riot is running on port '+PORT));
process.on('SIGTERM',()=>{for(const ws of wss.clients)try{ws.close(1012)}catch(e){}server.close(()=>process.exit(0));setTimeout(()=>process.exit(0),2000).unref()});
