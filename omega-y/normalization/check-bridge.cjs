'use strict';
const C=require('./bridge.js'),W=require('./normal.js'),O=require('../engine.js'),
 Y=require('../../y1/normalization/normal.js'),Yraw=require('../../y1/engine.js'),
 V=require('./verify.js'),assert=require('node:assert/strict');
const argv=process.argv.slice(2);
const opts={maxColumns:240,maxSteps:2000,path:false};
const stats={tried:0,common:0,outside:0,omega:0,one:0,identity:0,paths:0,expanded:0,limited:0,peak:0};
let seed=Number(argv[4]||119);
const rand=n=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return Math.floor(seed*n/4294967296)};
function round(w,from,also=false){
 const r=C.convert(w,from,opts);
 assert.equal(r.output,from==='1-Y'?r.omega:r.one);
 assert.equal(r.rankImage,r.one);
 assert.equal(r.sourceForm,from==='1-Y'?Y.normalize(w,opts).output:W.normalize(w,opts).output);
 assert.equal(Y.normalize(r.omega,opts).output,r.one);
 assert(W.isStandard(r.omega));assert(Y.isStandard(r.one));
 assert.equal(C.toOne(r.omega,opts),r.one);
 assert.equal(C.toOmega(r.one,opts),r.omega);
 if(also&&W.parse(r.one)[1]<=5n)assert.equal(C.toOmega(r.one,{...opts,numeric:true}),r.omega);
 if(r.omega===r.one)stats.identity++;
 if(from==='ω-Y')stats.omega++;else stats.one++;
 stats.peak=Math.max(stats.peak,r.stats.peak);
 return r;
}
function physical(w){
 const low=C.common(w,opts).low;
 const m=O.build(w);
 assert.equal(low,m.rows.every(row=>row.length<=2));
 if(!low){
   stats.outside++;
   assert.throws(()=>C.toOne(w),/超出对应范围/);
   const b=W.parse(W.normalize(w,opts).output);
   assert(b.length>1&&b[1]>=4n);
   return;
 }
 stats.common++;
 const r=round(w,'ω-Y',w.length<6);
 assert.equal(V.standard(w).status,r.standard?'yes':'no');
 assert.equal(V.replay(W.parse(r.omega),r.path).status,'yes');stats.paths++;
 if(!w.length)return;
 for(const k of [0,1,2,3]){
   const a=O.expand(w,k).result,b=Yraw.expand(w,k).result;
   assert.deepEqual(a,b);
   assert.equal(W.expand(w,k),W.show(a));
   assert.equal(Y.expand(w,k),W.show(a));
   assert(C.common(a).low);
   stats.expanded++;
 }
}
function run(s,mode){
 stats.tried++;
 try{
  const w=W.parse(s);
  if(mode==='one')round(w,'1-Y',w[1]<=5n&&w.length<=5);
  else physical(w);
 }catch(e){
   if(/预算|改写次数|计算量超过|中间式超过|山脉节点超过|展开结果超过/.test(e.message)&&argv[5]!=='strict'){
     stats.limited++;if(stats.limited<4)console.log('limit',String(s),e.message);return;
   }
   console.log('FAIL',W.show(s),mode,seed,stats);throw e;
 }
}
function generate(w,n,h){
 run(w,'physical');
 if(n>0)for(let i=1;i<=h;i++)generate(w.concat(i),n-1,h);
}
const mode=argv[0]||'sample';
if(mode==='all'){run([]);generate([1],Number(argv[1])-1,Number(argv[2]))}
else if(mode==='sample'){
 for(const s of [[],[1],[1,1],[1,1,4],[1,2,5],[1,2,6],[1,3,10,37],[1,3,10,38],[1,3,10,29,36],[1,3,4,2,5,6,5],[1,3,4,2,5,7,12,16,12],[1,3,4,3],[1,4],[1,4,5,10,4],[1,2,5,7]])run(s,'physical');
 for(const s of [[1,4],[1,5],[1,4,5,6],[1,4,11,3,10,29,36],[1,4,16,64,256],[1,6,7,8],[1,4,5,10,4],[1,3,10,37],[1,4,20,129,140]])run(s,'one');
}else{
 const n=+argv[1],width=+argv[2],bound=+argv[3];
 for(let i=0;i<n;i++){
  const a=[1];for(let j=1,k=2+rand(width-1);j<k;j++)a.push(1+rand(bound));
  if(mode==='desc'){
    let w=W.parse(W.expand([1,4],1+rand(bound)));
    for(let j=1;j<width&&w.length;j++){
      const x=O.expand(w,rand(3)).result;
      if(!x.length||x.length>20)break;w=x;
    }
    run(w,mode);
  }else run(a,mode);
 }
}
console.log(mode,stats);
