'use strict';
const W=require('./normal.js'),assert=require('node:assert/strict');
const args=process.argv.slice(2);
let seed=Number(args[0]||6143);
const n=+args[1]||3000,rand=N=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed*N/4294967296)};
function sample(){
 let w=[1n,BigInt(1+rand(65))];
 for(let j=2,m=3+rand(7);j<m;j++){
  const v=rand(3)?w.at(-1):w[rand(j)];
  let b=rand(4)?v*BigInt(1+rand(5)):1n;
  if(b>10000n)b=v;
  w.push(b+BigInt(rand(40)))
 }
 return w;
}
let checked=0,limited=0;
for(let i=0;i<n;i++){
 const s=sample();
 try{
   const A=W.create({maxNodes:40000,sparse:false,verifySteps:true,maxColumns:60,maxSteps:130,path:false});
   const B=W.create({sparse:true,verifySteps:true,maxColumns:60,maxSteps:130,path:false});
   const x=A.tables.encode(s),y=B.tables.encode(s);
   assert.deepEqual(y,x);
   assert.deepEqual(B.tables.decode(x),s);
   const count=rand(3);
   const u=A.expand(s,count),v=B.expand(s,count);
   assert.equal(v,u);
   const normal=A.normalize(s);
   assert.deepEqual(B.normalize(s),normal);
   checked++;
 }catch(e){
   if(/预算|改写次数/.test(e.message)){limited++;continue}
   console.log('case',i,s.join(','));throw e
 }
}
console.log({n,checked,limited,seed});
