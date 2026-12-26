'use strict';
const W=require('./normal.js'),O=require('../engine.js');
const assert=require('node:assert/strict');
function cmp(a,b){
 const m=Math.min(a.length,b.length);
 for(let i=0;i<m;i++)if(a[i]!==b[i])return a[i]<b[i]?-1:1;
 return a.length-b.length;
}
const stats={inputs:0,rounds:0,references:0,shifts:0,steps:0,edits:0,projections:0,lifts:0,splits:0,variants:0,rewrites:0};
const opts={verifySteps:true,path:false,maxColumns:500,maxSteps:500,maxNodes:500000};
function replay(w,P){
 let t=W.parse(P.seed);
 t.length-=P.deletions;
 for(const row of P.rounds){
    const r=O.expand(t,row.copies);
    assert.equal(row.column,t.length);
    assert.equal(row.root,r.root.column+1);
    t=r.result;
    assert.equal(t.length-row.take,row.trim);
    t.length=row.take;
    assert.equal(String(t.at(-1)),row.from);
    assert(BigInt(row.to)>0n&&BigInt(row.to)<=t.at(-1));
    t[t.length-1]=BigInt(row.to);
    stats.rounds++;
 }
 assert.deepEqual(t,w);
}
function native(s,n){
 const old=O.expand(s,n);
 assert.equal(W.expand(s,n),W.show(old.result));
 stats.references++;
 return old.result;
}
function run(s,mode='normal',seed=1){
 const input=W.parse(s);
 const out=W.normalize(s,{...opts,path:mode!=='fast'});
 const ans=W.parse(out.output);
 assert(cmp(input,ans)<=0);
 assert(W.isStandard(ans));
 assert.equal(out.standard,W.isStandard(s));
 assert.equal(out.steps===0,!cmp(input,ans));
 stats.edits+=out.steps;stats.splits+=out.stats.split;
 stats.projections+=out.steps-out.stats.sibling-out.stats.fold;
 stats.lifts+=out.stats.lift+out.stats.bridge;
 if(mode!=='fast')replay(ans,out.path);
 if(!out.standard){
   for(const shortcut of [false,true]){
     const b=W.normalize(s,{...opts,shortcuts:shortcut,relative:false});
     assert.equal(b.output,out.output,'alternative '+s+' '+[out.output,b.output].join(' != '));
     stats.variants++;
   }
 }
 if(s.length>1){
   const h=W.create().tables,A=h.encode(input),p=A.at(-1),v=input.at(-1);
   assert(h.sameTable(A,h.encode(h.decode(A))));
   const u=h.up(A,p),L=A.slice(0,-1);
   assert.equal(h.decode(L.concat([u])).at(-1),v+1n);
   if(v>1n)assert.equal(h.decode(L.concat([h.lower(A,p)])).at(-1),v-1n);
   if(mode!=='fast'){
     const after=native(s,1+seed%2);
     if(mode==='all'||mode==='deep'){
       const tests=mode==='deep'?[0,1,2,3]:[seed%2+1];
       for(const n of tests){
          const b=mode==='deep'?native(s,n):after;
          const std=W.normalize(b,opts);
          assert(cmp(W.parse(std.output),ans)<0,'descent '+s+' ['+n+'] '+std.output+' >= '+out.output);
          stats.steps++;
       }
       if(v>1n){
         const virtual=W.expand(s,1,true);
         const vout=W.normalize(virtual,opts);
         assert.equal(vout.output,out.output,'virtual '+s+' => '+virtual+' '+[vout.output,out.output].join(' != '));
         stats.shifts++;
         if(mode==='deep'){
           assert.equal(W.expand(virtual,2),W.expand(s,3));
           const b=W.normalize(virtual,{...opts,shortcuts:false});
           assert.equal(b.output,out.output,'fold-free '+s+' => '+virtual+' '+[b.output,out.output].join(' != '));
           stats.variants++;
         }
       }
     }
   }
 }
 stats.inputs++;
}
function safe(s,mode,seed){
 try{run(s,mode,seed)}catch(e){console.log('FAILED',s.join(','),stats);throw e}
}
function all(w,n,h,mode) {
 if(!n){safe(w,mode,stats.inputs);return}
 for(let i=1;i<=h;++i)all(w.concat(i),n-1,h,mode)
}
if(require.main===module){
 const [type='sample',mode='deep',a='5',b='8',c='900',v='5']=process.argv.slice(2);
 let seed=+v;
 function pick(h){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(h*seed/4294967296)}
 if(type==='all')all([1],+a-1,+b,mode);
 else if(type==='rand')for(let i=0;i<+c;i++){
   const w=[1];for(let j=1;j<+a;++j)w.push(1+pick(+b));safe(w,mode,seed);
 }else if(type==='sample'){
    for(const s of [[],[1],[1,1],[1,2,5,7],[1,3,4,3],[1,3,10,37],[1,3,10,29,36],[1,3,4,2,5,6,5],[1,3,10,38],[1,4,18,48,32],[1,3,4,2,5,7,12,16,12],[1,3,5,8],[1,1,2],[1,3,7],[1,4,6,4],[1,2,12,18]])safe(s,mode,seed);
 }else throw Error('sample / all / rand')
 console.log(type,mode,stats);
}
module.exports={run,cmp,replay,stats};
