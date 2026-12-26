/* Independent return-pair test. The source of the word may be the
 * original mountain engine or the compressed integer parser. The
 * recognition step does not call locate(), up(), change() or expand().
 */
'use strict';
const U=require('./normal.js'),T=U.tables;
const floor=(A,i,h)=>{
  if(!h)return 0;
  const k=T.tier(h);
  for(let r=Math.min(T.rootOfRow(h),i);r>=0;--r){
    const p=T.key(k,r);
    if(r===i||A[i][r]>=p)return p;
  }
  return k?T.key(BigInt(k)-1n,i):0;
};
function compareImage(A,r,i,src,cur){
  const d=i-r;
  const shift=z=>T.rootOfRow(z)<r?z:
    T.key(T.tier(z),T.rootOfRow(z)+d);
  for(let t=src.length-1;t>=r;t--){
    const h=shift(src[t]);
    if(h!==cur[t+d])return h<cur[t+d]?-1:1;
  }
  const h=shift(src[r]);
  for(let t=i-1;t>=r;--t){
    const x=floor(A,t,h), v=x<A[i][t]?x:A[i][t];
    if(v!==cur[t])return v<cur[t]?-1:1;
  }
  for(let t=r-1;t>=0;t--)if(src[t]!==cur[t])return src[t]<cur[t]?-1:1;
  return 0;
}
function obstruction(A){
  for(let i=1;i+1<A.length;i++)for(let r=0;r<i;r++){
    if(!A[r].every((v,j)=>v===A[i][j]))continue;
    for(let t=1;i+t<A.length;t++){
      const b=compareImage(A,r,i,A[r+t],A[i+t]);
      if(b<0)return {r,i,x:i+t};
      if(b>0)break;
    }
  }
  return null;
}
function intrinsic(src){
  const A=T.encode(U.parse(src));
  return !obstruction(A);
}
module.exports={intrinsic,obstruction,compareImage};
if(require.main===module){
  const assert=require('node:assert/strict'),Y=require('../engine.js');
  const [size=6,range=10,count=10000,init=116803]=process.argv.slice(2).map(Number);
  let n=0,good=0,bad=0,generated=0,origin=0,seed=init;
  const rand=k=>Math.floor((seed=Math.imul(seed,1664525)+1013904223>>>0)/2**32*k);
  function test(a,native=false,known=false){
    const A=T.encode(a),g=T.locate(A),r=obstruction(A);
    assert.equal(!r,!g,'scan disagreement on '+String(a));
    if(g){
      assert(T.fromRaisedPrefix(A,g.f,g),'not reachable '+String(a));
      bad++;
    }else good++;
    if(native){
      const status=Y.checkStandard(a).status;
      if(status!=='unknown'){
        assert.equal(status==='standard',!r,'native disagreement on '+String(a));
        origin++;
      }
    }
    if(known){assert(!r);generated++}
    n++;
  }
  function rec(a){
    test(a);
    if(a.length>=size)return;
    for(let k=1;k<=range;k++)rec(a.concat(BigInt(k)));
  }
  rec([1n]);
  for(let i=0;i<count;i++){
    const a=[1n,...Array.from({length:3+rand(11)},()=>1n+BigInt(rand(64)))];
    test(a,true);
    let w=[1n,BigInt(2+rand(6))];
    for(let k=0;k<8&&w.length>1;k++){
      let t=Y.expand(w,1+rand(4)).result.slice(0,16);
      if(t.length>3&&rand(3)===0)t=t.slice(0,2+rand(t.length-1));
      if(t.at(-1)>1n&&rand(3)===0)t[t.length-1]=BigInt(1+rand(Number(t.at(-1))));
      test(t,false,true);w=t;
    }
  }
  console.log({size,range,n,good,bad,origin,generated,init});
}
