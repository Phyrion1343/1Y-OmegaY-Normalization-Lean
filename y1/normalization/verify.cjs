/* Reproduce with node y1/normalization/verify.cjs [basic|exhaustive|single|multilayer|accelerated] [size] [seed]
 * Uses the original independent mountain engine and the earlier finite BMS normalizer.
 * These checks are regression tests, not a proof of the general rank identity.
 */
'use strict';
const assert=require('node:assert/strict');
const U=require('./normal.js'), Y=require('../engine.js'), T=U.tables;
const args=process.argv.slice(2), mode=args[0]||'basic';
const W=mode==='single' ? require('./finite-reference.cjs') : null;
const seed0=Number(args[2]||7950641)>>>0;
let seed=seed0;
const rand=k=>Math.floor((seed=Math.imul(1664525,seed)+1013904223>>>0)/2**32*k);
const options={maxSteps:20000,maxColumns:1200,verifySteps:mode!=='multilayer',shortcuts:false};
const counts={inputs:0,already:0,changed:0,actions:0,classic:0,paths:0,rounds:0,expand:0,
  inputChecks:0,virtual:0,descent:0,dual:0,oneLayer:0,severalLayers:0,skippedNative:0,limits:0};
const stats={}, largest={};
const cmp=(a,b)=>{
  for(let i=0;i<a.length&&i<b.length;i++)if(a[i]!==b[i])return a[i]<b[i]?-1:1;
  return a.length===b.length?0:a.length<b.length?-1:1;
};
const parse=U.parse;
const str=s=>s.join(',')||'∅';
const replay=(path,goal)=>{
  let s=parse(path.seed);
  for(let k=0;k<path.deletions;k++)s=Y.expand(s,0).result;
  for(const c of path.rounds){
    assert.equal(s.length,c.column);
    const p=Y.expand(s,c.copies);
    assert.equal(p.root.column+1,c.root);
    assert.equal(p.result.length,c.trim+c.take);
    s=p.result.slice(0,c.take); // each omitted entry is one zero-copy deletion
    assert.equal(String(s.at(-1)),c.from);
    const gap=BigInt(c.lowerings);
    assert(gap>=0n);
    assert.equal(BigInt(c.from)-gap,BigInt(c.to));
    for(let j=0n;j<gap;j++){
      const old=s;
      s=Y.expand(s,1).result.slice(0,s.length);
      assert.equal(s.length,old.length);
      assert.equal(s.at(-1),old.at(-1)-1n);
      assert.equal(cmp(s.slice(0,-1),old.slice(0,-1)),0);
    }
    assert.equal(String(s.at(-1)),c.to);
    counts.rounds++;
  }
  assert.equal(str(s),goal);
  counts.paths++;
};
function nativeDiagram(b,n){
  const a=Array.from({length:n},(_,j)=>Array(j).fill(0));
  for(const [k,l] of b.layers.entries())for(const p of l.parents){
    const root=[];
    for(let i=0;i<n;i++){
      const j=p[i];root[i]=j<0?i:root[j];
      if(j<0)continue;
      const label=T.key(k,root[i]);
      for(let h=j;h>=0;h=p[h])a[i][h]=label;
    }
  }
  return a;
}
function checkOne(s,detail=1){
  const z=U.normalize(s,options), w=parse(z.output), n=s.length;
  counts.inputs++;counts[z.standard?'already':'changed']++;counts.actions+=z.steps;
  if(z.steps>(largest.steps||0))Object.assign(largest,{input:z.input,steps:z.steps,peak:z.peak});
  for(const [k,v] of Object.entries(z.stats))stats[k]=(stats[k]||0)+v;
  assert.equal(cmp(w,s)>=0,true);
  assert.equal(z.input,str(s));
  assert.equal(z.standard,z.output===str(s));
  assert.equal(U.isStandard(s),z.standard);
  assert(U.isStandard(w));
  if(!z.standard)assert.equal(U.normalize(w,{path:false}).output,z.output);
  const a=T.encode(s);
  assert.equal(cmp(T.decode(a),s),0);
  if(n>1){
    const v=s.slice();v[n-1]++;
    assert.equal(T.cmp(T.up(a,a[n-1]),T.encode(v)[n-1]),0);
  }
  if(detail){
    const b=Y.build(s);
    if(n)counts[b.layers.length===1?'oneLayer':'severalLayers']++;
    assert(T.sameTable(a,nativeDiagram(b,n)));
    const check=Y.checkStandard(s);
    if(check.status==='unknown')throw Error(check.reason);
    assert.equal(check.status,z.standard?'standard':'nonstandard');
    counts.inputChecks++;
    replay(z.path,z.output);
    if(W){
      assert(b.layers.length===1);
      assert.equal(Y.build(w).layers.length,1);
      const old=t=>W.norm(W.fromWord(t.map(Number)));
      assert.equal(W.compare(old(w),old(s)),0);
      counts.classic++;
    }
  }
  if(!n)return;
  const m=1+rand(3);
  const turn=T.unfold(a,m), d=T.decode(turn);
  if(detail){
    const e=Y.expand(s,m);
    assert.equal(cmp(d,e.result),0);
    assert(T.sameTable(turn,nativeDiagram(Y.build(e.result),d.length)));
    counts.expand++;
  }
  if(!z.standard&&detail>=0){
    if(s.at(-1)>1n){
      const b=T.unfold(a,1,true);
      assert(T.sameTable(T.unfold(b,2),T.unfold(a,3)));
      const v=U.normalize(T.decode(b),{...options,path:false});
      assert.equal(v.output,z.output,'virtual copy changed normal form for '+str(s)+'\n'+z.output+'\n'+v.output);
      counts.virtual++;
    }
    const c=U.normalize(T.decode(T.unfold(a,1)),{...options,path:false});
    assert(cmp(parse(c.output),w)<0,'descent failed at '+str(s)+'\n'+c.output+'\n'+z.output);
    counts.descent++;
  }
}
function dense(){
  const a=[1n,BigInt(2+rand(6))],n=6+rand(6);
  while(a.length<n){
    const u=a[rand(3)?a.length-1:rand(a.length)],d=BigInt(rand(7)),f=rand(12);
    const t=f<2?2n+BigInt(rand(14)):f===2?u:f===3?u+1n:f<=6?u*BigInt(rand(3)+2)+d-2n:u+d;
    a.push(t<2n||t>=105n?2n+BigInt(rand(19)):t);
  }
  return a;
}
function dual(s){
  const old=U.normalize(s,{...options,path:false,verifySteps:false});
  const fast=U.normalize(s,{...options,shortcuts:true});
  assert.equal(fast.output,old.output,'changed answer at '+str(s));
  assert(U.isStandard(fast.output));
  for(const [k,v] of Object.entries(fast.stats))stats[k]=(stats[k]||0)+v;
  counts.dual++;
  if(fast.steps>(largest.steps||0))Object.assign(largest,{input:fast.input,steps:fast.steps,peak:fast.peak});
  if(s.at(-1)>1n && !old.standard){
    const pump=T.unfold(T.encode(s),1,true),orig=T.contract(pump);
    assert(orig && T.sameTable(orig.Q,T.encode(s)));
    counts.virtual++;
  }
}
function tests(){
  const stable=['∅','1','1,1','1,1,1','1,2,4','1,3,3','1,3,4,3','1,3,4,2,5,6,5',
    '1,3,4,2,5,7,5','1,3,4,2,5,7,10,5','1,3,4,2,5,7,12,16,12','1,3,4,2,5,8,10'];
  const fixes={'1,1,3':'1,3','1,2,5':'1,3','1,2,5,6':'1,3,4','1,2,5,7':'1,3,4,2,5,7',
    '1,3,5,8':'1,3,6','1,2,2,4':'1,2,4','1,1,1,2,5':'1,3'};
  for(const t of stable)fixes[t]=t;
  for(const [t,v] of Object.entries(fixes)){
    assert.equal(U.normalize(t).output,v);
    checkOne(parse(t));dual(parse(t));
  }
  for(const t of ['1,4,16,24,72,23,5','1,4,16,24,48,68,120,197,5','1,3,15,29',
    '1,5,2,5,15,19,5','1,5,25,49,97,15','1,2,3,6,15,18,75,47,52'])checkOne(parse(t),0);
  for(const x of ['2','0','1,0','1,2,','1,,2','1,-2','1.2','1e3','1,x','1, 3  ,  ,4',[1,Number.MAX_SAFE_INTEGER+1]]){
    assert.throws(()=>U.normalize(x));
  }
  assert.equal(U.normalize(' [ 01，2  5 ] ').output,'1,3');
  assert.throws(()=>U.normalize('1,2,5',{maxSteps:0}),/上限/);
  assert.throws(()=>U.normalize('1,2,5,7',{maxColumns:5}),/上限/);
  for(const d of [2n**21n-1n,2n**21n,2n**21n+1n,2n**21n+2n,10n**200n]){
    assert.equal(U.normalize([1,2,d]).output,'1,'+(d-2n));
    const a=[1n,d,2n*d,3n*d+17n,d*d+1n];
    assert.equal(cmp(T.decode(T.encode(a)),a),0);
    assert.equal(U.expand([1,d+1n],4),'1,'+[1n,2n,3n,4n].map(i=>d**i).join(','));
  }
  const stress=U.normalize('1,2,4,7,10,13,8,10,13,16,18,21,24,27,27,37,39,48,38,40,43,46,48,51,54,57,57,67,69,78',{verifySteps:true,maxSteps:200});
  assert.equal(stress.output,'1,7,8,2,9,11,4,13,15,24,14,21,23,16,25,27,36');
  assert.equal(U.expand('1,3,4,3',2),'1,3,4,2,5,9,4,9,18');
  assert.equal(U.expand('1,3,4,2,5,6,5',2),'1,3,4,2,5,6,4,9,10,8,17,18');
}
let current;
function run(){
  if(mode==='basic')return tests();
  if(mode==='exhaustive'||mode==='single'||mode==='accelerated'){
    const h=+(args[1]||7), k=+(args[2]||(W?20:6));
    function rec(a){
      current=a;
      if(W&&Y.build(a).layers.length!==1)return;
      if(mode==='accelerated')dual(a);else checkOne(a);
      if(a.length>=h)return;
      const m=W?Math.min(k,2**a.length):k;
      for(let i=1;i<=m;i++)rec([...a,BigInt(i)]);
    }
    rec([1n]);return;
  }
  if(mode!=='multilayer')throw Error('unknown test suite');
  for(let i=0;i<+(args[1]||10000);i++){
    try{current=dense();checkOne(current,i%20===0?1:0)}
    catch(e){
      if(/提取层数超过上限|山脉图过大|计算量超过|达到标准式检查步数上限/.test(e.message)){counts.skippedNative++;continue}
      if(/本次计算的.*上限/.test(e.message)){counts.limits++;console.error('limit',str(current));continue}
      throw e;
    }
  }
}
const time=Date.now();
try{run()}catch(e){console.error('Failed at',current?str(current):'basic',counts);throw e}
console.log(JSON.stringify({mode,seed:seed0,counts,stats,largest,ms:Date.now()-time}));
