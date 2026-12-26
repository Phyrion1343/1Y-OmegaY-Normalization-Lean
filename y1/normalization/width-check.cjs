/* Audit the shortest-period policy. This checks the hypotheses of the
 * finite-width argument on individual steps. No search for a normal form
 * is used to check an interval, its grade, or a comparison of bounded prefixes.
 */
'use strict';
const U=require('./normal.js'),T=U.tables;
const {compareImage}=require('./intrinsic.cjs');
const {key,tier,top,rootOfRow:root}=T;
const parent=c=>c.findLastIndex(x=>!!x);
const lex=(a,b)=>{
  for(let t=0;t<Math.min(a.length,b.length);t++)if(a[t]!==b[t])return a[t]<b[t]?-1:1;
  return Math.sign(a.length-b.length);
};
const check=(cond,what,more={})=>{if(!cond)throw Object.assign(Error(what),{details:more})};
const counts={words:0,gauges:0,deeper:0,steps:0,marks:0,higher:0,quiet:0,strict:0,closed:0,periods:0,spacers:0,
  locked:0,gain:0,intervals:0,edges:0,growth:0,slides:0,originDrops:0,levelDrops:0,clean:0,complete:0,limited:0};
function badReturn(A,l,r,bound){
  for(let j=1;r+j<=bound;j++){
    const d=compareImage(A,l,r,A[l+j],A[r+j]);
    if(d)return d<0?r+j:-1;
  }
  return -1;
}
function checkPeriod(A,g){
  const {x,w,m,a}=g;
  check(T.fromRaisedPrefix(A,g.f,g),'no path to gate');
  check(A[a].every((e,t)=>e===A[m][t])&&badReturn(A,a,m,x)===x,'return');
  for(let j=1;j<x;j++)for(let i=Math.max(j-w+1,0);i<j;i++){
    if(A[i].every((e,t)=>e===A[j][t])){
      counts.periods++;
      check(badReturn(A,i,j,x)!==x,'shorter period',{i,j});
    }
  }
}
function diagram(A,o,n){
  const parents=A.map(parent), kids=A.map(()=>[]),last=A.map((_,i)=>i);
  const childBase=[];
  for(let t=0;t<A.length;t++){
    const d=parents[t];if(d>=0)kids[d].push(t);else childBase.push(t);
  }
  for(let t=A.length-1;t>=0;t--){
    if(kids[t].length)last[t]=last[kids[t].at(-1)];else o[t]=n;
  }
  check(childBase.length<=n,'extra root');
  const through=(p,t)=>{
    for(let i=t;i>p;i=parents[i])if(parents[i]===p)return i;
    throw Error('missing ancestor '+p+' '+t);
  };
  const quiet=(p,h)=>root(h)===p||A[through(root(h),p)][root(h)]===h;
  const level=h=>h?(tier(h)*(n+1)+o[root(h)]+1):0;
  const tags=parents.map((d,i)=>d>=0&&o[d]===o[i]?A[i][d]:0);
  const mark=i=>[o[i],level(tags[i])];
  const size=(i,h=0,inclusive=false)=>{
    let e=i,count=0,width=0;
    for(const c of kids[i]){
      const z=A[c][i];
      if(z<h||z===h&&!inclusive)break;
      count++;e=last[c];width=Math.max(width,e-c+1);
    }
    return {count,counted:count-Number(inclusive&&e===last[i]&&e>i&&parents[e]===i),width,e};
  };
  function range(i,h=0){
    if(level(h)<=level(tags[i]))h=0;
    const inc=!!h&&!quiet(i,h);
    return {i,h,inc,grade:h?[o[i],level(h)]:mark(i),...size(i,h,inc)};
  }
  const codeCache=new Map(), ext=i=>{
    const chain=[];
    for(let j=i;j>=0;j=parents[j])if(o[j]!==chain.at(-1))chain.push(o[j]);
    return chain;
  };
  // Sparse representation of the finite digits in Gauge.lean.
  // The order is depth first, then columns left to right, and within
  // one column the highest address first. Zero addresses may be omitted.
  const depth=[], gaugeCache=new Map();
  for (const d of parents) depth.push(d<0?0:depth[d]+1);
  function densities(i,t){
    const id=i*A.length+t;
    if(gaugeCache.has(id))return gaugeCache.get(id);
    const b=[];
    for(let j=t-1;j>=0;j--){
      const h=A[t][j];
      if(!h)continue;
      // Count all available row labels of j at most h, including
      // labels rooted at j itself. Their roots lie on one ancestor path.
      let qty=tier(h)+Number(root(h)===j);
      for(let r=0;r<j;r++)if(A[j][r]){
        const u=Math.min(h,A[j][r]);
        qty+=tier(u)+Number(r<=root(u));
      }
      check(qty>0,'missing sublabel',{i,j,t,h});
      b.push(j<i?depth[j]:depth[i]+j-i,qty);
    }
    gaugeCache.set(id,b);
    return b;
  }
  // Additional independent comparison by strict right-to-left records. Mark an external row root
  // according to whether the next ancestor has the same source.
  function records(i,t){
    const id=i*A.length+t;
    if(codeCache.has(id))return codeCache.get(id);
    let h=0;const b=[];
    for(let j=t-1;j>=0;j--)if(A[t][j]>h){
      h=A[t][j];const r=root(h);
      let rc=2*(n+1)+r-i;
      if(r<i){
        let next=through(r,i);
        if(o[r]===o[next])check(A[next][r]===key(tier(h),r),'unavailable row code',{i,t,j,h,r,next});
        rc=2*o[r]+Number(o[r]!==o[next]);
      }
      if(j<i)check(o[j]!==o[through(j,i)],'unavailable column code',{i,t,j,h});
      b.push(j<i?o[j]:n+1+j-i,tier(h),rc);
    }
    codeCache.set(id,b);return b;
  }
  const earliest=[];
  function clean(i,b,h){
    const ck=i+'_'+h;
    if(!earliest[ck]){
      let end=A.length;
      for(let l=i;l<last[i];l++){
        for(let r=l+1;r<end&&r<=last[i];r++)if((l>i||A[r][l]>=h)&&A[l].every((e,j)=>e===A[r][j])){
          const fail=badReturn(A,l,r,Math.min(last[i],end-1));
          if(fail>=0)end=fail;
        }
      }
      earliest[ck]=end;
    }
    return earliest[ck]>b;
  }
  function locked(i,l){
    if(l<=i||parents[l]!==i||A[l][i]!==top(A[l])||o[root(A[l][i])]>=o[i])return false;
    while(tags[i])i=parents[i];
    return last[i]===l;
  }
  return {clean,locked,A,n,o,kids,parents,last,tags,mark,level,through,quiet,range,size,ext,records,depth,densities};
}
function checkMarks(D,M){
  const {A,parents,last,kids,o,mark,tags,through,quiet,size}=D;
  for(let i=0;i<A.length;i++){
    const d=parents[i],theta=tags[i];
    check(tier(top(A[i]))<=M,'new layer',{i});
    if(d<0)continue;
    check(lex(mark(d),mark(i))<0,'order of grades',{d,i});
    if(!theta)continue;
    counts.marks++;
    check(quiet(d,theta),'marker not quiet',{d,i,theta});
    const raised=root(theta)===d?key(tier(theta),i):theta;
    for(const c of kids[i])if(last[c]>c)
      check(A[c][i]>raised,'small child',{d,i,c,theta});
    for(let j=i+1;j<=last[i];j++){
      if(A[j][d]>A[j][i])
        check(j===last[i]&&A[j].lastIndexOf(top(A[j]))<=d,'parent bypass',{d,i,j,theta});
    }
    for(let K=0;key(K,d)<=theta;K++){
      const s=key(K,d),k=key(K,i),r=size(i,k).e;
      if(s<theta)counts.strict++;else counts.quiet++;
      for(let t=i+1;t<=last[i];t++)for(let j=i;j<t;j++)if(A[t][j]===s){
        if(s<theta)check(t===last[i]&&top(A[t])===s,'strict gap',{d,i,t,j,s});
        if(A[through(j,t)][j]>s)
          check(top(A[t])===s&&last[t]===t,'active gap',{d,i,t,j,s});
      }
      if(r<=i||top(A[r])!==k)continue;
      counts.closed++;
      for(let u=i;u<r;u++)for(let j=u+1;j<r;j++)
        if((u>i||A[j][u]>=k)&&A[u].every((e,t)=>e===A[j][t]))check(badReturn(A,u,j,r)<0,'failure in protected branch',{d,i,r,u,j,k});
    }
  }
}
function intervals(D,M){
  const {A,parents,last,range,level}=D;
  const out=[];
  for(let i=0;i<A.length;i++)if(last[i]!==i){
    const C=range(i);
    out.push(C);
    const max=A[i+1][i];
    for(let K=0;K<=Math.min(M,tier(max));K++){
      for(let p=i;p>=0;p=parents[p]){
        const h=key(K,p);
        if(h>max||p<i&&A[i][p]<h||level(h)<=C.grade[1])continue;
        const W=range(i,h);if(W.e>i)out.push(W);
      }
    }
  }
  for(const R of out){
    counts.intervals++;
    for(const c of D.kids[R.i])if(c<=R.e){
      counts.higher++;
      check(lex(R.grade,D.mark(c))<0,'child not higher',{R,c});
    }
  }
  return out;
}
const remap=(h,map)=>h?key(tier(h),map(root(h))):0;
function history(D,g,z){
  const {a,f,v,x,h}=g,{kind,b,guard,active,root:p,mask,spacer}=z;
  const {n,o,range}=D;
  const gap=Number(!!spacer),zpos=f+1+gap;
  const slide=j=>j<a?j:j+v-a;
  const tail=guard?p+1:active?b:x+1;
  const delta=zpos+Number(!!guard)-tail;
  const back=j=>j<tail+delta?j:j-delta;
  let colors;
  if(kind==='sibling')colors=o.slice(0,a).concat(o.slice(v));
  else{
    colors=o.slice(0,a+1).concat(o.slice(v+1,x+1));
    if(spacer){counts.spacers++;colors.push(n)}
    if(guard)colors.push(o[p]);
    colors.push(...o.slice(tail));
  }
  const E=diagram(z.Q,colors,n);
  function before(R){
    const {i,h:t}=R;
    if(kind==='sibling')return range(slide(i),remap(t,slide));
    if(i<a)return range(i,t);
    if(i===a){
      const base=range(i,t);
      if(!t||base.e>=b)return base;
      return range(v,remap(t,slide));
    }
    if(i<=f)return range(slide(i),remap(t,slide));
    if(guard&&i===zpos)return range(p,t?remap(t,j=>j===zpos?p:j):mask);
    return range(back(i),remap(t,j=>guard&&j===zpos?p:back(j)));
  }
  return {E,before};
}
function checkHistory(D,E,R,S){
  counts.edges++;
  const {i,e:b}=R,{i:j,e:c}=S;
  if(S.count<=1)return;
  check(b>i,'empty source',{R,S});
  const l=lex(R.grade,S.grade);
  check(l>=0,'grade increase',{R,S});
  if(l){counts.levelDrops++;check(S.count<=R.count+1,'fresh grow',{R,S});return}
  const ra=D.clean(i,b,R.h),sa=E.clean(j,c,S.h);
  const ca=R.count, cb=S.count;
  if(sa){
    counts.clean++;
    const q=Math.max(R.width,S.width);
    check(cb<=ca+q+2,'growth on clean interval',{R,S,ra,sa});
    if(ra){
      if(D.locked(i,b))counts.locked++;
      if(cb>ca)counts.gain++;
      const before=ca-Number(D.locked(i,b)),after=cb-Number(E.locked(j,c));
      check(after<=Math.max(before,q+1),'lock transfer',{R,S,before,after,ra,sa});
    }
    return;
  }
  check(!ra,'lost protection',{R,S,ra,sa});
  const x=D.ext(i),y=E.ext(j);
  let u=0;for(const v of x)if(v===y[u])u++;
  check(u===y.length,'external chain',{R,S,x,y});
  const G=cb>ca;
  const k=Math.max(R.width,S.width);
  if(G){counts.growth++;check(cb-ca<=k+2,'growth bound',{R,S})}
  check(x.length===y.length,'surprise external decrease',{R,S,x,y});
  const limit=Math.min(b-i,c-j);
  if(limit>k){
    counts.gauges++;
    let order=Math.sign(D.depth[i]-E.depth[j]);
    if(order<0)counts.deeper++;
    for(let d=1;d<=k&&!order;d++)
      order=lex(D.densities(i,i+d),E.densities(j,j+d));
    check(order<=0&&(!G||order<0),'gauge monotonicity',{R,S,k,order,G});
  }
  let diff=0;
  for(let d=1;d<limit;d++){
    const A=D.records(i,i+d),B=E.records(j,j+d);
    const f=lex(A,B);
    check(f<=0,'prefix decrease',{R,S,d,A,B,x,y});
    if(f){diff=d;break}
  }
  if(!diff)counts.slides++;
  if(G&&limit>k)check(diff&&diff<=k,'late change',{R,S,k,diff});
}
function audit(s,{limit=40000,width=650,detail=false}={}){
  const A=T.encode(U.parse(s)),n=A.length;
  const M=A.reduce((m,c)=>Math.max(m,tier(top(c))),0);
  check(M<10000,'this audit enumerates layers');
  let D=diagram(A,A.map((_,i)=>i),n),g,z;
  counts.words++;
  try{
    checkMarks(D,M);intervals(D,M);
    for(let j=0;j<limit&&D.A.length<=width;j++){
      const first=T.locate(D.A);
      if(!first){counts.complete++;return T.decode(D.A).join(',')||'∅'}
      g=T.shortestGate(D.A,first);z=T.change(D.A,g,true);
      if(detail)T.decode(z.Q);
      checkPeriod(D.A,g);
      const {E,before}=history(D,g,z);
      checkMarks(E,M);
      for(const I of intervals(E,M))checkHistory(D,E,before(I),I);
      D=E;counts.steps++;
    }
    counts.limited++;return null;
  }catch(e){
    e.stepInfo={s:String(s),A:T.decode(D.A).join(','),o:D.o,g,z:z&&{...z,Q:undefined},details:e.details};
    throw e;
  }
}
module.exports={audit,counts};
if(require.main===module){
const Y=require('../engine.js'),args=process.argv.slice(2),mode=args[0]||'basic';
const config={seed:Number(args[2]||761280),mode:'mixed'};
const y=(s,n)=>Y.expand(s,n).result;
let seed=config.seed;const rand=k=>(seed=Math.imul(seed,1664525)+1013904223>>>0,Math.floor(seed/2**32*k));
function gen(){
 let s=[1n,BigInt(rand(4)+3)];
 for(let m=rand(13)+1;m;--m){
  if(s.length>16)s.length=rand(15)+2;
  if(s.at(-1)<2n){if(s.length<=2)return gen();s.pop();continue}
  if(rand(4)===1&&s.at(-1)>2n){s[s.length-1]=BigInt(rand(Number(s.at(-1))-2)+2);continue}
  let g=y(s,1+rand(3)),n=Math.min(g.length,14);
  let l=2+rand(n-1);if(m===1){
    l=Math.min(rand(4)?s.length+1+rand(Math.max(1,n-s.length)):l,n);
    let w=g.slice(0,l);w[l-1]+=BigInt(1+rand(rand(3)?6:29));
    for(let m=rand(6);m>0;m--){let a=w[rand(w.length)];w.push(a+BigInt(rand(15)))}
    return w
  }
  s=g.slice(0,rand(3)?n:l)
 }
 return gen();
}
function sample(){
 if(config.mode==='mixed'&&rand(2))return gen();
 const a=[1n,BigInt(2+rand(6))];
 const n=5+rand(6);
 while(a.length<n){
  let u=a[rand(3)?a.length-1:rand(a.length)],d=BigInt(rand(6)),f=rand(10);
  let t=f<=1?2n+BigInt(rand(16)):f===2?u:f===3?u+1n:f<=5?u*BigInt(rand(3)+2)+d-2n:u+d;
  a.push(t<2n||t>=110n?2n+BigInt(rand(20)):t)
 }
 return a
}



function run(){
  if(mode==='basic'){
    for(const w of ['1','1,2,5','1,3,5,8','1,3,12,22,48','1,6,18,83,42,10','1,4,16,22,40,68,5,4','1,4,16,22,42,22',
      '1,2,3,6,15,18,75,47,52','1,5,25,33,61,105,106,16,44,74,32',
      '1,4,6,13,24,48,93,183,22,38,65,116,212,399,19,41,57,122',
      '1,5,7,15,27,53,100,105,120,150,211,332,219,34,111,332']){
      const a=audit(w,{detail:true});
      check(a===U.normalize(w).output,'accelerator disagreement',{w,a});
    }
  }else if(mode==='exhaustive'){
    function each(w){
      audit(w);
      if(w.length<Number(args[1]||7))for(let j=1;j<=Number(args[2]||6);j++)each(w.concat(j));
    }
    each([1]);
  }else if(mode==='random'){
    for(let i=0;i<Number(args[1]||10000);i++){
      const w=sample();if(w.some(t=>t>700n))continue;
      audit(w,{limit:1500,width:170});
    }
  }else for(const w of args)audit(w,{detail:true});
}
const t0=Date.now();
try{run()}catch(e){console.error(JSON.stringify(e.stepInfo??e.details));throw e}
console.log(JSON.stringify({mode,config,counts,ms:Date.now()-t0}));
}
