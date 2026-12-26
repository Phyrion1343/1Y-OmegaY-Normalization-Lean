'use strict';
const W=require('./normal.js'),assert=require('node:assert/strict');
const cfg=process.argv.slice(2);
let random=+cfg[1]||42;
const rand=n=>{random=(Math.imul(random,1664525)+1013904223)>>>0;return Math.floor(n*random/4294967296)};
const tally={cases:0,fresh:0,splits:0,rewrites:0,core:0,branch:0,virtual:0,strict:0,skipped:0,cap:0,max:0,deep:0};
let T,previous=[],s0,itr,show=A=>A.map(c=>c.map(T.name).join(' ')).join(' | '),debug=false;
function lex(A,B){for(let j=0;j<Math.min(A.length,B.length);j++){const d=T.cmp(A[j],B[j]);if(d)return d}return Math.sign(A.length-B.length)}
function check(A){
 const {has,cmp,prev,next,floor}=T;
 for(let i=0;i<A.length;++i){
    const c=A[i];assert.equal(c.length,i);
    for(let j=i-1;j>=0;--j){
       const t=c[j];if(t){
         if(!has(A,j,t))throw Error('membership '+[j,i,T.name(t)]);
         if(next(A,j,prev(A,j,t))!==t)throw Error('pred '+[j,i,T.name(t)]);
         for(let b=0;b<j;b++){
           const z=floor(A,b,t);
           if((c[b]<z?c[b]:z)!==(A[j][b]<z?A[j][b]:z))throw Error('coherence '+[b,j,i,T.name(z)]);
         }
       }
       if(cmp(c.slice(0,j),A[j])>0)throw Error('order '+[j,i]);
    }
 }
}
function fresh(A,r=rand(10)) {
 let m=A.length-1,c;
 if(r<4){
    const q=rand(A.length);
    c=A[q].concat(new Array(A.length-q).fill(''));
    for(let j=q+1;j<=m;j++)if(T.cmp(c.slice(0,j),A[j])>0){c=new Array(A.length).fill('');break}
    const d=rand(2)?rand(4):rand(12);
    for(let j=0;j<d;j++)c=T.up(A,c);
 }else if(r<8){
    let h='';
    if(r<=5)h=T.key(m,rand(4));
    else {
      for(let q=rand(9)+1;q>0;q--)h=T.next(A,m,h);
    }
    c=A[m].concat(h);
    for(let t=rand(4);t>0&&T.top(c);t--)c=T.lower(A,c);
 }else{
    const k=1+rand(m||1);
    const g=T.gate(k,T.up(A,A[k]));
    let B=A.slice(0,k+1);
    for(let i=k+1;i<=m+1;++i)B.push(T.at(B,g,i));
    if(!T.sameTable(B.slice(0,m+1),A))return fresh(A,rand(8));
    c=B.at(-1);
    for(let t=rand(4);t>0;t--)c=T.up(A,c);
 }
 return c;
}
function gen(n){
 const A=[[],[T.key(0,rand(4))]];
 while(A.length<n){
  if(A.length>=3&&rand(4)===0&&n-A.length>=2){
    const m=A.length-1,g=T.gate(m,T.up(A,A[m]));
    const k=Math.min(n,1+m+1+rand(g.w+2));
    for(let i=m+1;i<k;i++)A.push(T.at(A,g,i));
    for(let j=rand(4)+1;j>0;--j)A[k-1]=T.up(A,A[k-1]);
  }else A.push(fresh(A));
 }
 return A;
}

const hasOwner=(s,d)=>{while(s&&T.root(s)>=d){if(T.root(s)===d)return true;s=T.info(s).prefix}return false};
const par=c=>c.findLastIndex(Boolean);
const leaf=(A,i)=>!A[i+1]||!A[i+1][i];
const endAt=(A,i)=>A.findLastIndex((c,j)=>i===j||j>i&&!!c[i]);
const stat=(A,p,h)=>T.deg(h)>0n||T.root(h)===p||T.end(A,T.root(h),h)<p;
function certify(A,g,z) {
 const {a,h,x,v,f}=g;
 if(z.kind==='sibling')return;
 const {F,r,k,kind,seam,D}=T.project(A,g);
 const d=v-a,mu=h=>T.shift(h,a,d);
 const H=T.prev(A,a,h);
 const K=T.prev(A,r,k), L=mu(K),R=r<a?r:r+d;
 const c=A[x],kp=T.info(k);
 const high=kp.q===a&&kp.d>0n, gamma=high?kp.prefix:k;
 
 const maxc=T.top(c), src=c.lastIndexOf(maxc);
 const m=T.next(A,R,L);
 const err=(label,U)=>{console.log('cert',label,'a,v,f,r',a,v,f,r,'k',T.name(k),'h',T.name(h),'high',high,'gamma',T.name(gamma),'H',T.name(H),'K',T.name(K),'L',T.name(L),'m',T.name(m),'kind',kind,'seam',seam,'r',R,'src',src,'c',show([c]),'D',show([D]),'F',show(F),'U',U&&show([U]));throw Error(label)};
 const same=(l,r)=>T.sameTable([l],[r]);
 function classify(C,isD){
    if(r>=a&&!c.slice(R+1).every((s,i)=>s===mu(F[f][r+1+i])))err('right mismatch');
    for(let i=r+1;i<f;i++){
       if(C[i+(i<a?0:d)]<mu(F[f][i]))err('right cover',C);
    }
    if(r<a){
       if(C[r]<k)err('external down',C);
       if(!same(c,T.copyColumn(A,a,d,F[f])))err('external image');
    } else if(r>a){
       const kl=T.root(k)===a&&T.deg(k)===0n&&k<=H?k:mu(k);
       if(m!==kl)err('proxy value');
       if(C[R]<m)err('proxy bound',C);
       if(C.slice(R+1).some(s=>s>=m))err('right peak',C);
    } else {
       if(k>=h&&C[v]<mu(k))err('internal',C);
       if(C[v]<m){
         if(!gamma||C[v]!==L||k>=h||C[a]<gamma||H<gamma)err('low',C);
         if(C.slice(v+1).some(s=>s>=gamma))err('low right',C);
         if(high)tally.lowpos=(tally.lowpos||0)+1;
       }
       if(!high&&k<h&&(m!==k||C[a]<k))err('usual low',C);
    }
    if(!isD&&!seam){
      const low=r===a&&gamma&&gamma<=H;
      const rnew=low?a:R, knew=low?gamma:m;
      if(src!==rnew||maxc!==knew)err('alignment');
      if(!same(D,T.copyColumn(A,a,d,T.lower(A,F[f]))))err('commute');
      if(low&&high)tally.comm=(tally.comm||0)+1;
    }
 }
 classify(c,false);
 if(seam)classify(D,true);
}

function grade(A,o,i,h){
  if(!h)return h;
  const path=[];
  for(let p=i;p>=0;p=par(A[p]))path[o[p]]??=p;
  let out='';
  for(const [q,d] of T.pairs(h)) {
    if(path[o[q]]!==q) return T.address(out,o[q],0n);
    out=T.address(out,o[q],d);
  }
  return out;
}
function passes(A,i,t,l){
 for(let j=i+1;j<l;j++)for(let p=i;p<j;p++){
   if(p===i&&A[j][p]<t||T.cmp(A[j].slice(0,p),A[p]))continue;
   for(let k=j+1;k<=l;k++){
     const s=T.cmp(A[k],T.copyColumn(A,p,j-p,A[k-j+p]));
     if(s>0)return false;
     if(s<0)break;
   }
 }
 return true;
}
function owners(A,i){
 const out=[];
 for(let j=i;j>=0;j=par(A[j]))out.push(j);
 return out.reverse();
}
function fullCheck(A,n,o,d,i,t,u,L,f) {
   if(grade(A,o,d,t)!==grade(A,o,i,u))f('grade at edge');
   if(grade(A,o,d,T.prev(A,d,t))>=grade(A,o,d,t))f('grade strict');
   const q=par(A[d]), theta=q<0||o[q]!==o[d]?'':A[d][q];
   if(grade(A,o,d,t)<=grade(A,o,d,theta))f('grade along path');
   for(let v='';(v=T.next(A,d,v))<=t;){
      if(T.root(v)!==d||T.deg(v)!==0n)continue;
      const r=T.shift(v,d,i-d),l=T.end(A,i,r);
      if(!T.has(A,i,r)||r>u)f('gap ceiling');
      if(l>i&&T.top(A[l])===r){
         tally.fifth=(tally.fifth||0)+1;
         if(!passes(A,i,r,l))f('5');
      }
      for(let j=i+1;j<=L;++j)if(!leaf(A,j)&&T.has(A,j,v)&&!T.has(A,j,r))f('no cap');
   }
}
function localCheck(A,o,g,z){
 if(z.kind==='sibling')return;
 const {a,h,x,v,f}=g;
 const {F,r,k}=T.project(A,g);
 const H=T.prev(A,a,h);
 if(z.guard){
    let p=z.base,s=z.mask;
    if(!stat(A,p,s)||T.root(s)===p&&T.deg(s)>0n)throw Error('choice');
    let d=par(A[p]);
    if(d>=0&&o[d]===o[p]&&s<=T.shift(A[p][d],d,p-d))throw Error('choice vs mark');
    if(z.l<x||z.l!==T.end(A,p,s))throw Error('end');
 }
 for(let i of owners(A,a)){
    let d=par(A[i]);if(d<0||o[d]!==o[i])continue;
    const u=T.shift(A[i][d],d,i-d);
    if(i===a&&h<=u)throw Error('gate vs mark');
    if(r===a&&k<h&&T.root(k)===i&&T.deg(k)===0n&&k<=u&&A[x][v]<k)throw Error('low return');
 }
 if(cfg[3]==='full'&&!passes(F,a,H,f))throw Error('shortest');
}
function markCheck(A,n,o){
 if(o.length!==A.length)throw Error('length');
 for(let i=0;i<A.length;i++)if(leaf(A,i))o[i]=n;
 for(let i=1;i<A.length;++i){
    const d=par(A[i]);if(d<0)continue;
    if(o[d]>o[i])throw Error('orientation');
    if(o[d]!==o[i])continue;
    const t=A[i][d],u=T.shift(t,d,i-d);
    tally.mark=(tally.mark||0)+1;
    const f=m=>{console.log('MARK',m,'d',d,'i',i,T.name(t),'theta',T.name(u),o.join(),show(A));throw Error(m)};
    if(T.cmp(A[i].slice(0,d),A[d]))f('pre');
    if(T.root(t)===d&&T.deg(t)>0n)f('positive self');
    if(!stat(A,d,t))f('1');
    const L=endAt(A,i);
    fullCheck(A,n,o,d,i,t,u,L,f);
    for(let j=i+1;j<=L;j++){
      const m=T.top(A[j]);
      if(!leaf(A,j)&&par(A[j])===i&&A[j][i]<=u)f('2 '+j);
      if(A[j][d]>A[j][i]&&!(j===L&&A[j].lastIndexOf(m)<=d))f('3 '+j);
      for(let k=i;k<j;k++){
        const s=A[j][k];if(!hasOwner(s,d))continue;
        tally.hit=(tally.hit||0)+1;
        if(s!==t&&(j!==L||s!==m))f('4a '+j+' '+k+' '+T.name(s));
        if(T.end(A,k,s)>=j&&(s!==m||!leaf(A,j)))f('4b '+j+' '+k);
        if(T.root(s)!==d||T.deg(s)>0n)f('EX');
      }
    }
 }
}
function norm(A,policy=1,maxSteps=220){
 let i=0;previous=[];const n=A.length;
 let o=A.map((_,i)=>i),dirty=false;
 markCheck(A,n,o);
 for(;;){
   let g=T.locate(A);
   if(!g)return A;
   if(i++>maxSteps||A.length>85)throw RangeError('width');
   g=T.shortestGate(A,g);
   const b={A,g,policy,o};previous.push(b);if(previous.length>5)previous.shift();
   const z=T.change(A,g,true);b.z=z;certify(A,g,z);localCheck(A,o,g,z);
   if(z.kind==='sibling')o=o.slice(0,g.a).concat(o.slice(g.v));
   else{
     const q=o.slice(0,g.a+1).concat(o.slice(g.v+1,g.x+1));
     if(z.spacer)q.push(n);
     if(z.guard){
       tally.splits++;dirty=true;
       if(z.base===g.a&&T.deg(g.h)>0n&&T.root(g.h)===g.a&&z.mask===T.info(g.h).prefix)tally.fresh++;
       if(T.deg(z.mask)>0n)tally.deep++;
       o=q.concat(o.slice(z.base));
     }else o=q.concat(o.slice(z.active?z.b:g.x+1));
   }
   tally.rewrites++;
   if(z.kind==='cap'||z.kind==='bridge')tally.cap++;
   tally.max=Math.max(z.Q.length,tally.max);
   if(dirty)markCheck(z.Q,n,o);else for(let j=0;j<z.Q.length;j++)if(leaf(z.Q,j))o[j]=n;
   A=z.Q;
 }
}
function audit(A){norm(A)}
for(itr=0;itr<+(cfg[0]||1000);itr++){
 const start=random;
 previous=[];T=W.create({maxNodes:30000}).tables;
 s0=gen(4+rand(+cfg[2]||9));
 try{
   audit(s0);tally.cases++;
 }catch(e){
   if(e instanceof RangeError&&e.message==='width'){
      tally.skipped++;
      if(tally.skipped<3)console.log('limit',start);
      continue;
   }
   console.log('failed',itr,'seed',start,show(s0),tally);
   try{console.log('values',T.decode(s0).join(','));}catch{}
   for(const {A,g,z,policy,o} of previous){
      console.log(o.join(),'g',policy,[g.m,g.a,g.x,g.v,g.f,T.name(g.h)],'z',z&&[z.kind,z.active,z.guard,z.base,z.l,T.name(z.mask||'')],'\n'+show(A))
      if(z)console.log('→',show(z.Q))
   }
   throw e;
 }
}
console.log(tally);
