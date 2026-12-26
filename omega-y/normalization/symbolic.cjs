'use strict';
const W=require('./normal.js'),assert=require('node:assert/strict');
const cfg=process.argv.slice(2);
let random=+cfg[1]||42;
const rand=n=>{random=(Math.imul(random,1664525)+1013904223)>>>0;return Math.floor(n*random/4294967296)};
const tally={cases:0,splits:0,rewrites:0,core:0,branch:0,virtual:0,strict:0,skipped:0,cap:0,max:0,deep:0};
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
function norm(A,policy=1,maxSteps=200){
 let i=0;previous=[];
 for(;;){
   let g=T.locate(A);
   if(!g)return A;
   if(i++>maxSteps||A.length>75)throw RangeError('width');
   if(policy===1)g=T.shortestGate(A,g);
   if(policy===2)g=T.laterGate(A,g);
   const b={A,g,policy};previous.push(b);if(previous.length>5)previous.shift();
   const z=T.change(A,g,policy===1);b.z=z;
   if(z.guard){tally.splits++;if(T.deg(z.mask)>0n)tally.deep++;}
   tally.rewrites++;
   if(z.kind==='cap'||z.kind==='bridge')tally.cap++;
   if(policy===1)tally.core++;
   tally.max=Math.max(z.Q.length,tally.max);
   if(lex(z.Q,A)<=0)throw Error('not increasing');
   if(cfg[4]!=='quick'||z.guard)check(z.Q);
   A=z.Q;
 }
}
function audit(s){
 const A=norm(s,1);
 if(!T.sameTable(s,A)){
   for(const policy of [0,2]){
     const B=norm(s,policy,90);tally.branch++;
     if(!T.sameTable(A,B))throw Error('branch '+policy+'\n'+show(A)+'\n'+show(B));
   }
 }
 if(cfg[3]!=='fast'&&T.top(s.at(-1))){
   const V=T.unfold(s,1,true);
   check(V);
   const N=norm(V,1,250);
   if(!T.sameTable(A,N))throw Error('virtual\n'+show(A)+'\n'+show(N));
   tally.virtual++;
   const X=T.unfold(s,1+rand(3));
   check(X);
   const D=norm(X);
   if(lex(D,A)>=0)throw Error('descent\n'+show(A)+'\n'+show(D));
   tally.strict++;
 }
}
for(itr=0;itr<+(cfg[0]||1000);itr++){
 const start=random;
 previous=[];T=W.create({maxNodes:30000}).tables;
 s0=gen(4+rand(+cfg[2]||9));
 try{
   check(s0);audit(s0);tally.cases++;
 }catch(e){
   if(e instanceof RangeError&&e.message==='width'){
      tally.skipped++;
      if(tally.skipped<3)console.log('limit',start);
      continue;
   }
   console.log('failed',itr,'seed',start,show(s0),tally);
   try{console.log('values',T.decode(s0).join(','));}catch{}
   for(const {A,g,z,policy} of previous){
      console.log('g',policy,[g.m,g.a,g.x,g.v,g.f,T.name(g.h)],'z',z&&[z.kind,z.active,z.guard,z.base,z.l,T.name(z.mask||'')],'\n'+show(A))
      if(z)console.log('→',show(z.Q))
   }
   throw e;
 }
}
console.log(tally);
