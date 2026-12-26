"use strict";
// Ordinary BM4. All internal pointers are absolute, one-based; zero means no parent.
// Based on hzyhhzy/googology-misc, bms-levels/index.html @ e1ee3d97.
// Local changes include lazy column lookup, compact chain merge, and shared output depths.
// The Lean proofs apply to the mathematical algorithms. This browser port is tested separately.
const BMS=(()=>{
  function requireThat(ok,msg="内部校验未通过，请保留原输入以便复查。"){
    if(!ok)throw new Error(msg);
  }
  const fill=(n,x=0)=>Array(n).fill(x);
  const equal=(a,b)=>a.length===b.length&&a.every((x,r)=>x===b[r]);
  const identical=(a,b)=>a.length===b.length&&a.every((x,i)=>equal(x,b[i]));
  function control(c){let j=c.length;while(j&&!c[j-1])--j;return j}
  function number(s){
    requireThat(/^\d+$/.test(s),"矩阵只接受非负整数。请检查“"+s.slice(0,24)+"”。");
    return Number.isSafeInteger(Number(s))?Number(s):BigInt(s);
  }
  function parse(text,rows=false){
    const cleaned=text.replace(/（/g,"(").replace(/）/g,")").replace(/，/g,",").trim();
    requireThat(cleaned,"请先输入矩阵。");
    let a;
    if(rows){
      const m=cleaned.split(/\r?\n/).filter(x=>x.trim()).map(line=>
        line.trim().replace(/[ \t]*,[ \t]*/g," ").split(/[ \t]+/).map(number));
      requireThat(m.every(r=>r.length===m[0].length),"各行列数不一致。按行输入时，请用空格分开每个数。");
      a=m[0].map((_,i)=>m.map(r=>r[i]));
    }else{
      const s=cleaned.replace(/\s*,\s*/g,",").replace(/\(\s+/g,"(").replace(/\s+\)/g,")")
        .replace(/\)\s*,?\s*\(/g,") (");
      a=s.split(/\s+/).map(c=>{
        if(c.startsWith("(")&&c.endsWith(")"))return c.slice(1,-1).split(",").map(x=>number(x||"0"));
        return (c.includes(",")?c.split(","):Array.from(c)).map(number);
      });
      const h=a.reduce((height,c)=>Math.max(height,c.length),1);
      requireThat(a.length*h<=3e6,"补零后超过 300 万个单元格，请缩小输入。");
      for(const c of a)while(c.length<h)c.push(0);
    }
    return a;
  }
  const formatCol=c=>"("+c.join(",")+")";
  const format=p=>p.map(formatCol).join("");
  function depths(p){
    const d=[];
    for(const c of p)d.push(c.map((y,r)=>y?d[y-1][r]+1:0));
    return d;
  }
  function natural(a){
    const p=[];
    for(let i=0;i<a.length;i++){
      let v=i;
      const c=a[i], col=fill(c.length);
      for(let j=0;j<c.length&&v;j++){
        if(!c[j])break;
        // A rejected ancestor's own next-smaller pointer skips only
        // elements at least as large as that ancestor on the same path.
        while(v&&a[v-1][j]>=c[j])v=p[v-1][j];
        col[j]=v;
      }
      p.push(col);
    }
    return p;
  }
  function convert(table,mode="numeric"){
    requireThat(table.length&&table[0].length,"矩阵不能为空。");
    const h=table[0].length;
    for(const [i,c] of table.entries()){
      requireThat(c.length===h&&c.every(y=>(Number.isSafeInteger(y)||typeof y==="bigint")&&y>=0),
        "请使用等高的非负整数列。");
      requireThat(i||!c.some(Boolean),"原版 BM4 的首列必须全为 0。");
      if(mode==="parents"){
        for(let j=0;j<h;j++)requireThat(c[j]<=i,"第 "+(i+1)+" 列第 "+(j+1)+" 行的父地址必须在 0 到 "+i+" 之间。");
      }else{
        const end=control(c);
        for(let j=0;j<end;j++)requireThat(c[j],"第 "+(i+1)+" 列在 0 之后又出现了正数。正数应集中在一列的开头。");
      }
    }
    if(mode==="parents"){
      const q=natural(depths(table));
      for(let i=0;i<q.length;i++)for(let r=0;r<h;r++)
        requireThat(q[i][r]===table[i][r],"第 "+(i+1)+" 列第 "+(r+1)+" 行的父地址不符合原版最近较小规则。这里只接受原版父表。");
      return table;
    }
    const p=natural(table);
    const d=depths(p);
    for(let i=0;i<p.length;i++)for(let r=0;r<h;r++)if(table[i][r]!==d[i][r]){
      const u=p[i][r],why=u?"第 "+u+" 列的父项值为 "+table[u-1][r]+"，本项应为 "+d[i][r]:"没有父项，本项应为 0";
      throw new Error("输入不合法。第 "+(i+1)+" 列第 "+(r+1)+" 行填了 "+table[i][r]+"，"+why+"。");
    }
    return p;
  }
  function ends(p){
    const end=Array.from({length:p.length+1},(_,i)=>i);
    for(let i=p.length;i;i--){
      const u=p[i-1][0];
      if(end[i]>end[u])end[u]=end[i];
    }
    return end;
  }
  const translate=(p,old,now)=>p.map(c=>c.map(y=>y>=old?y-old+now:y));
  // A gate consists of p[0..x-2] and its final column g. Only one
  // address column of the unfolded table is needed for the next comparison.
  function atGate(p,x,g,i){
    const m=control(g), u=g[m-1], w=x-u, offset=i-x+1;
    requireThat(w>0&&m>0);
    const local=offset%w, d=offset-local;
    if(local)return p[u-1+local].map(y=>y>=u?y+d+w:y);
    return g.map((y,r)=>r<m-1?y+d:p[u-1][r]);
  }
  // Save the common prefix as the two chains meet. Only the last predecessor of each
  // chain is observable; the unread suffix can point straight into p.
  function merge(p,cur,want){
    let l=cur,r=want,hi=-1,lo=-1,hv=0,lv=0;
    const common=[];
    for(let j=0;j<want.length;j++){
      while(l[j]!==r[j]){
        if(l[j]>r[j]){hi=j;hv=l[j];l=p[hv-1]}
        else{lo=j;lv=r[j];r=p[lv-1]}
      }
      common.push(l[j]);
    }
    const prior=(j,v)=>{
      if(j<0)return null;
      const c=fill(want.length);
      for(let k=0;k<j;k++)c[k]=common[k];
      c[j]=v;return c;
    };
    return [prior(hi,hv),prior(lo,lv)];
  }
  // Each rewrite reuses the first a-1 columns by identity. Checkpoints
  // before that cut remain valid because the scan only looks left.
  function locate(p,scan){
    let saved=scan?.at(-1),gate=saved?.gate,x=saved?.x;
    for(let i=scan?.length||0;i<p.length;i++){
      const cur=gate?atGate(p,x,gate,i):fill(p[i].length,i);
      if(equal(cur,p[i])){if(scan)scan.push(saved);continue}
      const [high,low]=merge(p,cur,p[i]);
      if(high){x=i+1;gate=high;if(scan)saved={x,gate}}
      if(low){
        requireThat(gate);
        const g=p.slice(0,x-1);g.push(gate);
        return {x:i+1,c:low,g};
      }
      if(scan)scan.push(saved);
    }
    return null;
  }
  function separate(p,a,s){
    let b=p.length;
    while(b>a&&p[b-1][s-1]!==a)b--;
    requireThat(b>a);
    let x=b;
    while(p[x-1][0]>a)x=p[x-1][0];
    const l=ends(p)[x],m=control(p[l-1]);
    const keep=m<s&&p[l-1][m-1]===a?m:0;
    const q=p.slice(0,a);
    q.push(fill(s-1,a).concat(p[a-1].slice(s-1)));
    for(let i=a+1;i<=p.length;i++){
      q.push(p[i-1].map((y,j)=>y+Number(y>a||(y===a&&(i<l||(i===l&&j+1!==keep))))));
    }
    return q;
  }
  function preparation(p,sparse){
    const n=p.length,h=p[0].length,levels=fill(n,2);
    for(const c of p)c.forEach((u,r)=>{if(u)levels[u-1]=Math.max(levels[u-1],r+1)});
    const risks=Array.from({length:n},()=>new Set());
    if(sparse){
      for(const c of p)for(let j=2;j<h;j++){
        for(let i=c[j-2];i>c[j-1];i=p[i-1][j-2])
          if(levels[i-1]>j&&p[i-1][j-1]===c[j-1])risks[i-1].add(j);
      }
    }
    const list=[];
    for(let a=n-1;a>0;a--){
      for(let j=levels[a-1]-1;j>=2;j--)if(!sparse||risks[a-1].has(j))list.push([a,j+1]);
    }
    return list;
  }
  function external(p,x,c,a){
    if(c[control(c)-1]>=a)return c;
    const end=c.findIndex(y=>y<a);
    let u=p[x-1];
    for(let j=0;j<=end;j++){
      while(u[j]>=(j===end?a:c[j]+1))u=u.slice(0,j).concat(p[u[j]-1].slice(j));
      requireThat(j===end||u[j]===c[j]);
    }
    return u;
  }
  function step(p,fixed=false,scan){
    const hit=locate(p,scan);
    if(!hit)return null;
    const {x,c,g}=hit,gate=g[g.length-1],s=control(gate),a=gate[s-1];
    if(scan)scan.length=a-1; // every branch below retains p.slice(0,a-1)
    const w=g.length-a;
    let v=x-(x-a)%w;
    if(v===x&&control(c)===s)v-=w;
    requireThat(v>a&&(v<x||control(c)>s));
    const info={x,a,s,v,c,w,gate,phase:fixed?"fixed":"fast"};
    if(s===1){
      const q=p.slice(0,a-1).concat(translate(p.slice(v-1),v,a));
      return {q,info:{...info,kind:"sibling",first:v,front:a-1}};
    }
    let b=x;
    while(p[b-1][0]>a)b=p[b-1][0];
    requireThat(p[b-1][0]===a&&b<=v);
    const X=p[x-1],Z=fixed&&v<x?external(p,x,c,a):X,j=control(Z);
    let last=Z,cap=0,seam=false,q;
    if(v===x){
      q=p.slice(0,a-1).concat([p[a-1].slice(0,s).concat(X.slice(s))]);
    }else{
      requireThat(last[0]>=v);
      cap=last.findIndex(y=>y>=a&&y<v)+1;
      if(cap){
        requireThat(cap>=2&&cap<s);
        seam=cap<j||last[cap-1]!==a;
        last=last.slice(0,cap-1).concat([a],fill(c.length-cap));
      }else if(last[j-1]===v&&j<s)seam=true;
      q=p.slice(0,a+x-v-1).concat([last.map(y=>y>=v?y-v+a:y)]);
    }
    requireThat(!fixed||!seam);
    const front=q.length;
    let active=!equal(Z,X)||seam||(x<p.length&&p[x][0]>=b);
    let first=active?b:x+1;
    const guard=p.slice(first-1).some(t=>t.indexOf(a,s)!==-1);
    const kind=v===x?"head":identical(q,g)?"unroll":cap?"cap":seam?"return":"body";
    if(guard){
      requireThat(!fixed);
      active=true;
      first=a+1;
      q=q.concat(translate(separate(p,a,s+1).slice(a),a+1,front+1));
    }else q=q.concat(translate(p.slice(first-1),first,front+1));
    return {q,info:{...info,kind,active,guard,seam,cap,front,b,first}};
  }
  // Two-row exponential family. The original numerical input is read back
  // from its ordinary parent table. A adds 4 columns, RA adds 6.
  function twoSource(levels,base,outer){
    const p=[[0,0]],close=[];
    for(let j=0;j<levels;j++){
      if(j||!outer)p.push([p.length,p.length],[p.length+1,0]);
      for(let k=0;k<3;k++)p.push([p.length,0]);
      close.push([p.length,0]);
    }
    const u=p.length;
    for(let j=1;j<base;j++)p.push([u,u]);
    return p.concat(close.reverse());
  }
  function twoExample(large=false){
    return depths(large?twoSource(20,2,false):twoSource(3,4,true));
  }
  function twoFormula(p){
    if(p[0].length!==2||p.length<6)return null;
    const outer=p[1][1]===0;
    for(const base of [2,4]){
      const levels=(p.length-base+(outer?2:0))/6;
      if(!Number.isInteger(levels)||levels<1||!identical(p,twoSource(levels,base,outer)))continue;
      return {two:true,levels,base,outer,width:BigInt(base+1)*(4n**BigInt(levels))-(outer?3n:1n)};
    }
    return null;
  }
  function twoColumn(c,i,parents){
    let start=1n,parent=0n,d=0,w=c.width;
    const low=(u,x)=>parents?[u,0n]:[x,0];
    const high=(u,x)=>parents?[u,u]:[x,1];
    for(let j=0;j<c.levels;j++){
      if(j||!c.outer){
        if(i===start)return low(parent,d);
        if(i===start+1n)return high(start,d+1);
        parent=start+1n;start+=2n;d+=2;w-=2n;
      }
      const b=(w-1n)/4n,block=(i-start)/b;
      if(block>0n)parent=start+(block-1n)*b;
      if(block===4n)return low(parent,d+4);
      start+=block*b;d+=Number(block);w=b;
    }
    return i===start?low(parent,d):high(start,d+1);
  }
  // A rising chain has a compressed normal form. Widths and addresses can be
  // larger than Number.MAX_SAFE_INTEGER, even when the input fits in one page.
  function chain(p){
    const t=p.length-2;
    if(t<1||p[0].some(Boolean)||p[t+1][0]!==t+1)return null;
    const h=p[0].length,ds=[0],counts=fill(t+1),size=fill(t+1,0n);
    for(let j=1;j<=t;j++){
      const d=control(p[j]);
      if(d<=ds[j-1]||!p[j].every((u,r)=>u===(r<d?j:0)))return null;
      ds.push(d);
    }
    const last=p[t+1];
    if(control(last)>ds[1])return null;
    for(const y of last)if(y)counts[y-1]++;
    const split=fill(t+1,false);
    let total=0;
    for(let j=1;j<t;j++){
      total+=counts[j-1];
      split[j]=!!((!total&&counts[j])||(total>=2&&counts[j-1]));
    }
    size[t]=3n;
    for(let j=t-1;j>0;j--)size[j]=size[j+1]*(split[j]?2n:1n);
    return {h,t,counts,ds,size,split,width:size[1]};
  }
  function column(C,i,parents=false){
    requireThat(i>=1n&&i<=C.width,"该列超出标准式范围。");
    if(C.two)return twoColumn(C,i,parents);
    const {h,t,counts,ds,split,size}=C;
    const zero=parents?0n:0;
    if(i===1n)return fill(h,zero);
    let a=1n,tail=fill(counts[0],1n);
    const active=new Map([[1n,fill(h)]]);
    function head(j){
      return parents?fill(ds[j],a).concat(fill(h-ds[j],0n)):
        active.get(a).map((x,r)=>r<ds[j]?x+1:0);
    }
    for(let j=1;j<t;j++){
      if(!split[j]){tail=fill(counts[j],a).concat(tail);continue}
      const v=a+size[j+1];
      if(i===v)return head(j);
      if(i<v)tail=fill(counts[j]+Number(!!tail.length),a);
      else{
        if(!parents)active.set(v,head(j));
        a=v;tail=fill(counts[j],a).concat(tail);
      }
    }
    if(i===a+1n)return head(t);
    requireThat(i===a+2n);
    let x=fill(counts[t],a+1n).concat(tail);
    if(!parents){
      active.set(a+1n,head(t));
      x=x.map((y,r)=>1+active.get(y)[r]);
    }
    return x.concat(fill(h-x.length,zero));
  }
  function example(n=20){
    const t=n-2,h=2*t-1,p=[fill(h)];
    requireThat(t>=2);
    for(let j=1;j<=t;j++)p.push(fill(t+j-1,j).concat(fill(t-j)));
    const x=[t+1];
    for(let i=t-1;i>=3;i--)x.push(i);
    x.push(2);
    if(t>=3)x.push(2);
    p.push(x.concat(fill(h-x.length)));
    return depths(p);
  }
  function run(original,method="auto",record=()=>{},tick=()=>{}){
    const h=original[0].length,n=original.length;
    if(method==="auto"){
      const formula=twoFormula(original)||chain(original);
      if(formula)return {formula,width:formula.width,standard:!locate(original),steps:0,method:formula.two?"two":"chain"};
    }
    let p=original,steps=0,prepared=false;
    const accept=(q,info)=>{
      requireThat(q.length*h<=3e6,"中间表超过 300 万个单元格，已停止计算。");
      steps++;record(p,q,info,steps);p=q;
      if((steps&31)===0)tick(steps,p.length);
    };
    const done=()=>{
      const d=depths(p);
      requireThat(identical(natural(d),p));
      return {p,d,width:BigInt(p.length),standard:steps===0,steps,method:prepared?(method==="reference"?"reference":"sparse"):"general"};
    };
    if(method!=="sparse"&&method!=="reference"){
      // Fixed height, bounded width, strictly increasing lexicographic order.
      // JS arrays have fewer than 2^32 entries, so exponents above 32 need no allocation.
      const exponent=Math.min(n*(n-1)/2,(n-1)*Math.max(1,h-1));
      const maxWidth=2**Math.min(32,exponent);
      const scan=n>=48?[]:undefined;
      for(;;){
        const z=step(p,false,scan);
        if(!z)return done();
        if(z.q.length>maxWidth){
          if(p!==original)accept(original,{kind:"restart",phase:"prepare"});
          break;
        }
        accept(z.q,z.info);
      }
    }
    if(!locate(p))return done();
    prepared=true;
    for(const [a,s] of preparation(p,method!=="reference")){
      accept(separate(p,a,s),{kind:"split",phase:"prepare",a,s,front:a+1});
    }
    const scan=p.length>=48?[]:undefined;
    for(;;){
      const z=step(p,true,scan);
      if(!z)return done();
      accept(z.q,z.info);
    }
  }
  function page(result,start,count,parents=false){
    const width=result.width;
    requireThat(start>0n&&start<=width,"请输入 1 到 "+width+" 之间的列号。");
    if(result.formula){
      const part=[];
      for(let i=start;i<=width&&part.length<count;i++)part.push(column(result.formula,i,parents));
      return part;
    }
    const i=Number(start)-1;
    return (parents?result.p:result.d).slice(i,i+count);
  }
  return {parse,convert,format,formatCol,natural,depths,locate,step,chain,column,example,twoExample,run,page,identical};
})();

// Input and output use the same parent convention as the BM4 core.
// Exact differences for the input; stay on fast integers when possible.
function fromWord(values){
  const n=values.length;
  if(!n)return [];
  const wide=values.some(v=>typeof v==='bigint');
  const one=wide?1n:1;
  if(wide)values=values.map(BigInt);
  if(values[0]!==one||values.some(v=>v<one))throw Error('0-Y 必须以 1 开头，且每一项都是正整数。');
  const p=Array.from({length:n},()=>[]);
  let prev=Array.from({length:n},(_,i)=>i);
  for(let r=0;;r++){
    if((r+1)*n>3000000)throw Error('0-Y 差分表超过 300 万个单元格，请缩小输入。');
    const row=[],next=[];
    let again=false;
    for(let i=0;i<n;i++){
      let u=prev[i];
      while(u&&values[u-1]>=values[i])u=row[u-1];
      row.push(u);
      p[i].push(u);
      const v=u?values[i]-values[u-1]:one;
      next.push(v);
      if(v>one)again=true;
    }
    if(!again)return p;
    prev=row;values=next;
  }
}

const norm=p=>p.length?BMS.run(p,"general").p:[];
const compare=(p,q)=>{
 for(let i=0;i<Math.min(p.length,q.length);i++){
  for(let r=0;r<Math.max(p[i].length,q[i].length);r++){
   const d=(p[i][r]||0)-(q[i][r]||0);if(d)return Math.sign(d);
  }
 }
 return Math.sign(p.length-q.length);
};
module.exports={norm,compare,fromWord};
