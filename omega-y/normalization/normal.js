/* Weak magma ω-Y. Root coordinates and jump exponents, high scale first.
 * No finite integer is used in place of ω. All numerical entries and
 * jump exponents are BigInts. Column numbers are zero-based internally.
 */
'use strict';
const OmegaYNormal = (() => {
  const min=(a,b)=>a<b?a:b, max=(a,b)=>a>b?a:b;
  const assert=(test,msg)=>{if(!test)throw new Error(msg)};
  const show=w=>w.join(',')||'∅';
  function parse(src) {
    let a=src;
    if(!Array.isArray(a)) {
      let s=String(a).trim();
      if(!s||s==='∅')return [];
      if((s[0]==='['&&s.at(-1)===']')||(s[0]==='('&&s.at(-1)===')'))s=s.slice(1,-1).trim();
      if(!s)return [];
      assert(/^\d+(?:(?:\s*[,，]\s*|\s+)\d+)*$/.test(s),'请用逗号或空格分隔正整数。');
      a=s.split(/[,，\s]+/);
    }
    const w=a.map(x=>{
      assert(typeof x!=='number'||Number.isSafeInteger(x),'大整数请用十进制文本或 BigInt 输入。');
      assert(/^\d+$/.test(String(x))&&BigInt(x)>0n,'输入的每一项都须为正整数。');
      return BigInt(x);
    });
    assert(!w.length||w[0]===1n,'非空 ω-Y 式必须以 1 开头。');
    return w;
  }
  const same=(c,d)=>c.length===d.length&&c.every((h,i)=>h===d[i]);
  const sameTable=(A,B)=>A.length===B.length&&A.every((c,i)=>same(c,B[i]));
  function cmp(c,d) {
    assert(c.length===d.length,'比较的两列有不同的编号。');
    for(let i=c.length-1;i>=0;--i)if(c[i]!==d[i])return c[i]<d[i]?-1:1;
    return 0;
  }
  const top=c=>c.reduce(max,'');
  function first(arr,pred) {
    let l=0,r=arr.length;
    while(l<r){const m=Math.floor((l+r)/2);if(pred(arr[m]))r=m;else l=m+1;}
    return l;
  }
  function create(options={}) {
    // A key is a chain of pairs (column,jump). Columns strictly increase,
    // exponents strictly decrease. Proper extensions precede their prefix.
    // The string order agrees with the infinite, eventually constant root vector.
    const empty='',endMark='\uffff';
    const meta=new Map([[empty,{q:-1,d:-1n,prefix:'',first:-1}]]);
    const info=h=>meta.get(h);
    const root=h=>info(h).q, deg=h=>info(h).d;
    function address(prefix,q,d) {
      d=BigInt(d);
      assert(d>=0n && q>root(prefix) && (!prefix||d<deg(prefix)),'无效的根列或跳跃次数。');
      const s=String(d);
      assert(s.length<=999999 && q<4294967295,'地址长度超过当前实现的上限。');
      const h=prefix.slice(0,-1)+String(q).padStart(10,'0')+String(s.length).padStart(6,'0')+s+endMark;
      if(!meta.has(h))meta.set(h,{prefix,q,d,first:prefix?info(prefix).first:q});
      return h;
    }
    function pairs(h) {
      const a=[];
      while(h){const {q,d,prefix}=info(h);a.push([q,d]);h=prefix;}
      return a.reverse();
    }
    const name=h=>!h?'·':pairs(h).map(([q,d])=>(q+1)+':'+d).join('/');
    const key=(q,d)=>address('',q,d);
    function shift(h,a,delta) {
      if(!h||!delta||root(h)<a)return h;
      const x=info(h);
      return address(shift(x.prefix,a,delta),x.q+delta,x.d);
    }
    // h is available at column j exactly when every consecutive pair of
    // owners admits the corresponding prefix. Last owner j means a free port.
    function has(A,j,h) {
      while(h){
        const p=root(h);
        if(p>j||(p<j&&A[j][p]<h))return false;
        j=p;h=info(h).prefix;
      }
      return true;
    }
    const memo=new WeakMap();
    function cache(A,j) {
      let c=memo.get(A[j]);
      if(!c){c={floor:new Map(),prev:new Map(),next:new Map()};memo.set(A[j],c)}
      return c;
    }
    // Only use an unbounded cut through min(...,finite address).
    function floor(A,j,h,strict=false) {
      if(!h)return empty;
      if(info(h).first>j)return h;
      const c=cache(A,j),m=strict?c.prev:c.floor;
      if(m.has(h))return m.get(h);
      if(!strict&&has(A,j,h))return h;
      let ans=empty;
      if(root(h)<j&&deg(h)>0n&&has(A,j,h)) {
        ans=address(h,j,deg(h)-1n);
      } else {
        let t=h,u='';
        while(t&&root(t)>=j){u=t;t=info(t).prefix;}
        if(u&&has(A,j,t)){
          const d=root(u)>j?deg(t)-1n:deg(u)-(u!==h||strict?1n:0n);
          if(d>=0n)ans=address(t,j,d);
        }
        for(let i=j-1;i>=0;--i){
          const b=A[j][i];
          if(b<=ans)continue;
          if(b<h||(b===h&&!strict))ans=b;
          else ans=max(ans,floor(A,i,h,strict));
        }
      }
      m.set(h,ans);return ans;
    }
    const prev=(A,j,h)=>floor(A,j,h,true);
    function next(A,j,h) {
      const c=cache(A,j).next;
      if(c.has(h))return c.get(h);
      let out;
      if(root(h)===j) {
        const {prefix,d}=info(h);
        out=prefix&&d+1n===deg(prefix)?prefix:address(prefix,j,d+1n);
      } else {
        let t='';
        for(let i=0;i<j;++i)if(A[j][i]>h) {
          const u=next(A,i,floor(A,i,h));
          if(!t||u<t)t=u;
        }
        out=!t?key(j,0n):deg(t)>0n?address(t,j,0n):t;
      }
      c.set(h,out);return out;
    }
    function lower(A,c) {
      const h=top(c);
      if(!h)return null;
      const r=c.lastIndexOf(h);
      return A[r].concat(prev(A,r,h),c.slice(r+1));
    }
    function up(A,c) {
      let peak='';
      for(let j=c.length-1;j>=0;--j) {
        const h=next(A,j,c[j]);
        if(h>peak&&A[j].every((z,i)=>z===c[i]))
          return A[j].map((z,i)=>min(z,floor(A,i,h))).concat(h,c.slice(j+1));
        peak=max(peak,c[j]);
      }
      throw new Error('非首列找不到数值后继。');
    }
    // The real edges in column j are the union of the eligible initial
    // segments selected at earlier columns. One edge ending in degree d
    // introduces d free ports just before it, each with the same mass.
    let nodes=0,visits=0;
    const nodeLimit=options.maxNodes??180000;
    // Compressed arithmetic for columns with very long jump intervals.
    // A trie is traversed in postorder. At each address u the earliest
    // owner and all active descendants update simultaneously. A child
    // subtracts its nearest active parent's pre-update value. The last
    // component integrates the new value in the requested column.
    const stem=(b,p)=>b.slice(0,-1)+String(p).padStart(10,'0');
    const component=(h,head)=>{
      const f=head.length,n=Number(h.slice(f,f+6));
      return BigInt(h.slice(f+6,f+6+n));
    };
    const matrixMemo=new Map();
    let work=0;
    function charge(n){
      work+=n;
      assert(work<=(options.maxWork??200000000),'本次数值计算达到预算，尚未得出结果。');
    }
    function unit(n){
      return Array.from({length:n},(_,i)=>Array.from({length:i+1},(_,j)=>i===j?1n:0n));
    }
    function product(A,B){
      const C=B.map(row=>row.slice());
      for(let i=1;i<A.length;i++)for(let k=0;k<i;k++){
        const a=A[i][k];
        if(a!==0n)for(let j=0;j<=k;++j)C[i][j]+=a*B[k][j];
      }
      return C;
    }
    function act(A,x,inverse=false) {
      const y=x.slice();
      for(let i=1;i<y.length;i++)for(let j=0;j<i;j++)
        if(A[i][j]!==0n)y[i]+=inverse?-A[i][j]*y[j]:A[i][j]*x[j];
      return y;
    }
    function diffMatrices(values,n){
      const out=Array.from({length:n},(_,i)=>Array.from({length:i},()=>[]));
      for(let i=1;i<n;++i)for(let j=0;j<i;++j){
        let seq=values.slice(0,1+(i-j)*(i+j+1)/2).map(m=>m[i][j]);
        const a=out[i][j];
        while(seq.length){
          a.push(seq[0]);
          let some=false;
          for(let k=0;k+1<seq.length;k++){seq[k]=seq[k+1]-seq[k];if(seq[k]!==0n)some=true}
          seq.pop();if(!some)break;
        }
        while(a.length&&a.at(-1)===0n)a.pop();
      }
      return out;
    }
    // On an interval with no cut strictly inside a subtree, the active
    // graph E is constant. G_p(n) reads that subtree for 0 <= d < n.
    // G_p(n+1) = U_p G_{q_last}(n)...G_{q_first}(n) G_p(n).
    // Unipotence bounds degree(i,j) by (i(i+1)-j(j+1))/2. Only integer
    // addition and multiplication and exact binomial division are used.
    function matrices(E,hasLast,need) {
      const m=E.length,n=m+1,D=m*(m+1)/2;
      const id=(hasLast?'t':'f')+E.map(r=>r.map(x=>x?'1':'0').join('')).join('/');
      let a=matrixMemo.get(id);
      if(!a){
        charge(2*n*n*n);
        const u=E.map((r,p)=>{
          const a=unit(n);
          for(let i=p+1;i<m;i++)if(r[i]){
            for(let j=i-1;j>=p;j--)if(r[j]&&E[j][i]){a[i][j]--;break}
          }
          if(hasLast&&r[m-1])for(let j=0;j<m;j++)a[m][j]=a[m-1][j];
          return a;
        });
        a={u,g:E.map(()=>unit(n)),values:[unit(n)],coeff:null};
        if(matrixMemo.size>90)matrixMemo.clear();
        matrixMemo.set(id,a);
      }
      const lim=Number(min(need,BigInt(D)));
      for(let t=a.values.length;t<=lim;t++){
        charge(m*m*m*(1+m*m)/4);
        for(let p=0;p<m;p++){
          let v=a.g[p];
          for(let q=p+1;q<m;q++)if(E[p][q])v=product(a.g[q],v);
          a.g[p]=product(a.u[p],v);
        }
        a.values.push(a.g[0]);
      }
      if(need>BigInt(D)&&!a.coeff)a.coeff=diffMatrices(a.values,n);
      return k=>{
        if(k<BigInt(a.values.length))return a.values[Number(k)];
        charge(n*n*D/2);
        const bin=[1n];
        for(let i=1;i<=D;i++)bin.push(bin[i-1]*(k-BigInt(i-1))/BigInt(i));
        const M=unit(n);
        for(let i=1;i<n;i++)for(let j=0;j<i;j++) {
          const c=a.coeff[i][j];
          for(let k=0;k<c.length;k++)M[i][j]+=bin[k]*c[k];
        }
        return M;
      };
    }
    function sweep(profile,goal,amount) {
      const {j,previous}=profile,A=previous;
      charge((j+1)*(j+1));
      const v=Array.from({length:j+1},(_,i)=>A[i].value),edges=[];
      for(let i=0;i<j;i++)for(let q=i+1;q<=j;q++)if(A[q].col[i])edges.push(A[q].col[i]);
      if(goal)edges.push(goal);
      let accum=0n,found='';
      const seek=amount!==null;
      function finish(h){
        assert(!found,'重复读到目标地址。');found=h;
      }
      function single(b,p,d) {
        const h=address(b,p,d),active=[p];
        for(let i=p+1;i<=j;i++)if(A[i].col[p]>=h)active.push(i);
        for(let i=1;i<active.length&&!found;i++)group(h,active[i]);
        if(found)return;
        for(let i=active.length-1;i>0;--i){
          const m=active[i];let z=i-1;
          while(z>0&&A[m].col[active[z]]<h)--z;
          v[m]-=v[active[z]];
          assert(v[m]>0n,'地址递推得到非正阶差。');
        }
        if(active.at(-1)===j){
          accum+=v[j];
          if(seek?accum>=amount:h===goal)finish(h);
        }
      }
      function plain(b,p,lo,hi){
        if(found||lo>=hi)return;
        const h=address(b,p,lo),active=[p];
        for(let i=p+1;i<=j;i++)if(A[i].col[p]>=h)active.push(i);
        if(active.length===1)return;
        if(hi<=3n||hi<=9n&&active.length<=5){
          for(let d=lo;d<hi&&!found;d++)single(b,p,d);
          return;
        }
        charge(active.length*active.length);
        const E=active.map(i=>active.map(q=>i===q||q>i&&A[q].col[i]>=h));
        const mat=matrices(E,active.at(-1)===j,hi);
        const w=active.map(i=>v[i]).concat(accum),base=lo?act(mat(lo),w,true):w;
        const value=k=>k===lo?w:act(mat(k),base);
        let result=value(hi),hit=null;
        if(seek&&result.at(-1)>=amount){
          let l=lo,r=hi;
          while(r-l>1n){
            const x=(l+r)>>1n;
            if(value(x).at(-1)>=amount)r=x;else l=x;
          }
          hit=l;result=value(l);
        }
        for(let i=0;i<active.length;i++)v[active[i]]=result[i];
        accum=result.at(-1);
        if(hit!==null)single(b,p,hit);
      }
      function group(b,p) {
        charge(j+1);
        const D=b?deg(b):null;
        if(D===0n)return;
        const head=stem(b,p);
        if(p===j){
          let n=null;
          if(seek)n=(amount-accum-1n)/v[j]+1n;
          else if(goal.startsWith(head))n=component(goal,head)+1n;
          if(n!==null&&(D===null||n<=D)){
            accum+=n*v[j];finish(address(b,j,n-1n));return;
          }
          assert(D!==null,'目标地址不在所用列上。');accum+=D*v[j];return;
        }
        let N=0n;
        for(let i=p+1;i<=j;i++){
          const h=A[i].col[p];
          if(h.startsWith(head)){
            const k=component(h,head);
            N=max(N,k+(address(b,p,k)===h?1n:0n));
          }else if(h>head){assert(D!==null,'地址超过所属列。');N=D;break;}
        }
        if(D!==null)N=min(N,D);
        if(!N)return;
        const cuts=new Set();
        for(const h of edges)if(h.startsWith(head)){
          const k=component(h,head);
          if(k<N)cuts.add(k);
        }
        let lo=0n;
        for(const d of [...cuts].sort((a,b)=>a<b?-1:a>b?1:0)){
          plain(b,p,lo,d);
          if(found)return;
          single(b,p,d);
          if(found)return;
          lo=d+1n;
        }
        plain(b,p,lo,N);
      }
      for(let i=0;i<=j&&!found;i++)group('',i);
      assert(found&&(seek?accum>=amount:found===goal),'数值搜索没有定位目标地址。');
      return [found,accum];
    }
    function massAt(p,h) {
      if(!h)return 0n;
      if(p.sparse){
        const cached=p.masses.get(h);if(cached!==undefined)return cached;
        const [,z]=sweep(p,h,null);p.masses.set(h,z);return z;
      }
      if(info(h).first===p.j)return p.total+deg(h)+1n;
      const i=first(p.events,e=>e.h>=h);
      if(i===p.events.length)return p.total;
      const e=p.events[i];
      if(e.h===h)return e.total;
      assert(root(h)===p.j&&info(h).prefix===e.h,'地址没有对应的数值位置。');
      return e.base+e.before*(deg(h)+1n);
    }
    function takeMass(p,x) {
      if(p.sparse){const r=sweep(p,'',x);p.masses.set(...r);return r;}
      if(x>p.total)return [key(p.j,x-p.total-1n),x];
      const e=p.events[first(p.events,e=>e.total>=x)];
      if(e.total-e.after<x)return [e.h,e.total];
      const d=(x-e.base-1n)/e.before;
      return [address(e.h,p.j,d),e.base+e.before*(d+1n)];
    }
    function addProfile(profiles,c,value) {
      const j=c.length,contrib=new Map();
      let sparse=options.sparse===true,estimate=0n;
      for(let i=0;i<j;i++)if(c[i]){
        if(profiles[i].sparse){sparse=true;break;}
        estimate+=profiles[i].count+(info(c[i]).first===i?deg(c[i])+1n:0n);
      }
      if(sparse||options.sparse!==false&&estimate>BigInt(Math.max(1,Math.min(8000,nodeLimit-nodes)))) {
        profiles.push({j,col:c,value,sparse:true,previous:profiles,masses:new Map()});
        return;
      }
      function inc(h,weight) {
        ++visits;
        if(!contrib.has(h)){
          if(++nodes>nodeLimit)throw new Error('当前山脉超过节点预算，未得出结果。');
          contrib.set(h,weight);
        }else contrib.set(h,contrib.get(h)+weight);
      }
      for(let i=0;i<j;++i)if(c[i]){
        const last=c[i],p=profiles[i];
        for(const e of p.events) {
          const n=e.h<=last?deg(e.h):info(last).prefix===e.h?deg(last)+1n:0n;
          for(let d=0n;d<n;d++)inc(address(e.h,i,d),e.before);
          if(e.h>last)break;
          inc(e.h,e.after);
          if(e.h===last)break;
        }
        if(info(last).first===i)for(let d=0n;d<=deg(last);d++)inc(key(i,d),1n);
      }
      let v=value,total=0n;
      const events=[];
      for(const h of [...contrib.keys()].sort()){
        const before=v,base=total;
        v-=contrib.get(h);
        total+=before*deg(h)+v;
        events.push({h,base,before,after:v,total});
      }
      assert(v===1n,'阶差列顶端未归一。');
      profiles.push({j,col:c,value,total,events,count:events.reduce((n,e)=>n+deg(e.h)+1n,0n)});
    }
    function readColumn(p,v) {
      const c=new Array(p.length).fill('');
      for(let j=c.length-1;j>=0;--j)if(v>p[j].value){
        const [h,b]=takeMass(p[j],v-p[j].value);
        c[j]=h;v-=b;
      }
      assert(v===1n,'列值分解未归一。');return c;
    }
    function encode(vals) {
      const p=[];
      return vals.map((v,j)=>{
        const c=readColumn(p,v);
        if(j+1<vals.length)addProfile(p,c,v);
        return c;
      });
    }
    function decode(A,check=true,p=[]) {
      return A.map((c,j)=>{
        let v=1n;
        assert(c.length===j,'列宽不符。');
        for(let i=0;i<j;i++)if(c[i]){
          assert(has(A,i,c[i]),'第 '+(j+1)+' 列的祖先地址不存在。');
          v+=massAt(p[i],c[i]);
        }
        if(check)assert(same(c,readColumn(p,v)),'第 '+(j+1)+' 列反向读数不符。');
        if(j+1<A.length)addProfile(p,c,v);
        return v;
      });
    }
    function gate(m,c) {
      const h=top(c),a=c.lastIndexOf(h);
      assert(h&&a>=0&&a<m,'缺少坏根。');
      return {m,c,h,a,w:m-a};
    }
    function copyColumn(A,a,d,old) {
      const z=a+d,b=shift(old[a],a,d),c=old.slice(0,a);
      for(let j=a;j<z;j++)c.push(min(A[z][j],floor(A,j,b)));
      for(let j=a;j<old.length;j++)c.push(shift(old[j],a,d));
      return c;
    }
    function at(A,g,i,virtual=false) {
      const {m,c,a,w}=g;
      if(i===m)return virtual?c:lower(A,c);
      const u=a+1+(i-a-1)%w;
      return copyColumn(A,a,i-u,u===m&&virtual?c:A[u]);
    }
    function unfold(A,n,virtual=false) {
      const m=A.length-1;
      if(m<0)return [];
      const T=A.slice(0,m);
      if(!top(A[m]))return T;
      const g=gate(m,A[m]);
      assert(m+n*g.w+(virtual?1:0)<=(options.maxColumns??4000),'展开超出列数预算。');
      for(let i=m;i<m+n*g.w;i++)T.push(at(T,g,i));
      if(virtual)T.push(at(T,g,T.length,true));
      return T;
    }
    function locate(A,saved=[]) {
      if(A.length<3)return null;
      if(!saved.length)saved[2]=gate(1,up(A,A[1]));
      for(let x=saved.length-1;x<A.length;++x) {
        let g=saved[x];const d=cmp(at(A,g,x),A[x]);
        if(d<0) {
          const {a,w}=g,v=a+Math.floor((x-a-1)/w)*w;
          assert(a<v&&v<x,'越界列与周期不相容。');
          return {...g,x,v,f:x-v+a};
        }
        if(d>0)g=gate(x,up(A,A[x]));
        saved[x+1]=g;
      }
      return null;
    }
    // Invert the simultaneous motion of all root coordinates. The first
    // address component in the inserted interval is rounded upwards.
    function unshift(h,a,v) {
      if(!h||root(h)<a)return {h,gap:false};
      let out='';
      for(const [q,t] of pairs(h)) {
        if(q>=a&&q<v)return {h:address(out,a,0n),gap:true};
        out=address(out,q>=v?q-(v-a):q,t);
      }
      return {h:out,gap:false};
    }
    function project(A,g) {
      const {a,x,v,f}=g,d=v-a,c=A[x],u=new Array(f);
      let stop=-1,kind='direct';
      for(let j=f-1;j>=a;j--) {
        const z=c[j+d],r=unshift(z,a,v);
        const cross=j===a&&c.slice(a,v).some(e=>e>z);
        if(r.gap||cross||!has(A,j,r.h)){
          stop=j;
          kind=cross?r.gap?'bridge':'cap':'lift';
          const h=next(A,j,floor(A,j,r.h,!cross||r.gap));
          u[j]=h;break;
        }
        u[j]=r.h;
      }
      if(stop>=0) {
        const h=u[stop];
        assert(u.slice(stop+1).every(e=>e<h),'投影后的右侧出现过高地址。');
        for(let j=0;j<stop;++j)u[j]=min(A[stop][j],floor(A,j,h));
      }else for(let j=0;j<a;j++)u[j]=c[j];
      const k=top(u),r=u.lastIndexOf(k),F=A.slice(0,f).concat([u]);
      assert(k&&cmp(u,A[f])>0,'投影没有提高首个变化列。');
      const left=copyColumn(A,a,d,lower(A,u)),right=copyColumn(A,a,d,u);
      assert(cmp(left,c)<0&&cmp(c,right)<=0,'末列越出投影区间。');
      const D=lower(A,c);
      return {F,r,k,kind,stop,seam:!same(left,D),D};
    }
    function paste(A,t,F) {
      const d=F.length-t;
      return F.concat(A.slice(t).map(c=>{
        const p=c.slice(0,Math.min(t,F.length));
        if(d>0)p.push(...new Array(d).fill(''));
        if(d<0)for(let i=F.length;i<t;++i)assert(!c[i],'待删列仍有后段引用。');
        return p.concat(c.slice(t).map(z=>shift(z,t,d)));
      }));
    }
    function child(A,i,a) {
      for(let b=a+1;b<i;b++)if(A[i][b])return b;
      assert(i>a&&A[i][a],'缺少底行分支。');return i;
    }
    function end(A,a,h) {
      const i=A.findLastIndex(c=>c[a]>h);
      if(i<0)return -1;
      const b=child(A,i,a);
      return A.findLastIndex((c,j)=>j===b||j>b&&c[b]!==empty);
    }
    // The first address *after* the transported predecessor is the
    // corrected cut. A positive final exponent already has an internal
    // predecessor in the same run, with no inserted slot in between.
    function split(A,a,h,l) {
      const c=A[l],m=top(c),y=c.lastIndexOf(m),q=root(m);
      const T=A.slice(0,a+1).concat([A[a].concat(h)]);
      for(let i=a+1;i<l;++i)T.push(copyColumn(T,a,1,A[i]));
      const U=copyColumn(T,a,1,lower(A,c));
      const corrected=up(T,U);
      const sat=y===a&&m<=h&&deg(m)===0n&&end(A,q,m)>l;
      if(sat) {
        const raw=copyColumn(T,a,1,c);
        T.push(raw.map((b,i)=>min(b,floor(T,i,m,i>a+1))));
      }else T.push(corrected);
      return paste(A,l+1,T);
    }
    function change(A,g,protect=false) {
      const {a,x,v,f,h}=g;
      if(h===next(A,a,''))return {Q:paste(A,v,A.slice(0,a)),kind:'sibling'};
      const {F,r,k,kind,seam,stop,D}=project(A,g);
      const b=child(A,x,a),more=x+1<A.length&&!!A[x+1][b];
      const q=root(k),u=root(h);
      const low=r===a&&k<h,cut=low&&A[x][v]<k;
      const cap=low&&seam&&!cut&&D[v]<k;
      const capH=u===a&&deg(h)>0n?info(h).prefix:h;
      const e0=low&&deg(k)===0n?end(A,q,k):-1,e2=capH?end(A,a,capH):-1;
      const e1=u<a&&deg(h)===0n?end(A,u,h):-1;
      const active=more||(seam&&!(cap&&e0>x)),t=active?b:x+1;
      // A positive free exponent has an internal predecessor. A clone
      // can only be forced at the enclosing real event (if there is one).
      let base=a,mask=capH||h,l=e2;
      if(u<a&&e1>=t&&A.slice(t).some(c=>c[a]>=h)){base=u;l=e1}
      if((cut||cap&&active&&!more&&e2<=x)&&e0>=t){base=q;mask=k;l=e0}
      const guard=l>=t;
      const spacer=protect&&guard&&base<q&&q<=a&&end(A,q,k)>=x;
      if(spacer){
        const H=prev(A,a,h);
        F.push(A[a].map((y,i)=>min(y,floor(A,i,H))).concat(H,new Array(f-a).fill('')));
      }
      const Q=guard?paste(split(A,base,mask,l),base+1,F):paste(A,t,F);
      return {Q,kind,b,active,guard,seam,stop,base,mask,l,spacer,exposed:cap&&e0>x};
    }
  function fromRaisedPrefix(A,f,g) {
    if (f===g.m) return true;
    let t=gate(f,up(A,A[f]));
    for (let i=f+1;i<=g.m;i++) {
      const d=cmp(at(A,t,i),i===g.m ? g.c : A[i]);
      if (d<0) return false;
      if (d>0 && i<g.m) t=gate(i,up(A,A[i]));
    }
    return true;
  }
  function laterGate(A,first) {
    for (let m=A.length-2;m>first.m;m--) {
      const g=gate(m,up(A,A[m]));
      for (let x=m+1;x<A.length;x++) {
        const d=cmp(at(A,g,x),A[x]);
        if (d===0) continue;
        if (d<0) {
          const {a,w}=g,v=a+Math.floor((x-a-1)/w)*w,f=x-v+a;
          if (fromRaisedPrefix(A,f,g)) return {...g,x,v,f,relative:true};
        }
        break;
      }
    }
    return first;
  }
  // First failing column, shortest return period. See returns.md.
  function shortestGate(A,first) {
    const x=first.x;
    let best=first;
    search: for (let m=x-1;m>=1 && best.w>1;--m) {
      const g=gate(m,up(A,A[m]));
      if (g.w>=best.w) continue;
      for (let j=m+1;j<x;j++) if (cmp(at(A,g,j),A[j])) continue search;
      if (cmp(at(A,g,x),A[x])>=0) continue;
      const {a,w}=g,v=a+Math.floor((x-a-1)/w)*w;
      best={...g,x,v,f:x-v+a};
    }
    assert(fromRaisedPrefix(A,best.f,best),'最短周期无法从相应前缀到达。');
    return best;
  }
  // A full virtual copy is redundant. Its final bad root is the
  // position of the previous last column. Match the entire table before
  // contracting it. The cofinal identity (X^(1))[n] = X[n+1] applies.
  function contract(A) {
    const x=A.length-1, h=top(A[x]);
    if (!h) return null;
    const m=A[x].lastIndexOf(h), w=x-m, a=m-w;
    if (a<0) return null;
    const c=up(A,A[m]), g=gate(m,c);
    if (g.a!==a || shift(g.h,a,w)!==h) return null;
    for (let i=x;i>=m;--i) if (!same(A[i],at(A,g,i,i===x))) return null;
    return {g:{...g,x,v:m,f:m},Q:A.slice(0,m).concat([c]),kind:'fold'};
  }
    function standardPath(A,values,p) {
      if(A.length<2)return {seed:'1,2',deletions:2-A.length,rounds:[]};
      const seed='1,'+(values[1]+1n),rounds=[];
      let g=gate(1,up(A,A[1]));
      function add(n,from,to) {
        const copies=Math.ceil((n-g.m)/g.w);
        rounds.push({column:g.m+1,root:g.a+1,copies,take:n,trim:g.m+copies*g.w-n,
          from:String(from),to:String(to),lowerings:String(from-to)});
      }
      for(let i=2;i<A.length;i++){
        const c=at(A,g,i),d=cmp(c,A[i]);
        assert(d>=0,'输出的第 '+(i+1)+' 列超过生成路径。');
        if(d>0){
          const v=p?c.reduce((s,h,j)=>s+massAt(p[j],h),1n):decode(A.slice(0,i).concat([c]),false).at(-1);
          assert(v>values[i],'数值不符合路径上的比较。');
          add(i+1,v,values[i]+1n);g=gate(i,up(A,A[i]));
        }
      }
      add(A.length,values.at(-1),values.at(-1));
      return {seed,deletions:0,rounds};
    }
    function normalize(src) {
      const vals=parse(src),saved=[],history=[],stats={fold:0,lift:0,bridge:0,cap:0,sibling:0,direct:0,split:0,kept:0,spacer:0,relative:0,shortest:0};
      const stepsLimit=options.maxSteps??10000,columns=options.maxColumns??2000;
      assert(vals.length<=columns,'输入超过列数预算。');
      let steps=0,peak=vals.length,A=encode(vals);
      const fast=options.shortcuts===false?0:2048+64*A.length;
      for(;;){
        let g=locate(A,saved);if(!g)break;
        assert(steps<stepsLimit,'达到改写次数上限，尚未得出标准式。');
        const protect=steps>=fast;
        const short=protect?null:contract(A);
        if(protect)g=shortestGate(A,g);
        else if(!short&&options.relative!==false)g=laterGate(A,g);
        const z=short||change(A,g,protect),Q=z.Q;
        if(short)g=z.g;
        assert(Q.length<=columns,'中间式超过列数预算，尚未得出标准式。');
        assert(g.f<Q.length&&cmp(Q[g.f],A[g.f])>0,'首个变化列没有严格提高。');
        ++steps;peak=Math.max(peak,Q.length);stats[z.kind]++;
        if(protect)stats.shortest++;
        if(g.relative)stats.relative++;
        if(z.guard)stats.split++;
        if(z.spacer)stats.spacer++;
        if(z.guard||z.active)stats.kept++;
        const want=history.length<(options.trace??0);
        let decoded;
        if(options.verifySteps||want||options.onStep)decoded=decode(Q);
        if(want||options.onStep) {
          const row={step:steps,x:g.x+1,a:g.a+1,v:g.v+1,f:g.f+1,period:g.w,key:name(g.h),
            kind:z.kind,relative:!!g.relative,shortest:protect,spacer:!!z.spacer,keep:!!(z.guard||z.active),
            split:z.guard?{at:z.base+1,through:z.l+1,key:name(z.mask)}:null,
            before:A.length,after:Q.length,result:show(decoded)};
          if(want)history.push(row);
          if(options.onStep)options.onStep(row);
        }
        A=Q;
        saved.length=g.f<2?0:Math.min(saved.length,g.f+1);
        if(options.progress&&(steps===1||steps%100===0))options.progress({steps,columns:A.length,peak});
      }
      const p=[],result=decode(A,true,p);
      assert(!locate(A),'结果没有通过重新扫描。');
      const path=options.path===false?null:standardPath(A,result,p);
      return {input:show(vals),output:show(result),standard:!steps,length:A.length,steps,peak,stats,history,path};
    }
    function expand(src,n,virtual=false) {
      assert(Number.isSafeInteger(n)&&n>=0,'复制次数须为非负整数。');
      return show(decode(unfold(encode(parse(src)),n,virtual)));
    }
    return {normalize,expand,isStandard:src=>!locate(encode(parse(src))),tables:{
      info,root,key,address,name,pairs,deg,shift,has,prev,floor,next,same,cmp,top,sameTable,encode,decode,lower,up,copyColumn,gate,at,unfold,locate,project,split,end,change,shortestGate,laterGate,contract,fromRaisedPrefix,standardPath,readColumn,addProfile,massAt,takeMass
    }};
  }
  return {create,parse,show,normalize:(s,o)=>create(o).normalize(s),expand:(s,n,virtual=false,o)=>create(o).expand(s,n,virtual),
    isStandard:(s,o)=>create(o).isStandard(s)};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=OmegaYNormal;
