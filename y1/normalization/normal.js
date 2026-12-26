/* 1-Y normalization. All column indices and layers are zero-based here.
 * Labels are (extraction layer, root column of the row), ordered lexicographically.
 * 0 denotes no edge. No finite approximation to omega is used.
 */
'use strict';
const OneYNormal = (() => {
  const RADIX = 2 ** 32, BIG = 1n << 32n;
  const plusOne = k => typeof k === 'number' ? k + 1 : k + 1n;
  const minusOne = k => typeof k === 'number' ? k - 1 : k - 1n;
  const min = (x, y) => x < y ? x : y;
  function key(k, q) {
    if (k < 2097152) return Number(k) * RADIX + q + 1;
    return BigInt(k) * BIG + BigInt(q + 1);
  }
  const tier = h => typeof h === 'number' ? Math.floor(h / RADIX) : h / BIG;
  const rootOfRow = h => (typeof h === 'number' ? h % RADIX : Number(h % BIG)) - 1;
  const moved = (h, d) => typeof h === 'number' ? h + d : h + BigInt(d);
  const shift = (h, a, d) => rootOfRow(h) < a ? h : moved(h, d);

  function requireThat(ok, msg) {
    if (!ok) throw new Error(msg);
  }
  function parse(src) {
    if (Array.isArray(src)) {
      return src.map(x => {
        requireThat(typeof x !== 'number' || Number.isSafeInteger(x), '大整数请用字符串或 BigInt 输入。');
        requireThat(/^\d+$/.test(String(x)), '每一项都须为正整数。');
        return BigInt(x);
      });
    }
    let s = String(src).trim();
    if (s === '∅' || !s) return [];
    if (s.startsWith('[') && s.endsWith(']') || s.startsWith('(') && s.endsWith(')')) s = s.slice(1,-1).trim();
    if (!s) return [];
    requireThat(/^\d+(?:(?:\s*[,，]\s*|\s+)\d+)*$/.test(s), '请用逗号或空格分隔正整数，空式可写 ∅。');
    return s.split(/[,，\s]+/).map(BigInt);
  }
  function read(src) {
    const s = parse(src);
    requireThat(!s.length || s[0] === 1n, '非空 1-Y 式必须以 1 开头。');
    requireThat(s.every(x => x > 0n), '每一项都须为正整数。');
    return s;
  }
  const same = (c,d) => c.length === d.length && c.every((z,j) => z === d[j]);
  const sameTable = (A,T) => A.length === T.length && A.every((c,i) => same(c,T[i]));
  const top = c => c.reduce((x,y) => x > y ? x : y, 0);
  const cmp = (c,d) => {
    for (let j=c.length-1; j>=0; --j) if (c[j] !== d[j]) return c[j] < d[j] ? -1 : 1;
    return 0;
  };
  function floor(A, j, h) {
    if (!h) return 0;
    const k = tier(h);
    for (let q=Math.min(j, rootOfRow(h)); q>=0; --q)
      if (q === j || A[j][q] >= key(k,q)) return key(k,q);
    return k ? key(minusOne(k),j) : 0;
  }
  const prev = (A,j,h) => floor(A,j,minusOne(h));
  function next(A, j, h) {
    let k = tier(h);
    for (let q=rootOfRow(h)+1; q<=j; ++q)
      if (q === j || A[j][q] >= key(k,q)) return key(k,q);
    k = plusOne(k);
    for (let q=0; q<=j; ++q)
      if (q === j || A[j][q] >= key(k,q)) return key(k,q);
  }

  // M_i(h) is the sum, up through label h, of column i's values one
  // position above each of its row labels. A column c has value
  // 1 + sum_j M_j(c[j]). Between consecutive changes in the forests,
  // each partial sum within a layer is a polynomial of degree at most i.
  // Forward differences let even very long constant runs be read exactly.
  function binomialSum(coeffs, n, integral) {
    let b=1n, sum=0n, r=0n;
    for (let i=0; i<coeffs.length; ++i) {
      if (integral || i) {
        if (n === r) break;
        b = b * (n-r) / ++r;
      }
      sum += b * coeffs[i];
    }
    return sum;
  }
  function differences(samples) {
    const out=[];
    while (samples.length) {
      out.push(samples[0]);
      if (samples.length === 1) break;
      samples = samples.slice(1).map((x,i) => x - samples[i]);
    }
    while (out.length>1 && out.at(-1) === 0n) out.pop();
    return out;
  }
  function firstIndex(arr, pred) {
    let l=0, r=arr.length;
    while (l<r) {
      const m=(l+r)>>>1;
      if (pred(arr[m])) r=m; else l=m+1;
    }
    return l;
  }
  const sumBeforeLayer = (s,n) => n === 0n ? s.base : s.base + binomialSum(s.rows.at(-1),n,true);
  function massAt(profile,h) {
    if (!h) return 0n;
    const k=BigInt(tier(h)), q=rootOfRow(h);
    if (k>=profile.tail) return profile.total + (k-profile.tail) + (q>=profile.i ? 1n : 0n);
    const s=profile.parts[firstIndex(profile.parts,p => k<p.end)];
    const t=k-s.start;
    const j=firstIndex(s.order,p => p>q)-1;
    return sumBeforeLayer(s,t) + (j<0 ? 0n : binomialSum(s.rows[j],t,false));
  }
  function takeMass(p,amount) {
    if (amount>p.total) return [key(p.tail+amount-p.total-1n,p.i),amount];
    const s=p.parts[firstIndex(p.parts,b => b.total>=amount)];
    let l=0n, r=s.end-s.start;
    while (r-l>1n) {
      const m=(l+r)>>1n;
      if (sumBeforeLayer(s,m)<amount) l=m; else r=m;
    }
    const b=sumBeforeLayer(s,l);
    const j=firstIndex(s.rows,c => binomialSum(c,l,false)>=amount-b);
    return [key(s.start+l,s.order[j]), b+binomialSum(s.rows[j],l,false)];
  }
  function addProfile(p,c,breaks) {
    const i=c.length, terms=[];
    let value=1n, last=-1n;
    for (let j=0;j<i;++j) if (c[j]) {
      const h=c[j], k=BigInt(tier(h));
      if (k>last) last=k;
      breaks.add(k);
      breaks.add(k+1n);
      value+=massAt(p[j],h);
      terms.push([p[j],h]);
    }
    let total=0n;
    const parts=[];
    if (terms.length) {
      const cuts=Array.from(breaks).filter(k => k<=last+1n).sort((a,b)=>a<b?-1:a>b?1:0);
      for (let b=1;b<cuts.length;b++) {
        const start=cuts[b-1], end=cuts[b], order=[];
        for (let q=0;q<i;q++) if (c[q]>=key(start,q)) order.push(q);
        order.push(i);
        const samples=order.map(()=>[]);
        const length=Number(min(end-start,BigInt(i+1)));
        for (let u=0;u<length;u++) {
          const k=start+BigInt(u);
          let sum=0n;
          for (let j=0;j<order.length;j++) {
            const h=key(k,order[j]);
            let delta=value;
            for (const [a,t] of terms) delta-=massAt(a,min(t,h));
            sum+=delta;
            samples[j].push(sum);
          }
        }
        const s={start,end,order,rows:samples.map(differences),base:total};
        total=s.total=sumBeforeLayer(s,end-start);
        parts.push(s);
      }
    }
    p.push({i,parts,value,total,tail:last+1n});
    return value;
  }
  function readColumn(p,v) {
    const c=new Array(p.length).fill(0);
    for (let j=c.length-1;j>=0;j--) if (v>p[j].value) {
      const [h,b]=takeMass(p[j],v-p[j].value);
      c[j]=h;
      v-=b;
    }
    requireThat(v===1n, '列值无法精确分解。');
    return c;
  }
  function encode(word) {
    const p=[], cuts=new Set([0n]);
    return word.map(v => {
      const c=readColumn(p,v);
      requireThat(addProfile(p,c,cuts)===v,'列值重建不一致。');
      return c;
    });
  }
  function decode(A,check=true) {
    const p=[], cuts=new Set([0n]);
    return A.map(c => {
      const d=p.length;
      const v=addProfile(p,c,cuts);
      if (check) {
        const rec=p.pop(), r=readColumn(p,v);
        p.push(rec);
        requireThat(c.length===d && same(c,r), '第 '+(d+1)+' 列的祖先关系未能通过回读核对。');
      }
      return v;
    });
  }

  // D keeps only the first seam. Its inverse on numerical columns takes
  // the rightmost permissible new parent, using the inherited row roots.
  function lower(A,c) {
    const h=top(c);
    if (!h) return null;
    const r=c.lastIndexOf(h);
    return A[r].concat(prev(A,r,h),c.slice(r+1));
  }
  function up(A,c) {
    let peak=0;
    for (let j=c.length-1; j>=0; --j) {
      const h=next(A,j,c[j]);
      if (h>peak && A[j].every((v,i)=>c[i]===v)) {
        return A[j].map((z,i)=>min(z,floor(A,i,h))).concat(h,c.slice(j+1));
      }
      if (c[j]>peak) peak=c[j];
    }
    throw new Error('未找到可用的后继列。');
  }
  function gate(m,c) {
    const h=top(c), a=c.lastIndexOf(h);
    requireThat(h && a>=0 && a<m, '控制式缺少坏根。');
    return {m,c,h,a,w:m-a};
  }
  // AlgoCopy.copy and AlgoPredict.predict. The stored column at the
  // first seam is already the decrement, so every later copy uses it
  // directly. Only a virtual endpoint retains the raised column.
  function copyColumn(A,a,d,old) {
    const z=a+d, b=shift(old[a],a,d), out=old.slice(0,a);
    for (let j=a;j<z;++j) out.push(min(A[z][j],floor(A,j,b)));
    for (let j=a;j<old.length;++j) out.push(shift(old[j],a,d));
    return out;
  }
  function at(A,g,i,virtual=false) {
    const {m,c,a,w}=g;
    if (i===m) return virtual ? c : lower(A,c);
    const u=a+1+(i-a-1)%w;
    return copyColumn(A,a,i-u,u===m && virtual ? c : A[u]);
  }
  function unfold(A,n,keep=false) {
    const m=A.length-1;
    if (m<0) return [];
    const T=A.slice(0,m);
    if (!top(A[m])) return T;
    const g=gate(m,A[m]);
    for (let i=m; i<m+n*g.w; ++i) T.push(at(T,g,i));
    if (keep) T.push(at(T,g,T.length,true));
    return T;
  }
  // The first failing prefix determines the previous standard generator.
  // On a rewrite no column before f changes. The cached gate at f is
  // therefore still valid, including when it starts inside the first block.
  function locate(A,cache=[]) {
    if (A.length<3) return null;
    if (!cache.length) cache[2]=gate(1,up(A,A[1]));
    for (let i=cache.length-1;i<A.length;i++) {
      let g=cache[i];
      const d=cmp(at(A,g,i),A[i]);
      if (d<0) {
        const {a,w}=g, v=a+Math.floor((i-a-1)/w)*w;
        requireThat(a<v && v<i, '首次失配位置与复制周期不一致。');
        return {...g,x:i,v,f:i-(v-a)};
      }
      if (d>0) g=gate(i,up(A,A[i]));
      cache[i+1]=g;
    }
    return null;
  }

  // Project the last column through the copied block. A key inside the
  // inserted reference rows rounds up to the original first contour row.
  // An exit to an earlier block is cut at the first such parent.
  function project(A,g) {
    const {a,x,v,f}=g, d=v-a, c=A[x];
    const u=new Array(f);
    let stop=-1, kind='direct';
    for (let j=f-1;j>=a;j--) {
      const z=c[j+d],q=rootOfRow(z);
      if (j===a && c.slice(a,v).some((e,i)=>e>floor(A,i+a,z))) {
        stop=a;
        if (a<=q && q<v) {
          u[j]=key(tier(z),a);
          kind='bridge';
        } else {
          u[j]=next(A,a,q===v ? moved(z,-d) : z);
          kind='cap';
        }
        break;
      }
      if (q>=v) u[j]=moved(z,-d);
      else if (q>=a) {
        stop=j;
        u[j]=key(tier(z),a);
        kind='lift';
        break;
      } else u[j]=z;
    }
    if (stop>=0) {
      const y=u[stop];
      requireThat(u.slice(stop+1).every(e=>e<y),'投影后还有更高的未处理父项。');
      for (let j=0;j<stop;j++) u[j]=min(A[stop][j],floor(A,j,y));
    } else for (let j=0;j<a;j++) u[j]=c[j];

    const k=top(u), r=u.lastIndexOf(k), F=A.slice(0,f).concat([u]);
    // AlgoRestore.projected and seam_iff. Compare the actual projected
    // interval, then decide retention by equality with its lower end.
    requireThat(k && cmp(u,A[f])>0,'投影未使首个变化的列增加。');
    const left=copyColumn(A,a,d,lower(A,u)), right=copyColumn(A,a,d,u);
    requireThat(cmp(left,c)<0 && cmp(c,right)<=0,'末列不在投影区间内。');
    const D=lower(A,c);
    return {F,r,k,kind,stop,seam:!same(left,D),D};
  }

  function paste(A,t,F) {
    const d=F.length-t;
    return F.concat(A.slice(t).map(c=>{
      const p=c.slice(0,Math.min(t,F.length));
      if (d>0) p.push(...new Array(d).fill(0));
      if (d<0) for (let i=F.length;i<t;++i) requireThat(!c[i],'待删区间仍有后段引用。');
      return p.concat(c.slice(t).map(z=>shift(z,t,d)));
    }));
  }
  function child(A,i,a) {
    for (let j=a+1;j<i;j++) if (A[i][j]) return j;
    requireThat(i>a && A[i][a], '底行祖先链未到达根列。');
    return i;
  }
  function end(A,a,h) {
    const i=A.findLastIndex(c=>c[a]>h);
    if (i<0) return -1;
    const b=child(A,i,a);
    return A.findLastIndex((c,j)=>j===b || j>b && c[b]!==0);
  }
  // AlgoInsert.splitRow and AlgoTrim.trim. The last column is an
  // ordinary copy truncated at its corrected peak. To the right of
  // that parent the upper bound is strict.
  function split(A,a,h,l) {
    const c=A[l], m=top(c), y=c.lastIndexOf(m), r=rootOfRow(m);
    const T=A.slice(0,a+1).concat([A[a].concat(h)]);
    for (let i=a+1;i<l;++i) T.push(copyColumn(T,a,1,A[i]));
    const raw=copyColumn(T,a,1,c);
    const label=r===a && m<=h ? m : shift(m,a,1);
    const z=y===a && m<=h && end(A,r,m)<=l ? a : y<a ? y : y+1;
    T.push(raw.map((b,i)=>min(b,i<=z ? floor(T,i,label) : prev(T,i,label))));
    return paste(A,l+1,T);
  }
  function change(A,g,protect=false) {
    const {a,x,v,f,h}=g;
    if (h===next(A,a,0)) return {Q:paste(A,v,A.slice(0,a)),kind:'sibling'};
    const {F,r,k,kind,seam,stop,D}=project(A,g);
    const b=child(A,x,a), more=x+1<A.length && A[x+1][b]!==0;
    const q=rootOfRow(k), u=rootOfRow(h);
    const low=r===a && k<h, cut=low && A[x][v]<k;
    const cap=low && seam && !cut && D[v]<k;
    const e0=low ? end(A,q,k) : -1, e2=end(A,a,h);
    const e1=u<a ? end(A,u,h) : e2;
    const active=more || (seam && !(cap && e0>x)), t=active ? b : x+1;
    let root=a, mask=h, l=e2;
    if (u<a && e1>=t && A.slice(t).some(c=>c[a]>=h)) {
      root=u; l=e1;
    }
    if ((cut || cap && active && !more && e2<=x) && e0>=t) {
      root=q; mask=k; l=e0;
    }
    const guard=l>=t;
    // When an earlier row root is split, keep a final child of a if
    // otherwise the projection could expose an internal lifting endpoint.
    const spacer=protect && guard && root<q && q<=a && end(A,q,k)>=x;
    if (spacer) {
      const H=prev(A,a,h);
      F.push(A[a].map((y,i)=>min(y,floor(A,i,H))).concat(H,new Array(f-a).fill(0)));
    }
    const Q=guard ? paste(split(A,root,mask,l),root+1,F) : paste(A,t,F);
    return {Q,kind,b,active,guard,seam,stop,root,mask,l,spacer,exposed:cap && e0>x};
  }

  // A later gate G can be processed before the first global mismatch
  // if G is reachable from the prefix with its f-th value raised by 1.
  // Test that condition by the same prefix scan, starting at f. This
  // avoids building long runs of identical left prefixes on some inputs.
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
  // First failing column, shortest return period. See shortest.md.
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
    requireThat(fromRaisedPrefix(A,best.f,best),'最短周期无法从相应前缀到达。');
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
  // A compressed witness of membership in the standard family. Each
  // round expands the current gate, takes a prefix, then performs D on
  // its last column a specified number of times. A prefix is obtained by
  // repeated expansion with zero copies. D lowers the last digit by one.
  function standardPath(A,values) {
    if (A.length<=1) return {seed:'1,2',deletions:2-A.length,rounds:[]};
    const seed='1,'+(values[1]+1n), rounds=[], p=[], cuts=new Set([0n]);
    let g=gate(1,up(A,A[1]));
    function add(n,from,to) {
      const copies=Math.ceil((n-g.m)/g.w);
      rounds.push({column:g.m+1,root:g.a+1,copies,take:n,trim:g.m+copies*g.w-n,
        from:String(from),to:String(to),lowerings:String(from-to)});
    }
    for (let i=0;i<A.length;i++) {
      if (i>=2) {
        const c=at(A,g,i),d=cmp(c,A[i]);
        requireThat(d>=0,'输出在第 '+(i+1)+' 列超出标准式范围。');
        if (d>0) {
          const v=addProfile(p,c,cuts);
          p.pop();
          requireThat(v>values[i],'标准路径中的数值比较不一致。');
          add(i+1,v,values[i]+1n);
          g=gate(i,up(A,A[i]));
        }
      }
      addProfile(p,A[i],cuts);
    }
    add(A.length,values.at(-1),values.at(-1));
    return {seed,deletions:0,rounds};
  }
  const rowName = h => h ? {layer:String(tier(h)),rowRoot:rootOfRow(h)+1} : null;
  function normalize(src,options={}) {
    const input=read(src);
    const cache=[], history=[], stats={relative:0,shortest:0,spacer:0,fold:0,sibling:0,direct:0,lift:0,cap:0,bridge:0,split:0,kept:0,exposed:0};
    let steps=0, peak=input.length;
    const maxColumns=options.maxColumns??Infinity, maxSteps=options.maxSteps??Infinity;
    requireThat(input.length<=maxColumns, '输入超过本次计算的列数上限。');
    // Bound the optional accelerator by a finite number of edits.
    // From then on start the shortest-period procedure on the current word.
    const fastLimit=options.shortcuts===false ? 0 : 2048+64*input.length;
    let A=encode(input);
    for (;;) {
      let g=locate(A,cache);
      if (!g) break;
      requireThat(steps<maxSteps,'达到本次计算的改写次数上限，尚未得到标准式。');
      const protect=steps>=fastLimit;
      const short=protect ? null : contract(A);
      if (protect) g=shortestGate(A,g);
      else if (!short && options.relative!==false) g=laterGate(A,g);
      const z=short||change(A,g,protect), Q=z.Q;
      if (short) g=z.g;
      requireThat(Q.length<=maxColumns,'中间式超过本次计算的列数上限，尚未得到标准式。');
      requireThat(g.f<Q.length && cmp(Q[g.f],A[g.f])>0,'改写未使首个变化的列严格增加。');
      if (options.verifySteps) decode(Q);
      steps++;
      peak=Math.max(peak,Q.length);
      stats[z.kind]++;
      if (g.relative) ++stats.relative;
      if (protect) ++stats.shortest;
      if (z.spacer) ++stats.spacer;
      if (z.guard) ++stats.split;
      if (z.active || z.guard) ++stats.kept;
      if (z.exposed) ++stats.exposed;
      if (history.length<(options.trace??0) || options.onStep) {
        const log={step:steps,x:g.x+1,a:g.a+1,v:g.v+1,f:g.f+1,period:g.w,key:rowName(g.h),
          kind:z.kind,relative:!!g.relative,shortest:protect,spacer:!!z.spacer,keep:!!(z.active||z.guard),exposed:!!z.exposed,
          split:z.guard ? {at:z.root+1,through:z.l+1,key:rowName(z.mask)} : null,
          before:A.length,after:Q.length};
        if (options.includeWords!==false) log.result=decode(Q).join(',')||'∅';
        if (history.length<(options.trace??0)) history.push(log);
        if (options.onStep) options.onStep(log);
      }
      A=Q;
      cache.length=g.f<2 ? 0 : Math.min(cache.length,g.f+1);
      if (options.progress && (steps===1 || steps%100===0)) options.progress({steps,columns:A.length,peak});
    }
    // Check the numerical inverse on every column, then start the
    // standardness test afresh, without reusing the rewrite cursor.
    const result=decode(A);
    requireThat(!locate(A),'结果未通过独立的标准性复查。');
    const path=options.path===false ? null : standardPath(A,result);
    return {input:input.join(',')||'∅',output:result.join(',')||'∅',standard:steps===0,
      length:result.length,steps,peak,stats,history,path};
  }
  function expand(src,n,virtual=false) {
    requireThat(Number.isSafeInteger(n)&&n>=0,'复制次数必须为非负安全整数。');
    const word=read(src);
    return decode(unfold(encode(word),n,virtual)).join(',')||'∅';
  }
  function isStandard(src) {
    return !locate(encode(read(src)));
  }
  return {normalize,expand,isStandard,parse:read,
    tables:{contract,laterGate,shortestGate,fromRaisedPrefix,encode,decode,unfold,locate,change,project,split,end,lower,up,gate,at,top,prev,next,key,rootOfRow,tier,sameTable,cmp}};
})();
if (typeof module!=='undefined' && module.exports) module.exports=OneYNormal;
