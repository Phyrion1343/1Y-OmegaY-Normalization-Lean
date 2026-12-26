/* Conversion between lifted 1-Y and the exact ω-Y interval below (1,4).
 * Executable forward map: 1-Y normalization of the common low drawing.
 * Its inverse searches the bounded children of a single ω-Y prefix, using
 * the canonical 1-Y order. A failed bound never counts as equality.
 */
'use strict';
const OneOmega=(()=>{
  const node=typeof module!=='undefined'&&module.exports;
  const W=node?require('./normal.js'):OmegaYNormal;
  const Y=node?require('../../y1/normalization/normal.js'):OneYNormal;
  const D=Y.tables;
  const check=(b,m)=>{if(!b)throw Error(m)};
  function cmp(a,b){
    for(let j=0;j<Math.min(a.length,b.length);j++){
      if(a[j]!==b[j])return a[j]<b[j]?-1:1;
    }
    return Math.sign(a.length-b.length);
  }
  function order(A,B){
    for(let i=0;i<Math.min(A.length,B.length);i++){
      const c=D.cmp(A[i],B[i]);if(c)return c;
    }
    return Math.sign(A.length-B.length);
  }
  // All rows are below ω². A cap (p,1) contributes one new band.
  // H[p] counts completed bands at p. An interior key ((p,1),(q,0))
  // denotes (H[p],q), whose owner is q, rather than p.
  function transform(T,c,H){
    let height=0;
    const col=c.map((h,i)=>{
      if(!h)return 0;
      const a=T.info(h),p=a.first;
      if(!a.prefix){
        check(a.d<=1n,'存在 ω² 或更高的行，超出 1-Y 可表示的初段。');
        if(a.d===1n&&p===i)height++;
        return D.key(H[p]+Number(a.d),p);
      }
      check(T.info(a.prefix).prefix===''&&T.deg(a.prefix)===1n&&a.d===0n,'地址超出 ω² 以下的范围。');
      return D.key(H[p],a.q);
    });
    return {height,col};
  }
  function floorLevel(T,A){
    for(let i=1;i<A.length;i++){
      for(let j=0;j<i;j++)if(A[i][j]>T.key(j,1n))return {column:i+1,root:j+1,key:T.name(A[i][j])};
    }
    return null;
  }
  function flatten(T,A){
    const heights=[],B=[];
    for(const c of A){
      const v=transform(T,c,heights);heights.push(v.height);B.push(v.col);
    }
    return {heights,B};
  }
  function common(src,options={}){
    const w=W.parse(src),T=W.create(options).tables,A=T.encode(w),high=floorLevel(T,A);
    if(high)return {low:false,high};
    const {heights,B}=flatten(T,A);
    const C=D.encode(w);
    check(D.sameTable(B,C),'两种山脉的祖先表在展平后不相同。');
    return {low:true,heights};
  }
  function create(options={}){
    const maxSteps=options.maxSteps??20000, maxColumns=options.maxColumns??2000;
    const maxTrials=options.maxTrials??50000;
    const trace=options.trace??120;
    const stats={probes:0,edits:0,peak:0,rounds:0,fast:0};
    const history=[];
    const yOpts={maxSteps,maxColumns,path:false};
    function log(row){stats.rounds++;if(history.length<trace)history.push(row)}
    // Work with label tables only for intermediate comparisons. Their order
    // is reverse lexicographic inside a column and lexicographic outside.
    // Once a table is greater, all its later rewrites are greater as well.
    function compareRank(A,target){
      check(++stats.probes<=maxTrials,'达到比较次数上限，尚未确定转换结果。');
      if(options.progress&&stats.probes%60===0)options.progress({...stats});
      const fast=options.shortcuts===false?0:2048+64*A.length,saved=[];
      for(let steps=0;;steps++){
        const d=order(A,target);
        if(d>=0){if(d>0)stats.fast++;return d}
        const g=D.locate(A,saved);
        if(!g)return d;
        check(steps<maxSteps,'某个中间式达到了 1-Y 改写上限，未得到转换结果。');
        const strict=steps>=fast,fold=strict?null:D.contract(A);
        const u=fold?fold.g:strict?D.shortestGate(A,g):D.laterGate(A,g);
        const z=fold||D.change(A,u,strict);
        check(z.Q.length<=maxColumns,'比较时的中间式超出列数预算，未得到转换结果。');
        check(D.cmp(z.Q[u.f],A[u.f])>0,'比较中首个变化列未提高。');
        stats.edits++;stats.peak=Math.max(stats.peak,z.Q.length);
        A=z.Q;saved.length=u.f<2?0:Math.min(saved.length,u.f+1);
      }
    }
    function invert(y){
      if(y.length<=1||y[1]<=3n&&W.isStandard(y,options)){
        log({kind:'same',take:y.length,probes:0});return y;
      }
      check(y[1]>=4n,'初段重合性检查失败。');
      check(y[1]-1n<=BigInt(maxColumns),'ω-Y 结果的起始段已经超过列数上限。');
      const target=D.encode(y),n=Number(y[1]-2n);
      const T=W.create(options).tables;
      const w=[],A=[],H=[],B=[],p=[];
      const value=c=>c.reduce((v,h,j)=>v+T.massAt(p[j],h),1n);
      function append(c,d){
        const b=transform(T,c,H);
        A.push(c);B.push(b.col);H.push(b.height);w.push(d);
      }
      function storeProfile(){T.addProfile(p,A.at(-1),w.at(-1))}
      function finish(){
        check(!T.locate(A),'输出并非 ω-Y 标准式。');
        check(D.sameTable(D.encode(w),B),'输出在两种山脉上的祖先表不同。');
        return w;
      }
      let g=T.gate(1,[T.key(0,2n)]);
      append([],1n);
      // Δ_n is (1,4)[n]. Its 1-Y representative is (1,n+2).
      for(let j=1;j<=n;j++){
        storeProfile();
        const c=T.at(A,g,j);append(c,value(c));
      }
      const boot=compareRank(B,target);
      check(boot<=0,'起始段比目标大。');
      log({kind:'seed',take:w.length,probes:stats.probes,seed:String(y[1])});
      if(boot===0)return finish();
      let top=true;
      while(A.length<maxColumns){
        storeProfile();
        const j=A.length,upper=T.at(A,g,j),M=value(upper);
        const memo=new Map(),trials=stats.probes;
        function test(v){
          if(memo.has(v))return memo.get(v);
          const c=v===M?upper:T.readColumn(p,v);
          const b=transform(T,c,H).col;
          const d=compareRank(B.concat([b]),target);
          memo.set(v,d);return d;
        }
        function commit(v,eq){
          const c=v===M?upper:T.readColumn(p,v);
          append(c,v);
          log({kind:'choose',take:w.length,limit:String(M),digit:String(v),
               probes:stats.probes-trials,exact:eq,gate:g.m+1});
          if(v<M)g=T.gate(j,T.up(A,c));
        }
        if(top){
          // Check the end of the interval before skipping its interior.
          check(test(M)>0,'对角上界未超过目标。');top=false;
        }
        let l=1n,r=M;
        const bottom=test(l);
        check(bottom<=0,'当前前缀的最小孩子已超过目标。');
        if(!bottom){commit(l,true);return finish()}
        if(options.numeric){
          while(l<r){
            const mid=(l+r+1n)>>1n,a=test(mid);
            if(!a){commit(mid,true);return finish()}
            if(a<0)l=mid;else r=mid-1n;
          }
        }else{
          // Split at exact starts of intervals for a fixed ancestor
          // address. This avoids large normal forms at arbitrary probes.
          let offset=0n;
          for(let q=j-1;q>=0&&l<r;q--){
            const low=T.readColumn(p,l)[q],high=T.readColumn(p,r)[q];
            if(low===high){offset+=T.massAt(p[q],low);continue}
            const keys=[low];
            while(keys.at(-1)<high){
              const z=T.next(A,q,keys.at(-1));
              check(z>keys.at(-1)&&z<=high,'可用地址的搜索越界。');keys.push(z);
            }
            let i=0,k=keys.length-1;
            while(i<k){
              const b=Math.ceil((i+k)/2),key=keys[b];
              const v=offset+p[q].value+T.massAt(p[q],T.prev(A,q,key))+1n;
              check(l<v&&v<=r,'子区间端点不在搜索范围。');
              const a=test(v);
              if(!a){commit(v,true);return finish()}
              if(a<0){l=v;i=b}else{r=v-1n;k=b-1}
            }
            offset+=T.massAt(p[q],keys[i]);
          }
        }
        check(l===r&&test(l)<0&&(l===M||test(l+1n)>0),'未找到正确的相邻边界。');
        commit(l,false);
      }
      throw Error('输出超过列数预算，未得到转换结果。');
    }
    function convert(src,from='1-Y'){
      check(from==='1-Y'||from==='ω-Y','来源须为 1-Y 或 ω-Y。');
      const input=W.parse(src),forward=from==='1-Y';
      check(input.length<=maxColumns,'输入超出列数上限。');
      if(!forward){
        const z=common(input,options);
        if(!z.low)throw Object.assign(Error('超出对应范围。第 '+z.high.column+' 列含有达到 ω² 或更高的行，无法转换到 1-Y。'),{outside:true,input:W.show(input)});
      }
      const y0=Y.normalize(input,yOpts),one=Y.parse(y0.output);
      const oAlready=!forward&&W.isStandard(input,options);
      const omega=oAlready?input:invert(one);
      const data=common(omega,options);
      check(data.low&&cmp(omega,[1n,4n])<0,'结果未落入 (1,4) 以下的 ω-Y 初段。');
      const native=W.normalize(omega,{...options,path:true,progress:undefined});
      check(native.standard,'结果未通过 ω-Y 标准性检查。');
      const same=cmp(input,omega)===0;
      const y1=same?y0:Y.normalize(omega,yOpts);
      check(y1.output===y0.output,'闭合复核异常，转换两端的 1-Y 标准式不同。');
      check(Y.isStandard(one),'结果未通过 1-Y 标准性检查。');
      if(oAlready)log({kind:'read',take:omega.length,probes:0});
      const inputStandard=forward?y0.standard:oAlready;
      return {from,to:forward?'ω-Y':'1-Y',input:W.show(input),one:W.show(one),omega:W.show(omega),
        output:W.show(forward?omega:one),sourceForm:W.show(forward?one:omega),standard:inputStandard,
        height:data.heights.length?Math.max(...data.heights):0,heights:data.heights,
        path:native.path,stats:{...stats},history:history.slice(),readSteps:y1.steps,
        inputSteps:y0.steps,rankImage:y1.output};
    }
    return {convert,compareRank,invert};
  }
  return {create,convert:(s,from,opts)=>create(opts).convert(s,from),
    toOmega:(s,o)=>create(o).convert(s,'1-Y').output,toOne:(s,o)=>create(o).convert(s,'ω-Y').output,
    common,tables:{flatten,transform,floorLevel,order}};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=OneOmega;
