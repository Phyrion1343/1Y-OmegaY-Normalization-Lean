/* This module checks generatedness using only the original sparse ordinal
 * mountain, independently of the address rewrite. See OmegaReach.lean.
 * It never infers non-standardness or rank equality from a timeout.
 */
'use strict';
const OmegaCheck=(()=>{
  const O=typeof module!=='undefined'&&module.exports?require('../engine.js'):YOmega;
  const limits=/超过|最多支持|至多 1000 位|计算量|预算/;
  function assert(ok,msg){if(!ok)throw Error('原生复核不一致。'+msg)}
  function within(s){
    if(s.length>125||s.some(x=>x>10n**900n)||s.length>1&&s[1]>140n)
      throw Error('输入超过逐节点复核预算。');
  }
  // y is a current upper expression. If the target x first drops at i,
  // keep prefix x[0..i), raise x[i] by one, and take that expression's
  // fundamental sequence. Compare only the prefix needed to find the
  // next difference. Its finite truncations are nested by prefix.
  function reachable(source,target){
    let y=source,x=target,i=0,calls=0,nodes=0;
    const rounds=[];
    within(source);within(target);
    while(i<x.length){
      while(i<y.length&&i<x.length&&x[i]===y[i])++i;
      if(i===x.length)break;
      if(i>=y.length||x[i]>y[i])return {status:'no',at:i+1,expected:String(y[i]??'结束'),found:String(x[i]),rounds,calls,nodes};
      const lead=x.slice(0,i).concat(x[i]+1n);
      const old=y;
      let n=1,j=i+1;
      for(;;){
        if(++calls>360||nodes>260000)throw Error('生成路径超过逐节点复核预算。');
        const step=O.expand(lead,n);
        y=step.result;
        const cost=step.after.columns.reduce((a,c)=>a+c.length,0);
        nodes+=cost;
        assert(y[i]===x[i]&&step.root,'展开首项不符。');
        while(j<y.length&&j<x.length&&y[j]===x[j])++j;
        if(j<x.length&&j===y.length){
          const want=Math.ceil((x.length-i)/step.badPartLength);
          n=Math.min(n*2,want);continue;
        }
        rounds.push({column:i+1,root:step.root.column+1,copies:n,reach:j,
          trim:old.length-i-1,lowerings:String(old[i]-lead[i]),value:String(lead[i])});
        break;
      }
      i=j;
    }
    return {status:'yes',trim:y.length-x.length,rounds,calls,nodes};
  }
  function standard(x){return reachable([1n,(x[1]??0n)+2n],x)}
  // Replay a short witness. D abbreviates exactly one [1] followed by
  // enough zero-copy steps, hence any number of consecutive D is compact.
  function replay(x,P){
    let y=P.seed.split(',').map(BigInt),nodes=0;
    assert(y.length===2&&y[0]===1n&&y[1]>=2n,'种子错误。');
    assert(Number.isSafeInteger(P.deletions)&&P.deletions>=0&&P.deletions<=2,'起始删除数不符。');
    within(y);within(x);
    y.length-=P.deletions;
    for(const r of P.rounds){
      if(nodes>260000)throw Error('路径复算超过逐节点复核预算。');
      const c=O.expand(y,r.copies);
      assert(c.root&&y.length===r.column&&r.root===c.root.column+1,'坏根或控制列不符。');
      nodes+=c.after.columns.reduce((a,b)=>a+b.length,0);
      y=c.result;
      assert(Number.isSafeInteger(r.take)&&0<r.take&&r.take<=y.length&&y.length-r.take===r.trim,'截取长度不符。');
      y.length=r.take;
      const t=BigInt(r.to);
      assert(String(y.at(-1))===r.from&&t>0n&&y.at(-1)>=t&&String(y.at(-1)-t)===r.lowerings,'减一次数不符。');
      y[y.length-1]=t;
    }
    assert(x.length===y.length&&x.every((v,i)=>v===y[i]),'路径终点不同。');
    return {status:'yes',nodes,calls:P.rounds.length};
  }
  function attempt(f){
    try{return f()}catch(e){if(limits.test(e.message))return {status:'limit',reason:e.message};throw e}
  }
  function verify(data,read){
    const source=read(data.input),dest=read(data.output);
    const input=attempt(()=>standard(source));
    assert(input.status==='limit'||(input.status==='yes')===data.standard,'输入的标准性判断不同。');
    const output=attempt(()=>replay(dest,data.path));
    return {input,output};
  }
  return {standard,reachable,replay,verify};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=OmegaCheck;
