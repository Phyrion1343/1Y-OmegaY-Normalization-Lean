/* Independent finite checks using the original lifted mountain implementation.
 * Rank equality for nonempty inputs with two matching expansions is a theorem
 * in Tail.lean. The evaluations below are JavaScript, not a Lean elaborator.
 */
'use strict';
function evidenceFor(OneYNormal,Y1) {
function replayOriginal(goal,path) {
  if (path.rounds.length>70 || path.rounds.some(c=>c.take>180)) return 'table';
  let s=OneYNormal.parse(path.seed),compressed=false, allow=260;
  const ensure=ok=>{ if (!ok) throw Error('原版山脉展开器未能复现这条生成路径。'); };
  try {
    for(let j=0;j<path.deletions;j++)s=Y1.expand(s,0).result;
    for(const c of path.rounds){
      ensure(s.length===c.column);
      const p=Y1.expand(s,c.copies);
      ensure(p.root && p.root.column===c.root-1 && p.result.length===c.take+c.trim);
      s=p.result.slice(0,c.take);
      const gap=BigInt(c.lowerings);
      ensure(gap>=0n && s.at(-1)===BigInt(c.from) && s.at(-1)-gap===BigInt(c.to));
      if (gap>BigInt(allow)) {
        s[s.length-1]=BigInt(c.to);
        compressed=true;
      } else {
        allow-=Number(gap);
        for(let d=0n;d<gap;d++)s=Y1.expand(s,1).result.slice(0,c.take);
        ensure(s.at(-1)===BigInt(c.to));
      }
    }
    ensure((s.join(',')||'∅')===goal);
    return compressed?'compressed':'native';
  } catch(e) {
    if(!/上限|过大|结果超过/.test(e.message)) throw e;
    return 'table';
  }
}

function sameRank(input,output) {
  const x=OneYNormal.parse(input),y=OneYNormal.parse(output);
  if(x.join(',')===y.join(','))return {kind:'identical'};
  let ones=0;
  while(x.at(-1)===1n && y.at(-1)===1n){
    ++ones;x.pop();y.pop();
  }
  if(!x.length || !y.length || x.at(-1)===1n || y.at(-1)===1n)return {kind:'open'};
  if(x.length>180 || y.length>180)return {kind:'budget'};
  // The two widths would have to agree. The length difference then
  // determines the only possible offset and its direction.
  const flipped=x.length<y.length;
  const [s,t]=flipped?[y,x]:[x,y];
  try {
    const a=Y1.expand(s,1);
    if(!a.root)return {kind:'open'};
    const w=s.length-1-a.root.column;
    const d=(s.length-t.length)/w;
    if(!w || !Number.isInteger(d))return {kind:'open'};
    const t1=Y1.expand(t,1+d);
    if(!t1.root || t.length-1-t1.root.column!==w || a.result.join(',')!==t1.result.join(','))
      return {kind:'open'};
    const b=Y1.expand(s,2),t2=Y1.expand(t,2+d);
    if(b.result.join(',')!==t2.result.join(','))return {kind:'open'};
    return {kind:'shift',offset:d,ones,flipped,period:w,first:a.result.join(','),second:b.result.join(',')};
  } catch(e) {
    if(!/上限|过大|结果超过/.test(e.message))throw e;
    return {kind:'budget'};
  }
}
return {replayOriginal,sameRank};
}
if(typeof module!=='undefined' && module.exports)module.exports=evidenceFor(require('./normal.js'),require('../engine.js'));
