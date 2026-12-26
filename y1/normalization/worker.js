'use strict';
const {replayOriginal,sameRank}=evidenceFor(OneYNormal,Y1);
self.onmessage=({data})=>{
  const {words,steps,columns,trace,thorough,base}=data;
  for (let i=0;i<words.length;i++) {
    const item=words[i],start=performance.now();
    let last=start;
    const progress=p=>{
      if (performance.now()-last<150) return;
      last=performance.now();
      self.postMessage({type:'progress',i,...p});
    };
    try {
      const z=OneYNormal.normalize(item.word,{
        maxColumns:columns,maxSteps:steps,trace:words.length===1?trace:0,
        progress,verifySteps:thorough,shortcuts:!base
      });
      z.check=replayOriginal(z.output,z.path);
      z.equality=sameRank(z.input,z.output);
      if(z.steps && z.steps===z.stats.fold && z.equality.kind==='open')
        throw Error('虚拟副本未通过原版展开器的两项判据，请保留输入以便检查。');
      self.postMessage({type:'result',i,ms:performance.now()-start,z});
    } catch(e) {
      self.postMessage({type:'result',i,ms:performance.now()-start,error:e.message||String(e)});
    }
  }
  self.postMessage({type:'done'});
};
