'use strict';
function recheck(r){
  const source=r.from==='ω-Y';
  const v=OmegaCheck.verify({input:source?r.input:r.omega,output:r.omega,standard:source?r.standard:true,path:r.path},OmegaYNormal.parse);
  const w=OmegaYNormal.parse(r.omega);
  let matched=0;
  if(w.length&&w.length<=40&&v.output.status==='yes'){
    for(const k of [1,2]){
      try{
        const a=YOmega.expand(w,k).result,b=Y1.expand(w,k).result;
        if(a.length!==b.length||a.some((x,i)=>x!==b[i]))throw Error('两种原始展开在同一低行输入上不相同。');
        matched++;
      }catch(e){
        if(/超出|超过|上限|过多|过大/.test(e.message))break;
        throw e;
      }
    }
  }
  return {...v,matched};
}
self.onmessage=({data:{items,mode}})=>{
  for(let i=0;i<items.length;i++){
    try{
      const r=OneOmega.convert(items[i],mode,{trace:items.length>1?20:120,progress:x=>{
        self.postMessage({type:'progress',i,message:'第 '+(i+1)+' 行，已确定 '+x.rounds+' 段，比较 '+x.probes+' 次。'});
      }});
      if(items.length===1)self.postMessage({type:'preview',i,r});
      r.verification=recheck(r);
      self.postMessage({type:'row',i,r});
    }catch(e){
      const r=e.outside===true?{input:e.input,from:mode,outside:true,notice:e.message}:
        {input:items[i],from:mode,error:e.message||String(e)};
      self.postMessage({type:'row',i,r});
    }
  }
  self.postMessage({type:'done'});
};
