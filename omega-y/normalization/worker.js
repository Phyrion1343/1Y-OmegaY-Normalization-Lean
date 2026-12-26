'use strict';
self.onmessage=({data:{items,mode='fast'}})=>{
  for(let i=0;i<items.length;i++){
    const src=items[i];
    const calculate=shortcuts=>OmegaYNormal.normalize(src,{
      shortcuts,trace:items.length===1?150:20,
      progress:({steps,columns})=>{
        if(steps%100===0)self.postMessage({type:'progress',i,steps,columns});
      }
    });
    try{
      let r;
      if(mode==='both'){
        let fast,core,failure;
        try{fast=calculate(true)}catch(e){failure=e}
        try{core=calculate(false)}catch(e){if(!fast)throw failure||e;failure=e}
        if(failure&&!/预算|上限|限额/.test(failure.message))throw failure;
        if(fast&&core&&(fast.output!==core.output||fast.standard!==core.standard))
          throw Error('两路计算结果不一致，请保留输入并核对程序版本。');
        r=fast||core;
        r.strategy=fast?'fast':'core';
        if(fast&&core){
          const {steps,peak,stats,history,output}=core;
          r.comparison={status:'same',steps,peak,stats,history,output};
        }else r.comparison={status:'incomplete',missing:fast?'core':'fast',reason:failure.message};
      }else{
        r=calculate(mode!=='core');
        r.strategy=mode;
      }
      if(items.length===1)self.postMessage({type:'preview',i,r});
      r.verification=OmegaCheck.verify(r,OmegaYNormal.parse);
      self.postMessage({type:'row',i,r});
    }catch(e){self.postMessage({type:'row',i,r:{input:src,error:e.message||String(e)}})}
  }
  self.postMessage({type:'done'});
};
