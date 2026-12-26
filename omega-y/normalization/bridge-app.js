'use strict';
globalThis.converterConfig=(()=>{
 const cases={
   '1-Y':[['1,4','初段起点示例'],['1,5','对应三块'],['1,4,5,6','逐列定位'],['1,4,16,64,256','多次复制'],['1,4,11,3,10,29,36','长度变短']],
   'ω-Y':[['1,3,10','对应 1,4'],['1,3,10,37','对应 1,5'],['1,3,10,29,36','长度变长'],['1,2,5,7','非标准式'],['1,3,10,38','边界检验']]
 };
 let from='1-Y';
 function direction(s,load=false){
   from=s;
   for(const b of document.querySelectorAll('#modes button'))b.setAttribute('aria-pressed',String(b.dataset.from===s));
   $('label').textContent=from+' 输入';
   $('outputLabel').textContent=(from==='ω-Y'?'1-Y':'ω-Y')+' 标准式';
   samples(cases[s]);
   if(load)preset(cases[s][2][0]);
 }
 function setup(){
   for(const b of document.querySelectorAll('#modes button'))b.onclick=()=>{
     if(from===b.dataset.from)return;
     const old=$('input').value.trim();
     const example=cases[from].some(a=>a[0]===old);
     direction(b.dataset.from,example);
     if(!example)reset();
   };
   direction(from);
 }
 function swap(){direction(from==='1-Y'?'ω-Y':'1-Y')}
 function summary(r){
   $('state').textContent=r.standard?'标准输入':'已标准化';
   appendFact((r.output==='∅'?0:r.output.split(',').length)+' 项');
   appendFact(r.stats.probes+' 次比较');
   appendFact('最高层 '+r.height);
   if(!r.verification)flag(busy?'正在复核原山脉':'复核已停止',false);
   else if(r.verification.output.status!=='yes'||r.verification.input.status!=='yes')flag('同一 1-Y 标准式，原山脉复核超限',false);
   else flag('标准式与生成路径已复核',true);
 }
 const tabs=r=>[['proof','两端对照'],['search','定位过程',r.stats.rounds],['path','复核']];
 function show(key,r){
   if(key==='proof'){
     record(1,'1-Y 标准式',r.from==='1-Y'?(r.standard?'输入已经标准。':'先对输入进行 1-Y 标准化。'):'在继承祖先关系的 1-Y 中标准化。',r.one);
     record(2,'ω-Y 标准式',r.omega===r.one?'两端在这里有相同的写法。':'严格位于 ω-Y 标准式 (1,4) 之前。',r.omega);
     if(!r.standard)note('原输入为非标准式。反向转换得到来源一侧的标准式 '+r.sourceForm+'。');
   }else if(key==='search'){
     const w=r.omega.split(',');
     for(const [i,v] of r.history.entries()){
       const out=v.take?w.slice(0,v.take).join(','):'∅';
       if(v.kind==='read')record(i+1,'展平并读成 1-Y','按各列已经跨过的 ω 行记录层号，再用 1-Y 算法标准化。',r.one);
       else if(v.kind==='same')record(i+1,'共同初段','目标本身就是两边的标准式，直接取原序列。',out);
       else if(v.kind==='seed')record(i+1,'确定起始前缀','从 ω-Y 的 (1,4) 复制 '+(v.take-1)+' 份，所得前缀在 1-Y 中对应 (1,'+v.seed+')。',out);
       else record(i+1,'第 '+v.take+' 项取 '+v.digit,'允许上界为 '+v.limit+'，用 1-Y 字典序比较 '+v.probes+' 次。'+(v.exact?'已命中目标。':''),out);
     }
     if(r.stats.rounds>r.history.length)note('仅显示最先的 '+r.history.length+' 段。');
   }else{
     record(1,'两种祖先表','逐列换算后，祖先关系与 1-Y 直接重建的表一致。各列跨过的 ω 行数如下。',r.heights.join(',')||'∅');
     record(2,'回读 1-Y','把 ω-Y 标准式作为低行序列交给 1-Y 标准化器，经过 '+r.readSteps+' 次改写后与目标逐项相同。',r.rankImage);
     if(!r.verification){note(busy?'正在复算生成路径…':'本次山脉复算已停止。');return}
     const v=r.verification;
     record(3,'ω-Y 原生生成路径',v.output.status==='yes'?'从种子 '+r.path.seed+' 出发，复算了 '+r.path.rounds.length+' 轮复制，终点与 ω-Y 标准式相同。':v.output.reason,r.omega);
     if(v.matched)record(4,'共同低行序列的展开','以同一个 ω-Y 标准式为数值输入，两种原山脉程序复制 '+(v.matched===2?'1 份、2 份':'1 份')+' 时分别得到相同的数列。');
     if(v.input.status==='limit')note('原始输入的独立复核超限。');
   }
 }
 return {examples:cases[from],setup,swap,mode:()=>from,summary,tabs,show};
})();
