'use strict';
const $=id=>document.getElementById(id);
let busy=false,worker=null,toastTimer,rows=[],focused=0,tab='proof',list=false;
const config=globalThis.converterConfig||null;
const examples=config?config.examples:[
 ['1,4,5,10,4','回投与保留'],['1,3,10,38','合并虚拟副本'],['1,2,5,7','向上取整'],['1,4,20,129,140','含分列的例子'],['1,3,10,29,36','原式已经标准'],
 ['1,4,5,8,18,26,21,31,40,69','对照快捷改写和最短周期，查看补末孩子','both']
];
const engineURL=URL.createObjectURL(new Blob([$('workerSource').textContent],{type:'text/javascript'}));
const word=(tag,value='',cls='')=>{
 const z=document.createElement(tag);z.textContent=value;
 if(cls)z.className=cls;return z;
};
function notify(v){
 clearTimeout(toastTimer);$('toast').textContent=v;$('toast').hidden=false;
 toastTimer=setTimeout(()=>$('toast').hidden=true,2050);
}
function msg(s){$('progress').hidden=!s;$('progress').textContent=s}
function buttons(on){
 busy=on;
 $('go').classList.toggle('cancel',on);
 $('goLabel').textContent=on?'停止':config?'转换':'标准化';
 $('go').querySelector('use').setAttribute('href',on?'#cross':'#arrow');
 $('input').setAttribute('aria-busy',String(on));
}
function stop(){
 if(worker){worker.terminate();worker=null}
 buttons(false);msg('');
}
function preset(s){
 reset();$('input').value=s;grow();run();
}
function grow(){
 const t=$('input');t.style.height='';
 const base=t.getBoundingClientRect().height;
 if(t.scrollHeight>base)t.style.height=Math.min(t.scrollHeight+4,245)+'px';
}
function reset(){
 stop();rows=[];list=false;tab='proof';focused=0;
 $('answer').textContent='输入序列后即可计算。';
 $('state').textContent='';$('target').dataset.state='blank';
 $('answer').className='';$('check').textContent='';$('metrics').replaceChildren();
 $('detail').hidden=true;$('copyBtn').disabled=$('reuse').disabled=true;
}
function appendFact(s){$('metrics').append(word('span',s))}
function flag(s,ok){
 const c=$('check');c.className=ok?'':'limit';
 c.replaceChildren();
 if(ok){
  const svg=$('copyBtn').querySelector('svg').cloneNode(true);
  svg.firstElementChild.setAttribute('href','#tick');c.append(svg);
 }
 c.append(s);
}
function draw(){
 $('metrics').replaceChildren();$('check').replaceChildren();
 $('copyBtn').disabled=$('reuse').disabled=true;$('detail').hidden=true;
 $('target').dataset.state='ok';$('state').textContent='';
 const out=$('answer'),r=rows[focused];
 out.className='';
 if(list){
   out.className='many';
   out.textContent=rows.map((v,i)=>v.error||v.outside?'第 '+(i+1)+' 行 · '+(v.error||v.notice):v.output).join('\n');
   const count=rows.filter(v=>!v.error&&!v.outside).length;
   const outside=rows.filter(v=>v.outside).length;
   $('state').textContent='批量结果';
   appendFact(count+' 行完成');if(outside)appendFact(outside+' 行超出对应范围');
   if(!outside||count+outside<rows.length)appendFact((rows.length-count-outside)+' 行未完成');
   if(!config&&$('policy').value==='both')appendFact(rows.filter(v=>v.comparison?.status==='same').length+' 行两路一致');
   if(count!==rows.length)flag('请在下方查看每行详情',false);
   else $('copyBtn').disabled=$('reuse').disabled=false;
 }else if(r?.outside){
   $('target').dataset.state='outside';out.textContent=r.notice;
   appendFact('标准代表 ≥ 1,4');appendFact('可导出记录供 Lean 复核');
 }else if(!r||r.error){
   out.textContent=r?.error||'本次计算没有产生结果。';
   $('target').dataset.state='error';if(rows.length<=1)return;
 }else{
   out.textContent=r.output;
   $('copyBtn').disabled=$('reuse').disabled=false;
   if(config)config.summary(r);
   else{
     $('state').textContent=r.standard?'输入已标准':'已改写';
     appendFact(r.length+' 项');
     if(r.comparison?.status==='same'){
       appendFact('两路结果一致');appendFact('快捷 '+r.steps+' 步');appendFact('最短周期 '+r.comparison.steps+' 步');
     }else{
       appendFact(r.steps+' 次改写');appendFact(r.stats.split+' 次分列');
       if(r.comparison)appendFact('仅一路完成');
     }
     if(!r.verification)flag(busy?'正用原山脉复核':'复核已停止',false);
     else{
       const {input,output}=r.verification;
       if(output.status!=='yes')flag('输出路径复核超限',false);
       else if(input.status==='limit')flag('输出路径已复核，输入复核超限',false);
       else flag('原山脉复核通过',true);
     }
   }
 }
 $('detail').hidden=false;details();
}
function record(n,title,description='',content='',badges=[]){
 const a=word('article','','entry'),box=word('div'),line=word('div','','recordTop');
 a.append(word('span',String(n),'number'),box);
 line.append(word('h3',title));
 for(const v of badges)line.append(word('span',v));
 box.append(line);
 if(description)box.append(word('p',description));
 if(content)box.append(word('code',content));
 $('panel').append(a);return box;
}
function note(s){$('panel').append(word('p',s,'note'))}
function details(){
 const r=rows[focused],tabs=[];
 if(rows.length>1)tabs.push(['batch','批量结果',rows.length]);
 if(r?.outside)tabs.push(['outside','对应范围']);
 else if(r&&!r.error){
   if(config)tabs.push(...config.tabs(r));
   else{
     const dual=r.comparison?.status==='same';
     tabs.push(['proof',dual?'快捷改写':'改写记录',r.steps]);
     if(dual)tabs.push(['core','最短周期',r.comparison.steps]);
     tabs.push(['path','生成路径',r.path.rounds.length],['native','独立复核']);
   }
 }
 if(!tabs.some(v=>v[0]===tab))tab=tabs[0][0];
 const wrap=$('tabs');wrap.replaceChildren();$('panel').replaceChildren();
 for(const [key,label,num] of tabs){
   const b=word('button',label);
   if(num!==undefined)b.append(word('b',num));
   b.dataset.key=key;b.setAttribute('role','tab');
   b.setAttribute('aria-selected',String(tab===key));b.setAttribute('aria-controls','panel');
   b.onclick=()=>{tab=key;list=tab==='batch';draw()};
   wrap.append(b);
 }
 if(tab==='batch'){
   for(const [i,v] of rows.entries()){
     const a=record(i+1,v.outside?'超出对应范围':v.error?'未得到结果':v.input,v.error||v.notice||'',v.error||v.outside?v.input:v.output);
     if(v.error){a.querySelector('p').classList.add('bad');continue}
     const b=word('button','查看第 '+(i+1)+' 行详情','choose');
     b.onclick=()=>{focused=i;list=false;tab='proof';draw();$('target').scrollIntoView({block:'start'})};a.append(b);
   }
   return;
 }
 if(rows.length>1)note('正在查看第 '+(focused+1)+' 行。通过“批量结果”切换行。');
 if(tab==='outside'){
   record(1,'ω-Y 输入','该式的展开秩至少是 ω-Y 的 (1,4) 的秩。这个端点和更高的式都没有同秩的 1-Y 式。',r.input);
   return note('换成标准式也不会改变可译性。导出的 JSON 会把这一行标为越界，Lean 能独立核对该结论。');
 }
 if(config)return config.show(tab,r);
 if(r.comparison?.status==='incomplete')
    note((r.comparison.missing==='core'?'最短周期':'快捷改写')+'未完成，显示另一路的结果。'+r.comparison.reason);
 if(tab==='proof'||tab==='core'){
   const plan=tab==='core'?r.comparison:r;
   if(!plan.steps)return note('原式能从标准种子生成，无需改写。点击“生成路径”查看具体过程。');
   const titles={fold:'收回虚拟副本',direct:'向前投影',sibling:'消去独立兄弟段',cap:'跨块取后继',bridge:'跨块并补行',lift:'向上取整'};
   if(r.comparison?.status==='same')note(tab==='core'?'从第一个失配处选择最短周期，需要时在末尾补一个孩子。两路所得标准式相同。':'优先收回完整虚拟副本或处理符合条件的较后失配。点击“最短周期”可对照另一路。');
   for(const v of plan.history){
     const labels=['周期 '+v.period];if(v.split)labels.push('在第 '+v.split.at+' 列分列');
     if(v.relative)labels.push('较后失配');if(v.keep)labels.push('保留后段');if(v.spacer)labels.push('补末孩子');
     const desc=v.kind==='fold'?'末段与虚拟复制逐列相同，收回至第 '+v.f+' 列。':
       '第 '+v.x+' 列越界，根在第 '+v.a+' 列。第 '+v.f+' 列最先改变。';
     const box=record(v.step,titles[v.kind]||v.kind,desc,v.result,labels);
     const d=word('details');
     d.append(word('summary','列与地址'),word('p','控制地址 '+v.key+'，块首在第 '+v.v+' 列，长度从 '+v.before+' 变为 '+v.after+'。'+(v.split?'分列覆盖到旧表第 '+v.split.through+' 列，使用地址 '+v.split.key+'。':'')));
     box.append(d);
   }
   if(plan.history.length<plan.steps)note('共 '+plan.steps+' 步。这里只保留最先的 '+plan.history.length+' 步。');
 }else if(tab==='path'){
   const p=r.path;
   note('从标准种子 '+p.seed+' 出发。'+(p.deletions?'删除末尾 '+p.deletions+' 项即可。':'每次减一均指复制一份再截到原长度。'));
   p.rounds.forEach((v,i)=>{
      const parts=['第 '+v.column+' 列为末列，坏根在第 '+v.root+' 列'];
      if(v.trim)parts.push('删去末尾 '+v.trim+' 项');
      if(v.lowerings!=='0')parts.push('将末项从 '+v.from+' 减至 '+v.to);
      const s=r.output.split(',').slice(0,v.take-1).concat(v.to).join(',');
      record(i+1,'复制 '+v.copies+' 份',parts.join('，')+'。',s);
   });
 }else if(tab==='native'){
   if(!r.verification)return note(busy?'原始山脉正在复算。':'已停止复算。');
   const {input:u,output:v}=r.verification;
   record(1,'输入的标准性',u.status==='limit'?u.reason:
       u.status==='yes'?'已独立找到一条从标准种子到输入的路径。':'在第 '+u.at+' 列，允许值为 '+u.expected+'，输入为 '+u.found+'，不能从标准种子生成。',r.input);
   record(2,'输出的可达性',v.status==='limit'?v.reason:
       '按生成记录从种子逐次展开，原山脉复算了 '+v.calls+' 轮复制，所得终点等于输出。',r.output);
   note('两项复核独立于改写算法，检验的是标准性与可达性。');
 }
}
function startError(message){
 stop();rows=[{error:message}];list=false;draw();
}
function run(){
 if(busy){
   stop();if(rows.length){list=rows.length>1;if(list)tab='batch';draw();msg('计算已停止，保留已完成的记录。')}
   else{reset();$('answer').textContent='计算已停止。'}return;
 }
 const items=$('input').value.split(/\r?\n/).map(s=>s.trim()).filter(Boolean);
 reset();if(!items.length){$('input').focus();return startError('请输入以 1 开头的序列。空式请写 ∅。')}
 if(items.length>200)return startError('每批最多 200 行。');
 if(items.some(s=>s.length>100000))return startError('单行超过 100,000 字符。');
 buttons(true);
 $('answer').textContent=items.length>1?'准备计算 '+items.length+' 行。':'正在计算…';
 const onError=e=>{if(worker===w)startError(e.message||'计算进程意外停止，请检查浏览器是否允许离线 Worker。')};
 let w;
 try{worker=w=new Worker(engineURL)}catch(e){startError(e.message);return}
 w.onmessage=({data})=>{
   if(worker!==w)return;
   const {type,i,r}=data;
   if(type==='progress'){msg(data.message||'第 '+(i+1)+' 行，已改写 '+data.steps+' 步，当前 '+data.columns+' 列。');return}
   if(type==='preview'){rows[i]=r;draw();return}
   if(type==='row'){rows[i]=r;if(items.length>1)msg('已完成 '+rows.length+' / '+items.length+' 行');return}
   if(type==='done'){
     stop();list=rows.length>1;
     if(list){tab='batch';focused=Math.max(0,rows.findIndex(r=>!r.error))}
     draw();
   }
 };
 w.onerror=onError;
 w.postMessage({items,mode:config?config.mode():$('policy').value});
}
async function copy(text){
 try{if(navigator.clipboard?.writeText){await navigator.clipboard.writeText(text);return true}}catch{}
 const t=word('textarea');t.value=text;t.style.cssText='position:fixed;opacity:0;pointer-events:none';document.body.append(t);
 try{t.select();return document.execCommand('copy')}catch{return false}finally{t.remove()}
}
$('copyBtn').onclick=async()=>{
 const value=$('answer').textContent;
 if(await copy(value))notify('已复制');
 else{
   const sel=getSelection(),range=document.createRange();range.selectNodeContents($('answer'));
   sel.removeAllRanges();sel.addRange(range);notify('已选中结果，请手动复制。');
 }
};
$('reuse').onclick=()=>{
 const s=$('answer').textContent;
 if(config)config.swap();preset(s);
};
$('export').onclick=()=>{
 const body={format:config?'1Y-omegaY-conversion-v1':'omega-Y-normalization-v1',rule:'weak magma',
  mode:config?config.mode():$('policy').value,records:rows};
 const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([JSON.stringify(body,null,2)+'\n'],{type:'application/json'}));
 a.download=config?'1Y-omegaY-conversion.json':'omega-Y-normalization.json';
 a.click();setTimeout(()=>URL.revokeObjectURL(a.href),5000);
};
$('clear').onclick=()=>{reset();$('input').value='';grow();$('input').focus()};
$('input').oninput=()=>{reset();grow()};
$('input').onkeydown=e=>{
 if(e.key==='Enter'&&!e.shiftKey&&!e.isComposing&&!busy){e.preventDefault();run()}
};
$('go').onclick=run;$('helpBtn').onclick=()=>$('guide').showModal();
$('guideClose').onclick=()=>$('guide').close();
$('guide').onclick=e=>{if(e.target===$('guide')){
 const p=e.target.getBoundingClientRect();
 if(e.clientX<p.x||e.clientY<p.y||e.clientX>p.right||e.clientY>p.bottom)e.target.close()
}};
function samples(items){
 const target=$('samples');target.replaceChildren(word('span','示例'));
 for(const [s,title,mode] of items){
   const b=word('button',s,'chip');b.title=title;b.onclick=()=>{if(!config&&mode)$('policy').value=mode;preset(s)};
   target.append(b);
 }
}
samples(examples);
if(config)config.setup();
else $('policy').onchange=()=>{reset();if($('input').value.trim())run()};
grow();run();
