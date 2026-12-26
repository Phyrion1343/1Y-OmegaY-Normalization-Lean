'use strict';
const $=id=>document.getElementById(id);
const make=(tag,cls,text)=>{
  const e=document.createElement(tag);
  if(cls)e.className=cls;
  if(text!==undefined)e.textContent=text;
  return e;
};
const wordsOf=()=>$('input').value.split(/\r?\n/).map((word,i)=>({word:word.trim(),line:i+1})).filter(d=>d.word);
const engineURL=URL.createObjectURL(new Blob([$('core').textContent],{type:'text/javascript'}));
let many=false,worker=null,items=[],busy=false,tab='changes',timer,configuration;
const defaultSettings={columns:640,steps:250000,trace:40,thorough:false,base:false};
configuration={...defaultSettings};
function toast(msg){
  $('toast').textContent=msg;$('toast').hidden=false;
  clearTimeout(timer);timer=setTimeout(()=>$('toast').hidden=true,2400);
}
function state(s,cls=''){
  $('status').textContent=s;$('status').className='badge '+cls;
}
function output(s,cls='info'){
  $('answer').textContent=s;$('answer').className=cls;
}
function enable(ok,valid=false){
  $('copyBtn').disabled=!valid;
  $('fillBtn').disabled=!valid;
  $('saveBtn').disabled=!ok;
  $('leanBtn').disabled=!valid;
}
function reset(){
  if(worker)worker.terminate();
  worker=null;busy=false;
  $('run').disabled=false;
  $('stop').hidden=true;$('key').hidden=false;
}
function clearOutput(){
  reset();
  state('待计算');output('标准化结果将在这里显示。');
  $('meta').replaceChildren();$('note').textContent='';
  $('inspect').hidden=true;$('detail').replaceChildren();
  items=[];enable(false);
}
function setMode(b){
  if(b===many)return;
  clearOutput();many=b;
  $('one').setAttribute('aria-pressed',String(!b));$('many').setAttribute('aria-pressed',String(b));
  $('hint').textContent=b?'每行一式，空行跳过，空式写 ∅':'以 1 开头，逗号或空格分隔，空式写 ∅';
  $('input').rows=b?5:3;
  $('outLabel').textContent=b?'批量结果':'标准式';
  if(!b&&wordsOf().length>1)toast('单条模式下请只保留一式。');
}
function stat(label,v){
  const d=make('span',null,label);
  d.append(make('b',null,v));$('meta').append(d);
}
function verifyText(check){
  return {native:'原版山脉展开器已重放',compressed:'山脉展开器已核对，减 1 步骤做了压缩',table:'仅祖先表检查'}[check];
}
function printRow(item){
  const row=make('div','item');
  row.append(make('span','number',item.line),make('span',item.error?'error':'word',item.error||item.z.output));
  $('answer').append(row);
}
function single(item){
  if(item.error){
    state('未完成','fail');output(item.error,'error');
    $('note').textContent=item.error.includes('上限')?'可在计算设置中调大相应上限。':'请核对输入。没有输出未经核验的中间结果。';
    return;
  }
  const z=item.z, s=z.output;
  state(z.standard?'原式已标准':'已改写','pass');
  output(s,s.length>130?'long':s.length>22?'medium':'');
  stat('结果项数',z.length);stat('改写次数',z.steps);stat('最多列数',z.peak);
  $('note').textContent='从 ('+z.path.seed+') 可达，生成路径共 '+z.path.rounds.length+' 轮。'+(z.standard?'':rankText(z)+'。');
}
function finish(stopped=false){
  reset();
  const done=items.filter(d=>d.z||d.error), count=done.filter(d=>d.z).length;
  const valid=count===items.length;
  if(!many){
    if(stopped){state('已停止');output('计算已停止。');items=[];return}
    single(items[0]);
  }else{
    state(stopped?'已停止':count===items.length?'已完成':'部分未完成',stopped?'':valid?'pass':'fail');
    stat('共',items.length+' 条');stat('完成',count);stat('失败',done.length-count);
    $('note').textContent=valid?'结果与原序列按行对应。':'请查看各行提示。可保存记录查看已完成的结果。';
  }
  enable(count>0,valid);
  if(count){
    $('inspect').hidden=false;
    $('changes').textContent=many?'逐条结果':'改写过程';
    $('route').hidden=$('equality').hidden=many;
    switchTab(!many&&items[0].z.standard?'route':'changes');
  }
}
function run(){
  clearOutput();
  items=wordsOf();
  if(!items.length||!many&&items.length>1){
    state('请检查输入','fail');output(!items.length?'请输入一个 1-Y 序列。空式请写 ∅。':'检测到多条输入，请切换到批量模式。','error');return;
  }
  state('正在计算','busy');output(many?'':'正在读入祖先关系…',many?'batch':'info');
  $('run').disabled=true;$('stop').hidden=false;$('key').hidden=true;
  busy=true;
  const fail=msg=>{clearOutput();state('无法计算','fail');output(msg,'error')};
  try {
    const w=worker=new Worker(engineURL);
    w.onerror=e=>{ if(worker===w)fail('计算线程出错。'+(e.message||'请用新版 Chrome、Edge 或 Firefox 打开。')); };
    w.onmessage=({data})=>{
      if(worker!==w)return;
      const {type,i}=data;
      if(type==='progress'){
        const msg='第 '+data.steps+' 步，当前 '+data.columns+' 列';
        if(many)state('第 '+(i+1)+' 条 · '+msg,'busy');else output(msg+'…');
      }else if(type==='result'){
        const t=items[i];Object.assign(t,{z:data.z,error:data.error,ms:data.ms});
        if(many){printRow(t);state((i+1)+' / '+items.length,'busy')}
      }else if(type==='done')finish();
    };
    currentConfig={...configuration};w.postMessage({words:items,...currentConfig});
  } catch(e) {fail('请用支持本地计算线程的浏览器打开。'+e.message)}
}
function renderStep(num,title,explanation){
  const row=make('div','step'), body=make('div'), line=make('div','caption');
  line.append(make('strong',null,title),make('span',null,explanation));body.append(line);
  row.append(make('div','stepNo',num),body);$('detail').append(row);
  return body;
}
function renderChanges(z){
  const names={sibling:'消去重复的兄弟分支',direct:'投影',cap:'截去越界关系',lift:'还原提升行',bridge:'回到轮廓行',fold:'收回虚拟副本'};
  if(!z.steps){
    $('detail').append(make('p',null,'原式已经是标准式，无需改写。可以在生成路径中查看其来源。'));return;
  }
  for(const h of z.history){
    const desc=h.kind==='fold'?'第 '+h.f+' 列还原为末项。':'第 '+h.x+' 列超出展开，改写第 '+h.f+' 列。';
    const body=renderStep(h.step,names[h.kind]+(h.split?'并分列':''),desc);
    const seq=make('div','word');
    const s=h.result.split(',');
    if(h.f>1)seq.append(s.slice(0,h.f-1).join(',')+',');
    seq.append(make('mark',null,s[h.f-1]));
    if(h.f<s.length)seq.append(','+s.slice(h.f).join(','));
    body.append(seq);
    if(h.keep||h.split||h.exposed||h.relative||h.shortest){
      const a=[];
      if(h.shortest)a.push('首次越界，最短周期 '+h.period);
      if(h.relative)a.push('已核对局部生成路径');
      if(h.keep)a.push('保留原分支');
      if(h.split)a.push('在原第 '+h.split.at+' 列后分列，处理至第 '+h.split.through+' 列');
      if(h.spacer)a.push('在投影后补一列作为第 '+h.a+' 列的末孩子');
      if(h.exposed)a.push('后段可再次提升');
      body.append(make('p','small',a.join('，')+'。'));
    }
  }
  if(z.steps===z.stats.fold)$('detail').append(make('p',null,'每次收回虚拟副本，原式复制 n 份的结果就等于改写后复制 n+1 份的结果。基本列共尾，秩保持不变。'));
  if(z.steps>z.history.length)$('detail').append(make('p',null,'共 '+z.steps+' 步，记录了前 '+z.history.length+' 步。可在计算设置中调整。'));
  if(z.history.length)$('detail').append(make('p','fine','高亮处是每次改写中最先改变的列。列号从 1 起，每一步按改写前的序列定位。'));
}

function rankText(z){
  return {identical:'输入输出相同',shift:'两项判据通过',open:'两项判据不适用',budget:'超出核对预算'}[z.equality.kind];
}
function renderEquality(z){
  const p=z.equality, box=$('detail');
  const para=(s,cls)=>box.append(make('p',cls,s));
  if(p.kind==='identical'){
    para('输入已经标准。输入与输出逐项相等，所以同秩。');
    return;
  }
  if(p.kind!=='shift'){
    para(p.kind==='budget'?'这组输入超出原版山脉展开器的核对预算。':'这组输入不能直接用两项判据确认。不同基本列仍可能具有相同的上确界。');
    if(z.steps===z.stats.fold)para('本次只收回了完整虚拟副本。按祖先表的复制公式，每收回一份，基本列的下标相差 1。');
    else para('Lean 已证明标准化算法的各个改写分支都保秩。这里的两项判据是对网页计算结果的额外检查。判据未能确认时，不能据此断定两式异秩。');
    para('可以点“记录”导出本次计算，在配套源码包中用 Lean 重新计算标准式并复核生成路径。具体命令见使用说明。','fine');
    return;
  }
  const a=p.flipped?'Y':'X',b=p.flipped?'X':'Y',d=p.offset;
  para(p.ones?'同时去掉输入与输出末尾的 '+p.ones+' 个 1，得到 X 与 Y。末尾每加一个 1，秩取一次后继。':'记输入为 X，输出为 Y。方括号内的数是坏部的复制份数。');
  for(const n of [1,2]){
    const line=renderStep(n,a+'['+n+'] = '+b+'['+(n+d)+']','');
    line.append(make('div','word',n===1?p.first:p.second));
  }
  para('两次原版展开均吻合。由两项判据，对任意自然数 n 都有 '+a+'[n] = '+b+'[n'+(d?'+'+d:'')+']。'+(d?'去掉基本列开头有限项不改变秩。':'')+'因此输入与输出同秩。');
  para('判据已在 Lean 4 的 Tail.lean 中证明。上面两组数值由本页内置的原版山脉展开器计算。','fine');
}
function renderRoute(z){
  const p=z.path;
  const intro=make('p');intro.append('从种子 ',make('strong','word',p.seed),' 开始。');
  if(p.deletions)intro.append('用零份展开连续删除 '+p.deletions+' 个末项，即得 '+z.output+'。');
  $('detail').append(intro);
  p.rounds.forEach((c,i)=>{
    let s='复制 '+c.copies+' 份';
    if(c.trim)s+='，删去末尾 '+c.trim+' 项';
    s+='，保留 '+c.take+' 项。';
    if(c.lowerings!=='0')s+='末项从 '+c.from+' 减至 '+c.to+'。';
    renderStep(i+1,'根列 '+c.root,s);
  });
  if(!p.deletions)$('detail').append(make('p','fine','每次删除末项相当于展开零份。每减 1 一次，展开一份再截回原长度。'));
  $('detail').append(make('p','fine','这条路径核验输出可达。它不能单独证明输入与输出同秩。'));
}
function switchTab(key){
  tab=key;
  for(const name of ['changes','route','equality'])$(name).setAttribute('aria-pressed',String(key===name));
  $('detail').replaceChildren();
  if(many){
    $('proofState').textContent='按原输入行号排列';
    for(const t of items){
      const r=make('div','batchRow'),u=t.z;
      r.append(make('span','',t.line),make('span','word',t.word),make('span',u?'word':'error',u?u.output:t.error||'未计算'),
        make('span','small',u?u.steps?u.steps+' 步 · '+rankText(u):'原式已标准':''));
      $('detail').append(r);
    }
    return;
  }
  const z=items[0]?.z;
  if(!z)return;
  $('proofState').textContent=key==='equality'?rankText(z):verifyText(z.check);
  if(key==='changes')renderChanges(z);else if(key==='equality')renderEquality(z);else renderRoute(z);
}
function results(){
  return items.filter(t=>t.z).map(t=>t.z.output).join('\n');
}
async function copyResult(){
  const s=results();
  try{
    await navigator.clipboard.writeText(s);
  }catch(e){
    const input=make('textarea');
    input.value=s;input.style.position='fixed';input.style.top='0';input.style.opacity='0';
    document.body.append(input);input.select();
    let copied=false;
    try{copied=document.execCommand('copy')}finally{input.remove()}
    if(!copied){toast('无法访问剪贴板，请手动选择结果复制。');return}
  }
  toast('已复制标准式');
}
function download(name,text,type){
  const data=new Blob([text],{type:type+';charset=utf-8'});
  const link=make('a');link.href=URL.createObjectURL(data);link.download=name;
  document.body.append(link);link.click();link.remove();setTimeout(()=>URL.revokeObjectURL(link.href),2000);
}
function saveRecord(){
  const bundle={format:'1-Y-normalization-v1',settings:currentConfig,items};
  download('1-Y标准化记录.json',JSON.stringify(bundle,null,2),'application/json');
}
function saveLean(){
  try{
    download('Y1Cases.lean',leanCertificate(items,currentConfig.base),'text/plain');
    toast('已导出 Lean 文件。检查命令见使用说明。');
  }catch(e){toast(e.message)}
}
let currentConfig={...configuration};
function configFill(v){
  for(const name of ['columns','steps','trace'])$(name).value=v[name];
  $('base').checked=v.base;$('thorough').checked=v.thorough;
}
$('configBtn').onclick=()=>{configFill(configuration);$('settings').returnValue='cancel';$('settings').showModal()};
$('defaults').onclick=()=>configFill(defaultSettings);
$('settings').onclose=()=>{
  if($('settings').returnValue!=='ok')return;
  for(const name of ['columns','steps','trace'])configuration[name]=+$(name).value;
  configuration.base=$('base').checked;configuration.thorough=$('thorough').checked;
  toast('已保存设置，下次计算生效。');
};
$('helpBtn').onclick=()=>$('guide').showModal();
$('guideClose').onclick=()=>$('guide').close();
$('one').onclick=()=>setMode(false);$('many').onclick=()=>setMode(true);
$('input').oninput=clearOutput;
$('input').onkeydown=e=>{if((e.ctrlKey||e.metaKey)&&e.key==='Enter'){e.preventDefault();run()}};
$('run').onclick=run;$('stop').onclick=()=>finish(true);
$('clear').onclick=()=>{$('input').value='';clearOutput();$('input').focus()};
$('copyBtn').onclick=copyResult;
$('fillBtn').onclick=()=>{$('input').value=results();run()};
$('saveBtn').onclick=saveRecord;
$('leanBtn').onclick=saveLean;
$('changes').onclick=()=>switchTab('changes');$('route').onclick=()=>switchTab('route');
$('equality').onclick=()=>switchTab('equality');
for(const b of document.querySelectorAll('[data-s]'))b.onclick=()=>{
  if(many){
    const old=$('input').value.trim();
    $('input').value=old?old+'\n'+b.dataset.s:b.dataset.s;
  }else $('input').value=b.dataset.s;
  run();
};
run();
