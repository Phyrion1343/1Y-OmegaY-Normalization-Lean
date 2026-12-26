'use strict';
(()=>{
const $=id=>document.getElementById(id);
const all=(selector,where=document)=>[...where.querySelectorAll(selector)];
const {code,index,copies,chapters,focusMap}=JSON.parse($('data').textContent);
$('data').remove();
const byName=new Map(chapters.map(c=>[c.slug,c]));
const create=(tag,cls,txt)=>{const el=document.createElement(tag);if(cls)el.className=cls;if(txt!==undefined)el.textContent=txt;return el};
const show=(dlg)=>{if(!dlg.open)dlg.showModal()};
let current, line=-1, renderId=0;
$('compact').innerHTML=$('chapters').innerHTML;
for(const d of all('dialog')){
  d.querySelector('.x').onclick=()=>d.close();
  d.addEventListener('click',e=>{
    if(e.target!==d)return;
    const r=d.getBoundingClientRect();
    if(e.clientX<r.left||e.clientX>r.right||e.clientY<r.top||e.clientY>r.bottom)d.close();
  });
}
function progress(){
  const cap=document.documentElement.scrollHeight-innerHeight;
  $('meter').style.width=100*(cap>0?Math.max(0,Math.min(1,scrollY/cap)):1)+'%';
}
function navigate(){
  const id=location.hash.slice(1),target=$(id);
  const chapter=target?.closest('article')||$('overview');
  const token=++renderId;
  current=byName.get(chapter.id);
  $('sources').title='本节源码 · '+primarySource()[0].split('/').pop();
  for(const item of chapters)$(item.slug).hidden=$(item.slug)!==chapter;
  for(const a of all('[data-chapter]')){
    if(a.dataset.chapter===chapter.id)a.setAttribute('aria-current','page');
    else a.removeAttribute('aria-current');
  }
  const nav=$('chapters').querySelector('[aria-current]'),box=nav.getBoundingClientRect();
  const side=$('chapters').parentElement;
  if(box.top<90||box.bottom>innerHeight-22)side.scrollTop+=box.top-innerHeight*0.53;
  document.title=current.caption+' · ω-Y 标准化';
  const jump=()=>{
    if(token!==renderId)return;
    if(target&&target!==chapter&&chapter.contains(target))target.scrollIntoView({block:'start'});
    else scrollTo(0,0);
    progress();
  };
  jump();
  if(target&&target!==chapter)document.fonts.ready.then(jump);
}
function go(id){if(location.hash==='#'+id)navigate();else location.hash=id}
window.addEventListener('hashchange',navigate);
window.addEventListener('resize',progress);
window.addEventListener('scroll',progress,{passive:true});
$('menu').onclick=()=>{show($('toc'));const n=$('compact').querySelector('[aria-current]');if(n)n.scrollIntoView({block:'center'})};
$('compact').onclick=e=>{if(e.target.closest('a'))$('toc').close()};
function primarySource(){
  const id=location.hash.slice(1);
  const key=Object.hasOwn(focusMap,id)?id:current.slug;
  return focusMap[key]||focusMap.overview;
}
const files=Object.keys(code).sort((a,b)=>a.split('/').pop().localeCompare(b.split('/').pop(),'en'));
for(const f of files){const op=create('option',null,f.split('/').pop());op.value=f;$('fileList').append(op)}
function listCode(f,needle=''){
  line=-1;
  $('fileList').value=f;$('filePath').textContent=f;
  const list=$('listing');list.replaceChildren();
  const frag=document.createDocumentFragment();
  code[f].split('\n').forEach((s,i)=>{
    const cls=/^\s*(--|\/[-*]|# )/.test(s)?'comment':/^(?:theorem|structure|inductive|def|noncomputable def|namespace|abbrev) /.test(s)?'decl':'';
    const row=create('code',cls);
    row.append(create('i',null,String(i+1)),document.createTextNode(s||' '));frag.append(row);
  });
  list.append(frag);
  list.scrollTop=0;list.scrollLeft=0;
  $('lineQuery').value=needle;
  if(needle)findLine();
}
function source(f,needle=''){
  if(!Object.hasOwn(code,f))return;
  if($('find').open)$('find').close();
  show($('code'));listCode(f,needle);
}
function findLine(){
  const q=$('lineQuery').value.trim().toLowerCase(),listing=$('listing'),rows=listing.children;
  for(const row of rows)row.classList.remove('hit');
  $('lineQuery').setCustomValidity('');
  if(!q)return;
  for(let j=0;j<rows.length;j++){
    const i=(line+1+j)%rows.length;
    if(rows[i].lastChild.textContent.toLowerCase().includes(q)){
      rows[i].classList.add('hit');rows[i].scrollIntoView({block:'center',inline:'nearest'});line=i;return;
    }
  }
  $('lineQuery').setCustomValidity('此文件中没有匹配的内容。');$('lineQuery').reportValidity();
}
$('lineQuery').addEventListener('input',()=>{line=-1;$('lineQuery').setCustomValidity('')});
$('lineQuery').addEventListener('keydown',e=>{if(e.key==='Enter'&&!e.isComposing){e.preventDefault();findLine()}});
$('fileList').onchange=()=>listCode($('fileList').value);
$('sources').onclick=()=>source(...primarySource());
$('nextHit').onclick=findLine;
$('saveSource').onclick=()=>{
  const f=$('fileList').value,link=create('a');
  link.href=URL.createObjectURL(new Blob([code[f]],{type:'text/plain;charset=utf-8'}));
  link.download=f.split('/').pop();document.body.append(link);link.click();link.remove();
  setTimeout(()=>URL.revokeObjectURL(link.href),2000);
};
document.addEventListener('click',e=>{
  if(e.defaultPrevented||e.ctrlKey||e.shiftKey||e.metaKey||e.altKey)return;
  const a=e.target.closest('a');
  if(a?.dataset.code){e.preventDefault();source(a.dataset.code)}
  else if(a?.getAttribute('href')?.startsWith('#')&&a.hash===location.hash){e.preventDefault();navigate()}
});
function addHit(label,text,action,q){
  const button=create('button');
  button.append(create('span',null,label));
  const j=text.toLowerCase().indexOf(q);
  if(!q||j<0)button.append(document.createTextNode(text));
  else{
    const before=Math.max(0,j-35),end=Math.min(text.length,j+q.length+65);
    button.append(document.createTextNode((before?'…':'')+text.slice(before,j)),create('mark',null,text.slice(j,j+q.length)),document.createTextNode(text.slice(j+q.length,end)+(end<text.length?'…':'')));
  }
  button.onclick=()=>{$('find').close();action()};$('matches').append(button);
}
function find(){
  $('matches').replaceChildren();
  const q=$('query').value.toLowerCase().trim();
  if(!q){
    $('hitCount').textContent='当前章节 · '+current.caption;
    for(const [id,t] of current.headings)addHit('小节',t,()=>go(id),q);
    const [f,k]=primarySource();
    addHit('本节源码',f.split('/').pop()+' · '+k.trim(),()=>source(f,k),q);
    return;
  }
  const prose=index.filter(v=>v[2].toLowerCase().includes(q)),matches=files.filter(f=>f.split('/').pop().toLowerCase().includes(q));
  const decls=[];
  if(/^[a-z_][a-z_.0-9']{2,}$/i.test(q)){
    for(const f of files)if(f.endsWith('.lean')){
      for(const m of code[f].matchAll(/^(?:@\[[^\]]+\]\s*)?(?:theorem|def|noncomputable def|abbrev|structure|inductive)\s+([A-Za-z_0-9'.]+)/gm)){
        if(m[1].toLowerCase().includes(q))decls.push([f,m[0]]);
      }
    }
  }
  const total=prose.length+matches.length+decls.length;
  $('hitCount').textContent=total?'共 '+total+' 处匹配'+(total>90?'，显示 90 处':''):'没有匹配，可换用正文术语或 Lean 声明名。';
  for(const [s,id,t] of prose.slice(0,40))addHit(byName.get(s).caption,t,()=>go(id),q);
  for(const f of matches.slice(0,25))addHit('源文件',f.split('/').pop(),()=>source(f),q);
  for(const [f,k] of decls.slice(0,Math.max(0,90-$('matches').childElementCount)))addHit(f.split('/').pop(),k,()=>source(f,k),q);
  for(const [s,id,t] of prose.slice(40,40+Math.max(0,90-$('matches').childElementCount)))addHit(byName.get(s).caption,t,()=>go(id),q);
  for(const f of matches.slice(25,25+Math.max(0,90-$('matches').childElementCount)))addHit('源文件',f.split('/').pop(),()=>source(f),q);
}
function finder(){show($('find'));$('query').focus();$('query').select();find()}
$('finder').onclick=finder;
$('query').addEventListener('input',find);
$('query').addEventListener('keydown',e=>{if(!e.isComposing&&e.key==='Enter')$('matches').firstElementChild?.click()});
document.addEventListener('keydown',e=>{
  if(document.querySelector('dialog[open]')||e.isComposing)return;
  if(e.key==='/'||((e.ctrlKey||e.metaKey)&&e.key==='k')){e.preventDefault();finder()}
});
function examples(n){
  const el=$('examples');
  el.replaceChildren();
  const top=create('div','row'),keys=create('div');
  top.append(create('strong',null,'同秩例子 · 选择展开份数'),keys);el.append(top);
  for(let i=0;i<=4;i++){
    const b=create('button',null,String(i));
    b.setAttribute('aria-pressed',String(i===n));b.setAttribute('aria-label','复制 '+i+' 份');
    b.onclick=()=>{examples(i);$('examples').querySelector('button[aria-pressed=true]').focus({preventScroll:true})};keys.append(b);
  }
  const outputs=create('div');outputs.setAttribute('aria-live','polite');el.append(outputs);
  for(const [i,s] of ['1,4','1,3,10,38'].entries()){
    const h=create('div','label','('+s+')['+n+']'),d=create('div','digits');
    const head=copies[i][0];d.append(document.createTextNode(head),create('span','tail',copies[i][n].slice(head.length)));
    outputs.append(h,d);
  }
}
$('print').onclick=()=>window.print();
window.addEventListener('beforeprint',()=>{
  for(const e of all('.eq>.katex-display,.inlineEq>.katex')){
    const width=e.getBoundingClientRect().width,goal=e.closest('.bullet')?560:606;
    if(width>goal){const block=e.classList.contains('katex-display');e.style.setProperty(block?'--printEq':'--printInline',Math.floor(goal/width*(block?100:107))+'%')}
  }
});
examples(1);navigate();
})();
