/* Build a local proof reader from the mathematical notes and Lean sources. */
'use strict';
const fs = require('node:fs'), path=require('node:path'), assert=require('node:assert/strict');
const root=path.resolve(__dirname,'../..'), home='omega-y/normalization/';
const exists=f=>fs.existsSync(path.join(root,f)), read=f=>fs.readFileSync(path.join(root,f),'utf8').replace(/\r\n/g,'\n');
const base=['support/katex','research/bms-levels-review/math-render/package'].find(x=>exists(x+'/dist/katex.min.js'));
if(!base)throw Error('Provide the KaTeX distribution in support/katex');
const katex=require(path.join(root,base,'dist/katex.min.js'));
const license=read(base+'/LICENSE');
const eqStyle=read(base+'/dist/katex.min.css').replace(/url\(fonts\/([-\w]+\.woff2)\)[^}]*\}/g,(_,f)=>
  'url(data:font/woff2;base64,'+fs.readFileSync(path.join(root,base,'dist/fonts',f)).toString('base64')+') format("woff2")}');
assert(!/url\(fonts\//.test(eqStyle));
const esc=s=>s.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
const json=data=>JSON.stringify(data).replaceAll('<','\\u003c').replaceAll('>','\\u003e').replaceAll('&','\\u0026');
const chapters=[
 ['overview','问题和结论','overview.md','导读'],
 ['addresses','祖先表与行标','addresses.md','原生展开'],
 ['copy','逐块复制与秩','copy.md'],
 ['conversion','1-Y 共同初段','conversion.md','双向互译'],
 ['returns','返回对与最大性','returns.md','标准化算法'],
 ['projection','失配列与上取整','projection.md'],
 ['calculus','局部秩演算','calculus.md'],
 ['suffix','后段与提升','suffix.md'],
 ['cycle','周期的上下界','cycle.md'],
 ['rewrite','分列和保留分支','rewrite.md'],
 ['spacer','额外的末孩子','spacer.md','终止性'],
 ['marks','来源与标记','marks.md'],
 ['width','列数上界与终止','width.md'],
 ['executable','可执行标准化','executable.md','实现与复核'],
 ['sparse','长指数段的读数','sparse.md'],
 ['index','核验范围与源码','README.md']
].map(([slug,caption,f,section],i)=>({slug,caption,file:home+f,section,index:i}));
const docs=new Map(chapters.map(c=>[c.file,c.slug])),code={},index=[];
for(const dir of [home+'lean/'])for(const f of fs.readdirSync(path.join(root,dir)).sort()) {
 if(f.endsWith('.lean'))code[dir+f]=read(dir+f);
}
function link(c,label,target){
 const [f,h]=target.split('#'),to=path.posix.normalize(path.posix.join(path.posix.dirname(c.file),f));
 if(docs.has(to))return '<a href="#'+docs.get(to)+'">'+esc(label)+'</a>';
 if(/\.(lean|js|cjs|ps1|md)$/.test(to)){
   code[to]??=read(to);
   return '<a class="source" href="'+esc(to)+'" data-code="'+esc(to)+'">'+esc(label)+'</a>';
 }
 if(to==='ω-Y标准化证明.html')return '<a href="#index">复核指南</a>';
 if(to==='ω-Y标准化器.html'||to==='1-Y与ω-Y互译器.html')return '<a href="'+esc(to)+'" target="_blank" rel="noopener">'+esc(label)+'</a>';
 throw Error('Unresolved link '+target+' in '+c.file);
}
const tick=String.fromCharCode(96), fence=tick.repeat(3);
let mathCount=0;
function buildChapter(c){
 const saved=[],store=html=>'\x01'+(saved.push(html)-1)+'\x02';
 let s=read(c.file).trim().replace(/\\\[([\s\S]*?)\\\]/g,(_,v)=>'$$'+v+'$$');
 if(c.slug==='overview'||c.slug==='index')s=s.split('\n').filter(x=>!x.startsWith('[打开离线标准化器]')&&!x.startsWith('[中文证明]')).join('\n');
 s=s.replace(new RegExp(fence+'[^\\n]*\\n([\\s\\S]*?)\\n'+fence,'g'),(_,cmd)=>store('<pre class="sample"><code>'+esc(cmd)+'</code></pre>'));
 s=s.replace(/\$\$([\s\S]*?)\$\$|\$([^$\n]+?)\$/g,(_,D,I)=>{
    const display=D!==undefined,tex=(display?D:I).trim();
    const h=katex.renderToString(tex,{displayMode:display,throwOnError:true,strict:false,trust:false,output:'htmlAndMathml'});
    mathCount++;
    const html='<span class="'+(display?'eq':'inlineEq')+'">'+h+'</span>';
    return display?'\n\n'+store(html)+'\n\n':store(html);
 });
 if(s.includes('$'))throw Error('Unbalanced math delimeters in '+c.file);
 const restore=x=>x.replace(/\x01(\d+)\x02/g,(_,i)=>saved[+i]);
 function inline(x){
   x=x.trim().replace(new RegExp(tick+'([^'+tick+']+)'+tick,'g'),(_,k)=>store('<code>'+esc(k)+'</code>'));
   x=x.replace(/\[([^\]]+)\]\(([^)]+)\)/g,(_,n,t)=>store(link(c,n,t)));
   return restore(esc(x).replace(/\*\*(.+?)\*\*/g,'<strong>$1</strong>'));
 }
 const out=[],headings=[];
 const pre=x=>x.replace(/\x01\d+\x02/g,' ').replace(/[*_]/g,'').replace(/\[([^\]]+)\]\([^)]+\)/g,'$1').replace(/\s+/g,' ').trim();
 let title='',n=0,part=0;
 const number=String(c.index).padStart(2,'0');
 const tag=(name,txt,cls='')=>{
   const id=c.slug+'-p'+(++n);
   let q=pre(txt).replaceAll(tick,'');
   if(q)index.push([c.slug,id,q]);
   return '<'+name+' id="'+id+'"'+(cls?' class="'+cls+'"':'')+'>'+inline(txt)+'</'+name+'>';
 };
 for(const p of s.split(/\n\s*\n/)){
    const b=p.trim(); if(!b)continue;
    if(b.startsWith('# ')){title=b.slice(2);out.push('<div class="kicker">'+(c.index===0?'总览':c.slug==='index'?'验证指南':'详证 · '+number)+'</div><h1>'+inline(title)+'</h1>');continue;}
    if(b.startsWith('### ')){out.push(tag('h3',b.slice(4)));continue;}
    if(b.startsWith('## ')){
      const t=b.slice(3);const id=c.slug+'-s'+(++part);
      headings.push([id,pre(t)]);index.push([c.slug,id,pre(t)]);
      out.push('<h2 id="'+id+'">'+inline(t)+'<a class="anchor" href="#'+id+'" aria-label="定位这个小节">#</a></h2>');continue;
    }
    if(/^\x01\d+\x02$/.test(b)){
      const h=restore(b); if(h.startsWith('<span class="eq"')||h.startsWith('<pre')){out.push(h);continue;}
    }
    if(b[0]==='|'){
      const lines=b.split('\n').filter(l=>!/^\|\s*-+/.test(l));
      const body=lines.map((l,i)=>'<tr>'+l.slice(1,-1).split('|').map(v=>i?'<td>'+inline(v)+'</td>':'<th>'+inline(v)+'</th>').join('')+'</tr>').join('');
      out.push('<div class="tbl"><table>'+body+'</table></div>');
      if(c.slug==='overview')out.push('<div id="examples" class="examples"></div>');
      continue;
    }
    if(/^(\*|\d+\.)\s/.test(b)){
      let items=[];
      for(const x of b.split('\n')){
        const m=x.match(/^(\s*)(\*|\d+\.)\s+(.+)/);
        if(m)items.push({mark:m[2]==='*'?'•':m[2],nested:!!m[1],text:m[3]});
        else items.at(-1).text+=' '+x.trim();
      }
      out.push('<div class="list">'+items.map(u=>'<div class="bullet'+(u.nested?' nested':'')+'"><span>'+u.mark+'</span>'+tag('p',u.text)+'</div>').join('')+'</div>');
      continue;
    }
    out.push(tag('p',b.replace(/\n\s*/g,' ')));
 }
 assert(title,c.file);
 const next=(i,d)=>chapters[i]?'<a href="#'+chapters[i].slug+'">'+(d===-1?'← ':'')+esc(chapters[i].caption)+(d===1?' →':'')+'</a>':'<span></span>';
 c.headings=headings;
 return '<article class="chapter" id="'+c.slug+'" data-caption="'+esc(c.caption)+'">'+out.join('\n')+
   '<nav class="pager">'+next(c.index-1,-1)+next(c.index+1,1)+'</nav></article>';
}
const content=chapters.map(buildChapter).join('\n');
const focusMap={"overview":["ScaleFast","theorem normalizeFast_spec"],
 "addresses":["ScaleRepresentation","theorem Table.Ordered.represent"],
 "copy":["ScaleActual","theorem actual "],
 "conversion":["OmegaTranslate","def translator "],
 "returns":["ScaleGreatest","theorem standard_iff_greatest"],
 "projection":["ScaleClassify","theorem classify "],
 "calculus":["ScaleRank","theorem Into.le "],
 "suffix":["ScaleProjection","theorem exact_suffix "],
 "cycle":["ScaleLower","theorem Slice.lower_bound"],
 "rewrite":["ScaleRewrite","theorem correct "],
 "spacer":["ScaleSpace","theorem Plan.Space.change"],
 "marks":["ScaleLineage","theorem Provenance.transport"],
 "width":["ScaleTermination","theorem core_terminates"],
 "executable":["ScaleNormalization","theorem normalization "],
 "sparse":["normal.js","function matrices("],
 "index":["OmegaAudit","#check OmegaY.Normalization.Scale.normalizeFast_spec"],
 "executable-s5":["ScaleAlgoGreedy","theorem pick_eq "],
 "executable-s6":["ScaleAlgoSeek","theorem cursor_eq "],
 "executable-s7":["ScaleFast","theorem budget_independent "],
 "executable-s8":["ScaleReview","theorem accept_iff "],
 "index-s7":["ScaleReview","theorem accept_iff "]};
for(const [id,[name,needle]] of Object.entries(focusMap)){
  const file=home+(name.endsWith('.js')?name:'lean/'+name+'.lean');
  assert(content.includes('id="'+id+'"') && code[file]?.includes(needle),'Missing chapter entry: '+id);
  focusMap[id]=[file,needle];
}
for(const c of chapters)assert(Object.hasOwn(focusMap,c.slug),'No source for '+c.slug);
const navigation=chapters.map((c,i)=>(c.section?'<div class="group">'+esc(c.section)+'</div>':'')+
 '<a data-chapter="'+c.slug+'" href="#'+c.slug+'"><span>'+String(i).padStart(2,'0')+'</span>'+esc(c.caption)+'</a>').join('\n');
const Y=require('../engine.js'),U=require('./normal.js');
const copies=['1,4','1,3,10,38'].map(w=>Array.from({length:5},(_,n)=>{
  const words=Y.expand(U.parse(w),n).result.join(',');
  assert.equal(words,U.expand(w,n));
  return words;
}));
for(let i=0;i<copies[0].length-2;i++)assert.equal(copies[0][i+2],copies[1][i]);
const book=read(home+'proof.html')
 .replace('/* MATH */',()=>eqStyle)
 .replace('/* STYLE */',()=>read(home+'proof.css'))
 .replace('<!-- NAV -->',()=>navigation)
 .replace('<!-- CHAPTERS -->',()=>content)
 .replace('<!-- LICENSE -->',()=>esc(license))
 .replace('/* DATA */',()=>json({code,index,copies,focusMap,chapters:chapters.map(({file,...c})=>c)}))
 .replace('/* UI */',()=>read(home+'proof.js').replace(/<\/script/gi,'<\\/script'));
assert(!/[\x01\x02]|<!-- (NAV|CHAPTERS|LICENSE) -->|\/\* (MATH|STYLE|DATA|UI) \*\//.test(book));
const out='ω-Y标准化证明.html';
if(process.argv.includes('--check'))assert(read(out)===book,'Rebuild the proof reader');
else fs.writeFileSync(path.join(root,out),book);
console.log({out,bytes:Buffer.byteLength(book),sections:chapters.length,mathCount,files:Object.keys(code).length});
