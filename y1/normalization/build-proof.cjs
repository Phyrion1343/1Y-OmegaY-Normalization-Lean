/* Build a local proof reader from the mathematical notes and Lean sources. */
'use strict';
const fs = require('node:fs'), path=require('node:path'), assert=require('node:assert/strict');
const root=path.resolve(__dirname,'../..'), home='y1/normalization/';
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
 ['overview','证明概述','1-Y标准化.md','导读'],
 ['foundations','祖先表与秩','foundations.md','标准代表'],
 ['return-pairs','返回对判据','return-pairs.md'],
 ['projection','第一次越界','projection.md','局部改写'],
 ['rank-calculus','局部秩演算','rank-calculus.md'],
 ['suffix','后段引用与提升','suffix.md'],
 ['cycle','双向秩比较','cycle.md'],
 ['split','分列与保留分支','split.md'],
 ['shortest','最短周期','shortest.md','停机证明'],
 ['spacer','额外的末孩子','spacer.md'],
 ['marks','来源与标记','marks.md'],
 ['width','宽度与终止','width.md'],
 ['order','最大性与序数加法','order-addition.md','推论'],
 ['index','Lean 证明索引','README.md','复核']
].map(([slug,caption,f,section],i)=>({slug,caption,file:i===0?f:home+f,section,index:i}));
const docs=new Map(chapters.map(c=>[c.file,c.slug])),code={},index=[];
for(const dir of [home,home+'cli/'])for(const f of fs.readdirSync(path.join(root,dir)).sort()) {
 if(f.endsWith('.lean'))code[dir+f]=read(dir+f);
}
function link(c,label,target){
 const [f,h]=target.split('#'),to=path.posix.normalize(path.posix.join(path.posix.dirname(c.file),f));
 if(docs.has(to))return '<a href="#'+docs.get(to)+'">'+esc(label)+'</a>';
 if(/\.(lean|js|cjs|ps1)$/.test(to)){
   code[to]??=read(to);
   return '<a class="source" href="'+esc(to)+'" data-code="'+esc(to)+'">'+esc(label)+'</a>';
 }
 if(to==='1-Y标准化证明.html')return '<a href="#index">复核指南</a>';
 if(to==='1-Y标准化器.html')return '<a href="'+esc(to)+'" target="_blank" rel="noopener">'+esc(label)+'</a>';
 throw Error('Unresolved link '+target+' in '+c.file);
}
const tick=String.fromCharCode(96), fence=tick.repeat(3);
let mathCount=0;
function buildChapter(c){
 const saved=[],store=html=>'\x01'+(saved.push(html)-1)+'\x02';
 let s=read(c.file).trim();
 if(c.slug==='overview'||c.slug==='index')s=s.split('\n').filter(x=>!x.startsWith('[打开离线标准化器]')&&!x.startsWith('[中文概述]')).join('\n');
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
const navigation=chapters.map((c,i)=>(c.section?'<div class="group">'+esc(c.section)+'</div>':'')+
 '<a data-chapter="'+c.slug+'" href="#'+c.slug+'"><span>'+String(i).padStart(2,'0')+'</span>'+esc(c.caption)+'</a>').join('\n');
const Y=require('../engine.js'),U=require('./normal.js');
const copies=['1,3,4,3','1,3,4,2,5,6,5'].map(w=>Array.from({length:5},(_,n)=>{
  const words=Y.expand(U.parse(w),n).result.join(',');
  assert.equal(words,U.expand(w,n));
  return words;
}));
const book=read(home+'proof.html')
 .replace('/* MATH */',()=>eqStyle)
 .replace('/* STYLE */',()=>read(home+'proof.css'))
 .replace('<!-- NAV -->',()=>navigation)
 .replace('<!-- CHAPTERS -->',()=>content)
 .replace('<!-- LICENSE -->',()=>esc(license))
 .replace('/* DATA */',()=>json({code,index,copies,chapters:chapters.map(({file,...c})=>c)}))
 .replace('/* UI */',()=>read(home+'proof.js').replace(/<\/script/gi,'<\\/script'));
assert(!/[\x01\x02]|<!-- (NAV|CHAPTERS|LICENSE) -->|\/\* (MATH|STYLE|DATA|UI) \*\//.test(book));
const out='1-Y标准化证明.html';
if(process.argv.includes('--check'))assert(read(out)===book,'Rebuild the proof reader');
else fs.writeFileSync(path.join(root,out),book);
console.log({out,bytes:Buffer.byteLength(book),sections:chapters.length,mathCount,files:Object.keys(code).length});
