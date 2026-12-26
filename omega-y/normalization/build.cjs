/* node build.cjs [--check]. Both the mountain and the recognizer run offline. */
'use strict';
const fs=require('node:fs'),path=require('node:path');
const engine=require('../engine.js');
const read=f=>fs.readFileSync(path.resolve(__dirname,f),'utf8').replace(/\r\n/g,'\n');
const script=f=>read(f).replace(/<\/script/gi,'<\\/script');
function figure(){
  const {columns,rows}=engine.build([1,3,10,37]);
  const index=r=>rows.findIndex(s=>engine.ordinal.compare(s,r)===0);
  const pos=(i,r)=>[34+i*76,110-11*index(r)];
  const xy=(i,r)=>pos(i,r).join(' ');
  const path=[],dots=[],labels=[];
  for(let i=0;i<4;i++){
    for(const t of columns[i]){
      const [x,y]=pos(i,t.row);
      if(t.left){
        path.push('M'+xy(t.left.column,t.left.row)+'L'+x+' '+y+'L'+xy(t.right.column,t.right.row));
      }else labels.push('<text x="'+x+'" y="128">'+t.value+'</text>');
      dots.push('<circle cx="'+x+'" cy="'+y+'" r="'+(t.left?2.3:3.2)+'"/>');
    }
  }
  for(const j of [1,4,7,9]){
    const t=engine.ordinal.format(rows[j]);
    const y=110-11*j;
    path.push('M27 '+y+'H276');
    labels.push('<text x="13" y="'+(y+3)+'">'+t+'</text>');
  }
  return '<svg viewBox="0 0 285 133" role="img" aria-label="1,3,10,37 的 ω-Y 山脉，最高行为 ω 乘 3"><path d="'+path.slice(-4).join('')+'" stroke="#d2e0db" stroke-dasharray="2.5 4"/><path d="'+path.slice(0,-4).join('')+'" fill="none" stroke="#79a69b" stroke-width="1.28"/><g stroke="#f6f7f3" stroke-width="0.8" fill="#107466">'+dots.join('')+'</g><g font-family="Georgia,serif" fill="#456963" text-anchor="middle" font-size="12">'+labels.join('')+'</g></svg>';
}
function assemble(page,worker,app,out,css=''){
  const html=page.replace('/* STYLE */',()=>read('page.css')+css)
   .replace('<!-- PLOT -->',figure)
   .replace('/* WORKER */',()=>worker.map(script).join('\n'))
   .replace('/* UI */',()=>app.map(script).join('\n'));
  if(/\/\* (?:STYLE|WORKER|UI) \*\//.test(html))throw Error('Unfilled field');
  const file=path.resolve(__dirname,'../../'+out);
  if(process.argv.includes('--check')){
    if(fs.readFileSync(file,'utf8').replace(/\r\n/g,'\n')!==html)throw Error('The page needs rebuilding: '+out);
  }else fs.writeFileSync(file,html);
  console.log(out,Buffer.byteLength(html),'bytes');
}
if(require.main===module){
  assemble(read('page.html'),['../engine.js','normal.js','verify.js','worker.js'],['app.js'],'ω-Y标准化器.html');
}
module.exports={read,assemble};
