/* Rebuild the standalone page. No external packages or network needed. */
'use strict';
const fs=require('node:fs'),path=require('node:path');
const read=f=>fs.readFileSync(path.resolve(__dirname,f),'utf8').replace(/\r\n/g,'\n');
const script=f=>read(f).replace(/<\/script/gi,'<\\/script');
const worker=['../engine.js','normal.js','evidence.js','worker.js'].map(script).join('\n');
const ui=['certificate.js','app.js'].map(script).join('\n');
const html=read('page.html').replace('/* STYLE */',()=>read('page.css')).replace('/* WORKER */',()=>worker).replace('/* UI */',()=>ui);
if(/\/\* (?:STYLE|WORKER|UI) \*\//.test(html))throw Error('Unfilled field');
const out=path.resolve(__dirname,'../../1-Y标准化器.html');
if(process.argv.includes('--check')) {
  if(fs.readFileSync(out,'utf8').replace(/\r\n/g,'\n')!==html)throw Error('The page needs rebuilding.');
} else fs.writeFileSync(out,html);
console.log(path.basename(out),Buffer.byteLength(html),'bytes');
