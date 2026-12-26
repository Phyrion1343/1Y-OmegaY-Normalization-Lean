/* Replay genuine exports through Lean, then check negative cases independently.
 * Run after lake build. With 'direct', lean and LEAN_PATH come from the caller.
 * The mutations target mathematical facts and the mapping of JSON to claims.
 */
'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const {spawnSync}=require('node:child_process');
const root=path.resolve(__dirname,'../..');
const samples=['export-norm-batch.json','export-forward-batch.json','export-boundary.json']
  .map(name=>path.join(__dirname,'checks',name));
const [norm,forward,back]=samples.map(p=>JSON.parse(fs.readFileSync(p,'utf8')));
const direct=process.argv.includes('direct');
function review(files) {
  const args=direct?[]:['env','lean'];
  args.push('-s','65536','--run','omega-y/normalization/lean/OmegaCLI.lean','review',...files);
  const result=spawnSync(direct?'lean':'lake',args,{encoding:'utf8',cwd:root,windowsHide:true});
  if(result.error)throw result.error;
  return {status:result.status,log:result.stdout+'\n'+result.stderr};
}
const count=[norm,forward,back].reduce((a,f)=>a+f.records.length,0);
const valid=review(samples);
assert.equal(valid.status,0,valid.log);
assert.equal((valid.log.match(/^OK row /gm)||[]).length,count,valid.log);
assert(valid.log.includes('All '+count+' mathematical claims accepted.'),valid.log);
console.log('Accepted '+count+' mathematical claims from the three browser exports.');

const dir=fs.mkdtempSync(path.join(os.tmpdir(),'omega-review-'));
const files=[];
let semantic=0,malformed=0;
function mutate(data,index,edit,badFormat=false) {
  const c=JSON.parse(JSON.stringify(data));
  const r=c.records[index];
  c.records=[r];
  edit(r,c);
  const name=path.join(dir,String(files.length)+'.json');
  fs.writeFileSync(name,JSON.stringify(c));
  files.push(name);
  if(badFormat)malformed++;else semantic++;
}
try {
  // Plausible legal forms, with consistent duplicate fields.
  mutate(norm,0,r=>{r.output=r.comparison.output='1,3,10'});
  mutate(norm,0,r=>{r.standard=!r.standard});
  mutate(forward,1,r=>{r.omega=r.output='1,3'});
  mutate(forward,1,r=>{r.one=r.sourceForm=r.rankImage='1,3'});
  mutate(forward,1,r=>{r.standard=!r.standard});
  mutate(back,1,r=>{r.omega=r.sourceForm='1,2'});
  mutate(back,1,r=>{r.one=r.output=r.rankImage='1,2'});
  mutate(back,1,r=>{r.standard=!r.standard});
  mutate(back,0,r=>{r.input='1,3,10'});
  // Malformed rows do not express successfully parsed mathematical claims.
  mutate(norm,0,r=>{r.comparison.output='1,3'},true);
  mutate(norm,0,r=>{r.input='1,0'},true);
  mutate(norm,0,r=>{r.input='1,02'},true);
  mutate(norm,0,(r,c)=>{c.rule='different'},true);
  mutate(norm,0,(r,c)=>{c.records=[]},true);
  mutate(forward,1,r=>{r.output='1,3'},true);
  mutate(back,1,r=>{r.from='1-Y'},true);
  mutate(back,0,r=>{r.output='1,3'},true);
  mutate(back,1,r=>{r.error='stopped'},true);
  const invalid=review(files);
  assert.equal(invalid.status,1,invalid.log);
  assert.equal((invalid.log.match(/^REJECT row /gm)||[]).length,semantic,invalid.log);
  assert.equal((invalid.log.match(/^Invalid export: /gm)||[]).length,malformed,invalid.log);
  assert(!/^OK row /m.test(invalid.log),invalid.log);
  console.log('Rejected '+semantic+' mathematically wrong results and '+malformed+' invalid exports.');
} finally {
  for(const file of files)fs.unlinkSync(file);
  fs.rmdirSync(dir);
}
