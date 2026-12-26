/* Reproducible comparison with the total Lean reference implementation.
 * Run after lake build. "direct" uses lean from PATH with LEAN_PATH set.
 * No output integer is converted to a JS Number. A skipped check is a failure.
 */
'use strict';
const assert=require('node:assert/strict');
const {spawn}=require('node:child_process');
const {createInterface}=require('node:readline');
const {once}=require('node:events');
const {resolve}=require('node:path');
const W=require('./normal.js'), V=require('./verify.js');
const maxLen=Number(process.argv[2]??4),limit=Number(process.argv[3]??5);
assert(Number.isSafeInteger(maxLen)&&maxLen>=1&&Number.isSafeInteger(limit)&&limit>=1);
const mode=process.argv.includes('fast')?'batch':'compare';
const corpus=new Set(['∅','1']);
function add(w){
  corpus.add(w.join(','));
  if(w.length<maxLen)for(let j=1;j<=limit;++j)add([...w,j]);
}
add([1]);
const full=corpus.size;
for(const v of [
  '1,3,4,3','1,3,4,2,5,6,5','1,3,4,2,5,7,5','1,3,4,2,5,7,10,5',
  '1,3,4,2,5,7,12,16,12','1,3,10,37','1,3,10,38','1,4,5,10,4',
  '1,4,5,10,10','1,4,16,64,256','1,4,20,129,140','1,4,18,48,32',
  '1,3,10,29,36','1,1,4','1,2,5,7','1,3,9,64','1,5,2,11,10,8',
  '1,1,1,2','1,3,2,5,6','1,2,1,2,5','1,2,5','1,5,3,12,8,24,28',
  '1,3,9,7,17,20','1,3,4,7,8,12,7','1,3,10,14,40,28','1,3,10,9,28,37','1,3,9,8,21,27',
  '1,4,5,8,18,26,21,31,40,69'
])corpus.add(v);
if(mode==='batch'){
  corpus.add('1,4,16,64,256,1024,4096,16384');
  corpus.add('1,3,10,37,145,583,2369,9737');
}
const rows=[...corpus],root=resolve(__dirname,'../..');
const direct=process.argv.includes('direct');
const args=direct?[]:['env','lean'];
args.push('-s','65536','--run','omega-y/normalization/lean/OmegaCLI.lean',mode);
let nonstandard=0,changes=0,splits=0,spacers=0,folds=0,later=0;
function verify(line,j){
  const m=/^\[\[([0-9,]*)\],(true|false),\[([0-9,]*)\]\]$/.exec(line.replace(/ /g,''));
  assert(m,line);
  const src=rows[j], lean=m[3]||'∅', same=m[2]==='true';
  assert.equal(m[1]||'∅',src);
  const normal=W.normalize(src);
  const core=W.normalize(src,{path:false,shortcuts:false});
  assert.equal(normal.output,lean,src+' fast');
  assert.equal(core.output,lean,src+' core');
  assert.equal(normal.standard,same,src+' standard');
  assert.equal(same,src===lean,src+' fixed');
  const native=V.verify(normal,W.parse);
  assert.notEqual(native.input.status,'limit',src+' input limit');
  assert.equal(native.output.status,'yes',src+' path');
  if(!same)nonstandard++;
  changes+=core.steps;
  splits+=core.stats.split;
  spacers+=core.stats.spacer;
  folds+=normal.stats.fold;
  later+=normal.stats.relative;
  if(src==='1,4,5,8,18,26,21,31,40,69'){
    assert.equal(core.stats.spacer,1,'guarded child not exercised');
    assert.equal(lean,'1,4,5,9');
  }
}
async function run(){
  const child=spawn(direct?'lean':'lake',args,{cwd:root,windowsHide:true,stdio:['pipe','pipe','inherit']});
  const done=once(child,'close');
  let count=0;
  const stream=createInterface({input:child.stdout,crlfDelay:Infinity});
  let early;
  child.stdin.on('error',e=>{early=e});
  try{
    child.stdin.end(rows.join('\n')+'\n');
    for await(const line of stream){
      verify(line,count++);
      if(count%2000===0)console.log('checked '+count+' / '+rows.length);
    }
    const [code]=await done;
    assert.equal(code,0,'Lean CLI failed');
    if(early)throw early;
    assert.equal(count,rows.length,'incomplete batch');
    console.log(JSON.stringify({mode,maxLen,limit,exhaustive:full,extra:rows.length-full,
  tried:rows.length,passed:rows.length,nonstandard,changes,splits,spacers,folds,later,skipped:0}));
  }catch(e){
    child.stdin.destroy();
    child.stdout.destroy();
    if(child.exitCode===null)child.kill();
    throw e;
  }
}
run().catch(e=>{console.error(e);process.exitCode=1});
