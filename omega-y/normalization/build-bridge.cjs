'use strict';
const {read,assemble}=require('./build.cjs');
const guide='<h3>对应的范围</h3><p>可转换全部 1-Y 标准式。对应的 ω-Y 标准式严格小于 <code>1,4</code>。例如 1-Y 的 <code>1,4</code> 对应 ω-Y 的 <code>1,3,10</code>。右端点 ω-Y 的 <code>1,4</code> 本身没有对应的 1-Y 式。</p>'+
 '<h3>非标准输入</h3><p>允许输入非标准式。按来源系统读入，输出目标标准式。ω-Y 一侧先检查完整山脉是否处处低于 ω²。以 <code>1,1,4</code> 为例，裸字典序虽小于 <code>1,4</code>，山脉已经越界。空式写 <code>∅</code>。输入多行可以批量转换。</p>'+
 '<h3>如何定位</h3><p>低行 ω-Y 和带提升的 1-Y 可以用同一数列展开。读出 1-Y 时，直接计算该数列的 1-Y 标准式。反向从对角前缀出发，在下一项的有限选择中，找出回读后仍不超过目标的最大一项。每次至少确定一个位置。</p>'+
 '<h3>为什么数字会变</h3><p>同一数列在一边可以标准，在另一边可以不标准。保存的是展开秩。互译后再转回，总是取来源系统的标准代表。两边标准式各自的一次展开无需逐项相同。</p>'+
 '<h3>如何复核</h3><p>“复核”页展示祖先表对应、完整的 1-Y 回读结果和 ω-Y 原生路径。Lean 已证明全部 1-Y 标准式与 ω-Y 的这个初段保序同构，并验证了可执行互译、输入范围和往返结果。网页使用 JavaScript 和额外的运算优化，与 Lean 的全称程序等价性尚未单独形式化。</p>'+
 '<h3>计算预算</h3><p>每批最多 200 行，默认中间式不超过 2,000 列，每次标准化最多 20,000 次改写，每式最多 50,000 次比较。触及预算会明确提示。导出 JSON 保留两端标准式、路径和最先 120 段定位记录，批量时为每行 20 段。证明包中的 <code>review</code> 命令可以独立检查两端标准式、输入标准性和越界结论。所有计算均在本地进行。</p>';
const css='.source{position:relative}#modes{display:inline-flex;gap:3px;border-radius:9px;padding:3px;background:#eef2ef;margin:1px 0 3px}#modes button{font-weight:600;padding:5px 17px;border-radius:7px;font-family:var(--body);font-size:15px;color:var(--mute)}#modes button[aria-pressed=true]{background:#fff;color:var(--teal);box-shadow:0 1px 4px #123b2823}#modes button:hover{color:var(--teal)}.recordTop{overflow-wrap:anywhere}@media(max-width:450px){#modes button{font-size:14px;padding:6px 14px}h1{font-size:26px}.target .secondary span{font-size:12px}#outputLabel{font-size:15px}}';
const page=read('page.html').replace('<title>ω-Y 标准化器</title>','<title>1-Y 与 ω-Y 互译器</title>')
 .replace('<span>ω-Y</span> 标准化器','<span>1-Y</span> 与 <span>ω-Y</span> 互译器')
 .replace(/<p id="introText">.*?<\/p>/,'<p id="introText">在全部 1-Y 标准式和 ω-Y 的 (1,4) 以下初段之间转换。</p>')
 .replace('aria-label="标准化"','aria-label="序列互译"')
 .replace(/<select id="policy".*?<\/select>/,'')
 .replace('<div id="modes" hidden></div>','<div id="modes" role="group" aria-label="转换方向"><button data-from="1-Y" aria-pressed="true">1-Y　→　ω-Y</button><button data-from="ω-Y" aria-pressed="false">ω-Y　→　1-Y</button></div>')
 .replace('1,4,5,10,4</textarea>','1,4,5,6</textarea>')
 .replace('id="goLabel">标准化','id="goLabel">转换')
 .replace('<span>用作输入</span>','<span>反向</span>')
 .replace(/<aside id="scope">.*?<\/aside>/,'<aside id="scope">ω-Y 采用无提取的 weak magma 规则。反向转换返回原式的标准代表。</aside>')
 .replace(/<div id="guideBody">[\s\S]*?<\/div><\/dialog>/,'<div id="guideBody">'+guide+'</div></dialog>');
assemble(page,['../engine.js','../../y1/engine.js','../../y1/normalization/normal.js','normal.js','verify.js','bridge.js','bridge-worker.js'],['bridge-app.js','app.js'],'1-Y与ω-Y互译器.html',css);
