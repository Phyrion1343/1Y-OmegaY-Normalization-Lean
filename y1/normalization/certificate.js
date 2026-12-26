/* Only canonical decimal expressions and integer counts enter the Lean file.
 * The imported theorem reduces one concrete claim to a closed finite check.
 */
'use strict';
function leanCertificate(items,base){
  const list=txt=>{
    if(txt==='∅')return '[]';
    if(!/^1(?:,[1-9][0-9]*)*$/.test(txt))throw Error('序列无法按十进制输出。');
    return '['+txt+']';
  };
  const lines=[
    'import cli.Certificate',
    '',
    '/- 将此文件与独立源码包的 lakefile.toml 放在同一目录。首次执行 lake build。',
    '   用 lake env lean -s 65536 Y1Cases.lean 检查每条结论。',
    '   最后一步由 Lean 内核归约。若计算资源不足，可以另用 --record 复核 JSON。 -/',
    'namespace Y1Cases',
    'open OneY.Normalization OneY.Numeric',
    'open ZeroY (Expr)',
    'set_option autoImplicit false',
    'set_option maxRecDepth 10000',
    'set_option maxHeartbeats 6000000',
    ''
  ];
  if(!items.length)throw Error('请先计算。');
  items.forEach(({z},i)=>{
    if(!z||!Number.isSafeInteger(z.steps)||z.steps<0)throw Error('只有全部完成后才能导出 Lean 文件。');
    const a=list(z.input),b=list(z.output),k=i+1,large=/[0-9]{4}/.test(a+b);
    lines.push(
      'def input'+k+' : Expr := ⟨'+a+',by simp [ZeroY.Legal]⟩',
      'def output'+k+' : Expr := ⟨'+b+',by simp [ZeroY.Legal]⟩',
      '',
      'theorem result'+k+' : Generated output'+k+' ∧ rank output'+k+' = rank input'+k+' ∧',
      '    Machine.normalizeLarge input'+k+' = output'+k+' := by',
      '  apply Y1Check.Certificate.sound (large := '+large+') (base := '+!!base+') (n := '+z.steps+')',
      '  decide +kernel',
      '',
      '#print axioms result'+k,
      ''
    );
  });
  lines.push('end Y1Cases','');
  return lines.join('\n');
}
if(typeof module!=='undefined'&&module.exports)module.exports=leanCertificate;
