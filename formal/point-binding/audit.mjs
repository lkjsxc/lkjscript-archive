// Optional external source audit, not a compiler or runtime dependency.
// Derive operand positions from the production text parser and touched fields
// from its independent checker's state transitions. Fail closed on source drift.
import fs from 'node:fs';
const [stack, bounds, out] = process.argv.slice(2);
if (!out) throw Error('usage: audit.mjs STACK BOUNDS_LEAN OUTPUT_LEAN');
const read = p => fs.readFileSync(p, 'utf8');
const kernel = read(`${stack}/src/check/kernel.lkj`);
const text = read(`${stack}/src/ir_text.lkj`);
const docs = read(`${stack}/docs/ir.md`);
const decoder = read(bounds);
function requireThat(ok, why) { if (!ok) throw Error(why); }
function section(s, start, end) {
  const a = s.indexOf(start); requireThat(a >= 0, `missing ${start}`);
  const b = s.indexOf(end, a + start.length); requireThat(b >= 0, `missing ${end}`);
  return s.slice(a, b);
}
const body = section(kernel, '        if !state.reachable {\n            continue;\n        }\n        match &instruction.op {', '        if state.reachable {\n            if let Some(pass)');
const control = section(kernel, '            Op::If { condition } => {\n                let predicate', '            Op::Loop => {');
function arm(start, end) { return section(body, `            Op::${start}`, `            Op::${end}`); }
const checker = {
  int: arm('Int { dst, .. }', 'Read { dst, place, moving }'),
  unit: arm('Int { dst, .. }', 'Read { dst, place, moving }'),
  read: arm('Read { dst, place, moving }', 'Borrow {'),
  borrow: arm('Borrow {', 'ViewRange {'),
  'view-range': arm('ViewRange {', 'Assign {'),
  assign: arm('Assign {', 'Drop { place }'),
  drop: arm('Drop { place }', 'Unary { dst, src, .. }'),
  unary: arm('Unary { dst, src, .. }', 'Binary {'),
  binary: arm('Binary {', 'Bind {'),
  if: control,
  return: arm('Return { src }', 'Break | Op::Continue'),
};
// Put/consume/forget are the checker's whole-local state updates; assignment
// updates live storage explicitly. Refuse if the underlying primitives drift.
for (const [start, end, needles] of [
  ['fn consume(', 'fn forget(', ['forget(state, local);']],
  ['fn forget(', 'fn put(', ['state.live.set(local, false);','state.maybe_live.set(local, false);']],
  ['fn put(', 'fn same_set', ['state.live.set(local, true);','state.maybe_live.set(local, true);']],
]) { const part = section(kernel,start,end); for (const n of needles) requireThat(part.includes(n), `${start}: missing ${n}`); }
const cases = [
  ['int', 'int 11 42'], ['unit','unit 11'], ['drop','drop 12'],
  ['read','read 11 copy 12','copy'], ['read','read 11 move 12','move'],
  ['assign','assign 12 11','move'], ['binary','binary 11 "+" 12 13'],
  ['borrow','borrow 11 shared 12 deref'],
  ['view-range','view-range 11 shared exclusive 12 13 14 deref'],
  ['binary','binary 11 "<" 12 13'], ['binary','binary 11 "<=" 12 13'],
  ['unary','unary 11 "!" 12'], ['if','if 12'],
  ['read','read 11 copy 12 deref index 13'], ['return','return 12'],
  ['loop','loop'], ['break','break'], ['continue','continue'], ['end','end'],
];
// All transfer decoder alternatives must have sentinel coverage. The structured
// decoder's special comparison/read/control cases are tested explicitly below.
const transfer = section(decoder, 'private def transfer :', 'private def isCmp');
for (const m of transfer.matchAll(/\["([a-z-]+)"[^\]]*\]/g)) requireThat(cases.some(c=>c[0]===m[1]), `untested transfer opcode ${m[1]}`);
const output = ['import BoundsFacts', 'open Lkj.Bounds', 'set_option maxRecDepth 32768'];
for (const [op, sample, flow] of cases) {
  requireThat(docs.includes('`'+op+(sample.includes(' ')?' ':'`')), `missing IR contract ${op}`);
  const words = sample.split(' ');
  const part = checker[op];
  let written = [], source, dest;
  if (part) {
    // The only conditional consume in this fragment is the moving Read.
    let effects = part;
    if (op === 'read') {
      requireThat(part.includes('if *moving {') && part.includes('if place.projections.is_empty() {'), 'read ownership branch drift');
      if (words[2] === 'copy') effects = effects.replace(/consume\(&mut state, types, function, place\.local, line\)\?/g, '');
    }
    const fields = [];
    for (const m of effects.matchAll(/(?:put\(&mut state, \*(\w+), line\)|consume\(&mut state, types, function, (?:\*(\w+)|(place\.local)), line\)|forget\(&mut state, (place\.local)\)|state\.live\.set\((place\.local), true\))/g)) fields.push(m.slice(1).find(Boolean));
    requireThat(fields.length > 0, `no effects extracted for ${op}`);
    const parserStart = text.indexOf(`        "${op}" =>`);
    requireThat(parserStart >= 0, `no parser for ${op}`);
    const next = text.indexOf('\n        "', parserStart+1);
    const parser = text.slice(parserStart,next);
    const fieldIndex = field => {
      const key = field === 'place.local' ? 'place' : field;
      const f = parser.match(new RegExp(`\\b${key}: (?:number|place)\\(words, (\\d+), line\\)`));
      requireThat(f, `missing parser field ${op}.${field}`); return Number(words[Number(f[1])-1]);
    };
    written = [...new Set(fields.map(fieldIndex))];
    requireThat(written.every(Number.isSafeInteger), `bad fields ${op}`);
    if (flow) { source = fieldIndex(op==='assign'?'src':'place.local'); dest = fieldIndex(op==='assign'?'place.local':'dst'); }
  } else {
    // These structured edges alter reachability, not concrete slots. Check the
    // production control-arm classification; join effects are not writes.
    requireThat(kernel.includes('Op::If { .. } | Op::Else | Op::End | Op::Loop => {}') &&
      kernel.includes('Op::Break | Op::Continue | Op::BreakTo { .. } | Op::ContinueTo { .. } => {'), 'control classification drift');
  }
  const list = '['+words.map(x=>JSON.stringify(x)).join(', ')+']';
  const expected = '['+written.join(', ')+']';
  const directional = flow ? ` && (decodedAudit ${list}).any (fun t => origin [t] ${dest} == some ${source})` : '';
  output.push(`example : ((decodedAudit ${list}).any (fun t => ${expected}.all (fun w => (transferWrites t).contains w))${directional}) = true := by decide`);
  console.log(`${sample}: checker writes ${written.join(',')}${flow?`; origin ${dest} <- ${source}`:''}`);
}
fs.writeFileSync(out, output.join('\n')+'\n');
