#!/usr/bin/env python3
"""Generate TypeCheck.lean: for each frozen statement S and its unconditional theorem t, check in
MetaM that type(t) is alpha-equivalent to `∀ params, S params` (after matching universe
parameters), and also report kernel defeq.  Also `#print axioms t`.  The input is the output
of `tools/axioms/FindProofs.lean`.

Usage (from the project root):
    lake env lean tools/axioms/FindProofs.lean > tools/axioms/find_proofs.out 2>&1
    python3 tools/axioms/gen_typecheck.py tools/axioms/find_proofs.out tools/axioms/TypeCheck.lean
    lake env lean tools/axioms/TypeCheck.lean 2>&1 | grep 'AUDIT '
Every line should read `AUDIT EXACT`.  Where a statement has several unconditional theorems, the
one named `…_exact` is checked if there is one."""
import re
import sys

PRED = {'CapsetPaper.Geom.IsRTree', 'CapsetPaper.Tensor.Nonzero', 'CapsetPaper.Tensor.IsSimple',
        'CapsetPaper.Tensor.Restricts', 'CapsetPaper.PartI.GenericallyHolds',
        'CapsetPaper.Shannon.IsAdmissibleProfile', 'CapsetPaper.PartI.Def4_4'}

lines = open(sys.argv[1], encoding='utf-8').read().split('\n')
recs = []
for l in lines:
    if l.startswith(('STMT', 'HYP', 'PROOF')):
        recs.append(l.strip())
    elif l.startswith(' ') and recs and not l.strip().startswith('/'):
        recs[-1] += ' ' + l.strip()
recs = [re.sub(r'\s+', ' ', r) for r in recs]
stmts = []
uncond = {}
for r in recs:
    m = re.match(r'STMT (\S+) ', r)
    if m and m.group(1) not in PRED:
        stmts.append(m.group(1))
        continue
    m = re.match(r'PROOF (\S+) (\S+) (\S+) \| \[(.*?)\] \| \[(.*)\]$', r)
    if m and not m.group(5).strip():
        uncond.setdefault(m.group(2), []).append(m.group(1))
pairs, missing = [], []
for s in sorted(set(stmts)):
    thms = sorted(uncond.get(s, []))
    if not thms:
        missing.append(s)
        continue
    exact = [t for t in thms if t.endswith('_exact')]
    pairs.append((s, (exact or thms)[0]))

out = ['import CapsetPaper', 'import CapsetPaper.PartI.Proof.All', '',
       'open Lean Meta Elab Command', '',
       '/-- `#audit_exact S t`: is `type(t)` alpha-equivalent to `∀ params, S params`? -/',
       'elab "#audit_exact " s:ident t:ident : command => liftTermElabM do',
       '  let env ← getEnv',
       '  let sN := s.getId',
       '  let tN := t.getId',
       '  let some sci := env.find? sN | throwError "AUDIT NOSTMT {sN}"',
       '  let some tci := env.find? tN | throwError "AUDIT NOTHM {tN}"',
       '  let isThm := match tci with | .thmInfo _ => true | _ => false',
       '  if sci.levelParams.length != tci.levelParams.length then',
       '    logInfo m!"AUDIT LEVELS-DIFFER {sN} {sci.levelParams} {tN} {tci.levelParams}"',
       '  let lvls := sci.levelParams.map Level.param',
       '  let tty := tci.type.instantiateLevelParams tci.levelParams (lvls.take tci.levelParams.length)',
       '  let expected ← forallTelescope sci.type fun xs _ => mkForallFVars xs (mkAppN (mkConst sN lvls) xs)',
       '  let exact := tty == expected',
       '  let dq ← withTransparency .all <| isDefEq tty expected',
       '  let tag := if exact && isThm then "EXACT" else if dq then "DEFEQ-ONLY" else "MISMATCH"',
       '  logInfo m!"AUDIT {tag} {sN} := {tN} (theorem? {isThm})"',
       '  if !exact then',
       '    logInfo m!"AUDIT   expected: {expected}\\n   actual: {tty}"',
       '']
for s, t in pairs:
    out.append(f'#audit_exact {s} {t}')
out.append('')
for s, t in pairs:
    out.append(f'#print axioms {t}')
out.append('')
open(sys.argv[2], 'w', encoding='utf-8').write('\n'.join(out) + '\n')
print(f'pairs: {len(pairs)}; statements without uncond theorem (non-predicate): {missing}')
