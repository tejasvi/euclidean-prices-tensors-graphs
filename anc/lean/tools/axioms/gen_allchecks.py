#!/usr/bin/env python3
"""Generate CapsetPaper/AllChecks.lean (one `#print axioms` per theorem proving a frozen statement).

Input: tools/axioms/find_proofs.out, the output of
    lake env lean tools/axioms/FindProofs.lean > tools/axioms/find_proofs.out 2>&1
which lists every frozen statement (`STMT name module | hypotheses | statements used`) and every
theorem whose conclusion is a frozen statement (`PROOF thm stmt module | premises`).
Each `#print axioms` line carries a trailing comment `-- <statement> [<label>]` that
`axiom_table.py` uses for its table.  Run from the project root:
    python3 tools/axioms/gen_allchecks.py
"""
import re
import collections

import os
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))) + '/'
OUT = ROOT + 'CapsetPaper/AllChecks.lean'

# auxiliary predicates defined in the statement files (not results to be proved)
AUX = {'CapsetPaper.Tensor.Nonzero', 'CapsetPaper.Tensor.IsSimple', 'CapsetPaper.Tensor.Restricts',
       'CapsetPaper.Geom.IsRTree', 'CapsetPaper.PartI.GenericallyHolds', 'CapsetPaper.PartI.Def4_4',
       'CapsetPaper.Shannon.IsAdmissibleProfile'}

# statements without an unconditional theorem, with the reason
NOTES = {
    'CapsetPaper.PartII.Theorem_8_3': 'assumed: the statement is (H14) `∀ K, H_zhou K`; no proof intended',
}

# Stage 1 (frozen theorems, stated directly; no separate `Prop`)
STAGE1 = [
    ('CapsetPaper.Staircase.staircase_covers_quarter_disk', 'Stage 1: Lemma 6.1 (21 points, a²+b² < 0.9)'),
    ('CapsetPaper.Staircase.staircase_covers_disk', 'Stage 1: Lemma 6.1, disk form'),
    ('CapsetPaper.TreeCriterion.tree_criterion_iff', 'Stage 1: §7.3 criterion'),
    ('CapsetPaper.TreeCriterion.tree_criterion', 'Stage 1: §7.3 criterion'),
    ('CapsetPaper.TreeCriterion.tree_criterion_eq', 'Stage 1: §7.3 criterion'),
    ('CapsetPaper.HarmonicMean.H_pos_le', 'Stage 1: Lemma 5.2, 0 < H ≤ α₁'),
    ('CapsetPaper.HarmonicMean.one_sub_sq_mem_Icc', 'Stage 1: Lemma 5.2, 0 ≤ 1-(H/α₁)² ≤ 1'),
]

SECTIONS = [
    ('Classical library (Metric/Library.lean)', 'CapsetPaper.Metric.Library', 'CapsetPaper/Metric/Library.lean'),
    ('Classical statements outside Library.lean (Metric/CAT0.lean, Spectral/, Tensor/)', None, None),
    ('Part I (PartI/Statements.lean)', 'CapsetPaper.PartI.Statements', 'CapsetPaper/PartI/Statements.lean'),
    ('Part II (PartII/Statements.lean)', 'CapsetPaper.PartII.Statements', 'CapsetPaper/PartII/Statements.lean'),
    ('Part III (PartIII/Statements.lean)', 'CapsetPaper.PartIII.Statements', 'CapsetPaper/PartIII/Statements.lean'),
    ('Part II, statements added in version 2 (PartII/PropLStatement.lean, PartII/Conj103.lean)', 'V2', None),
    ('Part II, statements added in version 4 (PartII/Colour/Statements.lean)', 'CapsetPaper.PartII.Colour.Statements',
     'CapsetPaper/PartII/Colour/Statements.lean'),
]
V2 = ['CapsetPaper.PartII.Proposition_L', 'CapsetPaper.PartII.Conj_10_3_evidence']
CLASSICAL = ['CapsetPaper.Geom.CAT0_iff_comparison', 'CapsetPaper.StrassenDuality',
             'CapsetPaper.Tensor.AsymptoticRankIsLimit', 'CapsetPaper.TauSpec',
             'CapsetPaper.MeanWidthThreePoints']
# obligations stated in docstrings of frozen files (not `Prop` statements)
EXTRA = [('CapsetPaper.PartI.Euclid.harm3_bridge',
          'ConeCert bridge: ConeCert.Dstar = CapsetPaper.Dstar for α ≥ 0 (docstring of CompHyp/ConeCert.lean)'),
         ('CapsetPaper.PartII.Maj.polygon_majorization',
          'classical, proved along the way: PolygonMaj (Reshetnyak-type polygon majorization, PartII/Prop104.lean)')]


def parse():
    lines = open(ROOT + 'tools/axioms/find_proofs.out').read().split('\n')
    recs = []
    for l in lines:
        if l.startswith(('STMT', 'HYP', 'PROOF')):
            recs.append(l.strip())
        elif l.startswith(' ') and recs and not l.strip().startswith('/'):
            recs[-1] += ' ' + l.strip()
    recs = [re.sub(r'\s+', ' ', r) for r in recs]
    stmts, proofs = {}, collections.defaultdict(list)
    for r in recs:
        m = re.match(r'STMT (\S+) (\S+) \| \[(.*?)\] \| \[(.*?)\]$', r)
        if m:
            hyps = [h for h in m.group(3).split(', ') if h]
            stmts[m.group(1)] = (m.group(2), hyps)
            continue
        m = re.match(r'PROOF (\S+) (\S+) (\S+) \| \[(.*?)\] \| \[(.*)\]$', r)
        if m:
            # premises: all Prop-valued explicit hypotheses of the theorem (pretty-printed)
            pp = m.group(5).strip()
            proofs[m.group(2)].append((m.group(1), m.group(3), pp))
    return stmts, proofs


def file_order(path, namespace):
    src = open(ROOT + path).read()
    names = re.findall(r'^(?:noncomputable\s+)?(?:def|abbrev)\s+([\w\.]+)', src, re.M)
    return [namespace + '.' + n for n in names]


def short(n):
    return n.replace('CapsetPaper.', '')


def main():
    stmts, proofs = parse()
    ns = {'CapsetPaper.Metric.Library': 'CapsetPaper.Geom', 'CapsetPaper.PartI.Statements': 'CapsetPaper.PartI',
          'CapsetPaper.PartII.Statements': 'CapsetPaper.PartII', 'CapsetPaper.PartIII.Statements': 'CapsetPaper.Shannon',
          'CapsetPaper.PartII.Colour.Statements': 'CapsetPaper.PartII'}
    out = ['module', '', 'public import CapsetPaper', 'public import CapsetPaper.PartI.Proof.All', '',
           '/-!', '# Axiom check of every theorem proving a frozen statement',
           '',
           'Generated by `tools/axioms/gen_allchecks.py` from the output of',
           '`tools/axioms/FindProofs.lean` (every theorem in the environment whose conclusion is a',
           'frozen statement, including the conditional forms `X_of_Y : Y → X`).  Not imported by the root.',
           'Build with `lake build CapsetPaper.AllChecks` and read the output with',
           '`python3 tools/axioms/axiom_table.py`: every line must report only `propext`,',
           '`Classical.choice`, `Quot.sound`.',
           '',
           'Each line carries the statement it proves; `[if P]` marks a conditional form with premise `P`.',
           'Statements without an unconditional theorem are listed as comments `-- MISSING`.',
           '-/', '']
    out.append('/-! ## Stage 1 -/')
    for thm, label in STAGE1:
        out.append('#print axioms %s -- %s' % (thm, label))
    out.append('')
    missing = []
    for title, mod, path in SECTIONS:
        out.append('/-! ## %s -/' % title)
        if mod is None:
            order = CLASSICAL
        elif mod == 'V2':
            order = V2
        else:
            order = [n for n in file_order(path, ns[mod]) if n in stmts]
        for s in order:
            if s in AUX:
                continue
            ps = proofs.get(s, [])
            uncond = [p for p in ps if not p[2]]
            cond = [p for p in ps if p[2]]
            for thm, m, _ in uncond:
                out.append('#print axioms %s -- %s' % (thm, short(s)))
            for thm, m, pp in cond:
                out.append('#print axioms %s -- %s [if %s]' % (thm, short(s), short(pp)))
            if not uncond:
                note = NOTES.get(s, 'only conditional forms above' if cond else 'no theorem')
                out.append('-- MISSING %s: %s' % (short(s), note))
                missing.append((short(s), note))
        out.append('')
    out.append('/-! ## Docstring obligations of frozen files; classical results proved along the way -/')
    for thm, label in EXTRA:
        out.append('#print axioms %s -- %s' % (thm, label))
    out.append('')
    open(OUT, 'w').write('\n'.join(out))
    print('wrote %s; %d #print axioms lines' % (OUT, sum(1 for l in out if l.startswith('#print'))))
    for s, note in missing:
        print('MISSING %s: %s' % (s, note))


if __name__ == '__main__':
    main()
