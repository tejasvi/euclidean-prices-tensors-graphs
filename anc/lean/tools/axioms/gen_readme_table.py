#!/usr/bin/env python3
"""Markdown table for README.md: paper result -> Lean statement -> theorem -> hypotheses -> file.

Reads tools/axioms/find_proofs.out (output of FindProofs.lean) and the docstrings of the
statement files (printed numbers).  Run from the project root:
    python3 tools/axioms/gen_readme_table.py > tools/axioms/readme_table.md
"""
import re
import collections

import os
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))) + '/'
HYP = {'CapsetPaper.H_calc': 'H1', 'CapsetPaper.H_limits': 'H2', 'CapsetPaper.H_field': 'H3',
       'CapsetPaper.H_star': 'H4', 'CapsetPaper.H_geod': 'H5', 'CapsetPaper.H_cat': 'H6',
       'CapsetPaper.H_euclid': 'H7', 'CapsetPaper.H_zariski': 'H8', 'CapsetPaper.H_patch': 'H9',
       'CapsetPaper.H_tripod': 'H10', 'CapsetPaper.H_hull': 'H11', 'CapsetPaper.H_square': 'H12',
       'CapsetPaper.H_rect': 'H13', 'CapsetPaper.H_zhou': 'H14', 'CapsetPaper.H_wclg': 'H15',
       'CapsetPaper.CompHyp.ConeCert': 'ConeCert', 'CapsetPaper.Shannon.Search4D': 'Search4D',
       'CapsetPaper.Shannon.Search4D_q7': 'Search4D (q=7)', 'CapsetPaper.Shannon.Search4D_q9': 'Search4D (q=9)',
       'CapsetPaper.Shannon.B45Unsat': 'B45Unsat'}
AUX = {'CapsetPaper.Tensor.Nonzero', 'CapsetPaper.Tensor.IsSimple', 'CapsetPaper.Tensor.Restricts',
       'CapsetPaper.Geom.IsRTree', 'CapsetPaper.PartI.GenericallyHolds', 'CapsetPaper.PartI.Def4_4',
       'CapsetPaper.Shannon.IsAdmissibleProfile'}
FILES = [('CapsetPaper/PartI/Statements.lean', 'CapsetPaper.PartI'),
         ('CapsetPaper/PartII/Statements.lean', 'CapsetPaper.PartII'),
         ('CapsetPaper/PartII/PropLStatement.lean', 'CapsetPaper.PartII'),
         ('CapsetPaper/PartII/Conj103.lean', 'CapsetPaper.PartII'),
         ('CapsetPaper/PartII/Colour/Statements.lean', 'CapsetPaper.PartII'),
         ('CapsetPaper/PartIII/Statements.lean', 'CapsetPaper.Shannon'),
         ('CapsetPaper/Metric/Library.lean', 'CapsetPaper.Geom'),
         ('CapsetPaper/Metric/CAT0.lean', 'CapsetPaper.Geom'),
         ('CapsetPaper/Tensor/Graph.lean', 'CapsetPaper'),
         ('CapsetPaper/Spectral/Point.lean', 'CapsetPaper'),
         ('CapsetPaper/Spectral/MeanWidth.lean', 'CapsetPaper'),
         ('CapsetPaper/Tensor/Basic.lean', 'CapsetPaper.Tensor')]
NOTES = {'CapsetPaper.PartII.Theorem_8_3': 'assumed, = (H14)'}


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
            stmts[m.group(1)] = [h for h in m.group(3).split(', ') if h]
            continue
        m = re.match(r'PROOF (\S+) (\S+) (\S+) \| \[(.*?)\] \| \[(.*)\]$', r)
        if m:
            proofs[m.group(2)].append((m.group(1), m.group(3), m.group(5).strip()))
    return stmts, proofs


def docs(path, ns):
    src = open(ROOT + path).read()
    out = []
    for m in re.finditer(r'/--(.*?)-/\s*(?:open [^\n]*\n\s*)?(?:noncomputable\s+)?(?:def|abbrev)\s+([\w\.]+)', src, re.S):
        doc = re.sub(r'\s+', ' ', m.group(1).strip())
        b = re.search(r'\*\*([^*]+)\*\*', doc)
        label = b.group(1).strip().rstrip('.') if b else doc.split('.')[0][:60]
        out.append((ns + '.' + m.group(2), label))
    return out


def modfile(mod):
    return mod.replace('CapsetPaper.', '').replace('.', '/') + '.lean'


def main():
    stmts, proofs = parse()
    print('| paper | Lean statement | theorem | hypotheses of the statement | proof file |')
    print('|---|---|---|---|---|')
    for path, ns in FILES:
        for name, label in docs(path, ns):
            if name not in stmts or name in AUX:
                continue
            hyps = []
            for h in stmts[name]:
                if h in HYP and HYP[h] not in hyps:
                    hyps.append(HYP[h])
            ps = proofs.get(name, [])
            unc = [p for p in ps if not p[2]]
            cond = [p for p in ps if p[2]]
            if unc:
                thm = ', '.join('`%s`' % p[0].replace('CapsetPaper.', '') for p in unc)
                files = ', '.join(sorted({modfile(p[1]) for p in unc}))
            elif cond:
                thm = ', '.join('`%s` (needs %s)' % (p[0].replace('CapsetPaper.', ''),
                                                    p[2].replace('CapsetPaper.', '')) for p in cond)
                files = ', '.join(sorted({modfile(p[1]) for p in cond}))
            else:
                thm = NOTES.get(name, '—')
                files = '—'
            print('| %s | `%s` | %s | %s | %s |' % (label, name.replace('CapsetPaper.', ''), thm,
                                                   ', '.join(hyps) if hyps else '—', files))


if __name__ == '__main__':
    main()
