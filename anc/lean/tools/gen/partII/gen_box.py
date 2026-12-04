"""Convert a box-certificate file (graphs/*/certs/*.jsonl) into Lean data for CapsetPaper.PartII.Box.

Output (per certificate file NAME): a module with `ctx`, `root`, `tree`, `boxes`, and leaf chunks
`leaves_j : List Leaf` with kernel checks.  The propagation trace of every leaf is recomputed here
(the verifier's own propagation, recording each effective update)."""
import json, sys, os, itertools
from fractions import Fraction as Fr
import importlib.util
import os as _os
# the paper's ancillary directory (override with the environment variable ANC); default: the parent
# directory of the Lean project root, which is the ancillary directory when the package sits in anc/lean
LEAN_ROOT = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__)))))
ANC = _os.environ.get('ANC', _os.path.join(LEAN_ROOT, '..'))
spec = importlib.util.spec_from_file_location('rv', _os.path.join(ANC, 'graphs', 'cbar', 'r53_verify.py'))
RV = importlib.util.module_from_spec(spec); spec.loader.exec_module(RV)

def q(x):
    x = Fr(x)
    assert x >= 0, x
    return f"({x.numerator}, {x.denominator})"

def qL(x):
    x = Fr(x)
    return f"{x.numerator}" if x.denominator == 1 else f"({x.numerator}/{x.denominator})"

def trace_prop(v, box, rounds=60):
    N = len(v.P); INF = Fr(10 ** 6)
    lo = [Fr(0)] * N; hi = [INF] * N
    lo[v.ke] = hi[v.ke] = Fr(1)
    for k, (a, b) in box.items():
        lo[k] = max(lo[k], a); hi[k] = min(hi[k], b)
    for k in range(N):
        if v.cap == 'diam' or (v.cap == 'edge' and k in v.edges):
            hi[k] = min(hi[k], Fr(1))
    trip = []
    for i, j, k in itertools.permutations(range(v.n), 3):
        if i < j: trip.append((v.g(i, j), v.g(i, k), v.g(j, k)))
    tr = []
    for _ in range(rounds):
        ch = False
        for a, b, c in trip:
            if hi[b] + hi[c] < hi[a]: hi[a] = hi[b] + hi[c]; ch = True; tr.append((0, a, b, c))
            if lo[a] - hi[c] > lo[b]: lo[b] = lo[a] - hi[c]; ch = True; tr.append((1, a, b, c))
            if lo[a] - hi[b] > lo[c]: lo[c] = lo[a] - hi[b]; ch = True; tr.append((2, a, b, c))
        if any(lo[k] > hi[k] for k in range(N)): return None, tr
        if not ch: break
    return (lo, hi), tr

def build_tree(root, boxes, keys):
    """guillotine tree (same procedure as r53_verify.tiles); leaves are indices into boxes."""
    def rec(B, idx):
        L = [boxes[i] for i in idx]
        if len(idx) == 1 and all(L[0][k] == B[k] for k in keys):
            return ('leaf', idx[0])
        for k in keys:
            cuts = sorted({b[k][0] for b in L if B[k][0] < b[k][0] < B[k][1]})
            for c in cuts:
                if all(b[k][1] <= c or b[k][0] >= c for b in L):
                    B1 = dict(B); B1[k] = (B[k][0], c); B2 = dict(B); B2[k] = (c, B[k][1])
                    return ('node', k, c, rec(B1, [i for i in idx if boxes[i][k][1] <= c]),
                            rec(B2, [i for i in idx if boxes[i][k][0] >= c]))
        raise ValueError('no guillotine cut')
    return rec(root, list(range(len(boxes))))

def tree_lean(t):
    out = []
    def go(t):
        if t[0] == 'leaf':
            out.append(f"(.leaf {t[1]})")
        else:
            out.append(f"(.node {t[1]} {q(t[2])} "); go(t[3]); out.append(" "); go(t[4]); out.append(")")
    go(t)
    return ''.join(out)

def label_lean(lab, v):
    t = lab[0]
    if t == 'T': return f".tri {lab[1]} {lab[2]} {lab[3]}"
    if t == 'MC': return f".mc {lab[1]} {lab[2]} {lab[3]}"
    if t == 'P':
        prs = [(tm[1], v.ke) if tm[0] == 'd' else (tm[1], tm[2]) for tm in lab[1:]]
        return ".pt " + ' '.join(f"{a} {b}" for a, b in prs)
    if t == 'PD': return f".pd {lab[1]} {lab[2]} {lab[3]} {lab[4]}"
    if t == 'EPI': return ".epi [" + ', '.join(q(x) for x in lab[1]) + "]"
    raise ValueError('label ' + t)

def box_lean(B, keys):
    return "[" + ', '.join(f"({k}, {q(B[k][0])}, {q(B[k][1])})" for k in keys) + "]"

def convert(fn, name, outdir, chunk=40):
    lines = open(fn).read().splitlines()
    head = json.loads(lines[0]); cfg = head['config']; v = RV.V(cfg)
    keys = sorted(v.coords)
    root = {int(k): (Fr(a), Fr(b)) for k, (a, b) in head['root'].items()}
    leaves = [json.loads(l)['leaf'] for l in lines[1:] if 'leaf' in json.loads(l)]
    boxes = [{int(k): (Fr(a), Fr(b)) for k, (a, b) in lf['box'].items()} for lf in leaves]
    tree = build_tree(root, boxes, keys)
    adj = sorted(v.P[k] for k in v.edges)
    mods = []
    hdr = [f"/-- context of `{os.path.basename(fn)}` -/",
           f"def ctx : Ctx where",
           f"  n := {v.n}",
           f"  adj := fun u v => decide ((min u v, max u v) ∈ ([{', '.join(f'({a}, {b})' for a, b in adj)}] : List (ℕ × ℕ)))",
           f"  ke := {v.ke}", f"  L := {qL(v.L)}", "",
           f"def root : List (ℕ × ℚ × ℚ) := boxv {box_lean(root, keys)}", "",
           f"def tree : BTree := {tree_lean(tree)}", "",
           "def boxes : List (List (ℕ × QQ × QQ)) := [" + ',\n  '.join(box_lean(B, keys) for B in boxes) + "]", ""]
    leaf_lines = []
    for idx, lf in enumerate(leaves):
        B = boxes[idx]
        res, tr = trace_prop(v, B)
        empty = (res is None)
        if lf['kind'] == 'empty': assert empty
        trl = "[" + ', '.join(f"({a}, {b}, {c}, {d})" for a, b, c, d in tr) + "]"
        if empty:
            leaf_lines.append(f"  {{ trace := {trl}, lo := [], hi := [], empty := true, rows := [] }}")
        else:
            lo = [Fr(x) for x in lf['lo']]; hi = [Fr(x) for x in lf['hi']]
            olo, ohi = res
            assert all(lo[k] <= olo[k] and hi[k] >= ohi[k] and lo[k] >= 0 for k in range(len(v.P)))
            rows = ', '.join(f"({label_lean(lab, v)}, {q(y)})" for lab, y in lf['cert'])
            leaf_lines.append(f"  {{ trace := {trl}, lo := [{', '.join(q(x) for x in lo)}], hi := [{', '.join(q(x) for x in hi)}], empty := false, rows := [{rows}] }}")
    nch = (len(leaf_lines) + chunk - 1) // chunk
    return hdr, leaf_lines, nch, len(leaves)

if __name__ == '__main__':
    fn, name, outdir = sys.argv[1], sys.argv[2], sys.argv[3]
    chunk = int(sys.argv[4]) if len(sys.argv) > 4 else 40
    hdr, leaf_lines, nch, nl = convert(fn, name, outdir, chunk)
    ns = f"CapsetPaper.PartII.Box.Data.{name}"
    base = ["module", "", "public import CapsetPaper.PartII.Box.Defs", "",
            f"/-! Box certificate `{os.path.basename(fn)}` (generated by `tools/gen/partII/gen_box.py`). -/", "",
            "@[expose] public section", "", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "",
            f"namespace {ns}", "", "open CapsetPaper.PartII.Box", ""]
    open(os.path.join(outdir, f"{name}.lean"), 'w').write('\n'.join(base + hdr +
        [f"def numLeaves : ℕ := {nl}", "",
         f"theorem tree_ok : Ctx.treeOK numLeaves (fun i => boxes.getD i []) root tree = true := by decide +kernel", "",
         f"end {ns}", "", "end", ""]))
    for j in range(nch):
        part = leaf_lines[j * chunk:(j + 1) * chunk]
        L = ["module", "", f"public import CapsetPaper.PartII.Box.Data.{name}", "",
             "@[expose] public section", "", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "",
             f"namespace {ns}", "", "open CapsetPaper.PartII.Box", "",
             f"def leaves_{j} : List Leaf := [\n" + ',\n'.join(part) + "]", "",
             f"theorem leaves_{j}_ok : ∀ i < {len(part)}, ctx.leafOK (boxes.getD ({chunk} * {j} + i) []) "
             f"(leaves_{j}.getD i ⟨[], [], [], true, []⟩) = true := by decide +kernel", "",
             f"end {ns}", "", "end", ""]
        open(os.path.join(outdir, f"{name}_{j}.lean"), 'w').write('\n'.join(L))
    print(name, 'leaves', nl, 'chunks', nch)
