"""Generate the Lean data of all box certificates of one graph (CapsetPaper.PartII.Box.Data.<G>).
usage: gen_graph_box.py [--noncomputable] [--perleaf] [--splittree N] GRAPHNAME LEANGRAPH OUTROOT CHUNK FILE1.jsonl [...]
With `--noncomputable` the data definitions (tree, boxes, leaves, leafAt) are `noncomputable def`s:
no compiled code, smaller build artifacts; the kernel checks are unchanged (used for `C13bar`).
With `--perleaf` every leaf gets its own `decide +kernel` theorem (the kernel cache is per declaration:
peak memory per chunk drops from about 56 GB to about 4 GB for `C13bar`).
With `--splittree N` the tree check of a file is split along a cut of the tree into parts of at most `N`
leaves, one `decide +kernel` theorem per part (`PartII.Box.TreeSplit`; for `C15bar` the peak memory of the
largest file module drops from about 39 GB to about 9 GB).  The statement of `tree_ok` is unchanged.
Empty leaves (interval propagation reaches an empty box) are emitted with `empty := true`.
"""
import json, sys, os, itertools
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_box as GB
RV = GB.RV

# The verifier's `V(cfg)` recomputes `L` by enumerating all 3^(n-1) colourings, once per file (minutes for
# n = 15).  All files of one graph have the same graph, so the value is computed once (output unchanged).
_L_of, _L_cache = RV.L_of, {}
def _L_memo(n, W):
    key = (n, tuple(sorted(W.items())))
    if key not in _L_cache:
        _L_cache[key] = _L_of(n, W)
    return _L_cache[key]
RV.L_of = _L_memo

def q(x): return GB.q(x)

def shortest_paths(n, adjset):
    P = {}
    for s in range(n):
        prev = {s: None}; queue = [s]
        for u in queue:
            for w in range(n):
                if (min(u, w), max(u, w)) in adjset and w not in prev:
                    prev[w] = u; queue.append(w)
        for t in range(n):
            path = [t]
            while path[-1] != s: path.append(prev[path[-1]])
            P[(s, t)] = path[::-1]
    return P

def automorphisms(n, adjset, name):
    if name.endswith('bar'):   # dihedral group of the cycle 0..n-1
        res = []
        for r in range(n):
            res.append([(u + r) % n for u in range(n)])
            res.append([(r - u) % n for u in range(n)])
        return res
    return [list(p) for p in itertools.permutations(range(n))
            if all(((min(p[u], p[v]), max(p[u], p[v])) in adjset) == ((min(u, v), max(u, v)) in adjset)
                   for u in range(n) for v in range(n) if u != v)]

def split_tree_ok(tree, maxpart):
    """`tree_ok` from the parts of a cut of the tree (`Ctx.treeOK_of_parts_getD`, `lookFrom_eq`)."""
    def leaves_of(t):
        return [t[1]] if t[0] == 'leaf' else leaves_of(t[3]) + leaves_of(t[4])
    parts = []
    def shape(t):
        if t[0] == 'leaf' or len(leaves_of(t)) <= maxpart:
            parts.append(leaves_of(t)); return '.stop'
        return f"(.split {shape(t[3])} {shape(t[4])})"
    sh = shape(tree)
    P = len(parts)
    out = [f"def shape : Shape := {sh}", ""]
    for j, p in enumerate(parts):
        out += [f"theorem tree_part_{j} : Ctx.treeOK numLeaves (fun i => boxes.getD i [])",
                f"    ((Ctx.parts shape root tree).getD {j} ([], .leaf 0)).1",
                f"    ((Ctx.parts shape root tree).getD {j} ([], .leaf 0)).2 = true := by",
                f"  rw [← lookFrom_eq boxes {min(p)}]; decide +kernel", ""]
    out += ["theorem tree_ok : Ctx.treeOK numLeaves (fun i => boxes.getD i []) root tree = true := by",
            "  refine Ctx.treeOK_of_parts_getD numLeaves _ shape root tree fun j hj => ?_",
            f"  have hlen : (Ctx.parts shape root tree).length = {P} := by decide +kernel",
            "  rw [hlen] at hj", "  match j, hj with"]
    out += [f"  | {j}, _ => exact tree_part_{j}" for j in range(P)]
    out += [f"  | _ + {P}, h => exact absurd h (by omega)", ""]
    return out

def main():
    argv = sys.argv[1:]
    SPLIT = 0
    if '--splittree' in argv:
        i = argv.index('--splittree'); SPLIT = int(argv[i + 1]); argv = argv[:i] + argv[i + 2:]
    args = [a for a in argv if a not in ('--noncomputable', '--perleaf')]
    NC = 'noncomputable ' if '--noncomputable' in sys.argv[1:] else ''
    PERLEAF = '--perleaf' in sys.argv[1:]
    gname, leangraph, outroot, chunk = args[0], args[1], args[2], int(args[3])
    files = args[4:]
    outdir = os.path.join(outroot, gname); os.makedirs(outdir, exist_ok=True)
    ns0 = f"CapsetPaper.PartII.Box.Data.{gname}"
    hdr = ["@[expose] public section", "", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", ""]
    # graph-level data from the first file
    head0 = json.loads(open(files[0]).readline())
    v0 = RV.V(head0['config'])
    n = v0.n; adjset = {v0.P[k] for k in v0.edges}
    adjlist = sorted(adjset)
    sp = shortest_paths(n, adjset)
    N = len(v0.P)
    paths = [sp[v0.P[k]] for k in range(N)]
    base = ["module", "", "public import CapsetPaper.PartII.Box.Assemble", "",
            f"/-! Box certificates for `{gname}` (generated by `tools/gen/partII/gen_graph_box.py`). -/", ""] + hdr + [
            f"namespace {ns0}", "", "open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census", "",
            f"/-- The graph. -/", f"abbrev Gr : SimpleGraph (Fin {n}) := {leangraph}", "",
            f"instance instDecGr : DecidableRel Gr.Adj := by unfold Gr; infer_instance", "",
            f"def adj : ℕ → ℕ → Bool := fun u v => decide ((min u v, max u v) ∈ ([{', '.join(f'({a}, {b})' for a, b in adjlist)}] : List (ℕ × ℕ)))", "",
            f"def Lc : ℚ := {GB.qL(v0.L)}", "",
            f"theorem hG : ∀ u v : Fin {n}, Gr.Adj u v ↔ adj u v = true := by decide", "",
            f"theorem pairsOK : PairsOK {n} := by decide", "",
            f"def paths : List (List ℕ) := [{', '.join('[' + ', '.join(map(str, p)) + ']' for p in paths)}]", "",
            f"theorem paths_ok : (List.range {N}).all (fun k => pathOK {n} adj (pairOf {n} k).1 (pairOf {n} k).2",
            f"    (paths.getD k []) && decide ((paths.getD k []).length ≤ 1000001)) = true := by decide +kernel", "",
            f"end {ns0}", "", "end", ""]
    open(os.path.join(outdir, "Base.lean"), 'w').write('\n'.join(base))
    reps = []; fnames = []
    for fi, fn in enumerate(files):
        lines = open(fn).read().splitlines()
        head = json.loads(lines[0]); cfg = head['config']; v = RV.V(cfg)
        assert v.n == n and {v.P[k] for k in v.edges} == adjset and v.L == v0.L and cfg["cap"] == "edge" and not cfg.get("sym")
        fname = f"F{fi}"; fnames.append(fname)
        reps.append(tuple(v.e))
        keys = sorted(v.coords)
        root = {int(k): (Fr(a), Fr(b)) for k, (a, b) in head['root'].items()}
        leaves = [json.loads(l)['leaf'] for l in lines[1:] if 'leaf' in json.loads(l)]
        boxes = [{int(k): (Fr(a), Fr(b)) for k, (a, b) in lf['box'].items()} for lf in leaves]
        tree = GB.build_tree(root, boxes, keys)
        # root check data consistency: root hi = path length - 1
        for k in keys:
            assert root[k][0] == 0 and Fr(len(paths[k]) - 1) <= root[k][1], (k, root[k], paths[k])
        ns = f"{ns0}.{fname}"
        fl = ["module", "", f"public import {ns0}.Base"] + (["public import CapsetPaper.PartII.Box.TreeSplit"] if SPLIT else []) + ["",
              f"/-! `{os.path.basename(fn)}` -/", ""] + hdr + [f"namespace {ns}", "",
              "open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census", f"open {ns0}", "",
              f"def ctx : Ctx where", f"  n := {n}", f"  adj := adj", f"  ke := {v.ke}", f"  L := Lc", "",
              f"def root : List (ℕ × ℚ × ℚ) := boxv {GB.box_lean(root, keys)}", "",
              f"{NC}def tree : BTree := {GB.tree_lean(tree)}", "",
              f"{NC}def boxes : List (List (ℕ × QQ × QQ)) := [" + ',\n  '.join(GB.box_lean(B, keys) for B in boxes) + "]", "",
              f"def numLeaves : ℕ := {len(leaves)}", "",
              ] + (split_tree_ok(tree, SPLIT) if SPLIT else [
              f"theorem tree_ok : Ctx.treeOK numLeaves (fun i => boxes.getD i []) root tree = true := by decide +kernel", ""]) + [
              f"theorem root_ok : root.all (fun s => decide (s.2.1 ≤ 0) && decide (s.1 < ctx.N) &&",
              f"    decide ((((paths.getD s.1 []).length - 1 : ℕ) : ℚ) ≤ s.2.2)) = true := by decide +kernel", "",
              f"theorem hN : ctx.N = (pairsList ctx.n).length := by decide", "",
              f"theorem hN4 : ctx.N < 4096 := by decide", "",
              f"end {ns}", "", "end", ""]
        open(os.path.join(outdir, f"{fname}.lean"), 'w').write('\n'.join(fl))
        leaf_lines = []
        for idx, lf in enumerate(leaves):
            B = boxes[idx]
            res, tr = GB.trace_prop(v, B)
            trl = "[" + ', '.join(f"({a}, {b}, {c}, {d})" for a, b, c, d in tr) + "]"
            if res is None:
                leaf_lines.append(f"  {{ trace := {trl}, lo := [], hi := [], empty := true, rows := [] }}")
            else:
                assert lf['kind'] == 'lp'
                lo = [Fr(x) for x in lf['lo']]; hi = [Fr(x) for x in lf['hi']]
                olo, ohi = res
                assert all(lo[k] <= olo[k] and hi[k] >= ohi[k] and lo[k] >= 0 for k in range(N))
                rows = ', '.join(f"({GB.label_lean(lab, v)}, {q(y)})" for lab, y in lf['cert'])
                leaf_lines.append(f"  {{ trace := {trl}, lo := [{', '.join(q(x) for x in lo)}], hi := [{', '.join(q(x) for x in hi)}], empty := false, rows := [{rows}] }}")
        nch = (len(leaf_lines) + chunk - 1) // chunk
        for j in range(nch):
            part = leaf_lines[j * chunk:(j + 1) * chunk]
            L = ["module", "", f"public import {ns}", ""] + hdr + [f"namespace {ns}", "",
                 "open CapsetPaper.PartII CapsetPaper.PartII.Box", "",
                 f"{NC}def leaves_{j} : List Leaf := [\n" + ',\n'.join(part) + "]", ""]
            if PERLEAF:
                for i in range(len(part)):
                    L += [f"theorem leaf_{j}_{i}_ok : ctx.leafOK (boxes.getD ({chunk} * {j} + {i}) []) "
                          f"(leaves_{j}.getD {i} ⟨[], [], [], true, []⟩) = true := by decide +kernel", ""]
                L += [f"theorem leaves_{j}_ok : ∀ i < {len(part)}, ctx.leafOK (boxes.getD ({chunk} * {j} + i) []) "
                      f"(leaves_{j}.getD i ⟨[], [], [], true, []⟩) = true := by",
                      "  intro i hi", "  match i, hi with"]
                L += [f"  | {i}, _ => exact leaf_{j}_{i}_ok" for i in range(len(part))]
                L += [f"  | _ + {len(part)}, h => exact absurd h (by omega)", ""]
            else:
                L += [f"theorem leaves_{j}_ok : ∀ i < {len(part)}, ctx.leafOK (boxes.getD ({chunk} * {j} + i) []) "
                      f"(leaves_{j}.getD i ⟨[], [], [], true, []⟩) = true := by decide +kernel", ""]
            L += [
                 f"end {ns}", "", "end", ""]
            open(os.path.join(outdir, f"{fname}_{j}.lean"), 'w').write('\n'.join(L))
        # assembly of the file
        A = ["module", ""] + [f"public import {ns}_{j}" for j in range(nch)] + [""] + hdr + [f"namespace {ns}", "",
             "open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census", f"open {ns0}", "",
             f"{NC}def leafAt (i : ℕ) : Leaf :=",
             f"  match i / {chunk} with"]
        for j in range(nch):
            A.append(f"  | {j} => leaves_{j}.getD (i % {chunk}) ⟨[], [], [], true, []⟩")
        A.append("  | _ => ⟨[], [], [], true, []⟩")
        A += ["", f"theorem leaves_ok : ∀ i < numLeaves, ctx.leafOK (boxes.getD i []) (leafAt i) = true := by",
              "  intro i hi",
              f"  have hm : i = {chunk} * (i / {chunk}) + i % {chunk} := (Nat.div_add_mod i {chunk}).symm",
              f"  have hj : i % {chunk} < {chunk} := Nat.mod_lt _ (by norm_num)",
              f"  have hnl : numLeaves = {len(leaves)} := rfl",
              f"  have hc : i / {chunk} < {nch} := by omega",
              "  unfold leafAt",
              f"  generalize hq : i / {chunk} = c at hc hm",
              f"  generalize hr : i % {chunk} = r at hj hm",
              "  subst hm",
              "  match c, hc with"]
        for j in range(nch):
            ln = min(chunk, len(leaves) - chunk * j)
            A.append(f"  | {j}, _ => exact leaves_{j}_ok r (by rw [hnl] at hi; omega)")
        A.append(f"  | _ + {nch}, h => exact absurd h (by omega)")
        a, b = v.e
        A += ["",
              f"theorem file_ok : ∀ d : Fin {n} → Fin {n} → ℝ, IsPseudometric d → IsPtolemaic d →",
              f"    ∀ a b : Fin {n}, (a : ℕ) = {a} → (b : ℕ) = {b} → d a b = 1 → (∀ u v, Gr.Adj u v → d u v ≤ 1) →",
              f"      edgeSum Gr d ≤ (Lc : ℝ) * Cq d := by",
              "  intro d hd hpt a b ha hb hab1 hcap",
              "  have hab : a ≠ b := by intro h; rw [h] at ha; omega",
              "  have hke : ctx.ke = pix ctx.n a b := by rw [ha, hb]; decide",
              "  exact @Ctx.file_bound ctx pairsOK hN hN4 Gr instDecGr hG numLeaves boxes root tree tree_ok leafAt",
              "    leaves_ok paths paths_ok root_ok d hd hpt a b hab hke hab1 hcap",
              "", f"end {ns}", "", "end", ""]
        open(os.path.join(outdir, f"{fname}_All.lean"), 'w').write('\n'.join(A))
        print(gname, fname, os.path.basename(fn), 'leaves', len(leaves), 'chunks', nch)
    # orbit data
    autos = automorphisms(n, adjset, gname)
    orbit = []
    for k in range(N):
        u, w = v0.P[k]
        if (u, w) not in adjset:
            orbit.append((0, [])); continue
        found = None
        for j, (a, b) in enumerate(reps):
            for s in autos:
                if {s[u], s[w]} == {a, b}:
                    found = (j, s); break
            if found: break
        assert found, (u, w)
        orbit.append(found)
    G = ["module", ""] + [f"public import {ns0}.{f}_All" for f in fnames] + [""] + hdr + [f"namespace {ns0}", "",
         "open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census", "",
         f"def reps : List (ℕ × ℕ) := [{', '.join(f'({a}, {b})' for a, b in reps)}]", "",
         f"def orbitList : List (ℕ × List ℕ) := [{', '.join(f'({j}, [' + ', '.join(map(str, s)) + '])' for j, s in orbit)}]", "",
         "def orbit (k : ℕ) : ℕ × List ℕ := orbitList.getD k (0, [])", "",
         f"theorem orbit_ok : orbitOK {n} adj reps orbit = true := by decide +kernel", "",
         f"theorem hfiles : ∀ j < reps.length, ∀ d : Fin {n} → Fin {n} → ℝ, IsPseudometric d → IsPtolemaic d →",
         f"    ∀ a b : Fin {n}, (a : ℕ) = (reps.getD j (0, 0)).1 → (b : ℕ) = (reps.getD j (0, 0)).2 →",
         f"      d a b = 1 → (∀ u v, Gr.Adj u v → d u v ≤ 1) → edgeSum Gr d ≤ (Lc : ℝ) * Cq d := by",
         "  intro j hj",
         "  match j, hj with"]
    for j, f in enumerate(fnames):
        G.append(f"  | {j}, _ => exact {ns0}.{f}.file_ok")
    G.append(f"  | _ + {len(fnames)}, h => exact absurd h (by simp [reps])")
    G += ["", f"/-- `∑_E d ≤ L C(d)` for every Ptolemaic pseudometric on `{gname}` (box certificates). -/",
          f"theorem ptolemaic_bound : ∀ d : Fin {n} → Fin {n} → ℝ, IsPseudometric d → IsPtolemaic d →",
          f"    edgeSum Gr d ≤ (Lc : ℝ) * Cq d :=",
          f"  graph_bound_of_files Gr adj hG Lc (by norm_num [Lc]) reps hfiles orbit orbit_ok",
          "", f"end {ns0}", "", "end", ""]
    open(os.path.join(outdir, "Graph.lean"), 'w').write('\n'.join(G))
    print('orbits ok; files', len(files))

if __name__ == '__main__':
    main()
