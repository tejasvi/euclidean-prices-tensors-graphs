"""Lean 2.7: box certificates of Theorem 8.34 (ii) for the graphs added in version 8 of the census.

For a census graph `G7.k` certified on itself (no false-twin quotient), emit under `CapsetPaper/PartII/V27/Box8/G<k>/`:
  Base.lean        graph data (adjacency, `Lc`, paths), one `Ctx` per normalized pair, kernel checks;
  F<i>_M<m>.lean   chunks of file i: subtrees of its guillotine tree with at most CH leaves, each with its box and
                   its leaf certificates packed one natural number per leaf (`V27.decodeLeaf`), and the theorem
                   `Covered ctx obj box` by one kernel `decide` of `V27.ctreeOK` (`V27.covered_of_ptreeOK`);
  F<i>_All.lean    the top of the tree of file i: `Covered` for its root from the chunks by `V27.covered_splitQ`
                   (each half checked equal to the cut, on the stored pairs, by kernel `decide`); a delegated leaf is covered by the root
                   of a local file (`V27.covered_of_delegOK`, the covering local file found by containment, as in
                   deleg_assemble.py); for a standard or main file, `file_ok`, the normalized bound
                   (`V27.covered_bound_edgeSum`);
  Graph.lean       edge orbits over the standard and main files (`Box.graph_bound_of_files`) and the bound with
                   `L(G7.k)` from a map attaining it (`Seven.L_ge_of_colOK`), as in package 2.6.
Imports between generated modules are private except Base, so a module that imports Graph does not load the chunks.
The certificate files are read as data. The configuration semantics (pairs, coordinates, normalization, L) come from
the census verifier class `r53_verify.V`, loaded by the 2.6 library `gen_box_lib`. The trace of each leaf is
recomputed (2.6 `trace_prop`), and rows with multiplier 0 are dropped (the verifier skips them).
"""
import itertools, json, os
from fractions import Fraction as Fr

import gen_box_lib as GB
import gen_box7 as G7

RV = GB.RV
CH = 16            # leaves per checked subtree (one kernel decide)
MOD_LEAVES = 96    # leaves per chunk module
NSROOT = 'CapsetPaper.PartII.V27.Box8'
OPENS = ("open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census CapsetPaper.PartII.Seven "
         "CapsetPaper.PartII.V27")


# ---------------------------------------------------------------------------------------------------- packing
def enc_nat(v):
    assert v >= 0
    out = []
    while True:
        d = v & 0xFFFF
        v >>= 16
        if v:
            out.append(d | 0x10000)
        else:
            out.append(d)
            return out


def pack(nums):
    fields = enc_nat(len(nums))
    for x in nums:
        fields += enc_nat(x)
    assert all(len(enc_nat(x)) <= 128 for x in nums)
    n = 0
    for f in reversed(fields):
        n = (n << 17) | f
    return n


def unpack(n):
    """Python mirror of `V27.unpack` (used to self-check every packed leaf)."""
    def read(n):
        acc, mul = 0, 1
        for _ in range(128):
            f = n % 131072
            acc += (f % 65536) * mul
            n //= 131072
            if f < 65536:
                return acc, n
            mul *= 65536
        return acc, n
    m, n = read(n)
    out = []
    for _ in range(m):
        x, n = read(n)
        out.append(x)
    return out


def qq(x):
    x = Fr(x)
    assert x >= 0, x
    return [x.numerator, x.denominator]


def label_nums(lab, v):
    t = lab[0]
    if t == 'T':
        return [0, lab[1], lab[2], lab[3]]
    if t == 'MC':
        return [1, lab[1], lab[2], lab[3]]
    if t == 'P':
        prs = [(tm[1], v.ke) if tm[0] == 'd' else (tm[1], tm[2]) for tm in lab[1:]]
        assert len(prs) == 3
        return [2] + [x for p in prs for x in p]
    if t == 'PD':
        return [3, lab[1], lab[2], lab[3], lab[4]]
    if t == 'EPI':
        lam = lab[1]
        return [4, len(lam)] + [x for s in lam for x in qq(s)]
    if t == 'TRI':
        return [5, int(lab[1]), int(lab[2]), int(lab[3])] + qq(lab[4]) + qq(lab[5]) + qq(lab[6])
    raise ValueError('label ' + str(t))


def leaf_nums(v, lf, B):
    """The number list of a leaf on the box B (dict coordinate -> (lo, hi)); see `V27.decodeLeaf`."""
    N = len(v.P)
    res, tr = GB.trace_prop(v, B)
    trn = [x for t in tr for x in t]
    if res is None:
        return [1, len(tr)] + trn + [0, 0, 0], 'empty'
    assert lf['kind'] == 'lp', lf['kind']
    lo = [Fr(x) for x in lf['lo']]
    hi = [Fr(x) for x in lf['hi']]
    olo, ohi = res
    assert len(lo) == N and len(hi) == N
    assert all(lo[k] <= olo[k] and hi[k] >= ohi[k] and lo[k] >= 0 for k in range(N))
    rows = [(lab, Fr(y)) for lab, y in lf['cert'] if Fr(y) != 0]
    nums = [0, len(tr)] + trn + [N] + [x for a in lo for x in qq(a)] + [N] + [x for a in hi for x in qq(a)]
    nums += [len(rows)]
    for lab, y in rows:
        nums += label_nums(lab, v) + qq(y)
    return nums, 'lp'


def count_rows(nums):
    """The row count field of a leaf number list (see leaf_nums)."""
    i = 2 + 4 * nums[1]
    nl = nums[i]; i += 1 + 2 * nl
    nh = nums[i]; i += 1 + 2 * nh
    return nums[i]


# ---------------------------------------------------------------------------------------------------- trees
def build_tree_fast(root, boxes, keys):
    """The guillotine tree of the leaf boxes `boxes` tiling `root`, assuming that the leaves are listed in a
    depth-first order of the subdivision: at each node, the cut is read off the first leaf's box and the leaves of the
    left part form a prefix (checked; candidates are tried in turn). Falls back to the 2.6 search `GB.build_tree` if
    this fails. Returns (tree, 'fast' or 'search'). Either way, the Lean check verifies every box."""
    import sys
    sys.setrecursionlimit(max(10000, sys.getrecursionlimit()))

    def rec(B, lo, hi):
        if hi - lo == 1:
            if all(boxes[lo][k] == B[k] for k in keys):
                return ('leaf', lo)
            return None
        b0 = boxes[lo]
        for k in keys:
            if b0[k][0] == B[k][0] and b0[k][1] < B[k][1]:
                c = b0[k][1]
                m = lo
                while m < hi and boxes[m][k][1] <= c:
                    m += 1
                if lo < m < hi and all(boxes[j][k][0] >= c for j in range(m, hi)):
                    B1 = dict(B); B1[k] = (B[k][0], c)
                    B2 = dict(B); B2[k] = (c, B[k][1])
                    a = rec(B1, lo, m)
                    if a is None:
                        continue
                    b = rec(B2, m, hi)
                    if b is None:
                        continue
                    return ('node', k, c, a, b)
        return None
    t = rec(dict(root), 0, len(boxes))
    if t is not None:
        return t, 'fast'
    return GB.build_tree(root, boxes, keys), 'search'


def count(t):
    return 1 if t[0] == 'leaf' else count(t[3]) + count(t[4])


def has_deleg(t, deleg):
    return t[1] in deleg if t[0] == 'leaf' else (has_deleg(t[3], deleg) or has_deleg(t[4], deleg))


def split_box(B, k, c):
    B1 = dict(B); B1[k] = (B[k][0], c)
    B2 = dict(B); B2[k] = (c, B[k][1])
    return B1, B2


def box_lean(B, keys):
    return "boxv " + GB.box_lean(B, keys)


def qq_lean(c):
    c = Fr(c)
    return f"({c.numerator}, {c.denominator})"


# ---------------------------------------------------------------------------------------------------- files
def read_file(fn):
    lines = G7.read_lines(fn)
    head = json.loads(lines[0])
    leaves = []
    for l in lines[1:]:
        r = json.loads(l)
        assert 'unfinished' not in r, fn
        if 'leaf' in r:
            leaves.append(r['leaf'])
    return head, leaves


def header(fn):
    import lzma
    with lzma.open(fn, 'rt') as f:
        return json.loads(f.readline())


def classify(head, v, gd):
    """standard (root = [0, graph distance] on all coordinates) or local (anything else), as deleg_assemble.py."""
    root = {int(k): (Fr(a), Fr(b)) for k, (a, b) in head['root'].items()}
    full = {k: (Fr(0), Fr(gd[v.P[k][0]][v.P[k][1]])) for k in v.coords}
    assert set(root) == set(v.coords)
    return root, ('standard' if all(root[k] == full[k] for k in v.coords) else 'local'), full


def covers(loc, main, B):
    """deleg_assemble.covers: the local file `loc` covers the delegated box B of the main file `main`."""
    if loc['ke'] != main['ke']:
        return False
    if not set(main['keys']) <= set(loc['keys']):
        return False
    R = loc['root']
    for k in loc['keys']:
        if k in main['keys']:
            if not (R[k][0] <= B[k][0] and B[k][1] <= R[k][1]):
                return False
        elif R[k] != loc['full'][k]:
            return False
    return True


# ---------------------------------------------------------------------------------------------------- graph
def gen_graph8(root, k, files, censusE, colouring, bench_file=None, classes=None, only_files=None, emit_graph=True):
    """classes = None: certificate graph G7.k itself; else the false-twin classes of G7.k, and the certificate
    graph is the weighted quotient G7.kq (weighted objective, lift as in package 2.6).
    only_files = None: all files; else only the files with these indices (a main file then imports the file modules of
    its local files, built earlier). emit_graph: write Graph.lean (it imports the file modules of all standard and main
    files)."""
    weighted = classes is not None
    gname = f"G{k}q" if weighted else f"G{k}"
    ns0 = f"{NSROOT}.{gname}"
    pdir = '/'.join(NSROOT.split('.')) + f"/{gname}"
    base_dir = os.path.join(root, pdir)
    rel = lambda name: f"{pdir}/{name}.lean"
    mod = lambda name: f"{ns0}.{name}"
    deps = []
    stats = dict(files=len(files), leaves=0, lp=0, empty=0, deleg=0, chunks=0, modules=0, digits=0)
    # ---- pass 1: headers
    heads = [header(fn) for fn in files]
    v0 = RV.V(heads[0]['config'])
    n = v0.n
    if weighted:
        W = {p: Fr(w) for p, w in v0.W.items() if w}
        adjset = set(W)
        rep_ = list(range(7))
        for c in classes:
            for x in c:
                rep_[x] = min(c)
        keep = sorted(set(rep_)); lab = {x: i for i, x in enumerate(keep)}
        rho = [lab[rep_[x]] for x in range(7)]
        assert len(keep) == n
        Wq = {}
        for u, w in censusE:
            a, b = sorted((rho[u], rho[w]))
            assert a != b
            Wq[(a, b)] = Wq.get((a, b), 0) + 1
        assert {p: Fr(w) for p, w in Wq.items()} == W, (k, Wq, W)
        fibres = [[x for x in range(7) if rho[x] == a] for a in range(n)]
        sections = [list(t) for t in itertools.product(*fibres)]
        S = len(sections)
        for i_ in range(7):
            for j_ in range(i_ + 1, 7):
                c_ = Fr(0)
                for sg in sections:
                    for (a, b), w in W.items():
                        if {sg[a], sg[b]} == {i_, j_}:
                            c_ += w
                assert c_ == (S if (i_, j_) in set(censusE) else 0), (k, i_, j_, c_)
    else:
        assert n == 7
        adjset = {v0.P[kk] for kk in v0.edges}
        assert adjset == set(censusE), (k, sorted(adjset), censusE)
    adjlist = sorted(adjset)
    GR = 'Q' if weighted else f'(g7 {k})'
    OP = OPENS + (' CapsetPaper.PartII.Seven.WBox' if weighted else '')
    sp = G7.shortest_paths(n, adjset)
    N = len(v0.P)
    paths = [sp[v0.P[kk]] for kk in range(N)]
    gd = RV.graph_dist(v0.n, v0.W)
    Lc = v0.L
    info = []
    for i, (fn, head) in enumerate(zip(files, heads)):
        cfg = head['config']
        v = RV.V(cfg)
        assert v.n == n and {v.P[kk] for kk in v.edges} == adjset and v.L == Lc and v.P == v0.P
        assert not weighted or {p: Fr(w) for p, w in v.W.items() if w} == W
        assert cfg['cap'] == 'edge' and not cfg.get('sym'), (fn, cfg)
        assert set(cfg['use']) <= {'T', 'P', 'PD', 'TRI'}, cfg['use']
        assert set(cfg['enorm']) <= set(cfg['frame'])
        rootb, kind, full = classify(head, v, gd)
        info.append(dict(i=i, fn=fn, cfg=cfg, v=v, ke=v.ke, e=tuple(v.e), keys=sorted(v.coords), root=rootb,
                         kind=kind, full=full))
    kes = sorted({f['ke'] for f in info})
    # ---- Base
    base = ["module", "", "public import CapsetPaper.PartII.V27.GBox", "public import CapsetPaper.PartII.Seven.BoxBasic",
            "", f"/-! Box certificates of Theorem 8.34 (ii) for `G7.{k}` (census version 8): graph data (generated by",
            "`gen/gen_box8.py`). -/", "", "@[expose] public section", "", f"namespace {ns0}", "", OP, "",
            "def adj : ℕ → ℕ → Bool := fun u v => decide ((min u v, max u v) ∈ ([" +
            ', '.join(f'({a}, {b})' for a, b in adjlist) + "] : List (ℕ × ℕ)))", ""]
    if weighted:
        base += [f"/-- The quotient graph `G7.{k}q` (support of the weights) on `Fin {n}`. -/",
                 f"abbrev Q : SimpleGraph (Fin {n}) := ofEdges {n} [" + ', '.join(f'({a}, {b})' for a, b in adjlist) + "]", "",
                 "def wl : List ((ℕ × ℕ) × ℚ) := [" + ', '.join(f"(({a}, {b}), {GB.qL(W[(a, b)])})" for a, b in adjlist) + "]",
                 "", "def wp : ℕ × ℕ → ℚ := wpOf wl", ""]
    base += [f"def Lc : ℚ := {GB.qL(Lc)}", "",
            f"theorem hG : ∀ u v : Fin {n}, {GR}.Adj u v ↔ adj u v = true := by decide +kernel", "",
            f"theorem pairsOK : PairsOK {n} := by decide +kernel", "",
            "def paths : List (List ℕ) := [" + ', '.join('[' + ', '.join(map(str, p)) + ']' for p in paths) + "]", ""]
    for ke in kes:
        base += [f"/-- The context of the files normalized at the pair with index {ke}. -/",
                 f"def ctx{ke} : Ctx where", f"  n := {n}", "  adj := adj", f"  ke := {ke}", "  L := Lc", "",
                 f"theorem hN{ke} : ctx{ke}.N = (pairsList ctx{ke}.n).length := by decide +kernel", "",
                 f"theorem hN4_{ke} : ctx{ke}.N < 4096 := by decide +kernel", "",
                 f"theorem paths_ok{ke} : pathsOK ctx{ke} paths = true := by decide +kernel", ""]
    base += [f"end {ns0}", "", "end"]
    G7.write(os.path.join(base_dir, 'Base.lean'), base)
    deps.append(rel('Base') + ' CapsetPaper/PartII/V27/GBox.lean CapsetPaper/PartII/Seven/BoxBasic.lean')
    locs = [f for f in info if f['kind'] == 'local']
    stats['local_files'] = len(locs)
    # ---- pass 2: files (local files first, so that main files can import them)
    order = locs + [f for f in info if f['kind'] != 'local']
    order = [f for f in order if only_files is None or f['i'] in only_files]
    file_mods = {}
    reps = [(f['e'][0], f['e'][1], f"F{f['i']}") for f in info if f['kind'] != 'local']
    used_locals = set()
    stats['uses'] = {}
    stats['file_leaves'] = {}
    for f in order:
        head, leaves = read_file(f['fn'])
        v = f['v']; keys = f['keys']; rootb = f['root']; i = f['i']; ke = f['ke']
        ctx = f"ctx{ke}"; obj = f"(wobjective {ctx} wp)" if weighted else f"{ctx}.objective"
        fname = f"F{i}"
        boxes = [{int(kk): (Fr(a), Fr(b)) for kk, (a, b) in lf['box'].items()} for lf in leaves]
        assert all(set(b) == set(keys) for b in boxes), f['fn']
        deleg = {j for j, lf in enumerate(leaves) if lf['kind'] == 'delegate'}
        assert not deleg or f['kind'] == 'standard', f['fn']
        if deleg:
            f['kind'] = 'main'
        assert all(lf['kind'] in ('lp', 'empty', 'delegate') for lf in leaves)
        stats['leaves'] += len(leaves); stats['deleg'] += len(deleg)
        tree, how = build_tree_fast(rootb, boxes, keys)
        stats.setdefault('tree', {})[i] = how
        assert count(tree) == len(leaves)
        # chunk roots and top nodes
        chunks = []          # (box, subtree)
        top = []             # top theorems, in dependency order: (name, box, kind, data)
        cnt = [0]

        def assign(t, B):
            if t[0] == 'leaf' and t[1] in deleg:
                cnt[0] += 1
                name = f"d{cnt[0]}"
                Bl = boxes[t[1]]
                assert all(Bl[kk] == B[kk] for kk in keys)
                hit = [l_ for l_ in locs if covers(l_, f, B)]
                assert hit, (f['fn'], 'delegated leaf not covered')
                loc = hit[0]
                used_locals.add(loc['i'])
                top.append((name, B, 'deleg', loc))
                return ('top', name, B)
            if count(t) <= CH and not has_deleg(t, deleg):
                chunks.append((B, t))
                return ('chunk', len(chunks) - 1, B)
            assert t[0] == 'node'
            _, kk, c, l, r = t
            B1, B2 = split_box(B, kk, c)
            a = assign(l, B1)
            b = assign(r, B2)
            cnt[0] += 1
            name = f"n{cnt[0]}"
            top.append((name, B, 'split', (kk, c, a, b)))
            return ('top', name, B)

        rootref = assign(tree, rootb)
        # chunk modules
        cm = []              # list of lists of chunk indices
        cur, curn = [], 0
        for ci, (B, t) in enumerate(chunks):
            c_n = count(t)
            if cur and curn + c_n > MOD_LEAVES:
                cm.append(cur); cur, curn = [], 0
            cur.append(ci); curn += c_n
        if cur:
            cm.append(cur)
        chunk_mod = {}
        bench_leaves = []    # (packed hex, number of rows) of the leaves of the first chunk module (timing modules)
        bench_m0 = None      # the lines of chunk module M0 (profiled copy, timing only)
        for m, cis in enumerate(cm):
            ns = mod(f"{fname}_M{m}")
            L = ["module", "", f"public import {mod('Base')}", "", "@[expose] public section", "", f"namespace {ns}", "",
                 OP, f"open {ns0}", ""]
            for ci in cis:
                B, t = chunks[ci]

                def tl(t):
                    if t[0] == 'leaf':
                        lf = leaves[t[1]]
                        nums, kind = leaf_nums(v, lf, boxes[t[1]])
                        stats[kind] += 1
                        p = pack(nums)
                        assert unpack(p) == nums
                        h = format(p, 'x')
                        stats['digits'] += len(h)
                        if m == 0:
                            bench_leaves.append((h, count_rows(nums), box_lean(boxes[t[1]], keys), kind))
                        return f"(.leaf 0x{h})"
                    _, kk, c, l, r = t
                    return f"(.node {kk} {qq_lean(c)} {tl(l)} {tl(r)})"
                L += [f"theorem cov_{ci} : Covered {ctx} {obj} ({box_lean(B, keys)}) :=",
                      f"  covered_of_ptreeOK {ctx} {obj} pairsOK hN{ke} hN4_{ke}", f"    {tl(t)}",
                      "    _ (by decide +kernel)", ""]
                chunk_mod[ci] = f"{fname}_M{m}"
            L += [f"end {ns}", "", "end"]
            if m == 0:
                bench_m0 = list(L)
            G7.write(os.path.join(base_dir, f"{fname}_M{m}.lean"), L)
            deps.append(rel(f"{fname}_M{m}") + ' ' + rel('Base'))
        stats['chunks'] += len(chunks); stats['modules'] += len(cm)
        if bench_file == i and bench_leaves:
            for tag, stmt in (('BD', lambda h, r, b: f"(decodeLeaf 0x{h}).rows.length = {r}"),
                              ('BR', lambda h, r, b: f"(growsOf (xrow {ctx}) ((decodeLeaf 0x{h}).lo.map qv) "
                                                     f"((decodeLeaf 0x{h}).hi.map qv) (decodeLeaf 0x{h}).rows).isSome = true"),
                              ('BT0', lambda h, r, b: f"{ctx}.traceOK (decodeLeaf 0x{h}).trace = true"),
                              ('BT', lambda h, r, b: f"(let lf := decodeLeaf 0x{h}\n    let p := {ctx}.replay ({b}) lf.trace\n"
                                                     "    let lo := lf.lo.map qv\n    let hi := lf.hi.map qv\n"
                                                     f"    {ctx}.traceOK lf.trace && (List.range {ctx}.N).all (fun k => decide (0 ≤ get lo k) &&\n"
                                                     "      decide (get lo k ≤ get p.1 k) && decide (get p.2 k ≤ get hi k))) = true"),
                              ('BF', lambda h, r, b: f"(let lf := decodeLeaf 0x{h}\n    let lo := lf.lo.map qv\n"
                                                     "    let hi := lf.hi.map qv\n"
                                                     f"    match growsOf (xrow {ctx}) lo hi lf.rows with\n    | none => false\n"
                                                     f"    | some rs => fcheck {obj} lo hi rs) = true")):
                ns = mod(f"{fname}_{tag}")
                L = ["module", "", f"public import {mod('Base')}", "", "set_option profiler true",
                     "set_option profiler.threshold 10", "", f"/-! Timing module ({tag}): the leaves of",
                     f"`{fname}_M0`. -/", "", "@[expose] public section", "", f"namespace {ns}", "", OP, f"open {ns0}", ""]
                for bi, (h, r, b, kd) in enumerate(bench_leaves):
                    if tag in ('BR', 'BT', 'BF') and kd != 'lp':
                        continue
                    L += [f"theorem b{bi} : {stmt(h, r, b)} := by decide +kernel", ""]
                L += [f"end {ns}", "", "end"]
                G7.write(os.path.join(base_dir, f"{fname}_{tag}.lean"), L)
                deps.append(rel(f"{fname}_{tag}") + ' ' + rel('Base'))
                stats.setdefault('bench', []).append(mod(f"{fname}_{tag}"))
            P = [l.replace(f"namespace {mod(fname + '_M0')}", f"namespace {mod(fname + '_BP')}").replace(
                f"end {mod(fname + '_M0')}", f"end {mod(fname + '_BP')}") for l in bench_m0]
            P = P[:3] + ["", "set_option profiler true", "set_option profiler.threshold 10"] + P[3:]
            G7.write(os.path.join(base_dir, f"{fname}_BP.lean"), P)
            deps.append(rel(f"{fname}_BP") + ' ' + rel('Base'))
            stats['bench'].append(mod(f"{fname}_BP"))
        # All module
        ns = mod(f"{fname}_All")
        imps = [f"import {mod(cmn)}" for cmn in sorted(set(chunk_mod.values()), key=lambda s: int(s.split('_M')[1]))]
        locimps = sorted({loc['i'] for (_, _, kd, loc) in top if kd == 'deleg'})
        imps += [f"import {mod(f'F{j}_All')}" for j in locimps]
        A = ["module", "", f"public import {mod('Base')}"] + imps + [
            "", f"/-! `{os.path.basename(f['fn'])}` ({len(leaves)} leaves, {f['kind']} file). -/", "",
            "@[expose] public section", "", f"namespace {ns}", "", OP, f"open {ns0}", ""]

        def ref(x):
            if x[0] == 'chunk':
                return f"{mod(chunk_mod[x[1]])}.cov_{x[1]}"
            return x[1]
        for name, B, kd, data in top:
            if kd == 'deleg':
                loc = data
                A += [f"theorem {name} : Covered {ctx} {obj} ({box_lean(B, keys)}) :=",
                      f"  covered_of_delegOK {ctx} {obj} pairsOK {GR} hG paths paths_ok{ke} _",
                      f"    ({box_lean(loc['root'], loc['keys'])}) (by decide +kernel)",
                      f"    {mod('F' + str(loc['i']) + '_All')}.cov_root", ""]
            else:
                kk, c, a, b = data
                A += [f"theorem {name} : Covered {ctx} {obj} ({box_lean(B, keys)}) :=",
                      f"  covered_splitQ {ctx} {obj} _ {kk} {qq_lean(c)} {GB.box_lean(a[2], keys)}",
                      f"    {GB.box_lean(b[2], keys)} (by decide +kernel) (by decide +kernel) {ref(a)} {ref(b)}", ""]
        A += [f"theorem cov_root : Covered {ctx} {obj} ({box_lean(rootb, keys)}) := {ref(rootref)}", ""]
        if f['kind'] != 'local':
            for kk in keys:
                assert rootb[kk][0] == 0 and Fr(len(paths[kk]) - 1) <= rootb[kk][1], (kk, rootb[kk], paths[kk])
            a, b = f['e']
            A += ["theorem root_ok : (" + box_lean(rootb, keys) + ").all (fun s => decide (s.2.1 ≤ 0) &&",
                  f"    decide (s.1 < {ctx}.N) && decide ((((paths.getD s.1 []).length - 1 : ℕ) : ℚ) ≤ s.2.2)) = true :=",
                  "  by decide +kernel", "",
                  f"theorem file_ok : ∀ d : Fin {n} → Fin {n} → ℝ, IsPseudometric d → IsPtolemaic d →",
                  f"    ∀ a b : Fin {n}, (a : ℕ) = {a} → (b : ℕ) = {b} → d a b = 1 → (∀ u v, {GR}.Adj u v → d u v ≤ 1) →",
                  (f"      wedge {n} adj wp d ≤ (Lc : ℝ) * Cq d := by" if weighted else
                   f"      edgeSum (g7 {k}) d ≤ (Lc : ℝ) * Cq d := by"),
                  "  intro d hd hpt a b ha hb hab1 hcap",
                  "  have hab : a ≠ b := by intro h; rw [h] at ha; omega",
                  f"  have hke : {ctx}.ke = pix {ctx}.n a b := by rw [ha, hb]; decide +kernel"]
            if weighted:
                A += [f"  exact covered_bound_wedge {ctx} wp pairsOK Q hG hN{ke} _ cov_root paths paths_ok{ke} root_ok",
                      "    hd hpt hab hke hab1 hcap", ""]
            else:
                A += [f"  exact @covered_bound_edgeSum {ctx} pairsOK (g7 {k}) (inferInstanceAs (DecidableRel (g7 {k}).Adj)) hG",
                      f"    hN{ke} _ cov_root paths paths_ok{ke} root_ok d hd hpt a b hab hke hab1 hcap", ""]
        A += [f"end {ns}", "", "end"]
        G7.write(os.path.join(base_dir, f"{fname}_All.lean"), A)
        deps.append(rel(f"{fname}_All") + ' ' + rel('Base') + ''.join(
            ' ' + rel(cmn) for cmn in sorted(set(chunk_mod.values()))) + ''.join(
            ' ' + rel(f'F{j}_All') for j in locimps))
        file_mods[i] = f"{fname}_All"
        stats['file_leaves'][i] = len(leaves)
        if f['kind'] == 'main':
            stats['uses'][i] = sorted({loc['i'] for (_, _, kd, loc) in top if kd == 'deleg'})
        del leaves, boxes
    if only_files is None:
        assert used_locals == {l_['i'] for l_ in locs}, ('unused local files', sorted(used_locals),
                                                         [l_['i'] for l_ in locs])
    if not emit_graph:
        return deps, None, stats
    # ---- Graph
    autos = G7.automorphisms(n, adjset)
    if weighted:
        autos = [s_ for s_ in autos if all(W[tuple(sorted((s_[a], s_[b])))] == W[(a, b)] for (a, b) in adjset)]
    orbit = []
    for kk in range(N):
        u, w = v0.P[kk]
        if (u, w) not in adjset:
            orbit.append((0, [])); continue
        found = None
        for j, (a, b, _) in enumerate(reps):
            for s in autos:
                if {s[u], s[w]} == {a, b}:
                    found = (j, s); break
            if found:
                break
        assert found, (k, u, w)
        orbit.append(found)
    val, col = colouring
    assert val == Lc, (k, val, Lc)
    E = censusE
    G = ["module", "", f"public import {mod('Base')}"] + [f"import {mod(fm + '_All')}" for _, _, fm in reps] + [
        "", "@[expose] public section", "", f"namespace {ns0}", "", OP, "",
        "def reps : List (ℕ × ℕ) := [" + ', '.join(f'({a}, {b})' for a, b, _ in reps) + "]", "",
        "def orbitList : List (ℕ × List ℕ) := [" +
        ', '.join(f'({j}, [' + ', '.join(map(str, s)) + '])' for j, s in orbit) + "]", "",
        "def orbit (k : ℕ) : ℕ × List ℕ := orbitList.getD k (0, [])", "",
        f"theorem orbit_ok : orbitOK {n} adj reps orbit = true := by decide +kernel", ""]
    if weighted:
        G += [f"theorem wt_ok : ∀ u v : Fin {n}, u < v → adj u v = true → wtOK {n} adj wp (orbit (pix {n} u v)).2 = true := by",
              "  decide +kernel", ""]
    G += [
        f"theorem hfiles : ∀ j < reps.length, ∀ d : Fin {n} → Fin {n} → ℝ, IsPseudometric d → IsPtolemaic d →",
        f"    ∀ a b : Fin {n}, (a : ℕ) = (reps.getD j (0, 0)).1 → (b : ℕ) = (reps.getD j (0, 0)).2 →",
        (f"      d a b = 1 → (∀ u v, Q.Adj u v → d u v ≤ 1) → wedge {n} adj wp d ≤ (Lc : ℝ) * Cq d := by" if weighted else
         f"      d a b = 1 → (∀ u v, (g7 {k}).Adj u v → d u v ≤ 1) → edgeSum (g7 {k}) d ≤ (Lc : ℝ) * Cq d := by"),
        "  intro j hj", "  match j, hj with"]
    for j, (_, _, fm) in enumerate(reps):
        G.append(f"  | {j}, _ => exact {mod(fm + '_All')}.file_ok")
    G.append(f"  | _ + {len(reps)}, h => exact absurd h (by simp [reps])")
    if weighted:
        secs = '[' + ', '.join('[' + ', '.join(map(str, sg)) + ']' for sg in sections) + ']'
        G += ["",
              f"theorem quotient_bound : ∀ d : Fin {n} → Fin {n} → ℝ, IsPseudometric d → IsPtolemaic d →",
              f"    wedge {n} adj wp d ≤ (Lc : ℝ) * Cq d :=",
              "  wgraph_bound_of_files Q adj hG wp Lc (by norm_num [Lc]) reps hfiles orbit orbit_ok wt_ok", "",
              f"/-- Sections of the quotient map `Fin 7 → Fin {n}` (one vertex of `G7.{k}` in each class). -/",
              f"def sections : List (List ℕ) := {secs}", "",
              f"theorem lift_ok : liftOK 7 {n} (by norm_num) (g7 {k}) adj wp sections = true := by decide +kernel", "",
              "theorem ptolemaic_bound : ∀ d : Fin 7 → Fin 7 → ℝ, IsPseudometric d → IsPtolemaic d →",
              f"    edgeSum (g7 {k}) d ≤ (Lc : ℝ) * Cq d := by",
              "  intro d hd hpt",
              f"  exact twin_lift (m := {n}) (by norm_num) (g7 {k}) adj wp sections (by decide) lift_ok Lc",
              "    (fun d => IsPseudometric d ∧ IsPtolemaic d) (fun d => IsPseudometric d ∧ IsPtolemaic d)",
              "    (fun d h => h.1) (fun d h f => ⟨h.1.comp f, h.2.comp f⟩)",
              "    (fun d h => quotient_bound d h.1 h.2) (by norm_num [Lc]) d ⟨hd, hpt⟩", ""]
    else:
        G += ["",
          "theorem ptolemaic_bound : ∀ d : Fin 7 → Fin 7 → ℝ, IsPseudometric d → IsPtolemaic d →",
          f"    edgeSum (g7 {k}) d ≤ (Lc : ℝ) * Cq d :=",
          f"  graph_bound_of_files (g7 {k}) adj hG Lc (by norm_num [Lc]) reps hfiles orbit orbit_ok", ""]
    G += [
          
          "/-- A map attaining `Lc` (so `Lc ≤ L(G7.k)`). -/",
          "def colCert : IdCert 7 := ⟨[" + ', '.join(f'({u}, {v})' for u, v in E) + f"], {GB.qL(Lc)}, [], [], [], [" +
          ', '.join(str(c) for c in col) + "]⟩", "",
          f"theorem colCert_ok : ColOK colCert = true ∧ colCert.edges = g7E {k} := by decide +kernel", "",
          f"/-- **Theorem 8.34 (ii)** for `G7.{k}`: every Ptolemaic pseudometric satisfies `∑_E d ≤ L(G) C(d)`. -/",
          "theorem bound {d : Fin 7 → Fin 7 → ℝ} (hd : IsPseudometric d) (hpt : IsPtolemaic d) :",
          f"    edgeSum (g7 {k}) d ≤ L (g7 {k}) * Cq d := by",
          "  have h1 := ptolemaic_bound d hd hpt",
          "  have h2 := L_ge_of_colOK colCert colCert_ok.1",
          "  rw [colCert_ok.2] at h2",
          "  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Cq_nonneg hd.nonneg))",
          "", f"end {ns0}", "", "end"]
    G7.write(os.path.join(base_dir, 'Graph.lean'), G)
    deps.append(rel('Graph') + ' ' + rel('Base') + ''.join(' ' + rel(fm + '_All') for _, _, fm in reps))
    return deps, rel('Graph'), stats
