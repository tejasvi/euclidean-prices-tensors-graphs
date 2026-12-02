"""Certificate generator (not needed for checking).

Reconstructs the branch-and-bound tree of a completed run from its saved per-level open-box files, re-verifies every
leaf with the final certificate library (exact/cert.py) and writes a certificate in the format of checklib.py.

usage: gen_cert.py a b CHART out_prefix NPROC seg1 [seg2 ...]
  seg = RUNDIR,SIGW[,RESUMEFILE]   SIGW = split weight of sigma used by that run (1.5 or 3.0)
The first segment starts from the initial grid unless a resume file is given; every later segment must start from a
resume file equal to the last saved open-box file of the previous segment.
"""
import numpy as np, sys, os, json, lzma, hashlib, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(1, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))   # the library in exact/
import checklib as CL
import fscreen

a, b, CHART, OUT, NPROC = float(sys.argv[1]), float(sys.argv[2]), sys.argv[3], sys.argv[4], int(sys.argv[5])
SEGS = [s.split(',') for s in sys.argv[6:]]
W = (1.0, a, b)
LOG = open(OUT + '.genlog', 'a')
def say(s):
    print(s, flush=True); LOG.write(s + '\n'); LOG.flush()


def split_rule(B, sigw):
    wd = np.stack([B[:, 1]-B[:, 0], B[:, 3]-B[:, 2], B[:, 5]-B[:, 4], (B[:, 7]-B[:, 6])*sigw,
                   (B[:, 9]-B[:, 8])*(2.0 if CHART == 'F' else 1.0)], 1)
    return np.argmax(wd, 1)


def split_all(B, sigw):
    d = split_rule(B, sigw)
    lo = B.copy(); hi = B.copy()
    for k in range(5):
        m = d == k
        mid = 0.5*(B[m, 2*k] + B[m, 2*k+1])
        lo[m, 2*k+1] = mid; hi[m, 2*k] = mid
    return np.concatenate([lo, hi]), d


def keys(B):
    return [r.tobytes() for r in np.ascontiguousarray(B)]


CANDS = [3 + 12*sidx + j for j in range(12) for sidx in range(3)]


def assign_codes(B):
    """returns uint8 codes (0 = not certified) for leaf boxes B, using the checker's verification functions."""
    n = len(B); code = np.zeros(n, np.uint8)
    if n == 0: return code
    ok = CL.verify(B, 1, CHART, W); code[ok] = 1
    rest = np.where(code == 0)[0]
    if len(rest):
        ok = CL.verify(B[rest], 2, CHART, W); code[rest[ok]] = 2
    rest = np.where(code == 0)[0]
    if len(rest):
        C = 0.5*(B[rest, 0::2] + B[rest, 1::2])
        V = np.stack([fscreen.side_values(C, CHART, (c - 3)//12, CL.S_LIST[(c - 3) % 12], W) for c in CANDS], 1)
        order = np.argsort(-V, axis=1)
        for rank in range(len(CANDS)):
            todo = np.where(code[rest] == 0)[0]
            if len(todo) == 0: break
            pick = order[todo, rank]
            for ci in np.unique(pick):
                sel = todo[pick == ci]
                if len(sel) == 0: continue
                ok = CL.verify(B[rest[sel]], CANDS[ci], CHART, W)
                code[rest[sel[ok]]] = CANDS[ci]
    return code


def subtree(box, sigw, depth):
    """mini branch-and-bound for a leaf that the final library does not certify directly; returns a code list."""
    c = assign_codes(box[None, :])[0]
    if c: return [int(c)]
    if depth == 0: raise RuntimeError("leaf not certified within mini-B&B depth: %s" % box)
    k = int(split_rule(box[None, :], sigw)[0]); lo, hi = CL.bisect(box, k)
    return [100 + k] + subtree(lo, sigw, depth - 1) + subtree(hi, sigw, depth - 1)


def _sub(job):
    box, sigw = job
    return subtree(box, sigw, 10)


def pool_subtrees(boxes, sigw):
    if len(boxes) < 4 or NPROC <= 1: return [subtree(bx, sigw, 10) for bx in boxes]
    import multiprocessing as mp
    with mp.get_context('fork').Pool(NPROC) as pool:
        return pool.map(_sub, [(bx, sigw) for bx in boxes], chunksize=1)


def pool_codes(B):
    if len(B) < 2000 or NPROC <= 1: return assign_codes(B)
    import multiprocessing as mp
    chunks = np.array_split(B, NPROC*4)
    with mp.get_context('fork').Pool(NPROC) as pool:
        return np.concatenate(pool.map(assign_codes, chunks))


# ---------------------------------------------------------------- reconstruct and verify level by level
levels = []          # per global level: dict(n, open_pos, dims, codes, extra)
P = None; t0 = time.time()
for si, seg in enumerate(SEGS):
    rundir, sigw = seg[0], float(seg[1]); resume = seg[2] if len(seg) > 2 else None
    if si == 0 and resume is None:
        P = CL.initial_boxes(a, b)
    else:
        R = np.load(resume)
        if si > 0:
            assert np.array_equal(R, prevU), "segment %d resume file differs from previous segment's last open set" % si
            levels[-1]['dims'] = split_rule(R, sigw)            # the split of the last open set uses THIS segment's rule
        else:
            raise SystemExit("first segment with a resume file is not supported")
        P, _ = split_all(R, sigw)
    lmax = -1
    while os.path.exists(os.path.join(rundir, 'open_level%02d.npy' % (lmax + 1))): lmax += 1
    final = (si == len(SEGS) - 1)
    nlev = lmax + 2 if final else lmax + 1          # a resolved segment processes one more level with no open box
    if final:
        assert 'ALL BOXES RESOLVED at level %d' % (lmax + 2) in open(os.path.join(rundir, 'log.txt')).read(), \
            "final segment %s does not end with resolution at level %d" % (rundir, lmax + 2)
    for L in range(nlev):
        f = os.path.join(rundir, 'open_level%02d.npy' % L)
        U = np.load(f) if L <= lmax else np.zeros((0, 10))
        kP = {k: i for i, k in enumerate(keys(P))}
        pos = np.array([kP.get(k, -1) for k in keys(U)], dtype=np.int64)
        assert (pos >= 0).all(), "open set at %s level %d is not contained in the reconstructed processed set" % (rundir, L)
        isleaf = np.ones(len(P), bool); isleaf[pos] = False
        codes = np.zeros(len(P), np.uint8)
        li = np.where(isleaf)[0]
        codes[li] = pool_codes(P[li])
        need = [int(i) for i in li[codes[li] == 0]]      # leaves needing a mini B&B under the final library
        extra = dict(zip(need, pool_subtrees([P[i] for i in need], sigw)))
        dims = split_rule(U, sigw) if len(U) else np.zeros(0, int)
        levels.append(dict(n=len(P), pos=pos, dims=dims, codes=codes, extra=extra))
        say("seg %d level %2d: processed %8d  leaves %8d  open %8d  (inf %d, D* %d, side %d, mini %d)  %.0fs" % (
            si, L, len(P), len(li), len(U), (codes == 1).sum(), (codes == 2).sum(), (codes >= 3).sum(), len(extra), time.time() - t0))
        prevU = U
        if L < nlev - 1:
            P, _ = split_all(U, sigw)

# ---------------------------------------------------------------- depth-first encoding
out = []
def emit(g, i):
    stack = [(g, i)]
    while stack:
        g, i = stack.pop()
        lv = levels[g]
        j = lv.get('_open_index', None)
        if j is None:
            lv['_open_index'] = {int(p): jj for jj, p in enumerate(lv['pos'])}
        jj = lv['_open_index'].get(i)
        if jj is not None:
            k = int(lv['dims'][jj]); out.append(100 + k)
            m = len(lv['pos'])
            stack.append((g + 1, m + jj)); stack.append((g + 1, jj))     # lower half first
        elif i in lv['extra']:
            out.extend(lv['extra'][i])
        else:
            c = int(lv['codes'][i]); assert c > 0; out.append(c)
for r in range(levels[0]['n']):
    emit(0, r)
data = np.array(out, np.uint8).tobytes()
hdr = dict(a=a, b=b, chart=CHART, n_nodes=len(out), library_sha256=hashlib.sha256(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'cert.py'), 'rb').read()).hexdigest(),
           segments=[s for s in sys.argv[6:]])
with lzma.open(OUT + '.cert.xz', 'wb') as fh:
    fh.write((json.dumps(hdr) + '\n').encode()); fh.write(data)
say("wrote %s.cert.xz: %d nodes, %d leaves; total %.0fs" % (OUT, len(out), sum(1 for c in out if c < 100), time.time() - t0))
