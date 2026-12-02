"""Stand-alone checker for one certificate file (format: checklib.py).

usage: python3 check_cert.py FILE.cert.xz [NPROC]
Rebuilds every box from the initial grid by the recorded bisections, verifies that the code stream is consumed exactly,
and re-verifies every leaf with cert.py (interval arithmetic).  Prints PASS only if every leaf verifies."""
import numpy as np, sys, os, json, lzma, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import checklib as CL


def decode(codes, a, b):
    roots = CL.initial_boxes(a, b, top=CL.cert.ia.PI_UP)      # angle intervals end at the double just above pi
    leaves = {}; p = 0; n = len(codes)
    for r in range(len(roots)):
        stack = [roots[r]]
        while stack:
            box = stack.pop()
            if p >= n: raise ValueError("code stream ended early")
            c = int(codes[p]); p += 1
            if c >= 100:
                k = c - 100
                if k > 4: raise ValueError("bad split code %d" % c)
                lo, hi = CL.bisect(box, k)
                stack.append(hi); stack.append(lo)
            elif 1 <= c <= 38:
                leaves.setdefault(c, []).append(box)
            else:
                raise ValueError("bad leaf code %d" % c)
    if p != n: raise ValueError("%d unused codes" % (n - p))
    return {c: np.array(v) for c, v in leaves.items()}


LIBRARY_FILES = ('cert.py', 'ia.py', 'dualn.py', 'checklib.py')
def library_hash():
    import hashlib
    h = hashlib.sha256()
    for f in LIBRARY_FILES:
        h.update(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), f), 'rb').read())
    return h.hexdigest()


_G = {}
def _check(job):
    c, B = job
    return c, int(len(B)), int(CL.verify(B, c, _G['chart'], _G['w']).sum())


if __name__ == '__main__':
    fn = sys.argv[1]; nproc = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    with lzma.open(fn, 'rb') as fh:
        hdr = json.loads(fh.readline().decode()); codes = np.frombuffer(fh.read(), np.uint8)
    import math, hashlib
    from fractions import Fraction
    def up(x):
        # the stated weight is the shortest decimal of the header value; verify the smallest double >= that decimal,
        # so that the verified weights dominate the stated ones (FW_w is monotone in w)
        d = Fraction(repr(float(x)))
        return float(x) if Fraction(float(x)) >= d else math.nextafter(float(x), math.inf)
    a, b, chart = up(hdr['a']), up(hdr['b']), hdr['chart']
    lib = library_hash()
    if lib != hdr.get('library_sha256'):
        print("%s: LIBRARY MISMATCH (library sha256 %s, header %s)  FAIL" % (os.path.basename(fn), lib, hdr.get('library_sha256')), flush=True)
        sys.exit(1)
    _G.update(chart=chart, w=(1.0, a, b))
    t0 = time.time()
    leaves = decode(codes, a, b)
    jobs = []
    for c, B in leaves.items():
        for chunk in np.array_split(B, max(1, len(B)//5000)):
            jobs.append((c, chunk))
    if nproc > 1:
        import multiprocessing as mp
        with mp.get_context('fork').Pool(nproc) as pool: res = pool.map(_check, jobs)
    else:
        res = list(map(_check, jobs))
    tot = sum(r[1] for r in res); good = sum(r[2] for r in res)
    bycode = {}
    for c, n_, g in res: bycode[c] = (bycode.get(c, (0, 0))[0] + n_, bycode.get(c, (0, 0))[1] + g)
    summary = "infeasible %d, D* %d, side %d" % (bycode.get(1, (0, 0))[0], bycode.get(2, (0, 0))[0], sum(v[0] for k, v in bycode.items() if k >= 3))
    print("%s: a=%g b=%g chart=%s nodes=%d leaves=%d (%s) verified=%d  %s  [%.0fs]" % (
        os.path.basename(fn), a, b, chart, len(codes), tot, summary, good, "PASS" if good == tot else "FAIL", time.time() - t0), flush=True)
    sys.exit(0 if good == tot else 1)
