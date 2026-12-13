"""Coverage check for the disc3 certificates (diameter normalization): every pair orbit of Aut(G) has a representative e*
with a certificate file for the case 'e* is a diameter pair, d(e*) = 1' (cap = diam, enorm = e*, rows T,P,PD only)."""
import os, sys, json, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)                      # the verifier r53_verify.py ships in the same folder
import r53_verify as RV
ok_all = True
for name in ['K3uK2', 'K3uP3', 'pawuK2']:
    n, W = RV.build_graph(name); Es = {k for k, v in W.items() if v}
    A = [p for p in itertools.permutations(range(n)) if all(tuple(sorted((p[u], p[v]))) in Es for u, v in Es)]
    orbits, seen = [], set()
    for pr in itertools.combinations(range(n), 2):
        if pr in seen: continue
        o = sorted({tuple(sorted((p[pr[0]], p[pr[1]]))) for p in A}); seen |= set(o); orbits.append(o)
    files = [f for f in os.listdir(HERE) if f.startswith(name + '_F') and f.endswith('_diam.jsonl')]
    cover = {}
    for f in files:
        cfg = json.loads(open(os.path.join(HERE, f)).readline())['config']
        assert cfg['graph'] == name and cfg['cap'] == 'diam' and set(cfg['use']) <= {'T', 'P', 'PD'}, (f, cfg)
        cover[tuple(sorted(cfg['enorm']))] = f
    for o in orbits:
        hit = [e for e in o if e in cover]
        print(f"{name}: orbit {o}: {'covered by ' + cover[hit[0]] if hit else 'NOT COVERED'}")
        ok_all &= bool(hit)
print('ALL PAIR ORBITS COVERED' if ok_all else 'COVERAGE INCOMPLETE')
sys.exit(0 if ok_all else 1)
