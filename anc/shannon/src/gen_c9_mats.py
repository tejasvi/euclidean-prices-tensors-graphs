import json, subprocess, itertools, sys
L = json.load(open('out18m/c9_classes.json'))   # [[profile, F], ...] sorted by F desc
tot = 0
with open('out18m/c9/summary.txt', 'w') as summ:
    for i, j in itertools.combinations_with_replacement(range(len(L)), 2):
        a, b = L[i][0], L[j][0]
        fn = f'out18m/c9/m_{i:02d}_{j:02d}.txt'
        with open(fn, 'w') as fh:
            r = subprocess.run(['./c/cntcanonq', '9', '68'] + list(map(str, a + b)), stdout=fh, stderr=subprocess.PIPE, text=True)
        k = sum(1 for _ in open(fn)); tot += k
        summ.write(f"{i} {j} F={L[i][1]}+{L[j][1]} {r.stderr.strip()} lines={k}\n"); summ.flush()
    summ.write(f"TOTAL canonical matrices: {tot}\n")
print("TOTAL", tot)
