import json, itertools, os
L = json.load(open('out18m/c9_classes.json'))
done = set(tuple(map(int, l.split()[:2])) for l in open('out18m/c9/summary.txt') if l[0].isdigit())
if os.path.exists('out18m/c9run/gen2_done.txt'):
    done |= set(tuple(map(int, l.split()[:2])) for l in open('out18m/c9run/gen2_done.txt') if l[0].isdigit())
for i, j in itertools.combinations_with_replacement(range(len(L)), 2):
    if (i, j) in done: continue
    print(i, j, " ".join(map(str, L[i][0] + L[j][0])))
