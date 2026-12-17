# Exact quadratic certificates for 24 previously unresolved census graphs

This supplement addresses exactly the `open.box_unfinished` class from Remark 8.35 (v5). It does not address the three graphs in `open.kappa_exceeds_L`.

For all 24 graphs the CAT(0) and Ptolemaic optima both equal the three-block lower bound. The geometric conclusions are unconditional. Applying Propositions 8.2 and 8.4 gives the same tensor-rank exponents under the named hypotheses of v5, not a new proof of those hypotheses. The three $L=9$ cases have a maximum cut of size 9, so the lower bound there does not need (H13).

| Exact value | G7 indices |
|---|---|
| 169/24 | 240, 275, 487, 729 |
| 169/20 | 358, 446, 751, 777 |
| 9 | 471, 521, 620 |
| 25/3 | 473 |
| 49/6 | 732, 734, 752 |
| 2209/240 | 756, 757, 771, 780, 781, 813 |
| 64/7 | 761 |
| 81/8 | 793, 804 |

## What the certificates check

For $L=N/M$ in lowest terms, put $z=C(d)$ and $S=M\sum_{ij\in E}d_{ij}-Nz$. If $S>0$ then $z>0$ by $d_{ij}\le z$. At every leaf the certificate expresses $-DzS$, with $D>0$, as a nonnegative integer combination of products of nonnegative linear forms and Ptolemy residuals. The linear forms come from the metric constraints, the definition of $C(d)$ applied to explicit rational probability vectors, and the relabelling and branch constraints. This contradicts $S>0$.

For the relabelling, choose a shortest pair in the orbit of the anchor under the current automorphism group, then restrict to the setwise stabilizer of that anchor. Each distance split covers both signs of its linear comparison, including equality.

The matching lower witness is a tree. For an optimizing three-block partition with crossing multiplicities $a,b,c$ and $Q=ab+ac+bc$, the strict case uses masses $p=(ab,ac,bc)/Q$ and inter-block distances $d_{ij}=(1-2p_k)/(4p_ip_j)$ for distinct $i,j,k$. All masses are less than $1/2$, which makes the three branch lengths positive. The quadratic mass objective on the mass simplex is concave on that tree, and $dp=\tfrac12\mathbf{1}$ makes $p$ its maximizer with $C(d)=1$. The edge sum is $Q^2/(4abc)$. The non-strict case uses the two-point cut witness. These witnesses are CAT(0).

## Reproduce

Run from this directory with Python 3.10 or newer; only the standard library is used.

    python audit.py
    python replay24.py

The first checker expands each identity coefficient by coefficient; the second uses exact evaluations at the 22 basis vectors and their 231 pairwise sums, which determine a homogeneous quadratic. Both recompute the three-block scores. Expected totals: **24 graphs, 44 leaves, 10,518 certificate terms (669 Ptolemy terms)**. See [verified output](replay24_output.txt). The graph numbering and data refer to the v5 census at upstream commit `9f03cecf86ec89d913babc70d65d04c19db5d66b`.

The standalone [Lean sources](lean/Exact24.lean) state the normalized geometric bounds, attainable witnesses, and exact three-block optima; they do not reprove the transfer to tensor exponents. From the `lean/` directory on Windows with Elan:

    lake update
    lake exe cache get
    .\verify_formal24.ps1

The Lean version and mathlib revision are pinned. The script builds the proof modules and checks the axiom report for each final theorem.
