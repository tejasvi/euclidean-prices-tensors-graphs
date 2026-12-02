Certificates and checker for Theorems A and B (Section 6 of the paper)
======================================================================

Requirements: Python 3.9 or later with numpy. Nothing else is needed for checking.

Trusted base (854 lines of Python in total): the checker check_cert.py (82 lines) and the four library files
below. The checker verifies that the SHA-256 hash of the four library files equals the hash recorded in every
certificate.
  ia.py        (52 lines)   interval arithmetic with outward rounding
  dualn.py     (71 lines)   interval-valued forward-mode dual numbers
  cert.py      (597 lines)  the certificate library: feasibility test, D*/distance bound, side certificate
  checklib.py  (52 lines)   certificate format, initial grid, bisection, leaf verification

Checking:
  python3 check_cert.py certificates/FILE.cert.xz [NPROC]
      rebuilds every box from the initial grid by the recorded bisections, checks that the byte stream is consumed
      exactly, re-verifies every leaf, and prints PASS only if every leaf verifies; exit status 0 on PASS, 1 otherwise.
      The weights verified are the smallest doubles at least the decimals a, b of the header, and the angle
      intervals end at the double just above pi.
  bash check_all.sh [NPROC]
      runs the checker on all 46 certificates and the exact coverage check (coverage.py, standard library only).
  check_log.txt
      the output of the final run of the checker on all certificates, with the CPU time of each check in seconds.

Certificates: certificates/pA_B_C.cert.xz certifies the point (a, b) = (0.A, 0.B) in chart C (B or F).
Format: one JSON header line (a, b, chart, number of nodes, library hash), then one byte per tree node in
depth-first order over the 2304 boxes of the initial grid:
  100 + k          bisect coordinate k (0..4) at its midpoint; the lower half is visited first
  1                the box is discarded by the first-variation feasibility test
  2                the box is certified by the D*/distance bound
  3 + 12*sidx + j  the box is certified by the side certificate on side sidx (0: [p2,p3], 1: [p2,p1], 2: [p3,p1])
                   at link position s = S_LIST[j] (see checklib.py)
The stream is xz-compressed.

Tests: test_isect.py compares the enclosures of the building blocks with 40-digit values and finite differences,
and the D* bound with floating-point values at interior points (needs mpmath).

generator/: the program that reconstructed the certificate trees from the saved branch-and-bound runs and wrote the
certificates, with its floating-point pre-screen. It needs the saved runs, which are not included, and it is not
needed for checking or part of the proof.

Run statistics
--------------
Final check of all certificates with the library above (CPU seconds; one process per certificate with 8 workers).
point (a, b)       chart      nodes     leaves infeasible         D*       side       kB    CPU s  result
(0.64, 0.64)           B    1030616     516460      93174     247913     175373       88      309  PASS
(0.64, 0.64)           F     643726     323015      45579     249393      28043       35       30  PASS
(0.641, 0.6253)        B     720100     361202      62956     195563     102683       59      143  PASS
(0.641, 0.6253)        F     542508     272406      32281     223267      16858       28       16  PASS
(0.6545, 0.6248)       B     969882     486093      75138     241550     169405       80      278  PASS
(0.6545, 0.6248)       F     608424     305364      36254     246078      23032       31       25  PASS
(0.6555, 0.6101)       B     725076     363690      47069     196661     119960       58      166  PASS
(0.6555, 0.6101)       F     528318     265311      29166     220345      15800       27       17  PASS
(0.665, 0.61)          B    1311894     657099      64627     424523     167949       79      239  PASS
(0.665, 0.61)          F    1187024     594664      41946     532375      20343       38       24  PASS
(0.6695, 0.6096)       B     992328     497316      53893     247149     196274       83      273  PASS
(0.6695, 0.6096)       F     597522     299913      31815     245471      22627       31       22  PASS
(0.6705, 0.5936)       B     616142     309223      16852     175965     116406       53      159  PASS
(0.6705, 0.5936)       F     556368     279336      16994     234472      27870       27       24  PASS
(0.6857, 0.5931)       B     779218     390761      11318     212767     166676       75      252  PASS
(0.6857, 0.5931)       F     472350     237327      16325     206869      14133       24       14  PASS
(0.7, 0.575)           B    1118486     560395       6732     396889     156774       77      242  PASS
(0.7, 0.575)           F    1091150     546727      10500     512640      23587       34       31  PASS
(0.7038, 0.5743)       B     847074     424689       5776     233379     185534       80      315  PASS
(0.7038, 0.5743)       F     547074     274689       5973     242163      26553       27       30  PASS
(0.7048, 0.5525)       B     527880     265092       5083     169546      90463       47      177  PASS
(0.7048, 0.5525)       F     453968     228136       4648     211197      12291       22       15  PASS
(0.7237, 0.5519)       B    1089590     545947      21157     282073     242717       94      369  PASS
(0.7237, 0.5519)       F     646774     324539       5446     285885      33208       31       35  PASS
(0.7247, 0.5261)       B     678848     340576      20662     204108     115806       54      151  PASS
(0.7247, 0.5261)       F     532158     267231       3386     246644      17201       25       17  PASS
(0.7471, 0.5256)       B    1462674     732489      72212     348665     311612      113      514  PASS
(0.7471, 0.5256)       F     757698     380001      18632     322527      38842       36       45  PASS
(0.75, 0.515)          B    1758198     880251      82962     553650     243639      103      376  PASS
(0.75, 0.515)          F    1441706     722005      23323     666783      31899       49       41  PASS
(0.7747, 0.4917)       B    1510160     756232      60849     384441     310942      116      540  PASS
(0.7747, 0.4917)       F     833724     418014      12610     365759      39645       38       42  PASS
(0.8, 0.45)            B    2089790    1046047      21099     706468     318480      121      497  PASS
(0.8, 0.45)            F    2110478    1056391      74252     937334      44805       71       67  PASS
(0.8093, 0.4471)       B    2248746    1125525      76794     603881     444850      152      816  PASS
(0.8093, 0.4471)       F    1510706     756505      41024     650891      64590       57       70  PASS
(0.8356, 0.3897)       B    2159604    1080954     154019     635604     291331      120      435  PASS
(0.8356, 0.3897)       F    1880450     941377      75165     823516      42696       61       49  PASS
(0.85, 0.35)           B    2868210    1435257      35052    1210439     189766      121      264  PASS
(0.85, 0.35)           F    3559686    1780995      64289    1691337      25369       93       50  PASS
(0.9, 0.28)            B    4133762    2068033     192551    1431239     444243      174      704  PASS
(0.9, 0.28)            F    7614388    3808346     222293    3515978      70075      163      107  PASS
(0.9164, 0.2455)       B    3879362    1940833      67935    1629870     243028      137      360  PASS
(0.9164, 0.2455)       F     545854     274079      29058     226967      18054       29       19  PASS
(0.9652, 0.1357)       B    2944674    1473489      17139    1220250     236100      129      346  PASS
(0.9652, 0.1357)       F    1589186     795745      26979     729189      39577       55       44  PASS
Total: 46 certificates, 33409769 leaves, 3.2 MB, 2.43 CPU-hours.

Tests of the library
--------------------
The tests of the building blocks and of the D* bound at 1800 points (test_isect.py) were run on the final library. The other
tests were run during development on the versions of the library that introduced the component tested; the final library
keeps each component and only adds further valid enclosures (maxima of lower bounds, intersections of enclosures).
- Interval arithmetic: compared with 40-digit mpmath at 216,000 random intervals; no violation.
- Building blocks tri, e_mu, x_nu (intersection of the two enclosure forms): compared with 40-digit values at 12,000 points
  in 4000 random boxes, and the gradient enclosures of tri with finite differences (test_isect.py); no violation.
- D* bound: compared with 40-digit evaluations at 6000 point boxes and at 12,000 interior points of thin boxes near
  sigma = 0, and with floating-point values at 1800 interior points of random boxes in both charts; never above.
- Side certificate at point boxes: compared with a floating-point brute-force adversary on fine grids in both charts and
  on all sides (108 comparisons); the interval bound was always below, by 1e-5 to 1e-4.
- Feasibility test: checked at 3208 configurations; it never discarded a feasible one.
- Float audits of certified boxes: at seven points, between 969 and 2307 random configurations in certified boxes were
  re-evaluated in floating point with a fine adversary; minimum margins between +0.012 and +0.021.
- Corrupted certificates (relabelled leaves, a changed weight in the header) are rejected (exit status 1).
