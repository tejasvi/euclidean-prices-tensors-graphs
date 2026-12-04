module

public import CapsetPaper.PartII.Census

/-!
# Box certificates (§8.4): data format and Boolean checker

A *certificate file* certifies `∑_E d ≤ L C(d)` for the pseudometrics `d` of a class `𝒟` (here:
Ptolemaic pseudometrics) normalized so that a fixed edge `e*` has `d(e*) = 1` and every edge has
`d(e) ≤ 1` (the case "`e*` is a longest edge").  It consists of a *root box* over the frame
coordinates, a guillotine *tree* subdividing it, and one certificate per *leaf*:

* the *trace* of interval propagation (triangle inequalities) starting from the leaf box, the caps
  `d(e) ≤ 1` and the normalization `d(e*) = 1` — each step an inference `hi_a ≤ hi_b + hi_c`,
  `lo_b ≥ lo_a − hi_c` or `lo_c ≥ lo_a − hi_b` for a triangle `(a, b, c)` of pairs;
* the stored intervals `[lo_k, hi_k]` (all pairs), which must contain the propagated ones;
* for an `lp` leaf, rows of Definition 8.13 rebuilt from labels with multipliers `y ≥ 0`, and the
  weak-duality bound `y·b + ∑_v max_{x_v ∈ [lo_v, hi_v]} (c − Aᵀy)_v x_v ≤ 0`
  (objective `c·x = ∑_E d − L z − 1000 s`, a slack `s ∈ [0, 10⁴]` in every non-mass row, exactly as in
  `graphs/cbar/r53_verify.py`); for an `empty` leaf, an empty propagated interval.

Pairs `u < v` of `{0, …, n−1}` are indexed lexicographically (`Census.pidx`).  LP variables are
coded by natural numbers: `d_k ↦ 4k`, `q_k = d_k² ↦ 4k+1`, `p_kl = d_k d_l ↦ 4(4096k+l)+2`,
`z ↦ 3` (stands for `C(d)`), `s ↦ 7` (slack).  As in the verifier, a product with the normalized
pair `e*` is the other distance (`d(e*) = 1`).

Labels implemented: triangle `T`, McCormick `MC`, Ptolemy `P`, Ptolemy difference form `PD`
(Lemma 8.14) and mass rows `EPI` (the rows used by the certificates of Theorems 8.6(i) for the first
nine graphs of Table 5 and 8.12(i)).
-/

@[expose] public section

namespace CapsetPaper.PartII.Box

open Census

/-! ### Variables and pairs -/

def dc (k : ℕ) : ℕ := 4 * k
def qc (k : ℕ) : ℕ := 4 * k + 1
def pc (k l : ℕ) : ℕ := 4 * (k * 4096 + l) + 2
def zc : ℕ := 3
def sc : ℕ := 7

/-- The pair `(i, j)`, `i < j`, with index `k`. -/
def pairOf (n k : ℕ) : ℕ × ℕ := (pairsList n).getD k (0, 0)

/-- The index of the unordered pair `{x, y}`. -/
def pix (n x y : ℕ) : ℕ := pidx n (min x y) (max x y)

/-- Lookup in a list of rationals. -/
def get (l : List ℚ) (k : ℕ) : ℚ := l.getD k 0

/-- Nonnegative rationals in the data are stored as `(numerator, denominator)` (fast elaboration). -/
abbrev QQ := ℕ × ℕ

/-- The value of a stored rational. -/
def qv (p : QQ) : ℚ := (p.1 : ℚ) / p.2

/-- A stored box: `(coordinate, lo, hi)`. -/
def boxv (b : List (ℕ × QQ × QQ)) : List (ℕ × ℚ × ℚ) := b.map fun t => (t.1, qv t.2.1, qv t.2.2)

/-! ### Certificates -/

/-- A row label (Definition 8.13). -/
inductive Label where
  /-- triangle row `d_a ≤ d_b + d_c` -/
  | tri (a b c : ℕ)
  /-- McCormick row number `j` for the product of `d_{k1}`, `d_{k2}` -/
  | mc (k1 k2 j : ℕ)
  /-- Ptolemy row `p_{a1 b1} ≤ p_{a2 b2} + p_{a3 b3}` (pairs of pair indices) -/
  | pt (a1 b1 a2 b2 a3 b3 : ℕ)
  /-- the difference row of Lemma 8.14 for the points `a, b, c, e` -/
  | pd (a b c e : ℕ)
  /-- mass row with the probability vector `λ` -/
  | epi (lam : List QQ)

/-- A leaf certificate. -/
structure Leaf where
  /-- the propagation trace `(type, a, b, c)` -/
  trace : List (ℕ × ℕ × ℕ × ℕ)
  /-- the stored lower ends (all pairs) -/
  lo : List QQ
  /-- the stored upper ends (all pairs) -/
  hi : List QQ
  /-- `true` for an empty leaf -/
  empty : Bool
  /-- the rows with their multipliers -/
  rows : List (Label × QQ)

/-- A guillotine subdivision: a leaf index, or a cut `x_k ≤ c` / `x_k ≥ c`. -/
inductive BTree where
  | leaf (i : ℕ)
  | node (k : ℕ) (c : QQ) (l r : BTree)

/-- The data of a certificate file. -/
structure Ctx where
  /-- number of vertices -/
  n : ℕ
  /-- adjacency of the graph on `{0, …, n−1}` -/
  adj : ℕ → ℕ → Bool
  /-- the normalized pair `e*` (a pair index) -/
  ke : ℕ
  /-- the constant `L` -/
  L : ℚ

namespace Ctx

variable (C : Ctx)

def N : ℕ := C.n * (C.n - 1) / 2

/-- Is the pair with index `k` an edge? -/
def isEdge (k : ℕ) : Bool := C.adj (pairOf C.n k).1 (pairOf C.n k).2

/-- Product variable, with the substitution `d(e*) = 1`. -/
def prodvar (k1 k2 : ℕ) : ℕ :=
  if k1 = C.ke then dc k2 else if k2 = C.ke then dc k1 else pc (min k1 k2) (max k1 k2)

/-- `(a, b, c)` are the pairs `{i,j}`, `{i,k}`, `{j,k}` of three distinct vertices (`a` first). -/
def triOK (a b c : ℕ) : Bool :=
  let i := (pairOf C.n a).1
  let j := (pairOf C.n a).2
  let p := (pairOf C.n b).1
  let q := (pairOf C.n b).2
  let k := if p = i ∨ p = j then q else p
  decide (i < j) && decide (j < C.n) && decide (k < C.n) && decide (k ≠ i) && decide (k ≠ j) &&
    decide (a = pix C.n i j) &&
    ((decide (b = pix C.n i k) && decide (c = pix C.n j k)) ||
      (decide (b = pix C.n j k) && decide (c = pix C.n i k)))

/-! #### Propagation -/

/-- Initial intervals: the leaf box (a list `(coordinate, lo, hi)`), `d(e*) = 1`, caps `d(e) ≤ 1`. -/
def initLo (box : List (ℕ × ℚ × ℚ)) (k : ℕ) : ℚ :=
  if k = C.ke then 1 else ((box.find? fun t => t.1 = k).map fun t => max 0 t.2.1).getD 0

def initHi (box : List (ℕ × ℚ × ℚ)) (k : ℕ) : ℚ :=
  let h0 : ℚ := if k = C.ke ∨ C.isEdge k then 1 else 1000000
  ((box.find? fun t => t.1 = k).map fun t => min h0 t.2.2).getD h0

/-- One propagation step. -/
def step (lohi : List ℚ × List ℚ) (u : ℕ × ℕ × ℕ × ℕ) : List ℚ × List ℚ :=
  let lo := lohi.1
  let hi := lohi.2
  match u with
  | (0, a, b, c) => (lo, hi.set a (min (get hi a) (get hi b + get hi c)))
  | (1, a, b, c) => (lo.set b (max (get lo b) (get lo a - get hi c)), hi)
  | (_, a, b, c) => (lo.set c (max (get lo c) (get lo a - get hi b)), hi)

/-- Replay a trace (all its triples must be triangles). -/
def replay (box : List (ℕ × ℚ × ℚ)) (tr : List (ℕ × ℕ × ℕ × ℕ)) : List ℚ × List ℚ :=
  tr.foldl step ((List.range C.N).map (C.initLo box), (List.range C.N).map (C.initHi box))

def traceOK (tr : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  tr.all fun u => C.triOK u.2.1 u.2.2.1 u.2.2.2

/-! #### Rows -/

/-- The row of a label: terms, right-hand side, slack flag; `none` if the label is invalid. -/
def row (lo hi : List ℚ) : Label → Option (List (ℕ × ℚ) × ℚ × Bool)
  | .tri a b c =>
    if C.triOK a b c then some ([(dc a, 1), (dc b, -1), (dc c, -1)], 0, true) else none
  | .mc k1 k2 j =>
    if k1 = C.ke ∨ k2 = C.ke ∨ C.N ≤ k1 ∨ C.N ≤ k2 then none else
    let v := pc (min k1 k2) (max k1 k2)
    let l1 := get lo k1
    let h1 := get hi k1
    let l2 := get lo k2
    let h2 := get hi k2
    match j with
    | 0 => some ([(dc k1, l2), (dc k2, l1), (v, -1)], l1 * l2, true)
    | 1 => some ([(dc k1, h2), (dc k2, h1), (v, -1)], h1 * h2, true)
    | 2 => some ([(v, 1), (dc k1, -h2), (dc k2, -l1)], -(l1 * h2), true)
    | 3 => some ([(v, 1), (dc k1, -l2), (dc k2, -h1)], -(h1 * l2), true)
    | _ => none
  | .pt a1 b1 a2 b2 a3 b3 =>
    let a := (pairOf C.n a1).1
    let b := (pairOf C.n a1).2
    let c := (pairOf C.n b1).1
    let e := (pairOf C.n b1).2
    let ok := decide (a < C.n) && decide (b < C.n) && decide (c < C.n) && decide (e < C.n) &&
      decide (a ≠ b) && decide (a ≠ c) && decide (a ≠ e) && decide (b ≠ c) && decide (b ≠ e) &&
      decide (c ≠ e) && decide (a1 = pix C.n a b) && decide (b1 = pix C.n c e) &&
      (((decide (a2 = pix C.n a c) && decide (b2 = pix C.n b e)) ||
          (decide (a2 = pix C.n b e) && decide (b2 = pix C.n a c))) &&
        ((decide (a3 = pix C.n a e) && decide (b3 = pix C.n b c)) ||
          (decide (a3 = pix C.n b c) && decide (b3 = pix C.n a e))) ||
       ((decide (a2 = pix C.n a e) && decide (b2 = pix C.n b c)) ||
          (decide (a2 = pix C.n b c) && decide (b2 = pix C.n a e))) &&
        ((decide (a3 = pix C.n a c) && decide (b3 = pix C.n b e)) ||
          (decide (a3 = pix C.n b e) && decide (b3 = pix C.n a c))))
    if ok then
      some ([(C.prodvar a1 b1, 1), (C.prodvar a2 b2, -1), (C.prodvar a3 b3, -1)], 0, true)
    else none
  | .pd a b c e =>
    if a < C.n ∧ b < C.n ∧ c < C.n ∧ e < C.n ∧ a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e then
      let kac := pix C.n a c
      let kbe := pix C.n b e
      let kbc := pix C.n b c
      let kae := pix C.n a e
      let kab := pix C.n a b
      let kce := pix C.n c e
      let m := (get lo kac + get hi kac) / 2
      let r := (get hi kac - get lo kac) / 2
      let m2 := (get lo kbc + get hi kbc) / 2
      let r2 := (get hi kbc - get lo kbc) / 2
      some ([(dc kbe, m), (dc kbc, -m), (dc kae, -m2), (dc kac, m2),
        (dc kce, -(get hi kab + r + r2))], 0, true)
    else none
  | .epi lamq =>
    let lam := lamq.map qv
    if lam.length = C.n ∧ (lam.all fun x => decide (0 ≤ x)) = true ∧ lam.sum = 1 then
      some ((zc, -1) :: (List.range C.N).map (fun k =>
        (dc k, 4 * get lam (pairOf C.n k).1 * get lam (pairOf C.n k).2)), 0, false)
    else none

/-- Variable bounds `[lo_v, hi_v]` by code. -/
def vlo (lo _hi : List ℚ) (v : ℕ) : ℚ :=
  if v % 4 = 0 then get lo (v / 4)
  else if v % 4 = 1 then get lo (v / 4) * get lo (v / 4)
  else if v % 4 = 2 then get lo (v / 4 / 4096) * get lo (v / 4 % 4096)
  else 0

def vhi (_lo hi : List ℚ) (v : ℕ) : ℚ :=
  if v % 4 = 0 then get hi (v / 4)
  else if v % 4 = 1 then get hi (v / 4) * get hi (v / 4)
  else if v % 4 = 2 then get hi (v / 4 / 4096) * get hi (v / 4 % 4096)
  else if v = zc then 2 * hi.foldr max 0
  else if v = sc then 10000
  else 0

/-- Insert a term into a coefficient list sorted by code, adding coefficients of equal codes. -/
def ins (t : ℕ × ℚ) : List (ℕ × ℚ) → List (ℕ × ℚ)
  | [] => [t]
  | h :: l => if t.1 = h.1 then (h.1, h.2 + t.2) :: l
    else if t.1 < h.1 then t :: h :: l else h :: ins t l

def agg (ts : List (ℕ × ℚ)) : List (ℕ × ℚ) := ts.foldr ins []

/-- The objective `∑_E d − L z − 1000 s`. -/
def objective : List (ℕ × ℚ) :=
  (zc, -C.L) :: (sc, -1000) :: ((List.range C.N).filterMap fun k =>
    if C.isEdge k then some (dc k, 1) else none)

def maxTerm (r lo hi : ℚ) : ℚ := if 0 ≤ r then r * hi else r * lo

/-- The rows of a leaf with multipliers (`none` if a label is invalid). -/
def rowsOf (lo hi : List ℚ) : List (Label × QQ) → Option (List ((List (ℕ × ℚ) × ℚ × Bool) × ℚ))
  | [] => some []
  | (lab, y) :: l => match C.row lo hi lab, rowsOf lo hi l with
    | some r, some rs => some ((r, qv y) :: rs)
    | _, _ => none

/-- The full term of a row (with the slack). -/
def fullTerms (r : List (ℕ × ℚ) × ℚ × Bool) : List (ℕ × ℚ) :=
  if r.2.2 then (sc, -1) :: r.1 else r.1

/-- The weak-duality bound of a leaf. -/
def bound (lo hi : List ℚ) (rs : List ((List (ℕ × ℚ) × ℚ × Bool) × ℚ)) : ℚ :=
  (rs.map fun r => r.2 * r.1.2.1).sum +
    ((agg (C.objective ++ rs.flatMap fun r => (fullTerms r.1).map fun t => (t.1, -(r.2 * t.2)))).map
      fun t => maxTerm t.2 (vlo lo hi t.1) (vhi lo hi t.1)).sum

/-- The check of one leaf with (stored) box `boxq`. -/
def leafOK (boxq : List (ℕ × QQ × QQ)) (lf : Leaf) : Bool :=
  C.traceOK lf.trace &&
  let p := C.replay (boxv boxq) lf.trace
  if lf.empty then (List.range C.N).any fun k => decide (get p.2 k < get p.1 k)
  else
    let lo := lf.lo.map qv
    let hi := lf.hi.map qv
    lo.length = C.N && hi.length = C.N &&
    (List.range C.N).all (fun k => decide (0 ≤ get lo k) && decide (get lo k ≤ get p.1 k) &&
      decide (get p.2 k ≤ get hi k)) &&
    match C.rowsOf lo hi lf.rows with
    | none => false
    | some rs => (rs.all fun r => decide (0 ≤ r.2)) && decide (C.bound lo hi rs ≤ 0)

/-- Replace the interval of coordinate `k` in a box. -/
def setBox (box : List (ℕ × ℚ × ℚ)) (k : ℕ) (lo hi : ℚ) : List (ℕ × ℚ × ℚ) :=
  box.map fun t => if t.1 = k then (k, lo, hi) else t

def boxLo (box : List (ℕ × ℚ × ℚ)) (k : ℕ) : ℚ := ((box.find? fun t => t.1 = k).map fun t => t.2.1).getD 0
def boxHi (box : List (ℕ × ℚ × ℚ)) (k : ℕ) : ℚ := ((box.find? fun t => t.1 = k).map fun t => t.2.2).getD 0

/-- The tree check: the leaf boxes of the subdivision are the given (stored) ones, and the leaf
indices are below `nl`. -/
def treeOK (nl : ℕ) (boxes : ℕ → List (ℕ × QQ × QQ)) : List (ℕ × ℚ × ℚ) → BTree → Bool
  | B, .leaf i => decide (i < nl) && boxv (boxes i) == B
  | B, .node k c l r => treeOK nl boxes (setBox B k (boxLo B k) (qv c)) l &&
      treeOK nl boxes (setBox B k (qv c) (boxHi B k)) r

end Ctx

end CapsetPaper.PartII.Box

end
