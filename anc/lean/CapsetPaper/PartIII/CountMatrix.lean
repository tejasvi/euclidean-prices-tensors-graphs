module

public import CapsetPaper.PartIII.Defs

/-!
# Part III (Section 9.4): count matrices, canonical form, completions

The objects of the two-level search of Section 9.4 ("Four dimensions: the computations"), in the
form in which the ancillary programs check them:

* first level (Step 3): `q × q` *count matrices* `M` with prescribed row and column sums, all
  cyclic `n × n` window sums at most `4`, near-pair count `E(M) ≤ Emax`, and lexicographically
  minimal (row-major) in their orbit under the group of Step 3
  (programs `shannon/src/cntcanonE.c` for `q = 7` and `shannon/src/cntcanonq.c` for any `q`);
* second level (Step 4): *completions* of a count matrix, i.e. choices of `(x_3, x_4)` for the
  points in each cell, with the separation condition, the per-value bounds `[LB, CAP]` and the
  window bound `WCAP` on the profiles of coordinates 3 and 4, and the symmetry breaking of Step 4
  (programs `shannon/src/sub18f.c` for `q = 7` and `shannon/src/subq.c` for any `q`).

The computational hypothesis `Search4D` (in `CapsetPaper.CompHyp.Search4D`) is stated with these
definitions.  The normalization of Steps 1-4 (that every independent set of size `N` yields a
canonical count matrix with a normalized completion) is NOT part of these definitions; it is to
be proved in Lean.

Paper coordinates `1, 2, 3, 4` are Lean's `Fin 4` indices `0, 1, 2, 3`.  Throughout, `q = 2n+1`
and `n = half q = q / 2`.
-/

@[expose] public section

namespace CapsetPaper.Shannon

open Finset

/-! ## One-coordinate separation and nearness in `Z_q` -/

/-- `x, y ∈ Z_q` are *separated* if `x - y ≡ ±n` (`n = q / 2`).  In the programs:
`farv(x,y)`: `((x-y) mod q) ∈ {n, n+1}` (`subq.c` line 17; `sub18f.c` line 24 and 86 with
`{3,4}` for `q = 7`). -/
def SepR {q : ℕ} (x y : ZMod q) : Prop :=
  x - y = ((half q : ℕ) : ZMod q) ∨ x - y = -((half q : ℕ) : ZMod q)

/-- `x, y ∈ Z_q` are *near* if they are not separated.  In the programs: cyclic distance
`min((x-y) mod q, (y-x) mod q) ≤ n - 1` (`cntcanonq.c` line 12, `dist7 ≤ 2` in `cntcanonE.c`
line 7, `dq` in `subq.c` line 16, `d7` in `sub18f.c` line 18); for odd `q = 2n+1` this is
equivalent to `x - y ∉ {±n}`. -/
def NearR {q : ℕ} (x y : ZMod q) : Prop := ¬ SepR x y

instance {q : ℕ} (x y : ZMod q) : Decidable (SepR x y) := by unfold SepR; infer_instance
instance {q : ℕ} (x y : ZMod q) : Decidable (NearR x y) := by unfold NearR; infer_instance

/-! ## Cells and count matrices -/

/-- A cell `(j, k) ∈ Z_q × Z_q`: a value of the pair of coordinates `(x_1, x_2)`. -/
abbrev Cell (q : ℕ) := ZMod q × ZMod q

/-- A `q × q` matrix of natural numbers indexed by `Z_q × Z_q` (rows `j` = values of `x_1`,
columns `k` = values of `x_2`). -/
abbrev CountMat (q : ℕ) := ZMod q → ZMod q → ℕ

/-- The *count matrix* of `P ⊆ Z_q^4` (Step 3): `M_{jk} = |{x ∈ P : (x_1, x_2) = (j, k)}|`. -/
def countMatrix {q : ℕ} (P : Finset (Fin 4 → ZMod q)) : CountMat q :=
  fun j k => (P.filter (fun x => x 0 = j ∧ x 1 = k)).card

/-- Two cells are near in both coordinates (`(x_1, x_2)`-near; the same cell included). -/
def CellNear {q : ℕ} (c c' : Cell q) : Prop := NearR c.1 c'.1 ∧ NearR c.2 c'.2

instance {q : ℕ} (c c' : Cell q) : Decidable (CellNear c c') := by
  unfold CellNear; infer_instance

/-- Row-major index `q j + k` of the cell `(j, k)` (`j, k ∈ {0, …, q-1}`), the cell order of
the programs (`c = 7 j + k` in `cntcanonE.c` / `sub18f.c`, `c = q j + k` in `subq.c`). -/
def cellIdx {q : ℕ} (c : Cell q) : ℕ := q * c.1.val + c.2.val

/-- The sum of `M` over the cyclic `n × n` window with top-left corner `(s, t)`:
`∑_{x,y < n} M_{s+x, t+y}` (`okcell` in `cntcanonE.c` lines 25-31 and `cntcanonq.c` lines
23-29). -/
def matWindowSum {q : ℕ} (M : CountMat q) (s t : ZMod q) : ℕ :=
  ∑ x ∈ range (half q), ∑ y ∈ range (half q), M (s + (x : ZMod q)) (t + (y : ZMod q))

/-- The near-pair count `E(M)` (= `E_{12}` of Step 2 for a set with count matrix `M`): the
number of pairs of points whose cells are near in both coordinates, the same cell included:
`E = ∑_c [ C(M_c, 2) + ∑_{c' after c, c' near c} M_c M_{c'} ]`, with "after" in row-major order.
This is `nearE` in `cntcanonE.c` (lines 18-24); `cntcanonq.c` computes the same number
incrementally (lines 38-40). -/
def nearPairCount {q : ℕ} [NeZero q] (M : CountMat q) : ℕ :=
  ∑ c : Cell q, ((M c.1 c.2).choose 2 +
    ∑ c' ∈ univ.filter (fun c' : Cell q => cellIdx c < cellIdx c' ∧ CellNear c c'),
      M c.1 c.2 * M c'.1 c'.2)

/-! ## The group of Step 3 and lexicographic minimality -/

/-- The dihedral maps of `Z_q`, as enumerated in the programs (`stab` in `cntcanonE.c` lines
40-47 and `cntcanonq.c` lines 45-52): `f = false`: `j ↦ j + r`; `f = true`: `j ↦ r - j`. -/
def dihedral {q : ℕ} (f : Bool) (r : ZMod q) : Equiv.Perm (ZMod q) :=
  if f then Equiv.subLeft r else Equiv.addRight r

/-- `σ` fixes the profile `a` (`p[mm[j]] == p[j]` for all `j` in `stab`). -/
def FixesProfile {q : ℕ} (a : ZMod q → ℕ) (σ : Equiv.Perm (ZMod q)) : Prop := ∀ j, a (σ j) = a j

/-- The image of `M` under the group element `(t, σ, τ)` exactly as in `is_canon`
(`cntcanonE.c` line 12, `cntcanonq.c` line 17): with `σ` acting on rows and `τ` on columns,
`t = false`: `M'[σ j][τ k] = M[j][k]`;  `t = true` (transposition): `M'[τ k][σ j] = M[j][k]`. -/
def transformMat {q : ℕ} (t : Bool) (σ τ : Equiv.Perm (ZMod q)) (M : CountMat q) : CountMat q :=
  if t then fun x y => M (σ.symm y) (τ.symm x) else fun x y => M (σ.symm x) (τ.symm y)

/-- The entries of `M` in row-major order `M_{00}, M_{01}, …, M_{q-1,q-1}` (the order of the
comparison in `is_canon` and of the output lines of the programs). -/
def rowMajor {q : ℕ} (M : CountMat q) : List ℕ :=
  (List.range q).flatMap (fun j => (List.range q).map (fun k => M (j : ZMod q) (k : ZMod q)))

/-- `M` is lexicographically minimal (row-major) in its orbit under the group of Step 3, generated
by the dihedral maps of `Z_q` fixing `a` (on rows), those fixing `b` (on columns), and the
transposition when `a = b`.  Exactly as `is_canon` (`cntcanonE.c` lines 8-17, `cntcanonq.c`
lines 13-22): for every `t ∈ {0, 1}` (`t = 1` only if `a = b`), every `σ ∈ Stab(a)` and
`τ ∈ Stab(b)` among the dihedral maps, the transformed matrix is not lexicographically smaller
than `M`.  (`List ℕ`'s `<` is the lexicographic order; all lists have length `q²`.)
`cntcanonE.c` keeps at most two stabilizing maps per profile (`cnt < 2`, line 45); for `q = 7` this
is no restriction, since the rotations of `Z_7` act freely on non-constant profiles, so a
stabilizer has at most two elements.  `cntcanonq.c` keeps all of them. -/
def IsLexMinInOrbit {q : ℕ} (a b : ZMod q → ℕ) (M : CountMat q) : Prop :=
  ∀ (t f : Bool) (r : ZMod q) (f' : Bool) (r' : ZMod q),
    (t = true → a = b) → FixesProfile a (dihedral f r) → FixesProfile b (dihedral f' r') →
    ¬ (rowMajor (transformMat t (dihedral f r) (dihedral f' r') M) < rowMajor M)

/-- A *canonical count matrix* for the profile pair `(a, b)` and the bound `Emax` (Step 3), as
output by `cntcanonE a b Emax` (`q = 7`) and `cntcanonq q Emax a b` (any `q`):
* row sums `a` and column sums `b` (`enumm`: `rowrem`, `colrem`);
* every cyclic `n × n` window sum at most `4 = α_2` (`okcell`);
* `E(M) ≤ Emax` (`nearE` / incremental `E`);
* lexicographically minimal in its orbit (`is_canon`).
The programs also cap every entry at `4` (`hi = 4`); this is implied by the window condition. -/
structure IsCanonicalCountMatrix (q : ℕ) [NeZero q] (a b : ZMod q → ℕ) (Emax : ℕ)
    (M : CountMat q) : Prop where
  rowSums : ∀ j, ∑ k, M j k = a j
  colSums : ∀ k, ∑ j, M j k = b k
  windows : ∀ s t, matWindowSum M s t ≤ 4
  nearPairs : nearPairCount M ≤ Emax
  lexMin : IsLexMinInOrbit a b M

/-! ## Completions (Step 4) -/

/-- A value `(x_3, x_4) ∈ Z_q × Z_q`. -/
abbrev Val (q : ℕ) := ZMod q × ZMod q

/-- Two values are separated by coordinate 3 or 4 (`far_` in `sub18f.c` lines 84-86 and
`subq.c` line 84). -/
def SepVal {q : ℕ} (v w : Val q) : Prop := SepR v.1 w.1 ∨ SepR v.2 w.2

/-- Number of points with `x_3 = t` (`c3[t]` in the programs). -/
def count3 {q : ℕ} [NeZero q] (V : Cell q → Finset (Val q)) (t : ZMod q) : ℕ :=
  ∑ c : Cell q, ((V c).filter (fun v => v.1 = t)).card

/-- Number of points with `x_4 = t` (`c4[t]` in the programs). -/
def count4 {q : ℕ} [NeZero q] (V : Cell q → Finset (Val q)) (t : ZMod q) : ℕ :=
  ∑ c : Cell q, ((V c).filter (fun v => v.2 = t)).card

/-- A *completion* of the count matrix `M` with parameters `LB, CAP, WCAP` (Step 4), as searched
by `sub18f start stride [LB CAP WCAP]` (`q = 7`; defaults `2 4 8`) and
`subq q start stride LB CAP WCAP`.  A completion is given by the set `V c` of values
`(x_3, x_4)` of the points in each cell `c`; the programs list the points of a cell with strictly
increasing `p = q x_3 + x_4` (`mate_lo/mate_hi`), which is the same as choosing a set of `M_c`
distinct values.  Conditions:
* `card`: cell `c = (j, k)` has `M_{jk}` points;
* `sep`: two distinct points whose cells are near in both coordinates 1, 2 (the same cell
  included) are separated by coordinate 3 or 4 (`nb`, `far_`);
* `bounds3`, `bounds4`: every value `t` occurs between `LB` and `CAP` times as `x_3`, and as `x_4`
  (`c3`, `c4`, `CAP`, the `LB` lookahead, which on a full assignment demands `≥ LB`);
* `win3`, `win4`: every window `{w, …, w+n-1}` contains at most `WCAP` values of `x_3`, and of
  `x_4` (`inW`, `w3`, `w4`, `WCAP`). -/
structure IsCompletion (q : ℕ) [NeZero q] (M : CountMat q) (LB CAP WCAP : ℕ)
    (V : Cell q → Finset (Val q)) : Prop where
  card : ∀ c : Cell q, (V c).card = M c.1 c.2
  sep : ∀ c c' : Cell q, CellNear c c' → ∀ v ∈ V c, ∀ w ∈ V c', (c, v) ≠ (c', w) → SepVal v w
  bounds3 : ∀ t, LB ≤ count3 V t ∧ count3 V t ≤ CAP
  bounds4 : ∀ t, LB ≤ count4 V t ∧ count4 V t ≤ CAP
  win3 : ∀ w, ∑ t ∈ window q w, count3 V t ≤ WCAP
  win4 : ∀ w, ∑ t ∈ window q w, count4 V t ≤ WCAP

/-- `c0` is the first nonempty cell of `M` in row-major order (the cell of "vertex 0"). -/
def IsFirstNonemptyCell {q : ℕ} (M : CountMat q) (c0 : Cell q) : Prop :=
  0 < M c0.1 c0.2 ∧ ∀ c : Cell q, 0 < M c.1 c.2 → cellIdx c0 ≤ cellIdx c

/-- `c1` is the first cell in row-major order that holds exactly one point, differs from `c0`,
and is near `c0` in both coordinates (`sub18f.c` line 102, `subq.c` lines 100-101). -/
def IsFirstSingletonNear {q : ℕ} (M : CountMat q) (c0 c1 : Cell q) : Prop :=
  M c1.1 c1.2 = 1 ∧ c1 ≠ c0 ∧ CellNear c0 c1 ∧
  ∀ c : Cell q, M c.1 c.2 = 1 → c ≠ c0 → CellNear c0 c → cellIdx c1 ≤ cellIdx c

/-- The symmetry breaking of Step 4, exactly as imposed by the programs:
* `first`: "vertex 0" (the first point of the first nonempty cell, i.e. the one with the smallest
  `p` there) has value `(0, 0)`; since `p = 0` is the least possible value this says
  `(0, 0) ∈ V c0` (`S.dom[0] = 1`);
* `second`: the point of the first singleton cell near `c0` (if there is one) has value
  `(n, t)` with `0 ≤ t ≤ n` (`sub18f.c`: `{(3,0), …, (3,3)}`; `subq.c`: bits `n q + t`,
  `t = 0..n`). -/
structure IsStep4Normalized (q : ℕ) (M : CountMat q) (V : Cell q → Finset (Val q)) : Prop where
  first : ∀ c0, IsFirstNonemptyCell M c0 → ((0 : ZMod q), (0 : ZMod q)) ∈ V c0
  second : ∀ c0 c1, IsFirstNonemptyCell M c0 → IsFirstSingletonNear M c0 c1 →
    ∀ v ∈ V c1, v.1 = ((half q : ℕ) : ZMod q) ∧ v.2.val ≤ half q

/-- A completion satisfying the symmetry breaking of Step 4: exactly the objects whose existence
the completion search (`sub18f.c`, `subq.c`) decides for one count matrix. -/
def HasNormalizedCompletion (q : ℕ) [NeZero q] (M : CountMat q) (LB CAP WCAP : ℕ) : Prop :=
  ∃ V : Cell q → Finset (Val q), IsCompletion q M LB CAP WCAP V ∧ IsStep4Normalized q M V

/-- A profile given as the list `[a_0, …, a_{q-1}]` (the command-line order of the programs),
as a function on `Z_q`. -/
def profileOfList (q : ℕ) (l : List ℕ) : ZMod q → ℕ := fun j => l.getD j.val 0

end CapsetPaper.Shannon
