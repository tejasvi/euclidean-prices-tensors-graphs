module

public import CapsetPaper.PartII.OddCycle.Defs

/-!
# Exact integer verifier for the localized odd-cycle window certificates (Theorem 8.31)

A window certificate (Section 8.7, proof of Theorem 8.31) states that the localized functional
`F(κ)` of a window of `nw` cycle vertices, a mixture of window probability vectors, is
nonnegative on a box of the coordinates `σ_i = r_i + s_i`, `δ_i = r_i − s_i`
(`r_i = d(x_i, A₀)`, `s_i = d(x_i, A₁)`), for every `κ ∈ [0, 1 / k1Den]`.  The certificate
writes `F(κ)` at both ends of the `κ`-interval as a nonnegative combination of valid slacks
(triangle, Ptolemy on quadruples containing the normalized edge `A₀A₁`, and the bounds `d ≤ 1`
on local edges), plus nonnegative multiples of window distances, plus a multilinear polynomial
in `(σ, δ)` that is nonnegative on the box.

This file contains:
* `IQ.nonnegOK_sound` — a branch-and-bound nonnegativity check for integer multilinear quadratic
  polynomials on `[0, 1]^k`;
* `Form` — sparse integer linear/bilinear forms in `(x, D)` with exact evaluation lemmas;
* `endpointOK_sound` — the exact integer check of one endpoint certificate implies
  `F(kNum / k1Den) ≥ 0` on the leaf box;
* `leafOK_sound` — affine interpolation in `κ` (both endpoints, or a single fixed `κ`).
-/

@[expose] public section

namespace CapsetPaper.PartII.OddCycle

open Finset CapsetPaper CapsetPaper.PartII

/-! ## 1. List primitives -/

/-- `l[p]` for an integer list, `0` out of range. -/
def getZ : List ℤ → ℕ → ℤ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, p + 1 => getZ l p

/-- `l[p]` for a natural-number list, `0` out of range. -/
def getN : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, p + 1 => getN l p

/-- The list `[f 0, …, f (n − 1)]`. -/
def tab {α : Type} : (ℕ → α) → ℕ → List α
  | _, 0 => []
  | f, n + 1 => f 0 :: tab (fun p => f (p + 1)) n

/-- `∑_{p < n} f p` over `ℤ`, by recursion. -/
def sumTo : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_cast (n : ℕ) (f : ℕ → ℤ) : ((sumTo n f : ℤ) : ℝ) = ∑ p ∈ range n, (f p : ℝ) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, Int.cast_add, ih, Finset.sum_range_succ]

/-- Concatenation `g 0 ++ … ++ g (n − 1)`. -/
def genFlat {α : Type} : ℕ → (ℕ → List α) → List α
  | 0, _ => []
  | n + 1, g => genFlat n g ++ g n

/-- Concatenation over a list. -/
def flatL {α β : Type} : List β → (β → List α) → List α
  | [], _ => []
  | b :: l, g => g b ++ flatL l g

/-- All entries are nonnegative. -/
def allNonneg : List ℤ → Bool
  | [] => true
  | x :: l => decide (0 ≤ x) && allNonneg l

theorem allNonneg_getZ : ∀ (l : List ℤ), allNonneg l = true → ∀ p, 0 ≤ getZ l p
  | [], _, p => by simp [getZ]
  | x :: l, h, p => by
    simp only [allNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
    cases p with
    | zero => exact h.1
    | succ p => exact allNonneg_getZ l h.2 p

theorem lsum_map_add {α : Type} (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem lsum_map_mul_left {α : Type} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem lsum_map_nonneg {α : Type} (l : List α) (f : α → ℝ) (hf : ∀ a ∈ l, 0 ≤ f a) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (hf a (List.mem_cons_self ..)) (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))

theorem lsum_map_congr {α : Type} (l : List α) (f g : α → ℝ) (h : ∀ a ∈ l, f a = g a) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

/-! ## 2. Integer multilinear quadratics on `[0, 1]^k` and branch-and-bound -/

/-- `∑ x_i t_i` for an integer list. -/
noncomputable def evalL : List ℤ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | x :: l, t => (x : ℝ) * t 0 + evalL l (fun p => t (p + 1))

/-- Upper-triangular quadratic part: row `p`, entry `j` multiplies `t p * t (p + 1 + j)`. -/
noncomputable def evalB : List (List ℤ) → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | row :: rest, t => t 0 * evalL row (fun j => t (j + 1)) + evalB rest (fun p => t (p + 1))

/-- `min 0 z`. -/
def negPartZ (z : ℤ) : ℤ := if z < 0 then z else 0

def negSum : List ℤ → ℤ
  | [] => 0
  | x :: l => negPartZ x + negSum l

def negSumB : List (List ℤ) → ℤ
  | [] => 0
  | row :: rest => negSum row + negSumB rest

/-- Entrywise sum (zero-padded). -/
def addL : List ℤ → List ℤ → List ℤ
  | [], m => m
  | x :: l, [] => x :: l
  | x :: l, y :: m => (x + y) :: addL l m

def hdZ : List ℤ → ℤ
  | [] => 0
  | x :: _ => x

def hdL : List (List ℤ) → List ℤ
  | [] => []
  | r :: _ => r

/-- An integer multilinear quadratic `c + ∑ a_p t_p + ∑_{p<q} b_{p,q} t_p t_q`. -/
structure IQ where
  c : ℤ
  a : List ℤ
  b : List (List ℤ)

noncomputable def IQ.eval (Q : IQ) (t : ℕ → ℝ) : ℝ := (Q.c : ℝ) + evalL Q.a t + evalB Q.b t

def IQ.lb (Q : IQ) : ℤ := Q.c + negSum Q.a + negSumB Q.b

/-- Restriction to `t 0 = 0`. -/
def IQ.fix0 (Q : IQ) : IQ := ⟨Q.c, Q.a.tail, Q.b.tail⟩

/-- Restriction to `t 0 = 1`. -/
def IQ.fix1 (Q : IQ) : IQ := ⟨Q.c + hdZ Q.a, addL Q.a.tail (hdL Q.b), Q.b.tail⟩

theorem negPartZ_le_mul (z : ℤ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (negPartZ z : ℝ) ≤ (z : ℝ) * u := by
  unfold negPartZ
  split_ifs with h
  · have hz : (z : ℝ) ≤ 0 := by exact_mod_cast le_of_lt h
    nlinarith
  · have hz : (0 : ℝ) ≤ z := by exact_mod_cast not_lt.mp h
    simpa using mul_nonneg hz hu0

theorem negPartZ_nonpos (z : ℤ) : negPartZ z ≤ 0 := by
  unfold negPartZ; split_ifs with h <;> omega

theorem negSum_nonpos : ∀ l : List ℤ, negSum l ≤ 0
  | [] => le_rfl
  | x :: l => by simp only [negSum]; have := negPartZ_nonpos x; have := negSum_nonpos l; omega

theorem negSum_le : ∀ (l : List ℤ) (t : ℕ → ℝ), (∀ p, 0 ≤ t p ∧ t p ≤ 1) →
    (negSum l : ℝ) ≤ evalL l t
  | [], _, _ => by simp [negSum, evalL]
  | x :: l, t, ht => by
    simp only [negSum, evalL, Int.cast_add]
    have h1 := negPartZ_le_mul x (ht 0).1 (ht 0).2
    have h2 := negSum_le l (fun p => t (p + 1)) (fun p => ht (p + 1))
    linarith

theorem negSumB_le : ∀ (b : List (List ℤ)) (t : ℕ → ℝ), (∀ p, 0 ≤ t p ∧ t p ≤ 1) →
    (negSumB b : ℝ) ≤ evalB b t
  | [], _, _ => by simp [negSumB, evalB]
  | row :: rest, t, ht => by
    simp only [negSumB, evalB, Int.cast_add]
    have h1 := negSum_le row (fun j => t (j + 1)) (fun p => ht (p + 1))
    have h2 : (negSum row : ℝ) ≤ 0 := by exact_mod_cast negSum_nonpos row
    have h3 := negSumB_le rest (fun p => t (p + 1)) (fun p => ht (p + 1))
    have h0 := ht 0
    nlinarith

theorem IQ.lb_le (Q : IQ) (t : ℕ → ℝ) (ht : ∀ p, 0 ≤ t p ∧ t p ≤ 1) : (Q.lb : ℝ) ≤ Q.eval t := by
  unfold IQ.lb IQ.eval
  push_cast
  linarith [negSum_le Q.a t ht, negSumB_le Q.b t ht]

theorem evalL_addL : ∀ (l m : List ℤ) (t : ℕ → ℝ), evalL (addL l m) t = evalL l t + evalL m t
  | [], m, t => by simp [addL, evalL]
  | x :: l, [], t => by simp [addL, evalL]
  | x :: l, y :: m, t => by
    simp only [addL, evalL, Int.cast_add]
    rw [evalL_addL l m]; ring

theorem evalL_split (l : List ℤ) (t : ℕ → ℝ) :
    evalL l t = (hdZ l : ℝ) * t 0 + evalL l.tail (fun p => t (p + 1)) := by
  cases l with
  | nil => simp [evalL, hdZ]
  | cons x l => simp [evalL, hdZ]

theorem evalB_split (b : List (List ℤ)) (t : ℕ → ℝ) :
    evalB b t = t 0 * evalL (hdL b) (fun j => t (j + 1)) + evalB b.tail (fun p => t (p + 1)) := by
  cases b with
  | nil => simp [evalB, hdL, evalL]
  | cons r b => simp [evalB, hdL]

theorem IQ.eval_split (Q : IQ) (t : ℕ → ℝ) :
    Q.eval t = (1 - t 0) * Q.fix0.eval (fun p => t (p + 1)) +
      t 0 * Q.fix1.eval (fun p => t (p + 1)) := by
  unfold IQ.eval IQ.fix0 IQ.fix1
  simp only
  rw [evalL_split Q.a t, evalB_split Q.b t, evalL_addL]
  push_cast
  ring

/-- Branch-and-bound nonnegativity check with fuel `k` (the number of variables). -/
def IQ.nonnegOK : ℕ → IQ → Bool
  | 0, Q => decide (0 ≤ Q.lb)
  | k + 1, Q => if 0 ≤ Q.lb then true else IQ.nonnegOK k Q.fix0 && IQ.nonnegOK k Q.fix1

theorem IQ.nonnegOK_sound : ∀ (k : ℕ) (Q : IQ), Q.nonnegOK k = true →
    ∀ t : ℕ → ℝ, (∀ p, 0 ≤ t p ∧ t p ≤ 1) → 0 ≤ Q.eval t
  | 0, Q, h, t, ht => by
    simp only [IQ.nonnegOK, decide_eq_true_eq] at h
    exact le_trans (by exact_mod_cast h) (Q.lb_le t ht)
  | k + 1, Q, h, t, ht => by
    unfold IQ.nonnegOK at h
    split_ifs at h with hlb
    · exact le_trans (by exact_mod_cast hlb) (Q.lb_le t ht)
    · rw [Bool.and_eq_true] at h
      have ht' : ∀ p, 0 ≤ t (p + 1) ∧ t (p + 1) ≤ 1 := fun p => ht (p + 1)
      have h0 := IQ.nonnegOK_sound k Q.fix0 h.1 _ ht'
      have h1 := IQ.nonnegOK_sound k Q.fix1 h.2 _ ht'
      rw [Q.eval_split t]
      have := ht 0
      exact add_nonneg (mul_nonneg (by linarith) h0) (mul_nonneg this.1 h1)

/-! ## 3. Dense tables, triangular rows, and their evaluation -/

theorem evalL_tab (f : ℕ → ℤ) (n : ℕ) (t : ℕ → ℝ) :
    evalL (tab f n) t = ∑ p ∈ range n, (f p : ℝ) * t p := by
  induction n generalizing f t with
  | zero => simp [tab, evalL]
  | succ n ih =>
    simp only [tab, evalL]
    rw [ih, Finset.sum_range_succ']
    ring

/-- Upper-triangular rows of `G`: row `p` lists `G p q` for `q = p + 1, …, n − 1`. -/
def rowsOf : (ℕ → ℕ → ℤ) → ℕ → List (List ℤ)
  | _, 0 => []
  | G, n + 1 => tab (fun j => G 0 (j + 1)) n :: rowsOf (fun p q => G (p + 1) (q + 1)) n

theorem dsum_split (F : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ range (n + 1), ∑ q ∈ range (n + 1), (if p < q then F p q else 0) =
      ∑ q ∈ range n, F 0 (q + 1) +
      ∑ p ∈ range n, ∑ q ∈ range n, (if p < q then F (p + 1) (q + 1) else 0) := by
  rw [Finset.sum_range_succ']
  have h0 : ∑ q ∈ range (n + 1), (if (0 : ℕ) < q then F 0 q else 0) = ∑ q ∈ range n, F 0 (q + 1) := by
    rw [Finset.sum_range_succ', ite_eq_right (lt_irrefl 0), add_zero]
    exact Finset.sum_congr rfl fun q _ => ite_eq_left (Nat.succ_pos q)
  have hs : ∀ p : ℕ, ∑ q ∈ range (n + 1), (if p + 1 < q then F (p + 1) q else 0) =
      ∑ q ∈ range n, (if p < q then F (p + 1) (q + 1) else 0) := fun p => by
    rw [Finset.sum_range_succ', ite_eq_right (Nat.not_lt_zero _), add_zero]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : p < q
    · rw [ite_eq_left h, ite_eq_left (Nat.succ_lt_succ h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Nat.lt_of_succ_lt_succ h'))]
  rw [h0, Finset.sum_congr rfl fun p _ => hs p]
  ring

theorem evalB_rowsOf (G : ℕ → ℕ → ℤ) (n : ℕ) (t : ℕ → ℝ) :
    evalB (rowsOf G n) t =
      ∑ p ∈ range n, ∑ q ∈ range n, if p < q then (G p q : ℝ) * (t p * t q) else 0 := by
  induction n generalizing G t with
  | zero => simp [rowsOf, evalB]
  | succ n ih =>
    have hs := dsum_split (fun p q => (G p q : ℝ) * (t p * t q)) n
    rw [hs]
    simp only [rowsOf, evalB]
    rw [ih, evalL_tab, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by ring

/-! ## 4. Coefficient aggregation and symmetrization -/

/-- Total coefficient of index `p` in a sparse linear list. -/
def coef1 (L : List (ℕ × ℤ)) (p : ℕ) : ℤ := (L.map fun e => if e.1 = p then e.2 else 0).sum

/-- Total coefficient of the ordered pair `(p, q)` in a sparse bilinear list. -/
def coef2 (L : List (ℕ × ℕ × ℤ)) (p q : ℕ) : ℤ :=
  (L.map fun e => if e.1 = p ∧ e.2.1 = q then e.2.2 else 0).sum

/-- Value of a sparse linear list. -/
noncomputable def linV (x : ℕ → ℝ) (L : List (ℕ × ℤ)) : ℝ := (L.map fun e => (e.2 : ℝ) * x e.1).sum

/-- Value of a sparse bilinear list against `y`. -/
noncomputable def bilV (y : ℕ → ℕ → ℝ) (L : List (ℕ × ℕ × ℤ)) : ℝ :=
  (L.map fun e => (e.2.2 : ℝ) * y e.1 e.2.1).sum

theorem sum1_single (x : ℕ → ℝ) (n a : ℕ) (c : ℤ) (ha : a < n) :
    ∑ p ∈ range n, ((if a = p then c else 0 : ℤ) : ℝ) * x p = (c : ℝ) * x a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro p _ hp; simp [Ne.symm hp]
  · intro h; exact absurd (Finset.mem_range.mpr ha) h

theorem sum2_single (y : ℕ → ℕ → ℝ) (n a b : ℕ) (c : ℤ) (ha : a < n) (hb : b < n) :
    ∑ p ∈ range n, ∑ q ∈ range n, ((if a = p ∧ b = q then c else 0 : ℤ) : ℝ) * y p q =
      (c : ℝ) * y a b := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro q _ hq; simp [Ne.symm hq]
    · intro h; exact absurd (Finset.mem_range.mpr hb) h
  · intro p _ hp; exact Finset.sum_eq_zero fun q _ => by simp [Ne.symm hp]
  · intro h; exact absurd (Finset.mem_range.mpr ha) h

theorem agg1 (x : ℕ → ℝ) (n : ℕ) : ∀ L : List (ℕ × ℤ), (∀ e ∈ L, e.1 < n) →
    linV x L = ∑ p ∈ range n, (coef1 L p : ℝ) * x p
  | [], _ => by simp [linV, coef1]
  | e :: L, h => by
    have ih := agg1 x n L (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    have he : e.1 < n := h e (List.mem_cons_self ..)
    have hc : ∀ p, coef1 (e :: L) p = (if e.1 = p then e.2 else 0) + coef1 L p := fun p => by
      simp only [coef1, List.map_cons, List.sum_cons]
    have hl : linV x (e :: L) = (e.2 : ℝ) * x e.1 + linV x L := by
      simp only [linV, List.map_cons, List.sum_cons]
    rw [hl, ih]
    have hterm : ∀ p ∈ range n, (coef1 (e :: L) p : ℝ) * x p =
        ((if e.1 = p then e.2 else 0 : ℤ) : ℝ) * x p + (coef1 L p : ℝ) * x p := fun p _ => by
      rw [hc p, Int.cast_add, add_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, sum1_single x n e.1 e.2 he]

theorem agg2 (y : ℕ → ℕ → ℝ) (n : ℕ) : ∀ L : List (ℕ × ℕ × ℤ), (∀ e ∈ L, e.1 < n ∧ e.2.1 < n) →
    bilV y L = ∑ p ∈ range n, ∑ q ∈ range n, (coef2 L p q : ℝ) * y p q
  | [], _ => by simp [bilV, coef2]
  | e :: L, h => by
    have ih := agg2 y n L (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    have he := h e (List.mem_cons_self ..)
    have hc : ∀ p q, coef2 (e :: L) p q = (if e.1 = p ∧ e.2.1 = q then e.2.2 else 0) + coef2 L p q :=
      fun p q => by simp only [coef2, List.map_cons, List.sum_cons]
    have hl : bilV y (e :: L) = (e.2.2 : ℝ) * y e.1 e.2.1 + bilV y L := by
      simp only [bilV, List.map_cons, List.sum_cons]
    rw [hl, ih]
    have hterm : ∀ p ∈ range n, ∑ q ∈ range n, (coef2 (e :: L) p q : ℝ) * y p q =
        ∑ q ∈ range n, ((if e.1 = p ∧ e.2.1 = q then e.2.2 else 0 : ℤ) : ℝ) * y p q +
        ∑ q ∈ range n, (coef2 L p q : ℝ) * y p q := fun p _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by rw [hc p q, Int.cast_add, add_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, sum2_single y n e.1 e.2.1 e.2.2 he.1 he.2]

theorem sym2 (y : ℕ → ℕ → ℝ) (C : ℕ → ℕ → ℤ) (n : ℕ)
    (hy : ∀ p < n, ∀ q < n, y p q = y q p) (hdiag : ∀ p < n, (C p p : ℝ) * y p p = 0) :
    ∑ p ∈ range n, ∑ q ∈ range n, (C p q : ℝ) * y p q =
      ∑ p ∈ range n, ∑ q ∈ range n, if p < q then ((C p q + C q p : ℤ) : ℝ) * y p q else 0 := by
  have hsplit : ∀ p ∈ range n, ∀ q ∈ range n, (C p q : ℝ) * y p q =
      (if p < q then (C p q : ℝ) * y p q else 0) + (if q < p then (C p q : ℝ) * y p q else 0) +
      (if p = q then (C p q : ℝ) * y p q else 0) := by
    intro p _ q _
    rcases lt_trichotomy p q with h | h | h
    · rw [ite_eq_left h, ite_eq_right (lt_asymm h), ite_eq_right (ne_of_lt h)]; ring
    · subst h; rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]; ring
    · rw [ite_eq_right (lt_asymm h), ite_eq_left h, ite_eq_right (ne_of_gt h)]; ring
  have hdiagsum : ∑ p ∈ range n, ∑ q ∈ range n, (if p = q then (C p q : ℝ) * y p q else 0) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.sum_eq_single p (fun q _ hq => ite_eq_right (Ne.symm hq)) (fun h => absurd hp h), ite_eq_left rfl]
    exact hdiag p (Finset.mem_range.mp hp)
  have hswap : ∑ p ∈ range n, ∑ q ∈ range n, (if q < p then (C p q : ℝ) * y p q else 0) =
      ∑ p ∈ range n, ∑ q ∈ range n, (if p < q then (C q p : ℝ) * y p q else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
    split_ifs
    · rw [hy q (Finset.mem_range.mp hq) p (Finset.mem_range.mp hp)]
    · rfl
  rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => hsplit p hp q hq]
  simp only [Finset.sum_add_distrib]
  rw [hdiagsum, add_zero, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · push_cast; ring
  · ring

/-! ## 5. Sparse forms -/

/-- A sparse integer form `c + ∑ a x_p + ∑ b x_p x_q + ∑ e D_{ab}`. -/
structure Form where
  c : ℤ
  lin : List (ℕ × ℤ)
  quad : List (ℕ × ℕ × ℤ)
  dl : List (ℕ × ℕ × ℤ)

noncomputable def Form.eval (F : Form) (x : ℕ → ℝ) (D : ℕ → ℕ → ℝ) : ℝ :=
  (F.c : ℝ) + linV x F.lin + bilV (fun p q => x p * x q) F.quad + bilV D F.dl

def Form.add (F G : Form) : Form := ⟨F.c + G.c, F.lin ++ G.lin, F.quad ++ G.quad, F.dl ++ G.dl⟩

def Form.smul (k : ℤ) (F : Form) : Form :=
  ⟨k * F.c, F.lin.map (fun e => (e.1, k * e.2)), F.quad.map (fun e => (e.1, e.2.1, k * e.2.2)),
    F.dl.map (fun e => (e.1, e.2.1, k * e.2.2))⟩

def Form.zero : Form := ⟨0, [], [], []⟩

def Form.sumL {α : Type} : List α → (α → Form) → Form
  | [], _ => Form.zero
  | a :: l, f => (f a).add (Form.sumL l f)

theorem linV_append (x : ℕ → ℝ) (L M : List (ℕ × ℤ)) : linV x (L ++ M) = linV x L + linV x M := by
  simp only [linV, List.map_append, List.sum_append]

theorem bilV_append (y : ℕ → ℕ → ℝ) (L M : List (ℕ × ℕ × ℤ)) :
    bilV y (L ++ M) = bilV y L + bilV y M := by
  simp only [bilV, List.map_append, List.sum_append]

theorem linV_smul (x : ℕ → ℝ) (k : ℤ) (L : List (ℕ × ℤ)) :
    linV x (L.map fun e => (e.1, k * e.2)) = (k : ℝ) * linV x L := by
  induction L with
  | nil => simp [linV]
  | cons e L ih =>
    simp only [linV, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; push_cast; ring

theorem bilV_smul (y : ℕ → ℕ → ℝ) (k : ℤ) (L : List (ℕ × ℕ × ℤ)) :
    bilV y (L.map fun e => (e.1, e.2.1, k * e.2.2)) = (k : ℝ) * bilV y L := by
  induction L with
  | nil => simp [bilV]
  | cons e L ih =>
    simp only [bilV, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; push_cast; ring

theorem Form.eval_add (F G : Form) (x : ℕ → ℝ) (D : ℕ → ℕ → ℝ) :
    (F.add G).eval x D = F.eval x D + G.eval x D := by
  simp only [Form.eval, Form.add, linV_append, bilV_append]; push_cast; ring

theorem Form.eval_smul (k : ℤ) (F : Form) (x : ℕ → ℝ) (D : ℕ → ℕ → ℝ) :
    (F.smul k).eval x D = (k : ℝ) * F.eval x D := by
  simp only [Form.eval, Form.smul, linV_smul, bilV_smul]; push_cast; ring

theorem Form.eval_zero (x : ℕ → ℝ) (D : ℕ → ℕ → ℝ) : Form.zero.eval x D = 0 := by
  simp [Form.eval, Form.zero, linV, bilV]

theorem Form.eval_sumL {α : Type} (l : List α) (f : α → Form) (x : ℕ → ℝ) (D : ℕ → ℕ → ℝ) :
    (Form.sumL l f).eval x D = (l.map fun a => (f a).eval x D).sum := by
  induction l with
  | nil => simp [Form.sumL, Form.eval_zero]
  | cons a l ih => simp only [Form.sumL, Form.eval_add, ih, List.map_cons, List.sum_cons]

theorem linV_genFlat (x : ℕ → ℝ) (n : ℕ) (g : ℕ → List (ℕ × ℤ)) :
    linV x (genFlat n g) = ∑ i ∈ range n, linV x (g i) := by
  induction n with
  | zero => simp [genFlat, linV]
  | succ n ih => rw [genFlat, linV_append, ih, Finset.sum_range_succ]

theorem bilV_genFlat (y : ℕ → ℕ → ℝ) (n : ℕ) (g : ℕ → List (ℕ × ℕ × ℤ)) :
    bilV y (genFlat n g) = ∑ i ∈ range n, bilV y (g i) := by
  induction n with
  | zero => simp [genFlat, bilV]
  | succ n ih => rw [genFlat, bilV_append, ih, Finset.sum_range_succ]

theorem linV_flatL {β : Type} (x : ℕ → ℝ) (l : List β) (g : β → List (ℕ × ℤ)) :
    linV x (flatL l g) = (l.map fun b => linV x (g b)).sum := by
  induction l with
  | nil => simp [flatL, linV]
  | cons b l ih => rw [flatL, linV_append, ih, List.map_cons, List.sum_cons]

/-! ## 6. Windows, slacks and local data -/

/-- A window: `nw` cycle vertices (indices `0 … nw − 1`), its local inner edges and coordinate
edges `(i, k)` (an edge from window vertex `i` to the anchor `A_k`), and `κ₁ = 1 / k1Den`. -/
structure WinSpec where
  nw : ℕ
  inner : List (ℕ × ℕ)
  coord : List (ℕ × ℕ)
  k1Den : ℕ

/-- One window probability vector: weight `thNum / dTh` in the mixture, window weights
`ℓ_i = ell2[i] / 2`, anchor split `M₀ = m0_2 / 2`. -/
structure WinMixTerm where
  thNum : ℕ
  ell2 : List ℕ
  m0_2 : ℕ

structure WinMix where
  dTh : ℕ
  terms : List WinMixTerm

/-- `2 M₁ = ∑ ℓ2_i − 2 − 2 M₀`. -/
def WinMixTerm.m1_2 (nw : ℕ) (t : WinMixTerm) : ℤ :=
  sumTo nw (fun i => (getN t.ell2 i : ℤ)) - 2 - (t.m0_2 : ℤ)

/-- Valid mixture: positive denominators, weights summing to one, and `0 ≤ M₀, M₁ ≤ k1Den`. -/
def WinMix.valid (spec : WinSpec) (mix : WinMix) : Bool :=
  decide (0 < spec.k1Den) && decide (0 < mix.dTh) &&
  decide ((mix.terms.map (·.thNum)).sum = mix.dTh) &&
  mix.terms.all fun t =>
    decide (t.m0_2 ≤ 2 * spec.k1Den) && decide (0 ≤ t.m1_2 spec.nw) &&
    decide (t.m1_2 spec.nw ≤ 2 * (spec.k1Den : ℤ))

/-- A half-integer box `2 x_p ∈ [lo2_p, lo2_p + len2_p]`. -/
structure WinBox where
  lo2 : List ℤ
  len2 : List ℤ

/-- Valid inequalities on a normalized window. -/
inductive WinSlack where
  | U0 (i j : ℕ)
  | U1 (i j : ℕ)
  | UP (i j : ℕ)
  | L0p (i j : ℕ)
  | L0m (i j : ℕ)
  | L1p (i j : ℕ)
  | L1m (i j : ℕ)
  | LPp (i j : ℕ)
  | LPm (i j : ℕ)
  | Tri (i j k : ℕ)
  | ME (i j : ℕ)
  | C0 (i : ℕ)
  | C1 (i : ℕ)

/-- An endpoint certificate: multipliers `rows[k].2 / dMul`. -/
structure EndCert where
  dMul : ℕ
  rows : List (WinSlack × ℕ)

/-- A leaf: box, mixture, and certificates at `κ = 0` and `κ = 1 / k1Den`
(only the latter when `fixedOnly`). -/
structure WinLeaf where
  box : WinBox
  mix : WinMix
  cert0 : EndCert
  cert1 : EndCert
  fixedOnly : Bool

/-- `2 ×` the slack of a valid inequality. -/
def WinSlack.eval2 (r s : ℕ → ℝ) (D : ℕ → ℕ → ℝ) : WinSlack → ℝ
  | .U0 i j => 2 * (r i + r j - D i j)
  | .U1 i j => 2 * (s i + s j - D i j)
  | .UP i j => 2 * (r i * s j + s i * r j - D i j)
  | .L0p i j => 2 * (D i j - (r i - r j))
  | .L0m i j => 2 * (D i j + (r i - r j))
  | .L1p i j => 2 * (D i j - (s i - s j))
  | .L1m i j => 2 * (D i j + (s i - s j))
  | .LPp i j => 2 * (D i j - (r i * s j - s i * r j))
  | .LPm i j => 2 * (D i j + (r i * s j - s i * r j))
  | .Tri i j k => 2 * (D i k + D j k - D i j)
  | .ME i j => 2 * (1 - D i j)
  | .C0 i => 2 * (1 - r i)
  | .C1 i => 2 * (1 - s i)

def WinSlack.valid (spec : WinSpec) : WinSlack → Bool
  | .U0 i j | .U1 i j | .UP i j | .L0p i j | .L0m i j | .L1p i j | .L1m i j
  | .LPp i j | .LPm i j => decide (i < spec.nw) && decide (j < spec.nw)
  | .Tri i j k => decide (i < spec.nw) && decide (j < spec.nw) && decide (k < spec.nw)
  | .ME i j => decide ((i, j) ∈ spec.inner)
  | .C0 i => decide ((i, 0) ∈ spec.coord)
  | .C1 i => decide ((i, 1) ∈ spec.coord)

/-- The local metric data of a window under the normalization `d(A₀, A₁) = 1`, all edges `≤ 1`,
and Ptolemy's inequality on the quadruples containing `A₀, A₁`. -/
structure LocalData (spec : WinSpec) (r s : ℕ → ℝ) (D : ℕ → ℕ → ℝ) : Prop where
  D_nonneg : ∀ i < spec.nw, ∀ j < spec.nw, 0 ≤ D i j
  D_symm : ∀ i < spec.nw, ∀ j < spec.nw, D i j = D j i
  D_self : ∀ i < spec.nw, D i i = 0
  tri_r : ∀ i < spec.nw, ∀ j < spec.nw, D i j ≤ r i + r j ∧ r i ≤ D i j + r j ∧ r j ≤ D i j + r i
  tri_s : ∀ i < spec.nw, ∀ j < spec.nw, D i j ≤ s i + s j ∧ s i ≤ D i j + s j ∧ s j ≤ D i j + s i
  ptol : ∀ i < spec.nw, ∀ j < spec.nw,
    D i j ≤ r i * s j + s i * r j ∧ r i * s j ≤ D i j + s i * r j ∧ s i * r j ≤ D i j + r i * s j
  tri_D : ∀ i < spec.nw, ∀ j < spec.nw, ∀ k < spec.nw, D i j ≤ D i k + D j k
  me_inner : ∀ e ∈ spec.inner, D e.1 e.2 ≤ 1
  me_coord0 : ∀ i, (i, 0) ∈ spec.coord → r i ≤ 1
  me_coord1 : ∀ i, (i, 1) ∈ spec.coord → s i ≤ 1

theorem WinSlack.eval2_nonneg {spec : WinSpec} {r s : ℕ → ℝ} {D : ℕ → ℕ → ℝ}
    (hL : LocalData spec r s D) {sl : WinSlack} (hv : sl.valid spec = true) :
    0 ≤ sl.eval2 r s D := by
  cases sl with
  | U0 i j =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    have := (hL.tri_r i hv.1 j hv.2).1; simp only [eval2]; linarith
  | U1 i j =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    have := (hL.tri_s i hv.1 j hv.2).1; simp only [eval2]; linarith
  | UP i j =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    have := (hL.ptol i hv.1 j hv.2).1; simp only [eval2]; linarith
  | L0p i j =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    have := (hL.tri_r i hv.1 j hv.2).2.1; simp only [eval2]; linarith
  | L0m i j =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    have := (hL.tri_r i hv.1 j hv.2).2.2; simp only [eval2]; linarith
  | L1p i j =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    have := (hL.tri_s i hv.1 j hv.2).2.1; simp only [eval2]; linarith
  | L1m i j =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    have := (hL.tri_s i hv.1 j hv.2).2.2; simp only [eval2]; linarith
  | LPp i j =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    have := (hL.ptol i hv.1 j hv.2).2.1; simp only [eval2]; linarith
  | LPm i j =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    have := (hL.ptol i hv.1 j hv.2).2.2; simp only [eval2]; linarith
  | Tri i j k =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    have := hL.tri_D i hv.1.1 j hv.1.2 k hv.2; simp only [eval2]; linarith
  | ME i j =>
    simp only [valid, decide_eq_true_eq] at hv
    have := hL.me_inner (i, j) hv; simp only [eval2]; linarith
  | C0 i =>
    simp only [valid, decide_eq_true_eq] at hv
    have := hL.me_coord0 i hv; simp only [eval2]; linarith
  | C1 i =>
    simp only [valid, decide_eq_true_eq] at hv
    have := hL.me_coord1 i hv; simp only [eval2]; linarith

/-- Window coordinates: `x (2 i) = σ_i = r_i + s_i`, `x (2 i + 1) = δ_i = r_i − s_i`. -/
noncomputable def sdCoord (r s : ℕ → ℝ) (p : ℕ) : ℝ :=
  if p % 2 = 0 then r (p / 2) + s (p / 2) else r (p / 2) - s (p / 2)

theorem sdCoord_even (r s : ℕ → ℝ) (i : ℕ) : sdCoord r s (2 * i) = r i + s i := by
  unfold sdCoord
  rw [ite_eq_left (by omega), show 2 * i / 2 = i by omega]

theorem sdCoord_odd (r s : ℕ → ℝ) (i : ℕ) : sdCoord r s (2 * i + 1) = r i - s i := by
  unfold sdCoord
  rw [ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega]

/-- The sparse form of `2 ×` a slack. -/
def WinSlack.form : WinSlack → Form
  | .U0 i j => ⟨0, [(2 * i, 1), (2 * i + 1, 1), (2 * j, 1), (2 * j + 1, 1)], [], [(i, j, -2)]⟩
  | .U1 i j => ⟨0, [(2 * i, 1), (2 * i + 1, -1), (2 * j, 1), (2 * j + 1, -1)], [], [(i, j, -2)]⟩
  | .UP i j => ⟨0, [], [(2 * i, 2 * j, 1), (2 * i + 1, 2 * j + 1, -1)], [(i, j, -2)]⟩
  | .L0p i j => ⟨0, [(2 * i, -1), (2 * i + 1, -1), (2 * j, 1), (2 * j + 1, 1)], [], [(i, j, 2)]⟩
  | .L0m i j => ⟨0, [(2 * i, 1), (2 * i + 1, 1), (2 * j, -1), (2 * j + 1, -1)], [], [(i, j, 2)]⟩
  | .L1p i j => ⟨0, [(2 * i, -1), (2 * i + 1, 1), (2 * j, 1), (2 * j + 1, -1)], [], [(i, j, 2)]⟩
  | .L1m i j => ⟨0, [(2 * i, 1), (2 * i + 1, -1), (2 * j, -1), (2 * j + 1, 1)], [], [(i, j, 2)]⟩
  | .LPp i j => ⟨0, [], [(2 * i + 1, 2 * j, -1), (2 * i, 2 * j + 1, 1)], [(i, j, 2)]⟩
  | .LPm i j => ⟨0, [], [(2 * i + 1, 2 * j, 1), (2 * i, 2 * j + 1, -1)], [(i, j, 2)]⟩
  | .Tri i j k => ⟨0, [], [], [(i, k, 2), (j, k, 2), (i, j, -2)]⟩
  | .ME i j => ⟨2, [], [], [(i, j, -2)]⟩
  | .C0 i => ⟨2, [(2 * i, -1), (2 * i + 1, -1)], [], []⟩
  | .C1 i => ⟨2, [(2 * i, -1), (2 * i + 1, 1)], [], []⟩

theorem WinSlack.form_eval (r s : ℕ → ℝ) (D : ℕ → ℕ → ℝ) (sl : WinSlack) :
    sl.form.eval (sdCoord r s) D = sl.eval2 r s D := by
  cases sl <;>
    simp only [WinSlack.form, WinSlack.eval2, Form.eval, linV, bilV, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, sdCoord_even, sdCoord_odd] <;>
    push_cast <;> ring

/-! ## 7. The localized functional and its integer form -/

/-- The `κ`-free part of the localized functional of one window vector. -/
noncomputable def termA0 (spec : WinSpec) (t : WinMixTerm) (r s : ℕ → ℝ) (D : ℕ → ℕ → ℝ) : ℝ :=
  ((spec.inner.length : ℝ) + (spec.coord.length : ℝ) - 2 - (t.m0_2 : ℝ) / 2 -
      (t.m1_2 spec.nw : ℝ) / 2) +
    ∑ i ∈ range spec.nw, ((getN t.ell2 i : ℝ) / 2) * (r i + s i) -
    (spec.inner.map fun e => D e.1 e.2).sum -
    (spec.coord.map fun c => if c.2 = 0 then r c.1 else s c.1).sum

/-- The coefficient of `κ` in the localized functional of one window vector. -/
noncomputable def termA1 (spec : WinSpec) (t : WinMixTerm) (r s : ℕ → ℝ) (D : ℕ → ℕ → ℝ) : ℝ :=
  ((t.m0_2 : ℝ) / 2) * ((t.m1_2 spec.nw : ℝ) / 2) -
    ∑ i ∈ range spec.nw, ((getN t.ell2 i : ℝ) / 2) *
      (((t.m0_2 : ℝ) / 2) * r i + ((t.m1_2 spec.nw : ℝ) / 2) * s i) +
    ∑ i ∈ range spec.nw, ∑ j ∈ range spec.nw,
      if i < j then ((getN t.ell2 i : ℝ) / 2) * ((getN t.ell2 j : ℝ) / 2) * D i j else 0

/-- The localized functional `F(κ)` (Lemma 2.1) of one window vector:
`c₀ + ∑_x [(1 − κM₀)ℓ_x r_x + (1 − κM₁)ℓ_x s_x] + ∑_{x<y} κ ℓ_x ℓ_y d_xy − ∑_local d`. -/
noncomputable def evalTermF (spec : WinSpec) (t : WinMixTerm) (κ : ℝ) (r s : ℕ → ℝ)
    (D : ℕ → ℕ → ℝ) : ℝ :=
  termA0 spec t r s D + κ * termA1 spec t r s D

/-- The localized functional of a mixture. -/
noncomputable def evalMixF (spec : WinSpec) (mix : WinMix) (κ : ℝ) (r s : ℕ → ℝ)
    (D : ℕ → ℕ → ℝ) : ℝ :=
  (mix.terms.map fun t => ((t.thNum : ℝ) / (mix.dTh : ℝ)) * evalTermF spec t κ r s D).sum

/-- `8 k1Den × F(kNum / k1Den)` of one window vector as a sparse integer form. -/
def termForm (spec : WinSpec) (t : WinMixTerm) (kNum : ℕ) : Form :=
  let K : ℤ := spec.k1Den
  let k : ℤ := kNum
  let m0 : ℤ := t.m0_2
  let m1 : ℤ := t.m1_2 spec.nw
  ⟨8 * K * ((spec.inner.length : ℤ) + (spec.coord.length : ℤ) - 2) - 4 * K * (m0 + m1) +
      2 * k * m0 * m1,
    genFlat spec.nw (fun i =>
      [(2 * i, (getN t.ell2 i : ℤ) * ((2 * K - k * m0) + (2 * K - k * m1))),
       (2 * i + 1, (getN t.ell2 i : ℤ) * ((2 * K - k * m0) - (2 * K - k * m1)))]) ++
    flatL spec.coord (fun c =>
      if c.2 = 0 then [(2 * c.1, -4 * K), (2 * c.1 + 1, -4 * K)]
      else [(2 * c.1, -4 * K), (2 * c.1 + 1, 4 * K)]),
    [],
    genFlat spec.nw (fun i => genFlat spec.nw (fun j =>
      if i < j then [(i, j, 2 * k * (getN t.ell2 i : ℤ) * (getN t.ell2 j : ℤ))] else [])) ++
    spec.inner.map (fun e => (e.1, e.2, -8 * K))⟩

theorem termForm_eval (spec : WinSpec) (t : WinMixTerm) (kNum : ℕ) (hK : 0 < spec.k1Den)
    (r s : ℕ → ℝ) (D : ℕ → ℕ → ℝ) :
    (termForm spec t kNum).eval (sdCoord r s) D =
      8 * (spec.k1Den : ℝ) * evalTermF spec t ((kNum : ℝ) / (spec.k1Den : ℝ)) r s D := by
  have hK' : (spec.k1Den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hK)
  set K : ℝ := (spec.k1Den : ℝ)
  set k : ℝ := (kNum : ℝ)
  set m0 : ℝ := (t.m0_2 : ℝ)
  set m1 : ℝ := (t.m1_2 spec.nw : ℝ)
  have hlin : linV (sdCoord r s) (genFlat spec.nw (fun i =>
      [(2 * i, (getN t.ell2 i : ℤ) * ((2 * (spec.k1Den : ℤ) - (kNum : ℤ) * (t.m0_2 : ℤ)) +
          (2 * (spec.k1Den : ℤ) - (kNum : ℤ) * t.m1_2 spec.nw))),
       (2 * i + 1, (getN t.ell2 i : ℤ) * ((2 * (spec.k1Den : ℤ) - (kNum : ℤ) * (t.m0_2 : ℤ)) -
          (2 * (spec.k1Den : ℤ) - (kNum : ℤ) * t.m1_2 spec.nw)))])) =
      8 * K * ∑ i ∈ range spec.nw, ((getN t.ell2 i : ℝ) / 2) * (r i + s i) -
      8 * k * ∑ i ∈ range spec.nw, ((getN t.ell2 i : ℝ) / 2) * ((m0 / 2) * r i + (m1 / 2) * s i) := by
    rw [linV_genFlat, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [linV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sdCoord_even,
      sdCoord_odd]
    push_cast
    ring
  have hcoord : linV (sdCoord r s) (flatL spec.coord (fun c =>
      if c.2 = 0 then [(2 * c.1, -4 * (spec.k1Den : ℤ)), (2 * c.1 + 1, -4 * (spec.k1Den : ℤ))]
      else [(2 * c.1, -4 * (spec.k1Den : ℤ)), (2 * c.1 + 1, 4 * (spec.k1Den : ℤ))])) =
      -(8 * K) * (spec.coord.map fun c => if c.2 = 0 then r c.1 else s c.1).sum := by
    rw [linV_flatL, ← lsum_map_mul_left]
    refine lsum_map_congr _ _ _ fun c _ => ?_
    split_ifs <;>
      simp only [linV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sdCoord_even,
        sdCoord_odd] <;> push_cast <;> ring
  have hpair : bilV D (genFlat spec.nw (fun i => genFlat spec.nw (fun j =>
      if i < j then [(i, j, 2 * (kNum : ℤ) * (getN t.ell2 i : ℤ) * (getN t.ell2 j : ℤ))] else []))) =
      8 * k * ∑ i ∈ range spec.nw, ∑ j ∈ range spec.nw,
        if i < j then ((getN t.ell2 i : ℝ) / 2) * ((getN t.ell2 j : ℝ) / 2) * D i j else 0 := by
    rw [bilV_genFlat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bilV_genFlat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [bilV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
    · simp [bilV]
  have hinner : bilV D (spec.inner.map (fun e => (e.1, e.2, -8 * (spec.k1Den : ℤ)))) =
      -(8 * K) * (spec.inner.map fun e => D e.1 e.2).sum := by
    rw [← lsum_map_mul_left]
    simp only [bilV, List.map_map]
    refine lsum_map_congr _ _ _ fun e _ => ?_
    simp only [Function.comp]; push_cast; ring
  simp only [termForm, Form.eval, linV_append, bilV_append]
  rw [hlin, hcoord, hpair, hinner]
  simp only [bilV, List.map_nil, List.sum_nil]
  unfold evalTermF termA0 termA1
  push_cast
  field_simp
  ring

/-- The residual form `S F(κ) − ∑ (4 k1Den dTh μ) · (2 × slack)`, `S = 8 k1Den dTh dMul`. -/
def residualForm (spec : WinSpec) (mix : WinMix) (cert : EndCert) (kNum : ℕ) : Form :=
  (Form.sumL mix.terms fun t => (termForm spec t kNum).smul ((t.thNum : ℤ) * (cert.dMul : ℤ))).add
    (Form.sumL cert.rows fun row =>
      row.1.form.smul (-(4 * (mix.dTh : ℤ) * (spec.k1Den : ℤ) * (row.2 : ℤ))))

/-- The weighted slack sum. -/
noncomputable def slackSum (spec : WinSpec) (mix : WinMix) (cert : EndCert) (r s : ℕ → ℝ)
    (D : ℕ → ℕ → ℝ) : ℝ :=
  (cert.rows.map fun row =>
    (4 * (mix.dTh : ℝ) * (spec.k1Den : ℝ) * (row.2 : ℝ)) * row.1.eval2 r s D).sum

theorem residual_eval (spec : WinSpec) (mix : WinMix) (cert : EndCert) (kNum : ℕ)
    (hK : 0 < spec.k1Den) (hd : 0 < mix.dTh) (r s : ℕ → ℝ) (D : ℕ → ℕ → ℝ) :
    (residualForm spec mix cert kNum).eval (sdCoord r s) D =
      (8 * (spec.k1Den : ℝ) * (mix.dTh : ℝ) * (cert.dMul : ℝ)) *
        evalMixF spec mix ((kNum : ℝ) / (spec.k1Den : ℝ)) r s D -
      slackSum spec mix cert r s D := by
  have hd' : (mix.dTh : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  unfold residualForm slackSum evalMixF
  rw [Form.eval_add, Form.eval_sumL, Form.eval_sumL, ← lsum_map_mul_left]
  have h1 : ∀ t ∈ mix.terms, ((termForm spec t kNum).smul ((t.thNum : ℤ) * (cert.dMul : ℤ))).eval
      (sdCoord r s) D =
      (8 * (spec.k1Den : ℝ) * (mix.dTh : ℝ) * (cert.dMul : ℝ)) *
        (((t.thNum : ℝ) / (mix.dTh : ℝ)) *
          evalTermF spec t ((kNum : ℝ) / (spec.k1Den : ℝ)) r s D) := fun t _ => by
    rw [Form.eval_smul, termForm_eval spec t kNum hK]
    push_cast
    field_simp
  have h2 : ∀ row ∈ cert.rows,
      (row.1.form.smul (-(4 * (mix.dTh : ℤ) * (spec.k1Den : ℤ) * (row.2 : ℤ)))).eval (sdCoord r s) D =
      -((4 * (mix.dTh : ℝ) * (spec.k1Den : ℝ) * (row.2 : ℝ)) * row.1.eval2 r s D) := fun row _ => by
    rw [Form.eval_smul, WinSlack.form_eval]; push_cast; ring
  rw [lsum_map_congr _ _ _ h1, lsum_map_congr _ _ _ h2]
  have hneg : (cert.rows.map fun row =>
      -((4 * (mix.dTh : ℝ) * (spec.k1Den : ℝ) * (row.2 : ℝ)) * row.1.eval2 r s D)).sum =
      -(cert.rows.map fun row =>
        (4 * (mix.dTh : ℝ) * (spec.k1Den : ℝ) * (row.2 : ℝ)) * row.1.eval2 r s D).sum := by
    have := lsum_map_mul_left cert.rows (-1) (fun row =>
      (4 * (mix.dTh : ℝ) * (spec.k1Den : ℝ) * (row.2 : ℝ)) * row.1.eval2 r s D)
    simp only [neg_one_mul] at this
    exact this
  rw [hneg]
  ring

theorem slackSum_nonneg {spec : WinSpec} {mix : WinMix} {cert : EndCert} {r s : ℕ → ℝ}
    {D : ℕ → ℕ → ℝ} (hL : LocalData spec r s D) (hv : cert.rows.all (fun row => row.1.valid spec) = true) :
    0 ≤ slackSum spec mix cert r s D := by
  unfold slackSum
  refine lsum_map_nonneg _ _ fun row hrow => ?_
  have hval : row.1.valid spec = true := List.all_eq_true.mp hv row hrow
  have h1 := WinSlack.eval2_nonneg hL hval
  positivity

/-! ## 8. Box substitution and densification -/

def substEntryL (lo ln : ℕ → ℤ) (e : ℕ × ℤ) : Form :=
  ⟨2 * e.2 * lo e.1, [(e.1, 2 * e.2 * ln e.1)], [], []⟩

def substEntryQ (lo ln : ℕ → ℤ) (e : ℕ × ℕ × ℤ) : Form :=
  ⟨e.2.2 * lo e.1 * lo e.2.1,
    [(e.1, e.2.2 * ln e.1 * lo e.2.1), (e.2.1, e.2.2 * lo e.1 * ln e.2.1)],
    [(e.1, e.2.1, e.2.2 * ln e.1 * ln e.2.1)], []⟩

/-- Substitute `2 x_p = lo_p + ln_p t_p` into `4 × (c + lin + quad)` of `R`. -/
def substBox (R : Form) (lo ln : ℕ → ℤ) : Form :=
  (⟨4 * R.c, [], [], []⟩ : Form).add
    ((Form.sumL R.lin (substEntryL lo ln)).add (Form.sumL R.quad (substEntryQ lo ln)))

theorem substBox_eval (R : Form) (lo ln : ℕ → ℤ) (nv : ℕ) (x t : ℕ → ℝ) (D' : ℕ → ℕ → ℝ)
    (hxt : ∀ p < nv, 2 * x p = (lo p : ℝ) + (ln p : ℝ) * t p)
    (hlin : ∀ e ∈ R.lin, e.1 < nv) (hquad : ∀ e ∈ R.quad, e.1 < nv ∧ e.2.1 < nv) :
    (substBox R lo ln).eval t D' =
      4 * ((R.c : ℝ) + linV x R.lin + bilV (fun p q => x p * x q) R.quad) := by
  unfold substBox
  rw [Form.eval_add, Form.eval_add, Form.eval_sumL, Form.eval_sumL]
  have h1 : ∀ e ∈ R.lin, (substEntryL lo ln e).eval t D' = 4 * ((e.2 : ℝ) * x e.1) := fun e he => by
    have hx := hxt e.1 (hlin e he)
    simp only [substEntryL, Form.eval, linV, bilV, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    push_cast
    linear_combination (2 * (e.2 : ℝ)) * hx.symm
  have h2 : ∀ e ∈ R.quad, (substEntryQ lo ln e).eval t D' =
      4 * ((e.2.2 : ℝ) * (x e.1 * x e.2.1)) := fun e he => by
    have hx1 := hxt e.1 (hquad e he).1
    have hx2 := hxt e.2.1 (hquad e he).2
    simp only [substEntryQ, Form.eval, linV, bilV, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    push_cast
    have : (4 : ℝ) * ((e.2.2 : ℝ) * (x e.1 * x e.2.1)) =
        (e.2.2 : ℝ) * (2 * x e.1) * (2 * x e.2.1) := by ring
    rw [this, hx1, hx2]
    ring
  rw [lsum_map_congr _ _ _ h1, lsum_map_congr _ _ _ h2, lsum_map_mul_left, lsum_map_mul_left]
  simp only [Form.eval, linV, bilV, List.map_nil, List.sum_nil]
  push_cast
  ring

/-- Dense integer multilinear quadratic of a form with no `D` part, in `nv` variables. -/
def densify (T : Form) (nv : ℕ) : IQ :=
  ⟨T.c, tab (coef1 T.lin) nv, rowsOf (fun p q => coef2 T.quad p q + coef2 T.quad q p) nv⟩

theorem densify_eval (T : Form) (nv : ℕ) (t : ℕ → ℝ)
    (hlin : ∀ e ∈ T.lin, e.1 < nv) (hquad : ∀ e ∈ T.quad, e.1 < nv ∧ e.2.1 < nv)
    (hdiag : ∀ p < nv, coef2 T.quad p p = 0) :
    (densify T nv).eval t = (T.c : ℝ) + linV t T.lin + bilV (fun p q => t p * t q) T.quad := by
  unfold densify IQ.eval
  simp only
  rw [evalL_tab, evalB_rowsOf, agg1 t nv T.lin hlin, agg2 _ nv T.quad hquad]
  rw [sym2 (fun p q => t p * t q) (coef2 T.quad) nv (fun p _ q _ => mul_comm _ _)
    (fun p hp => by rw [hdiag p hp]; simp)]

/-! ## 9. Endpoint and leaf checks -/

def allLinLt (L : List (ℕ × ℤ)) (n : ℕ) : Bool := L.all fun e => decide (e.1 < n)

def allBilLt (L : List (ℕ × ℕ × ℤ)) (n : ℕ) : Bool :=
  L.all fun e => decide (e.1 < n) && decide (e.2.1 < n)

theorem allLinLt_spec {L : List (ℕ × ℤ)} {n : ℕ} (h : allLinLt L n = true) : ∀ e ∈ L, e.1 < n :=
  fun e he => by simpa using List.all_eq_true.mp h e he

theorem allBilLt_spec {L : List (ℕ × ℕ × ℤ)} {n : ℕ} (h : allBilLt L n = true) :
    ∀ e ∈ L, e.1 < n ∧ e.2.1 < n :=
  fun e he => by simpa using List.all_eq_true.mp h e he

/-- The exact integer check of one endpoint certificate. -/
def endpointOK (spec : WinSpec) (box : WinBox) (mix : WinMix) (cert : EndCert) (kNum : ℕ) : Bool :=
  let R := residualForm spec mix cert kNum
  let T := substBox R (getZ box.lo2) (getZ box.len2)
  decide (0 < spec.k1Den) && decide (0 < mix.dTh) && decide (0 < cert.dMul) &&
  allNonneg box.len2 &&
  cert.rows.all (fun row => row.1.valid spec) &&
  allLinLt R.lin (2 * spec.nw) && allBilLt R.quad (2 * spec.nw) && allBilLt R.dl spec.nw &&
  allLinLt T.lin (2 * spec.nw) && allBilLt T.quad (2 * spec.nw) && T.dl.isEmpty &&
  (List.range (2 * spec.nw)).all (fun p => decide (coef2 T.quad p p = 0)) &&
  (List.range spec.nw).all (fun a => (List.range spec.nw).all (fun b =>
    !decide (a < b) || decide (0 ≤ coef2 R.dl a b + coef2 R.dl b a))) &&
  (densify T (2 * spec.nw)).nonnegOK (2 * spec.nw)

/-- The window point lies in the box. -/
def InWinBox (nw : ℕ) (box : WinBox) (r s : ℕ → ℝ) : Prop :=
  ∀ p < 2 * nw, (getZ box.lo2 p : ℝ) ≤ 2 * sdCoord r s p ∧
    2 * sdCoord r s p ≤ (getZ box.lo2 p : ℝ) + (getZ box.len2 p : ℝ)

theorem endpointOK_sound {spec : WinSpec} {box : WinBox} {mix : WinMix} {cert : EndCert} {kNum : ℕ}
    (hok : endpointOK spec box mix cert kNum = true)
    {r s : ℕ → ℝ} {D : ℕ → ℕ → ℝ} (hL : LocalData spec r s D) (hbox : InWinBox spec.nw box r s) :
    0 ≤ evalMixF spec mix ((kNum : ℝ) / (spec.k1Den : ℝ)) r s D := by
  unfold endpointOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hK, hdTh⟩, hdMul⟩, hlen⟩, hrows⟩, hRlin⟩, hRquad⟩, hRdl⟩, hTlin⟩, hTquad⟩,
    hTdl⟩, hdiag⟩, hDc⟩, hbb⟩ := hok
  set R := residualForm spec mix cert kNum
  set T := substBox R (getZ box.lo2) (getZ box.len2)
  set x := sdCoord r s
  set nv := 2 * spec.nw
  -- 1. the `D` part of the residual is nonnegative
  have hDpart : 0 ≤ bilV D R.dl := by
    rw [agg2 D spec.nw R.dl (allBilLt_spec hRdl)]
    rw [sym2 D (coef2 R.dl) spec.nw hL.D_symm (fun p hp => by rw [hL.D_self p hp]; ring)]
    refine Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb => ?_
    split_ifs with hab
    · have hc := List.all_eq_true.mp (List.all_eq_true.mp hDc a (List.mem_range.mpr
        (Finset.mem_range.mp ha))) b (List.mem_range.mpr (Finset.mem_range.mp hb))
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hc
      have hc' : 0 ≤ coef2 R.dl a b + coef2 R.dl b a := hc.resolve_left (not_not.mpr hab)
      exact mul_nonneg (by exact_mod_cast hc')
        (hL.D_nonneg a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb))
    · exact le_rfl
  -- 2. box parameters `t ∈ [0, 1]`
  have hln : ∀ p, 0 ≤ getZ box.len2 p := allNonneg_getZ box.len2 hlen
  let t : ℕ → ℝ := fun p =>
    if p < nv ∧ getZ box.len2 p ≠ 0 then (2 * x p - (getZ box.lo2 p : ℝ)) / (getZ box.len2 p : ℝ)
    else 0
  have ht : ∀ p, 0 ≤ t p ∧ t p ≤ 1 := by
    intro p
    simp only [t]
    split_ifs with h
    · have hb := hbox p h.1
      have hpos : (0 : ℝ) < (getZ box.len2 p : ℝ) := by
        have : (0 : ℤ) < getZ box.len2 p := lt_of_le_of_ne (hln p) (Ne.symm h.2)
        exact_mod_cast this
      refine ⟨div_nonneg (by linarith [hb.1]) (le_of_lt hpos), ?_⟩
      rw [div_le_one hpos]; linarith [hb.2]
    · exact ⟨le_rfl, zero_le_one⟩
  have hxt : ∀ p < nv, 2 * x p = (getZ box.lo2 p : ℝ) + (getZ box.len2 p : ℝ) * t p := by
    intro p hp
    have hb := hbox p hp
    simp only [t]
    by_cases h0 : getZ box.len2 p = 0
    · rw [ite_eq_right (fun h => h.2 h0), h0]
      rw [h0] at hb
      simp only [Int.cast_zero, zero_mul, add_zero] at hb ⊢
      linarith [hb.1, hb.2]
    · rw [ite_eq_left ⟨hp, h0⟩]
      have hne : (getZ box.len2 p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0
      field_simp
      ring
  -- 3. the polynomial part is nonnegative
  have hT := substBox_eval R (getZ box.lo2) (getZ box.len2) nv x t (fun _ _ => 0) hxt
    (allLinLt_spec hRlin) (allBilLt_spec hRquad)
  have hdens := densify_eval T nv t (allLinLt_spec hTlin) (allBilLt_spec hTquad)
    (fun p hp => by
      have := List.all_eq_true.mp hdiag p (List.mem_range.mpr hp)
      simpa using this)
  have hnn := IQ.nonnegOK_sound nv (densify T nv) hbb t ht
  have hTeval : T.eval t (fun _ _ => 0) = (T.c : ℝ) + linV t T.lin + bilV (fun p q => t p * t q) T.quad := by
    simp only [Form.eval, hTdl, bilV, List.map_nil, List.sum_nil, add_zero]
  have hpoly : 0 ≤ (R.c : ℝ) + linV x R.lin + bilV (fun p q => x p * x q) R.quad := by
    have : 0 ≤ T.eval t (fun _ _ => 0) := by rw [hTeval, ← hdens]; exact hnn
    rw [hT] at this
    linarith
  -- 4. assemble
  have hres := residual_eval spec mix cert kNum hK hdTh r s D
  have hReval : R.eval x D = ((R.c : ℝ) + linV x R.lin + bilV (fun p q => x p * x q) R.quad) +
      bilV D R.dl := by
    simp only [Form.eval]
  have hslack := slackSum_nonneg (mix := mix) hL hrows
  have hS : 0 < 8 * (spec.k1Den : ℝ) * (mix.dTh : ℝ) * (cert.dMul : ℝ) := by
    have h1 : (0 : ℝ) < spec.k1Den := by exact_mod_cast hK
    have h2 : (0 : ℝ) < mix.dTh := by exact_mod_cast hdTh
    have h3 : (0 : ℝ) < cert.dMul := by exact_mod_cast hdMul
    positivity
  have hprod : 0 ≤ (8 * (spec.k1Den : ℝ) * (mix.dTh : ℝ) * (cert.dMul : ℝ)) *
      evalMixF spec mix ((kNum : ℝ) / (spec.k1Den : ℝ)) r s D := by
    rw [hReval] at hres
    linarith
  by_contra hneg
  push Not at hneg
  have := mul_neg_of_pos_of_neg hS hneg
  linarith

/-! ## 10. Affine interpolation in `κ` and the leaf check -/

theorem evalMixF_affine (spec : WinSpec) (mix : WinMix) (κ₁ κ : ℝ) (hκ₁ : κ₁ ≠ 0)
    (r s : ℕ → ℝ) (D : ℕ → ℕ → ℝ) :
    evalMixF spec mix κ r s D =
      (1 - κ / κ₁) * evalMixF spec mix 0 r s D + (κ / κ₁) * evalMixF spec mix κ₁ r s D := by
  unfold evalMixF evalTermF
  rw [← lsum_map_mul_left, ← lsum_map_mul_left, ← lsum_map_add]
  refine lsum_map_congr _ _ _ fun t _ => ?_
  field_simp
  ring

/-- The exact integer check of a leaf: a valid mixture and both endpoint certificates
(or the single certificate at `κ = 1 / k1Den`). -/
def leafOK (spec : WinSpec) (lf : WinLeaf) : Bool :=
  lf.mix.valid spec &&
    (if lf.fixedOnly then endpointOK spec lf.box lf.mix lf.cert1 1
     else endpointOK spec lf.box lf.mix lf.cert0 0 && endpointOK spec lf.box lf.mix lf.cert1 1)

theorem leafOK_sound {spec : WinSpec} {lf : WinLeaf} (hok : leafOK spec lf = true)
    {r s : ℕ → ℝ} {D : ℕ → ℕ → ℝ} (hL : LocalData spec r s D) (hbox : InWinBox spec.nw lf.box r s)
    {κ : ℝ} (hκ : κ = 1 / (spec.k1Den : ℝ) ∨
      (lf.fixedOnly = false ∧ 0 ≤ κ ∧ κ ≤ 1 / (spec.k1Den : ℝ))) :
    0 ≤ evalMixF spec lf.mix κ r s D := by
  unfold leafOK at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hmix, hok⟩ := hok
  have hK : 0 < spec.k1Den := by
    simp only [WinMix.valid, Bool.and_eq_true, decide_eq_true_eq] at hmix
    exact hmix.1.1.1
  have hKpos : (0 : ℝ) < 1 / (spec.k1Den : ℝ) := by
    have : (0 : ℝ) < spec.k1Den := by exact_mod_cast hK
    positivity
  cases hfix : lf.fixedOnly with
  | true =>
    rw [hfix] at hok
    simp only [ite_true] at hok
    have h1 := endpointOK_sound hok hL hbox
    rcases hκ with rfl | ⟨hf, _⟩
    · simpa using h1
    · rw [hfix] at hf; exact absurd hf (by decide)
  | false =>
    rw [hfix] at hok
    simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at hok
    have h0 := endpointOK_sound hok.1 hL hbox
    have h1 := endpointOK_sound hok.2 hL hbox
    simp only [Nat.cast_zero, zero_div, Nat.cast_one] at h0 h1
    have hκ' : 0 ≤ κ ∧ κ ≤ 1 / (spec.k1Den : ℝ) := by
      rcases hκ with rfl | ⟨_, h⟩
      · exact ⟨le_of_lt hKpos, le_rfl⟩
      · exact h
    rw [evalMixF_affine spec lf.mix (1 / (spec.k1Den : ℝ)) κ (ne_of_gt hKpos) r s D]
    have ht0 : 0 ≤ κ / (1 / (spec.k1Den : ℝ)) := div_nonneg hκ'.1 (le_of_lt hKpos)
    have ht1 : κ / (1 / (spec.k1Den : ℝ)) ≤ 1 := (div_le_one hKpos).mpr hκ'.2
    exact add_nonneg (mul_nonneg (by linarith) h0) (mul_nonneg ht0 h1)

end CapsetPaper.PartII.OddCycle
