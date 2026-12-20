module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Compactness.Compact

/-!
# Hyperboloid model `HypSpace N` of real hyperbolic space `ℍ^N`

Self-contained hyperboloid model
`HypSpace N` (points `val : Fin (N + 1) → ℝ` with `0 < val 0` and
`val 0 ^ 2 - ∑ i : Fin N, val i.succ ^ 2 = 1`) endowed with its unique `MetricSpace` instance
`dist x y = arcosh (x.val 0 * y.val 0 - ∑ i, x.val i.succ * y.val i.succ)`.

Provides:
* `arcosh` and elementary identities (`cosh_arcosh`, `arcosh_cosh`, `arcosh_strictMono`);
* `MetricSpace (HypSpace N)` via Lorentz orthogonal-complement Cauchy–Schwarz;
* `hypDist_four_point`: Gromov `8`-hyperbolicity via Poincaré-ball Euclidean Ptolemy;
* `hypExp`, `hypLog`, and `hypDist_exp_scale_bound`: tangent-space rescaling at the origin;
* `exists_lorentz_pair`: explicit `O^+(N, 1)` linear equivalence (with `|det| = 1`) sending
  `(1, 0, …, 0)` and `(cosh r, sinh r, 0, …, 0)` to any two points at distance `r > 0`;
* `exists_hyp_iso_embed`: any `n` points in `HypSpace N` map isometrically into `HypSpace m`
  for `m = max 2 (n - 1)` with a chosen basepoint at `hypOrigin m`.
-/

@[expose] public section

namespace CapsetPaper.PartII.KsDecomp

open Finset BigOperators Matrix

/-! ## Elementary hyperbolic and `arcosh` lemmas -/

theorem sinh_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.sinh t := by
  rw [Real.sinh_eq]
  have : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
  linarith

theorem sinh_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < Real.sinh t := by
  rw [Real.sinh_eq]
  have : Real.exp (-t) < Real.exp t := Real.exp_lt_exp.mpr (by linarith)
  linarith

theorem one_le_cosh (t : ℝ) : 1 ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]

theorem self_le_sinh {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t := by
  have hmono : Monotone (fun x : ℝ => Real.sinh x - x) := by
    refine monotone_of_deriv_nonneg (by fun_prop) (fun x => ?_)
    have hd : HasDerivAt (fun x : ℝ => Real.sinh x - x) (Real.cosh x - 1) x :=
      (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
    rw [hd.deriv]
    linarith [one_le_cosh x]
  have h := hmono ht
  simp only [Real.sinh_zero, sub_self] at h
  linarith

theorem one_add_sq_div_two_le_cosh (t : ℝ) : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
  have hhalf : |t| / 2 ≤ Real.sinh (|t| / 2) := self_le_sinh (by positivity)
  have hdouble : Real.cosh |t| = 2 * Real.sinh (|t| / 2) ^ 2 + 1 := by
    have h1 := Real.cosh_two_mul (|t| / 2)
    rw [show 2 * (|t| / 2) = |t| by ring, Real.cosh_sq] at h1
    linarith
  have hceq : Real.cosh |t| = Real.cosh t := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, Real.cosh_neg]
  rw [← hceq, hdouble]
  have hsq : (|t| / 2) ^ 2 ≤ Real.sinh (|t| / 2) ^ 2 := by nlinarith [abs_nonneg t]
  have habs : |t| ^ 2 = t ^ 2 := sq_abs t
  nlinarith

theorem cosh_taylor_err {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |Real.cosh t - (1 + t ^ 2 / 2)| ≤ t ^ 4 := by
  have hexp_p := Real.exp_bound (x := t) (n := 4) (by rw [abs_of_nonneg ht0]; exact ht1) (by omega)
  have hexp_m := Real.exp_bound (x := -t) (n := 4)
    (by rw [abs_neg, abs_of_nonneg ht0]; exact ht1) (by omega)
  rw [abs_of_nonneg ht0] at hexp_p
  rw [abs_neg, abs_of_nonneg ht0] at hexp_m
  have hp_sum : ∑ m ∈ Finset.range 4, t ^ m / (m.factorial : ℝ) = 1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  have hm_sum : ∑ m ∈ Finset.range 4, (-t) ^ m / (m.factorial : ℝ) = 1 - t + t ^ 2 / 2 - t ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num; ring
  have hc : ((Nat.succ 4 : ℕ) : ℝ) / ((Nat.factorial 4 : ℝ) * (4 : ℕ)) = 5 / 96 := by
    norm_num [Nat.factorial]
  rw [hp_sum, hc, abs_le] at hexp_p
  rw [hm_sum, hc, abs_le] at hexp_m
  rw [abs_le, Real.cosh_eq]
  have ht4 : 0 ≤ t ^ 4 := by positivity
  constructor <;> linarith

theorem sinh_taylor_err {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |Real.sinh t - t| ≤ t ^ 3 := by
  have hexp_p := Real.exp_bound (x := t) (n := 3) (by rw [abs_of_nonneg ht0]; exact ht1) (by omega)
  have hexp_m := Real.exp_bound (x := -t) (n := 3)
    (by rw [abs_neg, abs_of_nonneg ht0]; exact ht1) (by omega)
  rw [abs_of_nonneg ht0] at hexp_p
  rw [abs_neg, abs_of_nonneg ht0] at hexp_m
  have hp_sum : ∑ m ∈ Finset.range 3, t ^ m / (m.factorial : ℝ) = 1 + t + t ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  have hm_sum : ∑ m ∈ Finset.range 3, (-t) ^ m / (m.factorial : ℝ) = 1 - t + t ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num; ring
  have hc : ((Nat.succ 3 : ℕ) : ℝ) / ((Nat.factorial 3 : ℝ) * (3 : ℕ)) = 2 / 9 := by
    norm_num [Nat.factorial]
  rw [hp_sum, hc, abs_le] at hexp_p
  rw [hm_sum, hc, abs_le] at hexp_m
  rw [abs_le, Real.sinh_eq]
  have ht3 : 0 ≤ t ^ 3 := by positivity
  constructor <;> linarith

/-- Inverse hyperbolic cosine `arcosh x = log (x + √(x² − 1))` for `x ≥ 1`. -/
noncomputable def arcosh (x : ℝ) : ℝ :=
  Real.log (x + Real.sqrt (x ^ 2 - 1))

theorem arcosh_one : arcosh 1 = 0 := by
  unfold arcosh; norm_num

theorem arcosh_arg_ge_one {x : ℝ} (hx : 1 ≤ x) : 1 ≤ x + Real.sqrt (x ^ 2 - 1) := by
  linarith [Real.sqrt_nonneg (x ^ 2 - 1)]

theorem arcosh_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ arcosh x :=
  Real.log_nonneg (arcosh_arg_ge_one hx)

theorem exp_arcosh {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (arcosh x) = x + Real.sqrt (x ^ 2 - 1) :=
  Real.exp_log (by linarith [arcosh_arg_ge_one hx])

theorem exp_neg_arcosh {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (-(arcosh x)) = x - Real.sqrt (x ^ 2 - 1) := by
  have hsq : Real.sqrt (x ^ 2 - 1) ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hprod : (x + Real.sqrt (x ^ 2 - 1)) * (x - Real.sqrt (x ^ 2 - 1)) = 1 := by nlinarith
  rw [Real.exp_neg, exp_arcosh hx]
  exact inv_eq_of_mul_eq_one_right hprod

theorem cosh_arcosh {x : ℝ} (hx : 1 ≤ x) : Real.cosh (arcosh x) = x := by
  rw [Real.cosh_eq, exp_arcosh hx, exp_neg_arcosh hx]; ring

theorem sinh_arcosh {x : ℝ} (hx : 1 ≤ x) : Real.sinh (arcosh x) = Real.sqrt (x ^ 2 - 1) := by
  rw [Real.sinh_eq, exp_arcosh hx, exp_neg_arcosh hx]; ring

theorem arcosh_cosh {t : ℝ} (ht : 0 ≤ t) : arcosh (Real.cosh t) = t := by
  unfold arcosh
  have hsh : 0 ≤ Real.sinh t := sinh_nonneg_of_nonneg ht
  have hsq : Real.cosh t ^ 2 - 1 = Real.sinh t ^ 2 := by
    have := Real.cosh_sq_sub_sinh_sq t; linarith
  rw [hsq, Real.sqrt_sq hsh, Real.cosh_add_sinh, Real.log_exp]

theorem arcosh_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : arcosh x ≤ arcosh y := by
  unfold arcosh
  refine Real.log_le_log (by linarith [arcosh_arg_ge_one hx]) ?_
  have hsq : Real.sqrt (x ^ 2 - 1) ≤ Real.sqrt (y ^ 2 - 1) :=
    Real.sqrt_le_sqrt (by nlinarith)
  linarith

theorem arcosh_strictMono {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) : arcosh x < arcosh y := by
  unfold arcosh
  refine Real.log_lt_log (by linarith [arcosh_arg_ge_one hx]) ?_
  have hsq : Real.sqrt (x ^ 2 - 1) ≤ Real.sqrt (y ^ 2 - 1) :=
    Real.sqrt_le_sqrt (by nlinarith)
  linarith

theorem arcosh_eq_zero_iff {x : ℝ} (hx : 1 ≤ x) : arcosh x = 0 ↔ x = 1 := by
  constructor
  · intro h
    have h1 := congrArg Real.cosh h
    rw [cosh_arcosh hx, Real.cosh_zero] at h1
    exact h1
  · rintro rfl; exact arcosh_one

theorem continuousOn_arcosh : ContinuousOn arcosh (Set.Ici 1) := by
  unfold arcosh
  refine ContinuousOn.log ?_ ?_
  · fun_prop
  · intro x hx; exact ne_of_gt (by linarith [arcosh_arg_ge_one hx])

/-! ## Hyperboloid model `HypSpace N` -/

/-- Negative Lorentz bilinear form `x 0 * y 0 - ∑ i, x (i+1) * y (i+1)` on `ℝ^{N+1}`. -/
def hypInner {N : ℕ} (x y : Fin (N + 1) → ℝ) : ℝ :=
  x 0 * y 0 - ∑ i : Fin N, x i.succ * y i.succ

theorem hypInner_comm {N : ℕ} (x y : Fin (N + 1) → ℝ) : hypInner x y = hypInner y x := by
  unfold hypInner
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ => by ring

theorem hypInner_add_left {N : ℕ} (x y z : Fin (N + 1) → ℝ) :
    hypInner (x + y) z = hypInner x z + hypInner y z := by
  unfold hypInner
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem hypInner_add_right {N : ℕ} (x y z : Fin (N + 1) → ℝ) :
    hypInner x (y + z) = hypInner x y + hypInner x z := by
  rw [hypInner_comm, hypInner_add_left, hypInner_comm y, hypInner_comm z]

theorem hypInner_smul_left {N : ℕ} (c : ℝ) (x y : Fin (N + 1) → ℝ) :
    hypInner (c • x) y = c * hypInner x y := by
  unfold hypInner
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

theorem hypInner_smul_right {N : ℕ} (c : ℝ) (x y : Fin (N + 1) → ℝ) :
    hypInner x (c • y) = c * hypInner x y := by
  rw [hypInner_comm, hypInner_smul_left, hypInner_comm]

theorem hypInner_sub_left {N : ℕ} (x y z : Fin (N + 1) → ℝ) :
    hypInner (x - y) z = hypInner x z - hypInner y z := by
  unfold hypInner
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

theorem hypInner_sub_right {N : ℕ} (x y z : Fin (N + 1) → ℝ) :
    hypInner x (y - z) = hypInner x y - hypInner x z := by
  rw [hypInner_comm, hypInner_sub_left, hypInner_comm y, hypInner_comm z]

/-- Spatial squared norm `∑ i : Fin N, x (i+1) ^ 2`. -/
def spatialNormSq {N : ℕ} (x : Fin (N + 1) → ℝ) : ℝ :=
  ∑ i : Fin N, x i.succ ^ 2

theorem spatialNormSq_nonneg {N : ℕ} (x : Fin (N + 1) → ℝ) : 0 ≤ spatialNormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Upper sheet of the two-sheeted hyperboloid `ℍ^N ⊂ ℝ^{N+1}` (as a dedicated structure so its
`MetricSpace` instance is the hyperbolic distance rather than the ambient `ℓ_∞` subspace metric). -/
@[ext]
structure HypSpace (N : ℕ) where
  val : Fin (N + 1) → ℝ
  pos : 0 < val 0
  norm_eq : val 0 ^ 2 - spatialNormSq val = 1

/-- Origin `o = (1, 0, …, 0) ∈ HypSpace N`. -/
def hypOrigin (N : ℕ) : HypSpace N where
  val := fun i => if i = 0 then 1 else 0
  pos := by simp
  norm_eq := by unfold spatialNormSq; simp

theorem hypSpace_x0_ge_one {N : ℕ} (x : HypSpace N) : 1 ≤ x.val 0 := by
  have h1 := x.pos
  have h2 := x.norm_eq
  have hs := spatialNormSq_nonneg x.val
  nlinarith

theorem hypSpace_self_inner {N : ℕ} (x : HypSpace N) : hypInner x.val x.val = 1 := by
  unfold hypInner
  have h := x.norm_eq
  unfold spatialNormSq at h
  have hsq : ∑ i : Fin N, x.val i.succ * x.val i.succ = ∑ i : Fin N, x.val i.succ ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [hsq]; nlinarith

theorem spatial_cauchy_schwarz {N : ℕ} (u v : Fin (N + 1) → ℝ) :
    (∑ i : Fin N, u i.succ * v i.succ) ^ 2 ≤ spatialNormSq u * spatialNormSq v :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin N => u i.succ) (fun i : Fin N => v i.succ)

theorem hypInner_ge_one {N : ℕ} (x y : HypSpace N) : 1 ≤ hypInner x.val y.val := by
  have hcs := spatial_cauchy_schwarz x.val y.val
  have hx := x.norm_eq
  have hy := y.norm_eq
  have hsum_le : ∑ i : Fin N, x.val i.succ * y.val i.succ ≤
      Real.sqrt (spatialNormSq x.val * spatialNormSq y.val) := by
    calc ∑ i : Fin N, x.val i.succ * y.val i.succ
        ≤ |∑ i : Fin N, x.val i.succ * y.val i.succ| := le_abs_self _
      _ = Real.sqrt ((∑ i : Fin N, x.val i.succ * y.val i.succ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (spatialNormSq x.val * spatialNormSq y.val) := Real.sqrt_le_sqrt hcs
  have hprod : Real.sqrt (spatialNormSq x.val * spatialNormSq y.val) ≤ x.val 0 * y.val 0 - 1 := by
    have hxy1 : 0 ≤ x.val 0 * y.val 0 - 1 := by nlinarith [hypSpace_x0_ge_one x, hypSpace_x0_ge_one y]
    rw [Real.sqrt_le_iff]
    refine ⟨hxy1, ?_⟩
    have hxsq : spatialNormSq x.val = x.val 0 ^ 2 - 1 := by linarith
    have hysq : spatialNormSq y.val = y.val 0 ^ 2 - 1 := by linarith
    rw [hxsq, hysq]
    nlinarith [sq_nonneg (x.val 0 - y.val 0)]
  unfold hypInner
  linarith

theorem hypInner_eq_one_iff {N : ℕ} (x y : HypSpace N) : hypInner x.val y.val = 1 ↔ x = y := by
  constructor
  · intro h
    have hx := x.norm_eq
    have hy := y.norm_eq
    have hx0 := x.pos
    have hy0 := y.pos
    have hcs := spatial_cauchy_schwarz x.val y.val
    have hsxy : ∑ i : Fin N, x.val i.succ * y.val i.succ = x.val 0 * y.val 0 - 1 := by
      unfold hypInner at h; linarith
    have hxsq : spatialNormSq x.val = x.val 0 ^ 2 - 1 := by linarith
    have hysq : spatialNormSq y.val = y.val 0 ^ 2 - 1 := by linarith
    rw [hsxy, hxsq, hysq] at hcs
    have h0eq : x.val 0 = y.val 0 := by nlinarith [sq_nonneg (x.val 0 - y.val 0)]
    have hdiff_sq : ∑ i : Fin N, (x.val i.succ - y.val i.succ) ^ 2 = 0 := by
      have hexp : ∑ i : Fin N, (x.val i.succ - y.val i.succ) ^ 2 =
          spatialNormSq x.val + spatialNormSq y.val - 2 * ∑ i : Fin N, x.val i.succ * y.val i.succ := by
        unfold spatialNormSq
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, hxsq, hysq, hsxy, h0eq]; ring
    ext k
    refine Fin.cases h0eq (fun i => ?_) k
    have hi : (x.val i.succ - y.val i.succ) ^ 2 = 0 := by
      have hle : (x.val i.succ - y.val i.succ) ^ 2 ≤ ∑ j : Fin N, (x.val j.succ - y.val j.succ) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin N => (x.val j.succ - y.val j.succ) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith [sq_nonneg (x.val i.succ - y.val i.succ)]
    nlinarith
  · rintro rfl; exact hypSpace_self_inner x

/-- On the Lorentz-orthogonal complement of `y ∈ HypSpace N`, `-hypInner v v ≥ 0`. -/
theorem neg_hypInner_nonneg_of_orth {N : ℕ} (y : HypSpace N) (v : Fin (N + 1) → ℝ)
    (horth : hypInner v y.val = 0) : 0 ≤ -hypInner v v := by
  have hv0 : v 0 * y.val 0 = ∑ i : Fin N, v i.succ * y.val i.succ := by
    unfold hypInner at horth; linarith
  have hcs := spatial_cauchy_schwarz v y.val
  rw [← hv0] at hcs
  have hysq : spatialNormSq y.val = y.val 0 ^ 2 - 1 := by linarith [y.norm_eq]
  rw [hysq] at hcs
  have hy0_pos : 0 < y.val 0 ^ 2 := sq_pos_of_pos y.pos
  have hsp : spatialNormSq v ≥ 0 := spatialNormSq_nonneg v
  have hkey : y.val 0 ^ 2 * (spatialNormSq v - v 0 ^ 2) ≥ spatialNormSq v := by nlinarith
  have hge : 0 ≤ spatialNormSq v - v 0 ^ 2 := by nlinarith
  unfold spatialNormSq at hge
  unfold hypInner
  have hsq : ∑ i : Fin N, v i.succ * v i.succ = ∑ i : Fin N, v i.succ ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [hsq]; linarith

/-- Cauchy–Schwarz for `-hypInner` on the Lorentz-orthogonal complement of `y ∈ HypSpace N`. -/
theorem hypInner_orth_cs {N : ℕ} (y : HypSpace N) (u v : Fin (N + 1) → ℝ)
    (hu : hypInner u y.val = 0) (hv : hypInner v y.val = 0) :
    (hypInner u v) ^ 2 ≤ (-hypInner u u) * (-hypInner v v) := by
  have hquad : ∀ t : ℝ, 0 ≤ -hypInner (u + t • v) (u + t • v) := fun t => by
    refine neg_hypInner_nonneg_of_orth y _ ?_
    rw [hypInner_add_left, hypInner_smul_left, hu, hv]; ring
  have hexp : ∀ t : ℝ,
      -hypInner (u + t • v) (u + t • v) =
        (-hypInner u u) + 2 * t * (-hypInner u v) + t ^ 2 * (-hypInner v v) := fun t => by
    rw [hypInner_add_left, hypInner_add_right, hypInner_add_right,
      hypInner_smul_left, hypInner_smul_right, hypInner_smul_left, hypInner_smul_right,
      hypInner_comm v u]
    ring
  set A := -hypInner u u
  set B := -hypInner u v
  set C := -hypInner v v
  have hA : 0 ≤ A := neg_hypInner_nonneg_of_orth y u hu
  have hC : 0 ≤ C := neg_hypInner_nonneg_of_orth y v hv
  by_cases hC0 : C = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have h1 := hquad (-(A + 1) / (2 * B))
      rw [hexp, hC0] at h1
      have hcancel : 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) := by field_simp [hne]
      nlinarith
    rw [show hypInner u v = -B by ring, hB0, hC0]; norm_num
  · have h1 := hquad (-B / C)
    rw [hexp] at h1
    have hmul : 0 ≤ C * (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) := mul_nonneg hC h1
    have hsimp : C * (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) = A * C - B ^ 2 := by
      field_simp [hC0]; ring
    rw [hsimp] at hmul
    nlinarith [show hypInner u v ^ 2 = B ^ 2 by ring]

/-- Hyperbolic distance on `HypSpace N`. -/
noncomputable def hypDist {N : ℕ} (x y : HypSpace N) : ℝ :=
  arcosh (hypInner x.val y.val)

theorem hypDist_triangle {N : ℕ} (x y z : HypSpace N) :
    hypDist x z ≤ hypDist x y + hypDist y z := by
  have hxy : 1 ≤ hypInner x.val y.val := hypInner_ge_one x y
  have hyz : 1 ≤ hypInner y.val z.val := hypInner_ge_one y z
  have hxz : 1 ≤ hypInner x.val z.val := hypInner_ge_one x z
  let u : Fin (N + 1) → ℝ := x.val - hypInner x.val y.val • y.val
  let v : Fin (N + 1) → ℝ := z.val - hypInner z.val y.val • y.val
  have hu : hypInner u y.val = 0 := by
    dsimp only [u]; rw [hypInner_sub_left, hypInner_smul_left, hypSpace_self_inner]; ring
  have hv : hypInner v y.val = 0 := by
    dsimp only [v]; rw [hypInner_sub_left, hypInner_smul_left, hypSpace_self_inner]; ring
  have huu : -hypInner u u = hypInner x.val y.val ^ 2 - 1 := by
    dsimp only [u]
    rw [hypInner_sub_left, hypInner_sub_right, hypInner_sub_right,
      hypInner_smul_right, hypInner_smul_left, hypInner_smul_left, hypInner_smul_right,
      hypInner_comm y.val x.val, hypSpace_self_inner x, hypSpace_self_inner y]
    ring
  have hvv : -hypInner v v = hypInner y.val z.val ^ 2 - 1 := by
    dsimp only [v]
    rw [hypInner_sub_left, hypInner_sub_right, hypInner_sub_right,
      hypInner_smul_right, hypInner_smul_left, hypInner_smul_left, hypInner_smul_right,
      hypInner_comm y.val z.val, hypInner_comm z.val y.val, hypSpace_self_inner z, hypSpace_self_inner y]
    ring
  have huv_id : hypInner x.val z.val = hypInner x.val y.val * hypInner y.val z.val + hypInner u v := by
    dsimp only [u, v]
    rw [hypInner_sub_left, hypInner_sub_right, hypInner_sub_right,
      hypInner_smul_right, hypInner_smul_left, hypInner_smul_left, hypInner_smul_right,
      hypInner_comm y.val z.val, hypInner_comm z.val y.val, hypSpace_self_inner y]
    ring
  have hcs := hypInner_orth_cs y u v hu hv
  rw [huu, hvv] at hcs
  have huv_le : hypInner u v ≤ Real.sqrt (hypInner x.val y.val ^ 2 - 1) * Real.sqrt (hypInner y.val z.val ^ 2 - 1) := by
    rw [← Real.sqrt_mul (by nlinarith)]
    calc hypInner u v ≤ |hypInner u v| := le_abs_self _
      _ = Real.sqrt (hypInner u v ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((hypInner x.val y.val ^ 2 - 1) * (hypInner y.val z.val ^ 2 - 1)) := Real.sqrt_le_sqrt hcs
  have hcosh_le : hypInner x.val z.val ≤ Real.cosh (hypDist x y + hypDist y z) := by
    rw [Real.cosh_add, hypDist, hypDist, cosh_arcosh hxy, cosh_arcosh hyz,
      sinh_arcosh hxy, sinh_arcosh hyz]
    linarith
  calc hypDist x z = arcosh (hypInner x.val z.val) := rfl
    _ ≤ arcosh (Real.cosh (hypDist x y + hypDist y z)) := arcosh_mono hxz hcosh_le
    _ = hypDist x y + hypDist y z :=
        arcosh_cosh (add_nonneg (arcosh_nonneg hxy) (arcosh_nonneg hyz))

noncomputable instance (N : ℕ) : MetricSpace (HypSpace N) where
  dist := hypDist
  dist_self x := by unfold hypDist; rw [hypSpace_self_inner, arcosh_one]
  dist_comm x y := by unfold hypDist; rw [hypInner_comm]
  dist_triangle x y z := hypDist_triangle x y z
  eq_of_dist_eq_zero {x y} h := by
    unfold hypDist at h
    exact (hypInner_eq_one_iff x y).mp ((arcosh_eq_zero_iff (hypInner_ge_one x y)).mp h)

theorem hypSpace_dist_eq {N : ℕ} (x y : HypSpace N) : dist x y = arcosh (hypInner x.val y.val) :=
  rfl

/-! ## Euclidean Ptolemy in `ℝ^N` and Gromov hyperbolicity of `HypSpace N` -/

/-- Euclidean Ptolemy's inequality for four points in `ℝ^N` (via spherical inversion at `a`). -/
theorem euclidean_ptolemy {N : ℕ} (a b c d : EuclideanSpace ℝ (Fin N)) :
    ‖a - b‖ * ‖c - d‖ ≤ ‖a - c‖ * ‖b - d‖ + ‖a - d‖ * ‖b - c‖ := by
  by_cases hab : a = b
  · subst hab; simp; positivity
  by_cases hac : a = c
  · subst hac; simp only [sub_self, norm_zero, zero_mul, zero_add]
    rw [norm_sub_rev a b, mul_comm]
  by_cases had : a = d
  · subst had; simp only [sub_self, norm_zero, zero_mul, add_zero]
    rw [norm_sub_rev a b, norm_sub_rev c a, mul_comm]
  have hnb : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hab))
  have hnc : 0 < ‖c - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hac))
  have hnd : 0 < ‖d - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm had))
  let inv : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x => (‖x - a‖ ^ 2)⁻¹ • (x - a)
  have hinv_norm : ∀ x y : EuclideanSpace ℝ (Fin N), 0 < ‖x - a‖ → 0 < ‖y - a‖ →
      ‖inv x - inv y‖ = ‖x - y‖ / (‖x - a‖ * ‖y - a‖) := by
    intro x y hx hy
    have hsq : ‖inv x - inv y‖ ^ 2 = (‖x - y‖ / (‖x - a‖ * ‖y - a‖)) ^ 2 := by
      have h1 : ‖inv x - inv y‖ ^ 2 = ‖inv x‖ ^ 2 - 2 * inner ℝ (inv x) (inv y) + ‖inv y‖ ^ 2 :=
        norm_sub_sq_real _ _
      have h2 : ‖x - y‖ ^ 2 = ‖x - a‖ ^ 2 - 2 * inner ℝ (x - a) (y - a) + ‖y - a‖ ^ 2 := by
        have hxy : x - y = (x - a) - (y - a) := by abel
        rw [hxy]; exact norm_sub_sq_real _ _
      have hix : ‖inv x‖ = ‖x - a‖⁻¹ := by
        dsimp only [inv]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hx))]
        have hx0 : ‖x - a‖ ≠ 0 := ne_of_gt hx
        field_simp [hx0]
      have hiy : ‖inv y‖ = ‖y - a‖⁻¹ := by
        dsimp only [inv]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hy))]
        have hy0 : ‖y - a‖ ≠ 0 := ne_of_gt hy
        field_simp [hy0]
      have hi : inner ℝ (inv x) (inv y) = (‖x - a‖ ^ 2)⁻¹ * (‖y - a‖ ^ 2)⁻¹ * inner ℝ (x - a) (y - a) := by
        dsimp only [inv]; rw [inner_smul_left, inner_smul_right]; simp [mul_assoc]
      rw [h1, hix, hiy, hi, div_pow, h2]
      have hx0 : ‖x - a‖ ≠ 0 := ne_of_gt hx
      have hy0 : ‖y - a‖ ≠ 0 := ne_of_gt hy
      field_simp [hx0, hy0]; ring
    have hnonneg : 0 ≤ ‖x - y‖ / (‖x - a‖ * ‖y - a‖) := by positivity
    nlinarith [norm_nonneg (inv x - inv y)]
  have htri : ‖inv c - inv d‖ ≤ ‖inv c - inv b‖ + ‖inv b - inv d‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [hinv_norm c d hnc hnd, hinv_norm c b hnc hnb, hinv_norm b d hnb hnd] at htri
  have hmul := mul_le_mul_of_nonneg_left htri (show 0 ≤ ‖b - a‖ * ‖c - a‖ * ‖d - a‖ by positivity)
  have hL : ‖b - a‖ * ‖c - a‖ * ‖d - a‖ * (‖c - d‖ / (‖c - a‖ * ‖d - a‖)) = ‖a - b‖ * ‖c - d‖ := by
    rw [norm_sub_rev a b]; field_simp [ne_of_gt hnc, ne_of_gt hnd]
  have hR : ‖b - a‖ * ‖c - a‖ * ‖d - a‖ *
      (‖c - b‖ / (‖c - a‖ * ‖b - a‖) + ‖b - d‖ / (‖b - a‖ * ‖d - a‖)) =
      ‖a - c‖ * ‖b - d‖ + ‖a - d‖ * ‖b - c‖ := by
    rw [norm_sub_rev a c, norm_sub_rev a d, norm_sub_rev c b]
    field_simp [ne_of_gt hnb, ne_of_gt hnc, ne_of_gt hnd]; ring
  linarith

/-- Hyperbolic Ptolemy inequality for `sinh (d / 2)` on `HypSpace N` (via Poincaré ball map). -/
theorem hyp_sinh_ptolemy {N : ℕ} (a b c d : HypSpace N) :
    Real.sinh (dist a b / 2) * Real.sinh (dist c d / 2) ≤
      Real.sinh (dist a c / 2) * Real.sinh (dist b d / 2) +
      Real.sinh (dist a d / 2) * Real.sinh (dist b c / 2) := by
  let φ : HypSpace N → EuclideanSpace ℝ (Fin N) :=
    fun x => WithLp.toLp 2 (fun i : Fin N => x.val i.succ / (1 + x.val 0))
  have hφ_norm : ∀ x y : HypSpace N,
      ‖φ x - φ y‖ = 2 * Real.sinh (dist x y / 2) / Real.sqrt ((1 + x.val 0) * (1 + y.val 0)) := by
    intro x y
    have hx1 : 0 < 1 + x.val 0 := by linarith [x.pos]
    have hy1 : 0 < 1 + y.val 0 := by linarith [y.pos]
    have hsinh : 0 ≤ Real.sinh (dist x y / 2) := sinh_nonneg_of_nonneg (by positivity)
    have hsq : ‖φ x - φ y‖ ^ 2 = (2 * Real.sinh (dist x y / 2) / Real.sqrt ((1 + x.val 0) * (1 + y.val 0))) ^ 2 := by
      have hLHS : ‖φ x - φ y‖ ^ 2 =
          ∑ i : Fin N, (x.val i.succ / (1 + x.val 0) - y.val i.succ / (1 + y.val 0)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hsum : ∑ i : Fin N, (x.val i.succ / (1 + x.val 0) - y.val i.succ / (1 + y.val 0)) ^ 2 =
          2 * (hypInner x.val y.val - 1) / ((1 + x.val 0) * (1 + y.val 0)) := by
        have hxsp : ∑ i : Fin N, x.val i.succ ^ 2 = x.val 0 ^ 2 - 1 := by
          have := x.norm_eq; unfold spatialNormSq at this; linarith
        have hysp : ∑ i : Fin N, y.val i.succ ^ 2 = y.val 0 ^ 2 - 1 := by
          have := y.norm_eq; unfold spatialNormSq at this; linarith
        have hexp : ∑ i : Fin N, (x.val i.succ / (1 + x.val 0) - y.val i.succ / (1 + y.val 0)) ^ 2 =
            (∑ i : Fin N, x.val i.succ ^ 2) / (1 + x.val 0) ^ 2 +
            (∑ i : Fin N, y.val i.succ ^ 2) / (1 + y.val 0) ^ 2 -
            2 * (∑ i : Fin N, x.val i.succ * y.val i.succ) / ((1 + x.val 0) * (1 + y.val 0)) := by
          simp_rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by field_simp [ne_of_gt hx1, ne_of_gt hy1]; ring
        rw [hexp, hxsp, hysp]
        unfold hypInner
        field_simp [ne_of_gt hx1, ne_of_gt hy1]; ring
      have hcosh : 2 * Real.sinh (dist x y / 2) ^ 2 = hypInner x.val y.val - 1 := by
        have h1 : Real.cosh (dist x y) = hypInner x.val y.val := cosh_arcosh (hypInner_ge_one x y)
        have h2 := Real.cosh_two_mul (dist x y / 2)
        rw [show 2 * (dist x y / 2) = dist x y by ring, Real.cosh_sq] at h2
        linarith
      rw [hLHS, hsum, div_pow, Real.sq_sqrt (by positivity)]
      rw [show (2 * Real.sinh (dist x y / 2)) ^ 2 = 2 * (2 * Real.sinh (dist x y / 2) ^ 2) by ring, hcosh]
    have hR0 : 0 ≤ 2 * Real.sinh (dist x y / 2) / Real.sqrt ((1 + x.val 0) * (1 + y.val 0)) := by positivity
    nlinarith [norm_nonneg (φ x - φ y)]
  have hpt := euclidean_ptolemy (φ a) (φ b) (φ c) (φ d)
  rw [hφ_norm a b, hφ_norm c d, hφ_norm a c, hφ_norm b d, hφ_norm a d, hφ_norm b c] at hpt
  have ha1 : 0 < 1 + a.val 0 := by linarith [a.pos]
  have hb1 : 0 < 1 + b.val 0 := by linarith [b.pos]
  have hc1 : 0 < 1 + c.val 0 := by linarith [c.pos]
  have hd1 : 0 < 1 + d.val 0 := by linarith [d.pos]
  set S := Real.sqrt ((1 + a.val 0) * (1 + b.val 0) * (1 + c.val 0) * (1 + d.val 0))
  have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hfac : ∀ u v w z : ℝ, 0 < u → 0 < v → 0 < w → 0 < z →
      Real.sqrt (u * v) * Real.sqrt (w * z) = Real.sqrt (u * v * w * z) := fun u v w z hu hv hw hz => by
    rw [← Real.sqrt_mul (by positivity)]; ring_nf
  have h1 : Real.sqrt ((1 + a.val 0) * (1 + b.val 0)) * Real.sqrt ((1 + c.val 0) * (1 + d.val 0)) = S :=
    hfac _ _ _ _ ha1 hb1 hc1 hd1
  have h2 : Real.sqrt ((1 + a.val 0) * (1 + c.val 0)) * Real.sqrt ((1 + b.val 0) * (1 + d.val 0)) = S := by
    rw [hfac _ _ _ _ ha1 hc1 hb1 hd1]; congr 1; ring
  have h3 : Real.sqrt ((1 + a.val 0) * (1 + d.val 0)) * Real.sqrt ((1 + b.val 0) * (1 + c.val 0)) = S := by
    rw [hfac _ _ _ _ ha1 hd1 hb1 hc1]; congr 1; ring
  have hmul := mul_le_mul_of_nonneg_left hpt (show 0 ≤ S / 4 by positivity)
  have hL : S / 4 * ((2 * Real.sinh (dist a b / 2) / Real.sqrt ((1 + a.val 0) * (1 + b.val 0))) *
      (2 * Real.sinh (dist c d / 2) / Real.sqrt ((1 + c.val 0) * (1 + d.val 0)))) =
      Real.sinh (dist a b / 2) * Real.sinh (dist c d / 2) := by
    rw [div_mul_div_comm, h1]; field_simp [ne_of_gt hS]; ring
  have hR : S / 4 * ((2 * Real.sinh (dist a c / 2) / Real.sqrt ((1 + a.val 0) * (1 + c.val 0))) *
      (2 * Real.sinh (dist b d / 2) / Real.sqrt ((1 + b.val 0) * (1 + d.val 0))) +
      (2 * Real.sinh (dist a d / 2) / Real.sqrt ((1 + a.val 0) * (1 + d.val 0))) *
      (2 * Real.sinh (dist b c / 2) / Real.sqrt ((1 + b.val 0) * (1 + c.val 0)))) =
      Real.sinh (dist a c / 2) * Real.sinh (dist b d / 2) +
      Real.sinh (dist a d / 2) * Real.sinh (dist b c / 2) := by
    rw [div_mul_div_comm, h2, div_mul_div_comm, h3]; field_simp [ne_of_gt hS]; ring
  linarith

/-- Gromov hyperbolicity of `HypSpace N` with explicit universal constant `Δ = 8`. -/
theorem hypDist_four_point {N : ℕ} (a b c d : HypSpace N) :
    dist a b + dist c d ≤ max (dist a c + dist b d) (dist a d + dist b c) + 8 := by
  by_cases hab : dist a b ≤ 2
  · have h1 : dist c d ≤ dist a d + dist b c + dist a b := by
      have t1 : dist c d ≤ dist c b + dist b a + dist a d := by
        linarith [dist_triangle c b a, dist_triangle c a d]
      rw [dist_comm c b, dist_comm b a] at t1; linarith
    linarith [le_max_right (dist a c + dist b d) (dist a d + dist b c)]
  by_cases hcd : dist c d ≤ 2
  · have h1 : dist a b ≤ dist a c + dist b d + dist c d := by
      have t1 : dist a b ≤ dist a c + dist c d + dist d b := by
        linarith [dist_triangle a c d, dist_triangle a d b]
      rw [dist_comm d b] at t1; linarith
    linarith [le_max_left (dist a c + dist b d) (dist a d + dist b c)]
  push Not at hab hcd
  have hsinh_lb : ∀ t : ℝ, 2 < t → Real.exp (t / 2) / 4 ≤ Real.sinh (t / 2) := fun t ht => by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-(t / 2)) ≤ Real.exp (t / 2) / 2 := by
      rw [Real.exp_neg]
      have he : 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
      have hepos : 0 < Real.exp (t / 2) := Real.exp_pos _
      rw [le_div_iff₀ (by positivity)]
      calc (Real.exp (t / 2))⁻¹ * 2 ≤ (Real.exp (t / 2))⁻¹ * Real.exp (t / 2) := by gcongr
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hepos)
        _ ≤ Real.exp (t / 2) := by linarith
    linarith
  have hsinh_ub : ∀ t : ℝ, 0 ≤ t → Real.sinh (t / 2) ≤ Real.exp (t / 2) / 2 := fun t _ => by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (-(t / 2))]
  have hpt := hyp_sinh_ptolemy a b c d
  have hL : Real.exp ((dist a b + dist c d) / 2) / 16 ≤
      Real.sinh (dist a b / 2) * Real.sinh (dist c d / 2) := by
    have := mul_le_mul (hsinh_lb _ hab) (hsinh_lb _ hcd) (by positivity)
      (sinh_nonneg_of_nonneg (by linarith))
    rw [show (dist a b + dist c d) / 2 = dist a b / 2 + dist c d / 2 by ring, Real.exp_add]
    linarith
  set M := max (dist a c + dist b d) (dist a d + dist b c)
  have hR1 : Real.sinh (dist a c / 2) * Real.sinh (dist b d / 2) ≤ Real.exp (M / 2) / 4 := by
    have h1 := mul_le_mul (hsinh_ub (dist a c) dist_nonneg) (hsinh_ub (dist b d) dist_nonneg)
      (sinh_nonneg_of_nonneg (by positivity)) (by positivity)
    have hexp : Real.exp (dist a c / 2) * Real.exp (dist b d / 2) ≤ Real.exp (M / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [le_max_left (dist a c + dist b d) (dist a d + dist b c)])
    linarith
  have hR2 : Real.sinh (dist a d / 2) * Real.sinh (dist b c / 2) ≤ Real.exp (M / 2) / 4 := by
    have h1 := mul_le_mul (hsinh_ub (dist a d) dist_nonneg) (hsinh_ub (dist b c) dist_nonneg)
      (sinh_nonneg_of_nonneg (by positivity)) (by positivity)
    have hexp : Real.exp (dist a d / 2) * Real.exp (dist b c / 2) ≤ Real.exp (M / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [le_max_right (dist a c + dist b d) (dist a d + dist b c)])
    linarith
  have hineq : Real.exp ((dist a b + dist c d) / 2) ≤ Real.exp (M / 2 + 4) := by
    have h8 : (8 : ℝ) ≤ Real.exp 4 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      have h2 : (4 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
      nlinarith
    rw [Real.exp_add]
    have hexp_pos : 0 < Real.exp (M / 2) := Real.exp_pos _
    nlinarith
  have hlog := Real.exp_le_exp.mp hineq
  linarith

/-! ## Tangent-space exponential map at the origin and infinitesimal Euclidean limit -/

/-- Exponential map `exp_o : ℝ^N → HypSpace N` at `hypOrigin N`:
`exp_o u = (cosh ‖u‖, (sinh ‖u‖ / ‖u‖) · u)`. -/
noncomputable def hypExp {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) : HypSpace N where
  val := fun k => Fin.cases (Real.cosh ‖u‖) (fun i =>
    if ‖u‖ = 0 then 0 else (Real.sinh ‖u‖ / ‖u‖) * u i) k
  pos := by simp only [Fin.cases_zero]; exact Real.cosh_pos _
  norm_eq := by
    unfold spatialNormSq
    simp only [Fin.cases_zero, Fin.cases_succ]
    by_cases h0 : ‖u‖ = 0
    · simp only [h0, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero,
        Real.cosh_zero]; norm_num
    · simp only [h0, ↓reduceIte]
      have hsum : ∑ i : Fin N, (Real.sinh ‖u‖ / ‖u‖ * u i) ^ 2 = Real.sinh ‖u‖ ^ 2 := by
        have h1 : ∑ i : Fin N, (Real.sinh ‖u‖ / ‖u‖ * u i) ^ 2 =
            (Real.sinh ‖u‖ / ‖u‖) ^ 2 * ∑ i : Fin N, u i ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        have hnu : ∑ i : Fin N, u i ^ 2 = ‖u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ => by simp only [Real.norm_eq_abs, sq_abs]
        rw [h1, hnu]; field_simp [h0]
      rw [hsum]; exact Real.cosh_sq_sub_sinh_sq ‖u‖

theorem hypDist_origin_hypExp {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    dist (hypOrigin N) (hypExp u) = ‖u‖ := by
  rw [hypSpace_dist_eq]
  have hin : hypInner (hypOrigin N).val (hypExp u).val = Real.cosh ‖u‖ := by
    unfold hypInner hypOrigin hypExp; simp
  rw [hin, arcosh_cosh (norm_nonneg u)]

/-- Inverse exponential map `log_o : HypSpace N → ℝ^N` at `hypOrigin N`. -/
noncomputable def hypLog {N : ℕ} (x : HypSpace N) : EuclideanSpace ℝ (Fin N) :=
  let r := dist (hypOrigin N) x
  WithLp.toLp 2 (fun i : Fin N =>
    if r = 0 then 0 else (r / Real.sinh r) * x.val i.succ)

theorem norm_hypLog {N : ℕ} (x : HypSpace N) : ‖hypLog x‖ = dist (hypOrigin N) x := by
  set r := dist (hypOrigin N) x with hr_def
  have hr : 0 ≤ r := dist_nonneg
  have hcosh : Real.cosh r = x.val 0 := by
    have hin : hypInner (hypOrigin N).val x.val = x.val 0 := by unfold hypInner hypOrigin; simp
    rw [hr_def, hypSpace_dist_eq, cosh_arcosh (hypInner_ge_one _ _), hin]
  by_cases hr0 : r = 0
  · have hzero : hypLog x = 0 := by ext i; simp [hypLog, ← hr_def, hr0]
    rw [hzero, norm_zero, hr0]
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hshpos : 0 < Real.sinh r := sinh_pos_of_pos hrpos
    have hsp : ∑ i : Fin N, x.val i.succ ^ 2 = Real.sinh r ^ 2 := by
      have h1 := x.norm_eq; unfold spatialNormSq at h1
      have h2 := Real.cosh_sq_sub_sinh_sq r
      rw [hcosh] at h2; linarith
    have hsq : ‖hypLog x‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ i : Fin N, ‖(hypLog x) i‖ ^ 2 =
          (r / Real.sinh r) ^ 2 * ∑ i : Fin N, x.val i.succ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hypLog, ← hr_def, hr0, ↓reduceIte, Real.norm_eq_abs, sq_abs]
        ring
      rw [h1, hsp]; field_simp [ne_of_gt hshpos]
    nlinarith [norm_nonneg (hypLog x)]

theorem hypExp_hypLog {N : ℕ} (x : HypSpace N) : hypExp (hypLog x) = x := by
  set r := dist (hypOrigin N) x with hr_def
  have hnorm : ‖hypLog x‖ = r := norm_hypLog x
  have hcosh : Real.cosh r = x.val 0 := by
    have hin : hypInner (hypOrigin N).val x.val = x.val 0 := by unfold hypInner hypOrigin; simp
    rw [hr_def, hypSpace_dist_eq, cosh_arcosh (hypInner_ge_one _ _), hin]
  ext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp [hypExp, hnorm, hcosh]
  · simp only [hypExp, Fin.cases_succ, hnorm]
    by_cases hr0 : r = 0
    · have hxo : x = hypOrigin N := (dist_eq_zero.mp (hr_def ▸ hr0)).symm
      subst hxo; simp [hypOrigin, hr0]
    · have hshpos : 0 < Real.sinh r := sinh_pos_of_pos (lt_of_le_of_ne dist_nonneg (Ne.symm hr0))
      simp only [hr0, ↓reduceIte, hypLog, ← hr_def]
      field_simp [hr0, ne_of_gt hshpos]

/-- Helper for `hypDist_exp_scale_bound`: `cosh d ≤ 1 + d^2/2 + d^4` for `0 ≤ d ≤ 2`. -/
theorem cosh_le_taylor_two {d : ℝ} (hd0 : 0 ≤ d) (hd2 : d ≤ 2) :
    Real.cosh d ≤ 1 + d ^ 2 / 2 + d ^ 4 := by
  have hhalf := cosh_taylor_err (t := d / 2) (by linarith) (by linarith)
  rw [abs_le] at hhalf
  have hdouble : Real.cosh d = 2 * Real.cosh (d / 2) ^ 2 - 1 := by
    have h1 := Real.cosh_two_mul (d / 2)
    rw [show 2 * (d / 2) = d by ring] at h1
    have h2 := Real.cosh_sq_sub_sinh_sq (d / 2)
    linarith
  have hle : Real.cosh (d / 2) ≤ 1 + (d / 2) ^ 2 / 2 + (d / 2) ^ 4 := by linarith
  have hnn : 0 ≤ Real.cosh (d / 2) := le_of_lt (Real.cosh_pos _)
  have hsq : Real.cosh (d / 2) ^ 2 ≤ (1 + (d / 2) ^ 2 / 2 + (d / 2) ^ 4) ^ 2 := by nlinarith
  have hd_sq : d ^ 2 ≤ 4 := by nlinarith
  have hd4 : 0 ≤ d ^ 4 := by positivity
  have hd4_le : d ^ 4 ≤ 16 := by nlinarith
  rw [hdouble]
  have hpoly : 2 * (1 + (d / 2) ^ 2 / 2 + (d / 2) ^ 4) ^ 2 - 1 =
      1 + d ^ 2 / 2 + d ^ 4 * (9 / 32 + d ^ 2 / 32 + d ^ 4 / 128) := by ring
  have hcoef : 9 / 32 + d ^ 2 / 32 + d ^ 4 / 128 ≤ 1 := by linarith
  nlinarith

theorem abs_sub_le_of_sq_sub_le {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (h : |x ^ 2 - y ^ 2| ≤ r ^ 2) : |x - y| ≤ r := by
  have h1 : (x - y) ^ 2 ≤ |x ^ 2 - y ^ 2| := by
    rcases le_total x y with hle | hle
    · rw [abs_of_nonpos (by nlinarith)]; nlinarith
    · rw [abs_of_nonneg (by nlinarith)]; nlinarith
  have h2 : (x - y) ^ 2 ≤ r ^ 2 := h1.trans h
  rw [abs_le]
  constructor <;> nlinarith

theorem hypInner_exp_scale_approx {N : ℕ} {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (u v : EuclideanSpace ℝ (Fin N)) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |(hypInner (hypExp (c • u)).val (hypExp (c • v)).val - 1) - c ^ 2 * ‖u - v‖ ^ 2 / 2| ≤ 8 * c ^ 4 := by
  set a := c * ‖u‖
  set b := c * ‖v‖
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by nlinarith [norm_nonneg u]
  have hb0 : 0 ≤ b := by positivity
  have hb1 : b ≤ 1 := by nlinarith [norm_nonneg v]
  have hnu : ‖c • u‖ = a := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0]
  have hnv : ‖c • v‖ = b := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0]
  have hinner_eq : hypInner (hypExp (c • u)).val (hypExp (c • v)).val =
      Real.cosh a * Real.cosh b -
        (if a = 0 then 0 else Real.sinh a / a) * (if b = 0 then 0 else Real.sinh b / b) *
          (c ^ 2 * inner ℝ u v) := by
    unfold hypInner hypExp
    simp only [Fin.cases_zero, Fin.cases_succ, hnu, hnv, PiLp.smul_apply, smul_eq_mul]
    congr 1
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · simp only [ha, hb, ↓reduceIte]
        have hdot : ∑ i : Fin N, u i * v i = inner ℝ u v := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [dotProduct, star_trivial]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [← hdot, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
  have hfac_err : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |(if t = 0 then 1 else Real.sinh t / t) - 1| ≤ t ^ 2 := by
    intro t ht0 ht1
    by_cases ht : t = 0
    · simp [ht]
    · simp only [ht, ↓reduceIte]
      have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      rw [show Real.sinh t / t - 1 = (Real.sinh t - t) / t by field_simp [ht],
        abs_div, abs_of_pos htpos, div_le_iff₀ htpos]
      have hst := sinh_taylor_err ht0 ht1
      linarith [show t ^ 2 * t = t ^ 3 by ring]
  have hnorm_sub : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := norm_sub_sq_real u v
  have hcs_uv : |inner ℝ u v| ≤ 1 := by
    calc |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      _ ≤ 1 * 1 := mul_le_mul hu hv (norm_nonneg v) (by norm_num)
      _ = 1 := one_mul 1
  set ea := Real.cosh a - (1 + a ^ 2 / 2)
  set eb := Real.cosh b - (1 + b ^ 2 / 2)
  have ha2 : a ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ ha0 (by nlinarith) 2
  have hb2 : b ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hb0 (by nlinarith) 2
  have ha4 : a ^ 4 ≤ c ^ 4 := pow_le_pow_left₀ ha0 (by nlinarith) 4
  have hb4 : b ^ 4 ≤ c ^ 4 := pow_le_pow_left₀ hb0 (by nlinarith) 4
  have hea : |ea| ≤ c ^ 4 := (cosh_taylor_err ha0 ha1).trans ha4
  have heb : |eb| ≤ c ^ 4 := (cosh_taylor_err hb0 hb1).trans hb4
  set pa := if a = 0 then (1 : ℝ) else Real.sinh a / a
  set pb := if b = 0 then (1 : ℝ) else Real.sinh b / b
  have hpa : |pa - 1| ≤ c ^ 2 := (hfac_err a ha0 ha1).trans ha2
  have hpb : |pb - 1| ≤ c ^ 2 := (hfac_err b hb0 hb1).trans hb2
  have hprod_eq : (if a = 0 then 0 else Real.sinh a / a) * (if b = 0 then 0 else Real.sinh b / b) *
      (c ^ 2 * inner ℝ u v) = pa * pb * (c ^ 2 * inner ℝ u v) := by
    by_cases ha : a = 0
    · have hu0 : u = 0 := norm_eq_zero.mp (by nlinarith)
      simp [ha, hu0]
    · by_cases hb : b = 0
      · have hv0 : v = 0 := norm_eq_zero.mp (by nlinarith)
        simp [hb, hv0]
      · simp [pa, pb, ha, hb]
  rw [hinner_eq, hprod_eq, hnorm_sub]
  have hca : Real.cosh a = 1 + a ^ 2 / 2 + ea := by dsimp [ea]; ring
  have hcb : Real.cosh b = 1 + b ^ 2 / 2 + eb := by dsimp [eb]; ring
  rw [hca, hcb]
  have hid :
      (1 + a ^ 2 / 2 + ea) * (1 + b ^ 2 / 2 + eb) - pa * pb * (c ^ 2 * inner ℝ u v) - 1 -
        c ^ 2 * (‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2) / 2 =
      a ^ 2 * b ^ 2 / 4 + ea * (1 + b ^ 2 / 2) + eb * (1 + a ^ 2 / 2) + ea * eb -
        ((pa - 1) + (pb - 1) + (pa - 1) * (pb - 1)) * (c ^ 2 * inner ℝ u v) := by
    dsimp [a, b]; ring
  rw [hid]
  have hc2_le1 : c ^ 2 ≤ 1 := by nlinarith
  have hc4_nn : 0 ≤ c ^ 4 := by positivity
  have hc4_le1 : c ^ 4 ≤ 1 := by
    have : c ^ 2 * c ^ 2 ≤ 1 * 1 := mul_le_mul hc2_le1 hc2_le1 (sq_nonneg c) (by norm_num)
    linarith [show c ^ 2 * c ^ 2 = c ^ 4 by ring]
  have h1 : |a ^ 2 * b ^ 2 / 4| ≤ c ^ 4 / 4 := by
    rw [abs_of_nonneg (by positivity)]
    have hprod : a ^ 2 * b ^ 2 ≤ c ^ 2 * c ^ 2 := mul_le_mul ha2 hb2 (sq_nonneg b) (sq_nonneg c)
    linarith [show c ^ 2 * c ^ 2 = c ^ 4 by ring]
  have h2 : |ea * (1 + b ^ 2 / 2)| ≤ 3 / 2 * c ^ 4 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 + b ^ 2 / 2 by positivity)]
    calc |ea| * (1 + b ^ 2 / 2) ≤ c ^ 4 * (1 + 1 / 2) :=
          mul_le_mul hea (by linarith) (by positivity) hc4_nn
      _ = 3 / 2 * c ^ 4 := by ring
  have h3 : |eb * (1 + a ^ 2 / 2)| ≤ 3 / 2 * c ^ 4 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 + a ^ 2 / 2 by positivity)]
    calc |eb| * (1 + a ^ 2 / 2) ≤ c ^ 4 * (1 + 1 / 2) :=
          mul_le_mul heb (by linarith) (by positivity) hc4_nn
      _ = 3 / 2 * c ^ 4 := by ring
  have h4 : |ea * eb| ≤ c ^ 4 := by
    rw [abs_mul]
    calc |ea| * |eb| ≤ c ^ 4 * c ^ 4 := mul_le_mul hea heb (abs_nonneg _) hc4_nn
      _ ≤ c ^ 4 * 1 := mul_le_mul_of_nonneg_left hc4_le1 hc4_nn
      _ = c ^ 4 := mul_one _
  have h5 : |((pa - 1) + (pb - 1) + (pa - 1) * (pb - 1)) * (c ^ 2 * inner ℝ u v)| ≤ 3 * c ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg c)]
    have hsum3 : |(pa - 1) + (pb - 1) + (pa - 1) * (pb - 1)| ≤ 3 * c ^ 2 := by
      have hpp : |(pa - 1) * (pb - 1)| ≤ c ^ 2 := by
        rw [abs_mul]
        calc |pa - 1| * |pb - 1| ≤ c ^ 2 * c ^ 2 := mul_le_mul hpa hpb (abs_nonneg _) (sq_nonneg c)
          _ ≤ c ^ 2 * 1 := mul_le_mul_of_nonneg_left hc2_le1 (sq_nonneg c)
          _ = c ^ 2 := mul_one _
      calc |(pa - 1) + (pb - 1) + (pa - 1) * (pb - 1)|
          ≤ |(pa - 1) + (pb - 1)| + |(pa - 1) * (pb - 1)| := abs_add_le _ _
        _ ≤ |pa - 1| + |pb - 1| + |(pa - 1) * (pb - 1)| := by linarith [abs_add_le (pa - 1) (pb - 1)]
        _ ≤ 3 * c ^ 2 := by linarith
    calc |(pa - 1) + (pb - 1) + (pa - 1) * (pb - 1)| * (c ^ 2 * |inner ℝ u v|)
        ≤ (3 * c ^ 2) * (c ^ 2 * 1) :=
          mul_le_mul hsum3 (mul_le_mul_of_nonneg_left hcs_uv (sq_nonneg c)) (by positivity) (by positivity)
      _ = 3 * c ^ 4 := by ring
  calc |a ^ 2 * b ^ 2 / 4 + ea * (1 + b ^ 2 / 2) + eb * (1 + a ^ 2 / 2) + ea * eb -
          ((pa - 1) + (pb - 1) + (pa - 1) * (pb - 1)) * (c ^ 2 * inner ℝ u v)|
      ≤ |a ^ 2 * b ^ 2 / 4 + ea * (1 + b ^ 2 / 2) + eb * (1 + a ^ 2 / 2) + ea * eb| +
        |((pa - 1) + (pb - 1) + (pa - 1) * (pb - 1)) * (c ^ 2 * inner ℝ u v)| := abs_sub _ _
    _ ≤ |a ^ 2 * b ^ 2 / 4| + |ea * (1 + b ^ 2 / 2)| + |eb * (1 + a ^ 2 / 2)| + |ea * eb| +
        |((pa - 1) + (pb - 1) + (pa - 1) * (pb - 1)) * (c ^ 2 * inner ℝ u v)| := by
          linarith [abs_add_le (a ^ 2 * b ^ 2 / 4 + ea * (1 + b ^ 2 / 2) + eb * (1 + a ^ 2 / 2)) (ea * eb),
            abs_add_le (a ^ 2 * b ^ 2 / 4 + ea * (1 + b ^ 2 / 2)) (eb * (1 + a ^ 2 / 2)),
            abs_add_le (a ^ 2 * b ^ 2 / 4) (ea * (1 + b ^ 2 / 2))]
    _ ≤ 8 * c ^ 4 := by linarith

/-- Explicit quantitative bound for rescaled hyperbolic distance near the origin:
for `0 < c ≤ 1` and `‖u‖, ‖v‖ ≤ 1`,
`|(dist (hypExp (c • u)) (hypExp (c • v))) / c - ‖u - v‖| ≤ 10 * c`. -/
theorem hypDist_exp_scale_bound {N : ℕ} {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (u v : EuclideanSpace ℝ (Fin N)) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |dist (hypExp (c • u)) (hypExp (c • v)) / c - ‖u - v‖| ≤ 10 * c := by
  have hinner_approx := hypInner_exp_scale_approx hc0 hc1 u v hu hv
  set d := dist (hypExp (c • u)) (hypExp (c • v))
  have hd0 : 0 ≤ d := dist_nonneg
  have hnu : ‖c • u‖ = c * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0]
  have hnv : ‖c • v‖ = c * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0]
  have hd_le : d ≤ 2 * c := by
    calc d ≤ dist (hypExp (c • u)) (hypOrigin N) + dist (hypOrigin N) (hypExp (c • v)) :=
          dist_triangle _ _ _
      _ = ‖c • u‖ + ‖c • v‖ := by rw [dist_comm _ (hypOrigin N), hypDist_origin_hypExp, hypDist_origin_hypExp]
      _ = c * ‖u‖ + c * ‖v‖ := by rw [hnu, hnv]
      _ ≤ 2 * c := by nlinarith
  have hcosh_d : Real.cosh d = hypInner (hypExp (c • u)).val (hypExp (c • v)).val :=
    cosh_arcosh (hypInner_ge_one _ _)
  have hcosh_d_lb : 1 + d ^ 2 / 2 ≤ Real.cosh d := one_add_sq_div_two_le_cosh d
  have hcosh_d_ub : Real.cosh d ≤ 1 + d ^ 2 / 2 + d ^ 4 := cosh_le_taylor_two hd0 (by linarith)
  have hd_sq_diff : |d ^ 2 - c ^ 2 * ‖u - v‖ ^ 2| ≤ 48 * c ^ 4 := by
    rw [← hcosh_d] at hinner_approx
    rw [abs_le] at hinner_approx ⊢
    have hd4 : d ^ 4 ≤ 16 * c ^ 4 := by
      have := pow_le_pow_left₀ hd0 hd_le 4
      linarith [show (2 * c) ^ 4 = 16 * c ^ 4 by ring]
    constructor <;> linarith
  have hdiv : |(d / c) ^ 2 - ‖u - v‖ ^ 2| ≤ (10 * c) ^ 2 := by
    have h1 : (d / c) ^ 2 - ‖u - v‖ ^ 2 = (d ^ 2 - c ^ 2 * ‖u - v‖ ^ 2) / c ^ 2 := by
      field_simp [ne_of_gt hc0]
    rw [h1, abs_div, abs_of_pos (sq_pos_of_pos hc0), div_le_iff₀ (sq_pos_of_pos hc0)]
    have hc4 : 0 ≤ c ^ 4 := by positivity
    linarith [show (10 * c) ^ 2 * c ^ 2 = 100 * c ^ 4 by ring]
  exact abs_sub_le_of_sq_sub_le (by positivity) (norm_nonneg _) (by positivity) hdiv

/-! ## Lorentz transformations `O^+(N, 1)` -/

/-- A Lorentz linear equivalence on `ℝ^{N+1}` preserving `hypInner` and with `|det| = 1`. -/
structure LorentzEquiv (N : ℕ) where
  toLinearEquiv : (Fin (N + 1) → ℝ) ≃ₗ[ℝ] (Fin (N + 1) → ℝ)
  preserves_inner : ∀ x y, hypInner (toLinearEquiv x) (toLinearEquiv y) = hypInner x y
  preserves_pos : ∀ x : HypSpace N, 0 < toLinearEquiv x.val 0

theorem LorentzEquiv.abs_det_eq_one {N : ℕ} (T : LorentzEquiv N) :
    |LinearMap.det T.toLinearEquiv.toLinearMap| = 1 := by
  let J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    Matrix.diagonal (fun k => if k = 0 then (1 : ℝ) else -1)
  let M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := LinearMap.toMatrix' T.toLinearEquiv.toLinearMap
  have hquad : ∀ x y : Fin (N + 1) → ℝ, dotProduct x (J.mulVec y) = hypInner x y := by
    intro x y
    unfold hypInner J
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [Matrix.mulVec_diagonal, ↓reduceIte, one_mul, Fin.succ_ne_zero, neg_mul, mul_neg,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  have hMTJM : Mᵀ * J * M = J := by
    ext i j
    let ei : Fin (N + 1) → ℝ := Pi.single i 1
    let ej : Fin (N + 1) → ℝ := Pi.single j 1
    have hL : (Mᵀ * J * M) i j = dotProduct (M.mulVec ei) (J.mulVec (M.mulVec ej)) := by
      have h1 : dotProduct (M.mulVec ei) (J.mulVec (M.mulVec ej)) =
          dotProduct ei (Mᵀ.mulVec (J.mulVec (M.mulVec ej))) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      rw [h1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dotProduct, Finset.sum_eq_single i]
      · simp [ei, ej, Matrix.mulVec_single, Matrix.mul_assoc]
      · intro k _ hki; simp [ei, Pi.single_eq_of_ne hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hR : J i j = dotProduct ei (J.mulVec ej) := by
      rw [dotProduct, Finset.sum_eq_single i]
      · simp [ei, ej, Matrix.mulVec_single]
      · intro k _ hki; simp [ei, Pi.single_eq_of_ne hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hL, hR, hquad, hquad]
    have hMi : M.mulVec ei = T.toLinearEquiv ei :=
      LinearMap.toMatrix'_mulVec T.toLinearEquiv.toLinearMap ei
    have hMj : M.mulVec ej = T.toLinearEquiv ej :=
      LinearMap.toMatrix'_mulVec T.toLinearEquiv.toLinearMap ej
    rw [hMi, hMj]
    exact T.preserves_inner ei ej
  have hdetJ : J.det ≠ 0 := by
    dsimp [J]; rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by split_ifs <;> norm_num
  have hdet : M.det ^ 2 * J.det = J.det := by
    have := congrArg Matrix.det hMTJM
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
    linarith
  have hsq : M.det ^ 2 = 1 := mul_right_cancel₀ hdetJ (by linarith)
  rw [← LinearMap.det_toMatrix' T.toLinearEquiv.toLinearMap]
  change |M.det| = 1
  have habs : |M.det| ^ 2 = 1 := by rw [sq_abs, hsq]
  nlinarith [abs_nonneg M.det]

/-- Build a `LorentzEquiv N` from a `hypInner`-orthonormal basis `e : Fin (N + 1) → Fin (N + 1) → ℝ`. -/
noncomputable def lorentzOfFrame {N : ℕ} (e : Fin (N + 1) → Fin (N + 1) → ℝ)
    (he0 : 0 < e 0 0) (h00 : hypInner (e 0) (e 0) = 1)
    (h0i : ∀ i : Fin N, hypInner (e 0) (e i.succ) = 0)
    (hij : ∀ i j : Fin N, hypInner (e i.succ) (e j.succ) = if i = j then -1 else 0) :
    LorentzEquiv N := by
  let f : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) :=
    { toFun := fun c => ∑ k : Fin (N + 1), c k • e k
      map_add' := fun a b => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  have hpres : ∀ a b : Fin (N + 1) → ℝ, hypInner (f a) (f b) = hypInner a b := by
    intro a b
    have hlinL : ∀ (s : Finset (Fin (N + 1))) (g : Fin (N + 1) → Fin (N + 1) → ℝ) (y : Fin (N + 1) → ℝ),
        hypInner (∑ k ∈ s, g k) y = ∑ k ∈ s, hypInner (g k) y := by
      intro s g y
      classical
      induction s using Finset.induction_on with
      | empty => unfold hypInner; simp
      | insert k s hk ih =>
        rw [Finset.sum_insert hk, hypInner_add_left, Finset.sum_insert hk, ih]
    have hlinR : ∀ (x : Fin (N + 1) → ℝ) (s : Finset (Fin (N + 1))) (g : Fin (N + 1) → Fin (N + 1) → ℝ),
        hypInner x (∑ k ∈ s, g k) = ∑ k ∈ s, hypInner x (g k) := fun x s g => by
      rw [hypInner_comm, hlinL]; exact Finset.sum_congr rfl fun k _ => hypInner_comm _ _
    change hypInner (∑ k, a k • e k) (∑ l, b l • e l) = hypInner a b
    rw [hlinL]
    simp_rw [hlinR, hypInner_smul_left, hypInner_smul_right]
    rw [Fin.sum_univ_succ]
    have hfirst : ∑ l : Fin (N + 1), a 0 * (b l * hypInner (e 0) (e l)) = a 0 * b 0 := by
      rw [Fin.sum_univ_succ, h00]
      simp only [mul_one, h0i, mul_zero, Finset.sum_const_zero, add_zero]
    have hrest : ∑ i : Fin N, ∑ l : Fin (N + 1), a i.succ * (b l * hypInner (e i.succ) (e l)) =
        -(∑ i : Fin N, a i.succ * b i.succ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_succ, hypInner_comm (e i.succ) (e 0), h0i i]
      simp only [mul_zero, zero_add]
      rw [Finset.sum_eq_single i]
      · rw [hij i i]; simp only [↓reduceIte]; ring
      · intro j _ hji; rw [hij i j, ite_eq_right (Ne.symm hji)]; ring
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hfirst, hrest]; unfold hypInner; ring
  have hinj : Function.Injective f := by
    intro a b hab
    have hsub : f (a - b) = 0 := by rw [map_sub, hab, sub_self]
    funext k
    let ek : Fin (N + 1) → ℝ := Pi.single k 1
    have h0 : hypInner (a - b) ek = 0 := by
      rw [← hpres, hsub]; unfold hypInner; simp
    refine Fin.cases ?_ (fun i => ?_) k
    · have h0' : hypInner (a - b) (Pi.single 0 1 : Fin (N + 1) → ℝ) = a 0 - b 0 := by
        unfold hypInner
        have hz : ∑ i : Fin N, (a - b) i.succ * (Pi.single 0 1 : Fin (N + 1) → ℝ) i.succ = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i)]; ring
        rw [hz, Pi.single_eq_same]; simp
      have h0_0 : hypInner (a - b) (Pi.single 0 1 : Fin (N + 1) → ℝ) = 0 := by
        rw [← hpres, hsub]; unfold hypInner; simp
      linarith
    · have h0' : hypInner (a - b) (Pi.single i.succ 1 : Fin (N + 1) → ℝ) = -(a i.succ - b i.succ) := by
        unfold hypInner
        rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm, mul_zero, zero_sub]
        rw [Finset.sum_eq_single i]
        · rw [Pi.single_eq_same]; simp
        · intro j _ hji; rw [Pi.single_eq_of_ne (Fin.succ_injective _ |>.ne hji)]; ring
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have h0_i : hypInner (a - b) (Pi.single i.succ 1 : Fin (N + 1) → ℝ) = 0 := by
        rw [← hpres, hsub]; unfold hypInner; simp
      linarith
  let eEquiv : (Fin (N + 1) → ℝ) ≃ₗ[ℝ] (Fin (N + 1) → ℝ) :=
    LinearEquiv.ofBijective f ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨eEquiv, hpres, fun x => ?_⟩
  have h1 : hypInner (f x.val) (f x.val) = 1 := by rw [hpres]; exact hypSpace_self_inner x
  have h2 : hypInner (f x.val) (e 0) = x.val 0 := by
    let e0v : Fin (N + 1) → ℝ := Pi.single 0 1
    have he0_eq : e 0 = f e0v := by
      change e 0 = ∑ k, e0v k • e k
      rw [Finset.sum_eq_single 0]
      · simp [e0v]
      · intro k _ hk; simp [e0v, Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ 0) h
    rw [he0_eq, hpres]; unfold hypInner
    have hz : ∑ i : Fin N, x.val i.succ * e0v i.succ = 0 :=
      Finset.sum_eq_zero fun i _ => by simp only [e0v, Pi.single_eq_of_ne (Fin.succ_ne_zero i), mul_zero]
    rw [hz]; simp [e0v]
  have hx0 : 0 < x.val 0 := x.pos
  by_contra hle
  push Not at hle
  have hfx_sq : (f x.val 0) ^ 2 - spatialNormSq (f x.val) = 1 := by
    unfold hypInner at h1; unfold spatialNormSq
    have hsq : ∑ i : Fin N, f x.val i.succ * f x.val i.succ = ∑ i : Fin N, f x.val i.succ ^ 2 :=
      Finset.sum_congr rfl fun i _ => (sq _).symm
    rw [hsq] at h1; linarith
  have he0_sq : (e 0 0) ^ 2 - spatialNormSq (e 0) = 1 := by
    unfold hypInner at h00; unfold spatialNormSq
    have hsq : ∑ i : Fin N, e 0 i.succ * e 0 i.succ = ∑ i : Fin N, e 0 i.succ ^ 2 :=
      Finset.sum_congr rfl fun i _ => (sq _).symm
    rw [hsq] at h00; linarith
  have hneg : 0 < (-f x.val) 0 := by
    have hne : f x.val 0 ≠ 0 := by nlinarith [spatialNormSq_nonneg (f x.val)]
    simp; exact lt_of_le_of_ne hle hne
  let yneg : HypSpace N := ⟨-f x.val, hneg, by
    unfold spatialNormSq at hfx_sq ⊢
    simp [hfx_sq]⟩
  let ye0 : HypSpace N := ⟨e 0, he0, he0_sq⟩
  have hge1 : 1 ≤ hypInner yneg.val ye0.val := hypInner_ge_one yneg ye0
  have hneg_in : hypInner yneg.val ye0.val = -hypInner (f x.val) (e 0) := by
    dsimp [yneg, ye0]; unfold hypInner; simp [Finset.sum_neg_distrib]; ring
  linarith

/-- Lorentz boost sending `(1, 0, …, 0)` to any `x ∈ HypSpace N`. -/
noncomputable def lorentzBoostTo {N : ℕ} (x : HypSpace N) : LorentzEquiv N := by
  let x0 := x.val 0
  have hx0 : 1 ≤ x0 := hypSpace_x0_ge_one x
  have hdenom : 0 < x0 + 1 := by linarith
  let e : Fin (N + 1) → Fin (N + 1) → ℝ := fun k =>
    Fin.cases x.val (fun i => fun m =>
      Fin.cases (x.val i.succ) (fun j =>
        (if i = j then (1 : ℝ) else 0) + x.val i.succ * x.val j.succ / (x0 + 1)) m) k
  have hxsp : ∑ j : Fin N, x.val j.succ ^ 2 = x0 ^ 2 - 1 := by
    have := x.norm_eq; unfold spatialNormSq at this; linarith
  refine lorentzOfFrame e x.pos (hypSpace_self_inner x) (fun i => ?_) (fun i j => ?_)
  · unfold hypInner e
    simp only [Fin.cases_zero, Fin.cases_succ]
    have hsum : ∑ j : Fin N, x.val j.succ * ((if i = j then 1 else 0) + x.val i.succ * x.val j.succ / (x0 + 1)) =
        x.val i.succ + x.val i.succ / (x0 + 1) * ∑ j : Fin N, x.val j.succ ^ 2 := by
      have h1 : ∀ j : Fin N,
          x.val j.succ * ((if i = j then 1 else 0) + x.val i.succ * x.val j.succ / (x0 + 1)) =
          (if i = j then x.val j.succ else 0) + (x.val i.succ / (x0 + 1)) * x.val j.succ ^ 2 := fun j => by
        split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    rw [hsum, hxsp]
    field_simp [ne_of_gt hdenom]; ring
  · unfold hypInner e
    simp only [Fin.cases_zero, Fin.cases_succ]
    have hsum : ∑ m : Fin N,
        ((if i = m then (1 : ℝ) else 0) + x.val i.succ * x.val m.succ / (x0 + 1)) *
        ((if j = m then (1 : ℝ) else 0) + x.val j.succ * x.val m.succ / (x0 + 1)) =
        (if i = j then 1 else 0) +
        2 * x.val i.succ * x.val j.succ / (x0 + 1) +
        x.val i.succ * x.val j.succ / (x0 + 1) ^ 2 * ∑ m : Fin N, x.val m.succ ^ 2 := by
      have h1 : ∀ m : Fin N,
          ((if i = m then (1 : ℝ) else 0) + x.val i.succ * x.val m.succ / (x0 + 1)) *
          ((if j = m then (1 : ℝ) else 0) + x.val j.succ * x.val m.succ / (x0 + 1)) =
          (if i = m ∧ j = m then 1 else 0) +
          (if i = m then x.val j.succ * x.val m.succ / (x0 + 1) else 0) +
          (if j = m then x.val i.succ * x.val m.succ / (x0 + 1) else 0) +
          (x.val i.succ * x.val j.succ / (x0 + 1) ^ 2) * x.val m.succ ^ 2 := fun m => by
        by_cases hi : i = m <;> by_cases hj : j = m <;>
          simp only [hi, hj, and_self, and_false, false_and, ↓reduceIte] <;>
          field_simp [ne_of_gt hdenom] <;> ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hs1 : ∑ m : Fin N, (if i = m ∧ j = m then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
        by_cases hij : i = j
        · subst hij; simp
        · simp only [hij, ↓reduceIte]
          exact Finset.sum_eq_zero fun m _ => by
            split_ifs with h; exact absurd (h.1.trans h.2.symm) hij; rfl
      rw [hs1]; simp; ring
    rw [hsum, hxsp]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; field_simp [ne_of_gt hdenom]; ring
    · simp only [hij, ↓reduceIte]; field_simp [ne_of_gt hdenom]; ring

theorem lorentzBoostTo_origin {N : ℕ} (x : HypSpace N) :
    (lorentzBoostTo x).toLinearEquiv (hypOrigin N).val = x.val := by
  change ∑ k : Fin (N + 1), (hypOrigin N).val k • _ = x.val
  rw [Finset.sum_eq_single 0]
  · simp [hypOrigin]
  · intro k _ hk; simp [hypOrigin, hk]
  · intro h; exact absurd (Finset.mem_univ 0) h

/-- Explicit `LorentzEquiv N` sending `(1, 0, …, 0)` to `x` and `(cosh r, sinh r, 0, …, 0)` to `y`. -/
theorem exists_lorentz_pair {N : ℕ} (hN : 1 ≤ N) (x y : HypSpace N) (hxy : x ≠ y) :
    ∃ T : LorentzEquiv N,
      T.toLinearEquiv (hypOrigin N).val = x.val ∧
      T.toLinearEquiv (fun k =>
        if k = 0 then Real.cosh (dist x y)
        else if k = ⟨1, by omega⟩ then Real.sinh (dist x y)
        else 0) = y.val := by
  let B := lorentzBoostTo x
  let y1_vec := B.toLinearEquiv.symm y.val
  have hy1_pos : 0 < y1_vec 0 := by
    have h := B.preserves_inner (hypOrigin N).val y1_vec
    rw [lorentzBoostTo_origin, LinearEquiv.apply_symm_apply] at h
    have hin : hypInner (hypOrigin N).val y1_vec = y1_vec 0 := by unfold hypInner hypOrigin; simp
    rw [hin] at h
    linarith [hypInner_ge_one x y]
  have hy1_sq : y1_vec 0 ^ 2 - spatialNormSq y1_vec = 1 := by
    have h := B.preserves_inner y1_vec y1_vec
    rw [LinearEquiv.apply_symm_apply, hypSpace_self_inner] at h
    unfold hypInner at h; unfold spatialNormSq
    have hsq : ∑ i : Fin N, y1_vec i.succ * y1_vec i.succ = ∑ i : Fin N, y1_vec i.succ ^ 2 :=
      Finset.sum_congr rfl fun i _ => (sq _).symm
    rw [hsq] at h; linarith
  let y1 : HypSpace N := ⟨y1_vec, hy1_pos, hy1_sq⟩
  have hy1_0 : y1.val 0 = Real.cosh (dist x y) := by
    have h := B.preserves_inner (hypOrigin N).val y1.val
    have hBy : B.toLinearEquiv y1.val = y.val := B.toLinearEquiv.apply_symm_apply y.val
    rw [lorentzBoostTo_origin, hBy] at h
    have hin : hypInner (hypOrigin N).val y1.val = y1.val 0 := by unfold hypInner hypOrigin; simp
    rw [hin] at h
    rw [← h, hypSpace_dist_eq, cosh_arcosh (hypInner_ge_one x y)]
  let w : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i : Fin N => y1.val i.succ)
  have hdpos : 0 < dist x y := dist_pos.mpr hxy
  have hshpos : 0 < Real.sinh (dist x y) := sinh_pos_of_pos hdpos
  have hwnorm : ‖w‖ = Real.sinh (dist x y) := by
    have hsq : ‖w‖ ^ 2 = Real.sinh (dist x y) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ i : Fin N, ‖w i‖ ^ 2 = spatialNormSq y1.val := by
        unfold spatialNormSq
        refine Finset.sum_congr rfl fun i _ => by simp only [w, Real.norm_eq_abs, sq_abs]
      rw [h1]
      have h2 := Real.cosh_sq_sub_sinh_sq (dist x y)
      rw [← hy1_0] at h2; linarith [y1.norm_eq]
    nlinarith [norm_nonneg w]
  let i0 : Fin N := ⟨0, hN⟩
  let u : EuclideanSpace ℝ (Fin N) := (‖w‖)⁻¹ • w
  let e0' : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i0 1
  have hunorm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by rw [hwnorm]; exact hshpos)),
      inv_mul_cancel₀ (ne_of_gt (by rw [hwnorm]; exact hshpos))]
  have he0norm : ‖e0'‖ = 1 := by simp [e0']
  let z : EuclideanSpace ℝ (Fin N) := u - e0'
  let Rfun : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun v =>
    if z = 0 then v else v - (2 * inner ℝ z v / ‖z‖ ^ 2) • z
  have hR_inner : ∀ a b : EuclideanSpace ℝ (Fin N), inner ℝ (Rfun a) (Rfun b) = inner ℝ a b := by
    intro a b
    dsimp only [Rfun]
    split_ifs with hz
    · rfl
    · have hz2 : ‖z‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hz))
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm a z, real_inner_comm b z]
      simp only [conj_trivial]
      field_simp [hz2]; ring
  have hR_e0 : Rfun e0' = u := by
    dsimp only [Rfun]
    split_ifs with hz
    · exact (sub_eq_zero.mp hz).symm
    · have hz2 : ‖z‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hz))
      have hcoef : 2 * inner ℝ z e0' / ‖z‖ ^ 2 = -1 := by
        have hnz : ‖z‖ ^ 2 = 2 - 2 * inner ℝ u e0' := by
          dsimp [z]; rw [norm_sub_sq_real, hunorm, he0norm]; ring
        have hin : inner ℝ z e0' = inner ℝ u e0' - 1 := by
          dsimp [z]; rw [inner_sub_left, real_inner_self_eq_norm_sq, he0norm]; ring
        rw [hnz] at hz2 ⊢
        have h1ne : 1 - inner ℝ u e0' ≠ 0 := fun h => hz2 (by linarith)
        rw [hin, show 2 - 2 * inner ℝ u e0' = 2 * (1 - inner ℝ u e0') by ring]
        field_simp [h1ne]; ring
      rw [hcoef]
      simp only [neg_smul, one_smul, sub_neg_eq_add, z]
      abel
  let frame : Fin (N + 1) → Fin (N + 1) → ℝ := fun k =>
    Fin.cases (hypOrigin N).val (fun i => fun m =>
      Fin.cases 0 (fun j => (Rfun (EuclideanSpace.single i 1)) j) m) k
  let Rlor : LorentzEquiv N := lorentzOfFrame frame (by simp [frame, hypOrigin])
    (hypSpace_self_inner (hypOrigin N))
    (fun i => by unfold hypInner frame hypOrigin; simp)
    (fun i j => by
      unfold hypInner frame
      simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, zero_sub]
      have hdot : ∑ m : Fin N,
          Rfun (EuclideanSpace.single i (1 : ℝ)) m * Rfun (EuclideanSpace.single j (1 : ℝ)) m =
          inner ℝ (Rfun (EuclideanSpace.single i 1)) (Rfun (EuclideanSpace.single j 1)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hdot, hR_inner]
      by_cases hij : i = j
      · subst hij
        rw [real_inner_self_eq_norm_sq]; simp
      · rw [EuclideanSpace.inner_single_left]
        simp [hij])
  let T : LorentzEquiv N :=
    { toLinearEquiv := Rlor.toLinearEquiv.trans B.toLinearEquiv
      preserves_inner := fun a b => by
        simp only [LinearEquiv.trans_apply]
        rw [B.preserves_inner, Rlor.preserves_inner]
      preserves_pos := fun a => by
        simp only [LinearEquiv.trans_apply]
        have ha1 : 0 < Rlor.toLinearEquiv a.val 0 := Rlor.preserves_pos a
        have ha2 : (Rlor.toLinearEquiv a.val 0) ^ 2 - spatialNormSq (Rlor.toLinearEquiv a.val) = 1 := by
          have h := Rlor.preserves_inner a.val a.val
          rw [hypSpace_self_inner] at h
          unfold hypInner at h; unfold spatialNormSq
          have hsq : ∑ i : Fin N, Rlor.toLinearEquiv a.val i.succ * Rlor.toLinearEquiv a.val i.succ =
              ∑ i : Fin N, Rlor.toLinearEquiv a.val i.succ ^ 2 :=
            Finset.sum_congr rfl fun i _ => (sq _).symm
          rw [hsq] at h; linarith
        exact B.preserves_pos ⟨Rlor.toLinearEquiv a.val, ha1, ha2⟩ }
  refine ⟨T, ?_, ?_⟩
  · simp only [T, LinearEquiv.trans_apply]
    have hR0 : Rlor.toLinearEquiv (hypOrigin N).val = (hypOrigin N).val := by
      change ∑ k : Fin (N + 1), (hypOrigin N).val k • frame k = (hypOrigin N).val
      rw [Finset.sum_eq_single 0]
      · simp [hypOrigin, frame]
      · intro k _ hk; simp [hypOrigin, hk]
      · intro h; exact absurd (Finset.mem_univ 0) h
    rw [hR0, lorentzBoostTo_origin]
  · simp only [T, LinearEquiv.trans_apply]
    have hR_y1 : Rlor.toLinearEquiv (fun k =>
        if k = 0 then Real.cosh (dist x y)
        else if k = ⟨1, by omega⟩ then Real.sinh (dist x y)
        else 0) = y1.val := by
      have h1 : Rlor.toLinearEquiv (fun k =>
          if k = 0 then Real.cosh (dist x y)
          else if k = ⟨1, by omega⟩ then Real.sinh (dist x y)
          else 0) = Real.cosh (dist x y) • frame 0 + Real.sinh (dist x y) • frame i0.succ := by
        change ∑ k : Fin (N + 1), _ • frame k = _
        rw [Fin.sum_univ_succ]
        simp only [↓reduceIte]
        congr 1
        rw [Finset.sum_eq_single i0]
        · have hi0s : i0.succ = ⟨1, by omega⟩ := rfl
          simp [hi0s]
        · intro j _ hji
          have hne1 : j.succ ≠ ⟨1, by omega⟩ := fun h => hji (Fin.ext (by
            have := congrArg Fin.val h; dsimp [i0] at this ⊢; omega))
          simp [Fin.succ_ne_zero, hne1]
        · intro h; exact absurd (Finset.mem_univ i0) h
      rw [h1]
      funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, frame, hypOrigin,
          Fin.cases_zero, Fin.cases_succ, ↓reduceIte, mul_one, mul_zero, add_zero, hy1_0]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, frame, hypOrigin,
          Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte, mul_zero, zero_add]
        change Real.sinh (dist x y) * (Rfun e0') j = y1.val j.succ
        rw [hR_e0]
        simp only [u, PiLp.smul_apply, smul_eq_mul, hwnorm, w]
        field_simp [ne_of_gt hshpos]
    rw [hR_y1]
    exact B.toLinearEquiv.apply_symm_apply y.val

/-- Isometric embedding of any finite set of `n` points in `HypSpace N` into `HypSpace m`
(with `m = max 2 (n - 1)`), placing a chosen basepoint `x v₀` at `hypOrigin m`. -/
theorem exists_hyp_iso_embed {V : Type*} [Fintype V] [Nonempty V] {N : ℕ}
    (x : V → HypSpace N) (v₀ : V) :
    let m := max 2 (Fintype.card V - 1)
    ∃ y : V → HypSpace m, y v₀ = hypOrigin m ∧ ∀ u v, dist (y u) (y v) = dist (x u) (x v) := by
  classical
  intro m
  let B := lorentzBoostTo (x v₀)
  let x1 : V → HypSpace N := fun v =>
    let vec := B.toLinearEquiv.symm (x v).val
    ⟨vec, by
      have h := B.preserves_inner (hypOrigin N).val vec
      rw [lorentzBoostTo_origin, LinearEquiv.apply_symm_apply] at h
      have hin : hypInner (hypOrigin N).val vec = vec 0 := by unfold hypInner hypOrigin; simp
      rw [hin] at h; linarith [hypInner_ge_one (x v₀) (x v)], by
      have h := B.preserves_inner vec vec
      rw [LinearEquiv.apply_symm_apply, hypSpace_self_inner] at h
      unfold hypInner at h; unfold spatialNormSq
      have hsq : ∑ i : Fin N, vec i.succ * vec i.succ = ∑ i : Fin N, vec i.succ ^ 2 :=
        Finset.sum_congr rfl fun i _ => (sq _).symm
      rw [hsq] at h; linarith⟩
  have hx1_v0 : x1 v₀ = hypOrigin N := by
    ext k
    have h : (x1 v₀).val = (hypOrigin N).val :=
      B.toLinearEquiv.symm_apply_eq.mpr (lorentzBoostTo_origin (x v₀)).symm
    exact congrFun h k
  have hx1_dist : ∀ u v, dist (x1 u) (x1 v) = dist (x u) (x v) := fun u v => by
    rw [hypSpace_dist_eq, hypSpace_dist_eq]
    congr 1
    have h := B.preserves_inner (x1 u).val (x1 v).val
    simp only [x1, LinearEquiv.apply_symm_apply] at h
    exact h.symm
  let sp : V → EuclideanSpace ℝ (Fin N) := fun v => WithLp.toLp 2 (fun i : Fin N => (x1 v).val i.succ)
  have hsp_v0 : sp v₀ = 0 := by
    ext i; simp [sp, hx1_v0, hypOrigin]
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
    Submodule.span ℝ ((Finset.univ.erase v₀).image sp : Set (EuclideanSpace ℝ (Fin N)))
  have hmemS : ∀ v : V, sp v ∈ S := fun v => by
    by_cases hv : v = v₀
    · subst hv; rw [hsp_v0]; exact S.zero_mem
    · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem sp
        (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)))
  have hdim_le : Module.finrank ℝ S ≤ m := by
    have h1 : Module.finrank ℝ S ≤ ((Finset.univ.erase v₀).image sp).card := by
      have h := finrank_span_le_card (R := ℝ) (((Finset.univ.erase v₀).image sp : Set (EuclideanSpace ℝ (Fin N))))
      simpa [S, Finset.sdiff_singleton_eq_erase] using h
    have h2 : ((Finset.univ.erase v₀).image sp).card ≤ (Finset.univ.erase v₀).card :=
      Finset.card_image_le
    have h3 : (Finset.univ.erase v₀).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
    omega
  let d := Module.finrank ℝ S
  let b : OrthonormalBasis (Fin d) ℝ S := stdOrthonormalBasis ℝ S
  let coord : V → Fin m → ℝ := fun v j =>
    if hj : j.1 < d then b.repr ⟨sp v, hmemS v⟩ ⟨j.1, hj⟩ else 0
  have hcoord_inner : ∀ u v : V,
      ∑ j : Fin m, coord u j * coord v j = ∑ i : Fin N, (x1 u).val i.succ * (x1 v).val i.succ := by
    intro u v
    have hsum_d : ∑ j : Fin m, coord u j * coord v j =
        ∑ k : Fin d, b.repr ⟨sp u, hmemS u⟩ k * b.repr ⟨sp v, hmemS v⟩ k := by
      let emb : Fin d → Fin m := fun k => ⟨k.1, lt_of_lt_of_le k.2 hdim_le⟩
      have hemb_inj : Function.Injective emb := fun a b h =>
        Fin.ext (by simpa [emb] using congrArg Fin.val h)
      rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (Fin d)).image emb))]
      · rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
        refine Finset.sum_congr rfl fun k _ => by
          simp only [coord, emb, k.2, ↓reduceDIte]
      · intro j _ hj
        have hnot : ¬ j.1 < d := fun hlt =>
          hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp only [coord, hnot, ↓reduceDIte, mul_zero]
    rw [hsum_d]
    have hinner_b := b.repr.inner_map_map ⟨sp u, hmemS u⟩ ⟨sp v, hmemS v⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner_b
    simp only [dotProduct, star_trivial] at hinner_b
    have hsub_in : inner ℝ (⟨sp u, hmemS u⟩ : S) ⟨sp v, hmemS v⟩ = inner ℝ (sp u) (sp v) := rfl
    rw [hsub_in, EuclideanSpace.inner_eq_star_dotProduct] at hinner_b
    simp only [dotProduct, star_trivial] at hinner_b
    have hsym : ∑ k : Fin d, (b.repr ⟨sp u, hmemS u⟩) k * (b.repr ⟨sp v, hmemS v⟩) k =
        ∑ k : Fin d, (b.repr ⟨sp v, hmemS v⟩) k * (b.repr ⟨sp u, hmemS u⟩) k :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hsym2 : ∑ i : Fin N, (x1 u).val i.succ * (x1 v).val i.succ =
        ∑ i : Fin N, (sp v) i * (sp u) i :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hsym, hsym2]; exact hinner_b
  let y : V → HypSpace m := fun v =>
    ⟨fun k => Fin.cases ((x1 v).val 0) (coord v) k, by simpa using (x1 v).pos, by
      unfold spatialNormSq
      simp only [Fin.cases_zero, Fin.cases_succ]
      have hsq : ∑ j : Fin m, coord v j ^ 2 = spatialNormSq (x1 v).val := by
        have := hcoord_inner v v
        unfold spatialNormSq
        simpa [sq] using this
      rw [hsq]; exact (x1 v).norm_eq⟩
  refine ⟨y, ?_, fun u v => ?_⟩
  · ext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [y, Fin.cases_zero, hx1_v0, hypOrigin, ↓reduceIte]
    · simp only [y, Fin.cases_succ, hypOrigin, Fin.succ_ne_zero, ↓reduceIte, coord]
      split_ifs with hj
      · have h0 : (⟨sp v₀, hmemS v₀⟩ : S) = 0 := Subtype.ext hsp_v0
        rw [h0, map_zero]; rfl
      · rfl
  · rw [← hx1_dist u v, hypSpace_dist_eq, hypSpace_dist_eq]
    congr 1; unfold hypInner; simp only [y, Fin.cases_zero, Fin.cases_succ, hcoord_inner]

end CapsetPaper.PartII.KsDecomp
