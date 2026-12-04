module

public import CapsetPaper.PartI.Euclid.WMono
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.LinearAlgebra.AffineSpace.Combination

/-!
# Lemma 4.2 (Flat inequality): `FW_w(x) ≤ W(x)` for flat-admissible `w`

The paper uses Sion's minimax theorem for
`FW_w(x) = min_p max_{|yᵢ| ≤ wᵢ} ∑ ⟨yᵢ, xᵢ - p⟩ = max {∑ ⟨yᵢ, xᵢ⟩ : ∑ yᵢ = 0, |yᵢ| ≤ wᵢ}`, and then
bounds every feasible `y` by `W(x)` with the rotation `J` by `π/2` and flat-admissibility.  We prove
the needed half of the duality directly:

* `planar_dual_le` — the paper's last paragraph: for `x, y` in `ℝ²` with `∑ yᵢ = 0`, `|yᵢ| ≤ wᵢ`,
  `∑ ⟨yᵢ, xᵢ⟩ ≤ W(x)` (`zᵢ` with `yᵢ = J(z_{i+2} - z_{i+1})`, the disk of radius `1/2`).
* `exists_fw_min` — `f_w` has a global minimizer in `ℝ²` (coercivity, compact balls).
* `fw_dual` — first-order conditions at a minimizer `p` (right derivative of `t ↦ f_w(p + ts)`
  along `s = ∑_{xᵢ ≠ p} wᵢ uᵢ`) give a feasible `y` with `f_w(p) = ∑ ⟨yᵢ, xᵢ⟩`.
* `realize3`, `dist_affineComb_eq` — three points of `ℝⁿ` have a planar realization with the same
  pairwise distances, and the distance from an affine combination `∑ λᵢ xᵢ` to `xⱼ` depends only on
  `λ` and these distances; the planar minimizer is moved into the affine span by orthogonal
  projection.
-/

@[expose] public section

namespace CapsetPaper.PartI.Euclid

open Set Filter Topology CapsetPaper.Geom
open scoped RealInnerProductSpace

/-! ### Coordinates in `ℝ²` -/

theorem inner_E2 (u v : E2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

theorem norm_E2 (v : E2) : ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

/-! ### The planar bound for feasible dual vectors (paper, end of the proof of Lemma 4.2) -/

/-- **Planar bound.**  If `w` is flat-admissible, then every `y` with `∑ yᵢ = 0` and `|yᵢ| ≤ wᵢ`
satisfies `∑ ⟨yᵢ, xᵢ⟩ ≤ W(x)` for `x` in `ℝ²`. -/
theorem planar_dual_le {w : Fin 3 → ℝ} (hw : IsFlatAdmissible w) (x y : Fin 3 → E2)
    (hy0 : y 0 + y 1 + y 2 = 0) (hy : ∀ i, ‖y i‖ ≤ w i) :
    ⟪y 0, x 0⟫ + ⟪y 1, x 1⟫ + ⟪y 2, x 2⟫ ≤ halfPerim x := by
  -- coordinates of `y₀ = -(y₁ + y₂)`
  have hy00 : y 0 0 = -(y 1 0 + y 2 0) := by
    have := congrArg (fun v : E2 => v 0) hy0; simp at this; linarith
  have hy01 : y 0 1 = -(y 1 1 + y 2 1) := by
    have := congrArg (fun v : E2 => v 1) hy0; simp at this; linarith
  -- the triangle `z₀ = 0`, `z₁ = -J y₂`, `z₂ = J y₁` (`J (a, b) = (-b, a)`)
  set z : Fin 3 → E2 := ![mkE2 0 0, mkE2 (y 2 1) (-(y 2 0)), mkE2 (-(y 1 1)) (y 1 0)] with hz
  have hzd : ∀ i : Fin 3, dist (z (i + 1)) (z (i + 2)) ≤ w i := by
    intro i
    fin_cases i
    · -- `|z₁ z₂| = |y₁ + y₂| = |y₀|`
      have := hy 0
      rw [norm_E2, hy00, hy01] at this
      simp only [Fin.zero_eta, zero_add, hz]
      rw [E2_dist_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons, mkE2_zero, mkE2_one]
      calc Real.sqrt _ = Real.sqrt ((-(y 1 0 + y 2 0)) ^ 2 + (-(y 1 1 + y 2 1)) ^ 2) := by
            congr 1; ring
        _ ≤ w 0 := this
    · have := hy 1
      rw [norm_E2] at this
      simp only [Fin.mk_one, hz, show (1 : Fin 3) + 1 = 2 from rfl,
        show (1 : Fin 3) + 2 = 0 from rfl]
      rw [E2_dist_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        mkE2_zero, mkE2_one]
      calc Real.sqrt _ = Real.sqrt (y 1 0 ^ 2 + y 1 1 ^ 2) := by congr 1; ring
        _ ≤ w 1 := this
    · have := hy 2
      rw [norm_E2] at this
      simp only [Fin.reduceFinMk, hz, show (2 : Fin 3) + 1 = 0 from rfl,
        show (2 : Fin 3) + 2 = 1 from rfl]
      rw [E2_dist_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mkE2_zero, mkE2_one]
      calc Real.sqrt _ = Real.sqrt (y 2 0 ^ 2 + y 2 1 ^ 2) := by congr 1; ring
        _ ≤ w 2 := this
  obtain ⟨c, hc⟩ := hw z hzd
  -- the vectors `eᵢ = J(x_{i+2} - x_{i+1})`
  set e0 : E2 := mkE2 (-(x 2 1 - x 1 1)) (x 2 0 - x 1 0)
  set e1 : E2 := mkE2 (-(x 0 1 - x 2 1)) (x 0 0 - x 2 0)
  set e2 : E2 := mkE2 (-(x 1 1 - x 0 1)) (x 1 0 - x 0 0)
  have key : ⟪y 0, x 0⟫ + ⟪y 1, x 1⟫ + ⟪y 2, x 2⟫ =
      ⟪e0, z 0 - c⟫ + ⟪e1, z 1 - c⟫ + ⟪e2, z 2 - c⟫ := by
    simp only [inner_E2, hz, e0, e1, e2, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, mkE2_zero, mkE2_one, hy00, hy01]
    ring
  have hn0 : ‖e0‖ = dist (x 1) (x 2) := by
    rw [norm_E2, E2_dist_eq]; simp only [e0, mkE2_zero, mkE2_one]; congr 1; ring
  have hn1 : ‖e1‖ = dist (x 0) (x 2) := by
    rw [norm_E2, E2_dist_eq]; simp only [e1, mkE2_zero, mkE2_one]; congr 1; ring
  have hn2 : ‖e2‖ = dist (x 0) (x 1) := by
    rw [norm_E2, E2_dist_eq]; simp only [e2, mkE2_zero, mkE2_one]; congr 1; ring
  have bnd : ∀ (e v : E2), ‖v‖ ≤ 1 / 2 → ⟪e, v⟫ ≤ ‖e‖ / 2 := fun e v hv =>
    (real_inner_le_norm e v).trans (by nlinarith [norm_nonneg e])
  have b0 := bnd e0 (z 0 - c) (by rw [← dist_eq_norm]; exact hc 0)
  have b1 := bnd e1 (z 1 - c) (by rw [← dist_eq_norm]; exact hc 1)
  have b2 := bnd e2 (z 2 - c) (by rw [← dist_eq_norm]; exact hc 2)
  rw [key]
  unfold halfPerim
  rw [hn0, hn1, hn2] at *
  linarith

/-! ### Minimizers and first-order conditions -/

theorem continuous_fw {V : Type*} [MetricSpace V] (w : Fin 3 → ℝ) (x : Fin 3 → V) :
    Continuous (fw w x) := by
  unfold fw
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_id.dist continuous_const)

theorem fw_nonneg {V : Type*} [MetricSpace V] {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : Fin 3 → V) (p : V) : 0 ≤ fw w x p :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) dist_nonneg

/-- `f_w` has a global minimizer in `ℝ²`. -/
theorem exists_fw_min {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i) (x : Fin 3 → E2) :
    ∃ p, ∀ q, fw w x p ≤ fw w x q := by
  by_cases h0 : ∀ i, w i = 0
  · exact ⟨x 0, fun q => by simp [fw, h0]⟩
  push Not at h0
  obtain ⟨i₀, hi₀⟩ := h0
  obtain ⟨W₀, hW₀def⟩ : ∃ W₀, W₀ = ∑ i, w i := ⟨_, rfl⟩
  have hW₀ : 0 < W₀ := by
    rw [hW₀def]
    exact lt_of_lt_of_le (lt_of_le_of_ne (hw i₀) (Ne.symm hi₀))
      (Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ i₀))
  obtain ⟨M, hM⟩ : ∃ M, M = fw w x (x 0) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ i, w i * dist (x 0) (x i) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ fw_nonneg hw x (x 0)
  have hC0 : 0 ≤ C := hC ▸ Finset.sum_nonneg fun i _ => mul_nonneg (hw i) dist_nonneg
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (M + C) / W₀ + 1 := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  obtain ⟨p, -, hp⟩ := (isCompact_closedBall (x 0) ρ).exists_isMinOn
    ⟨x 0, Metric.mem_closedBall_self hρ0⟩ (continuous_fw w x).continuousOn
  have hpM : fw w x p ≤ M := hM ▸ hp (Metric.mem_closedBall_self hρ0)
  refine ⟨p, fun q => ?_⟩
  by_cases hq : q ∈ Metric.closedBall (x 0) ρ
  · exact hp hq
  · have hfar : ρ < dist q (x 0) := by simpa [Metric.mem_closedBall, not_le] using hq
    have h2 : W₀ * dist q (x 0) - C ≤ fw w x q := by
      unfold fw
      rw [hW₀def, hC, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h := dist_triangle q (x i) (x 0)
      rw [dist_comm (x i) (x 0)] at h
      have := mul_le_mul_of_nonneg_left (show dist q (x 0) - dist (x 0) (x i) ≤ dist q (x i) by
        linarith) (hw i)
      linarith
    have h3 : M < W₀ * dist q (x 0) - C := by
      have e : W₀ * ρ = M + C + W₀ := by rw [hρ]; field_simp
      nlinarith
    linarith

/-- A function with a minimum to the right of `x` has a nonnegative derivative at `x`. -/
theorem deriv_nonneg_of_le_right {f : ℝ → ℝ} {D x : ℝ} (hD : HasDerivAt f D x)
    (hmin : ∀ t, x < t → f x ≤ f t) : 0 ≤ D := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hD).mono_left
    (nhdsWithin_mono x (show Ioi x ⊆ {t | t ≠ x} from fun t ht => ne_of_gt ht))
  refine ge_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : x < t)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 (hmin t ht)) (sub_nonneg.2 ht.le)

/-- `t ↦ ‖v + t • s‖` is differentiable at `0` for `v ≠ 0`, with derivative `⟪v, s⟫ / ‖v‖`. -/
theorem hasDerivAt_norm_add_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v : V} (hv : v ≠ 0) (s : V) :
    HasDerivAt (fun t : ℝ => ‖v + t • s‖) (⟪v, s⟫ / ‖v‖) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => v + t • s) s 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const s).const_add v
  have h2 := h1.norm_sq
  have hne : ‖v + (0 : ℝ) • s‖ ^ 2 ≠ 0 := by simpa using hv
  have h3 := h2.sqrt hne
  have e1 : (fun t : ℝ => Real.sqrt (‖v + t • s‖ ^ 2)) = fun t => ‖v + t • s‖ := by
    funext t; exact Real.sqrt_sq (norm_nonneg _)
  rw [e1] at h3
  convert h3 using 1
  simp only [zero_smul, add_zero]
  rw [Real.sqrt_sq (norm_nonneg _)]
  have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  field_simp

/-- **First-order conditions** at a minimizer of `f_w`: a feasible dual vector `y`
(`∑ yᵢ = 0`, `|yᵢ| ≤ wᵢ`) with `f_w(p) = ∑ ⟨yᵢ, xᵢ⟩`. -/
theorem fw_dual {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {w : Fin 3 → ℝ}
    (hw : ∀ i, 0 ≤ w i) (x : Fin 3 → V) {p : V} (hp : ∀ q, fw w x p ≤ fw w x q) :
    ∃ y : Fin 3 → V, y 0 + y 1 + y 2 = 0 ∧ (∀ i, ‖y i‖ ≤ w i) ∧
      fw w x p = ⟪y 0, x 0⟫ + ⟪y 1, x 1⟫ + ⟪y 2, x 2⟫ := by
  classical
  -- `s = ∑_{xᵢ ≠ p} wᵢ uᵢ` and `m = ∑_{xᵢ = p} wᵢ`
  obtain ⟨s, hs⟩ : ∃ s : V, s = ∑ i, if p - x i = 0 then 0 else (w i / ‖p - x i‖) • (x i - p) :=
    ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∑ i, if p - x i = 0 then w i else 0 := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by
    rw [hm]; exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hw i]
  -- the right derivative of `t ↦ f_w(p + t s)` at `0`
  have hgd : ∀ i, HasDerivAt (fun t : ℝ => if p - x i = 0 then t * ‖s‖ else ‖(p - x i) + t • s‖)
      (if p - x i = 0 then ‖s‖ else ⟪p - x i, s⟫ / ‖p - x i‖) 0 := by
    intro i
    by_cases hv : p - x i = 0
    · simp only [hv, ite_true]
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const ‖s‖
    · simp only [hv, ite_false]
      exact hasDerivAt_norm_add_smul hv s
  have hh := HasDerivAt.sum (u := Finset.univ) fun i _ => (hgd i).const_mul (w i)
  have hhfw : ∀ t : ℝ, 0 ≤ t → (∑ i, w i * (if p - x i = 0 then t * ‖s‖ else
      ‖(p - x i) + t • s‖)) = fw w x (p + t • s) := by
    intro t ht
    unfold fw
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [dist_eq_norm, show p + t • s - x i = (p - x i) + t • s by abel]
    split_ifs with hv
    · rw [hv, zero_add, norm_smul, Real.norm_of_nonneg ht]
    · rfl
  have hD : 0 ≤ ∑ i, w i * (if p - x i = 0 then ‖s‖ else ⟪p - x i, s⟫ / ‖p - x i‖) := by
    refine deriv_nonneg_of_le_right (f := fun t => ∑ i, w i * (if p - x i = 0 then t * ‖s‖ else
      ‖(p - x i) + t • s‖)) (x := 0) ?_ fun t (ht : 0 < t) => ?_
    · convert hh using 1
      funext t
      simp
    · rw [hhfw 0 le_rfl, hhfw t ht.le, zero_smul, add_zero]
      exact hp _
  -- the derivative is `m ‖s‖ - ‖s‖²`
  have hsum : (∑ i, w i * (if p - x i = 0 then ‖s‖ else ⟪p - x i, s⟫ / ‖p - x i‖)) =
      m * ‖s‖ - ‖s‖ ^ 2 := by
    have e1 : ‖s‖ ^ 2 = ∑ i, (if p - x i = 0 then 0 else (w i / ‖p - x i‖) * ⟪x i - p, s⟫) := by
      have e0 : ⟪s, s⟫ = ⟪∑ i, (if p - x i = 0 then 0 else (w i / ‖p - x i‖) • (x i - p)), s⟫ := by
        rw [← hs]
      rw [← real_inner_self_eq_norm_sq, e0, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [real_inner_smul_left]
    rw [e1, hm, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hv
    · ring
    · have : ⟪p - x i, s⟫ = -⟪x i - p, s⟫ := by
        rw [← inner_neg_left, neg_sub]
      rw [this]
      ring
  rw [hsum] at hD
  have hsm : ‖s‖ ≤ m := by
    rcases (norm_nonneg s).eq_or_lt with h | h
    · rw [← h]; exact hm0
    · nlinarith
  -- the dual vector
  set y : Fin 3 → V := fun i => if p - x i = 0 then -(w i / m) • s
    else (w i / ‖p - x i‖) • (x i - p) with hy
  refine ⟨y, ?_, fun i => ?_, ?_⟩
  · -- `∑ yᵢ = s - (m/m) s = 0`
    have hy' : ∀ i, y i = (if p - x i = 0 then 0 else (w i / ‖p - x i‖) • (x i - p)) +
        (-(1 / m) * (if p - x i = 0 then w i else 0)) • s := by
      intro i
      simp only [hy]
      split_ifs <;> simp [div_eq_inv_mul, mul_comm]
    have hsy : ∑ i, y i = s + (-(1 / m) * m) • s := by
      simp only [hy', Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum, ← hs, ← hm]
    rw [← Fin.sum_univ_three, hsy]
    rcases hm0.eq_or_lt with h | h
    · have : s = 0 := norm_eq_zero.1 (le_antisymm (h ▸ hsm) (norm_nonneg s))
      rw [this, smul_zero, add_zero]
    · rw [show -(1 / m) * m = -1 by field_simp, neg_one_smul, add_neg_cancel]
  · simp only [hy]
    split_ifs with hv
    · rw [norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg (hw i) hm0)]
      rcases hm0.eq_or_lt with h | h
      · rw [← h, div_zero, zero_mul]; exact hw i
      · calc w i / m * ‖s‖ ≤ w i / m * m := mul_le_mul_of_nonneg_left hsm
              (div_nonneg (hw i) hm0)
          _ = w i := by field_simp
    · have e : ‖x i - p‖ = ‖p - x i‖ := by rw [← norm_neg, neg_sub]
      have : ‖p - x i‖ ≠ 0 := norm_ne_zero_iff.2 hv
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hw i) (norm_nonneg _)), e,
        div_mul_cancel₀ _ this]
  · -- `f_w(p) = ∑ ⟨yᵢ, xᵢ - p⟩ = ∑ ⟨yᵢ, xᵢ⟩`
    have e1 : fw w x p = ∑ i, ⟪y i, x i - p⟫ := by
      unfold fw
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hy]
      split_ifs with hv
      · have : x i - p = 0 := by rw [← neg_sub, hv, neg_zero]
        rw [this, inner_zero_right, dist_eq_norm, hv, norm_zero, mul_zero]
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, dist_eq_norm, ← norm_neg (p - x i),
          neg_sub]
        have : ‖x i - p‖ ≠ 0 := by rw [← norm_neg, neg_sub]; exact norm_ne_zero_iff.2 hv
        field_simp
    have e2 : ∑ i, ⟪y i, x i - p⟫ = ∑ i, ⟪y i, x i⟫ - ⟪∑ i, y i, p⟫ := by
      rw [sum_inner, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => inner_sub_right _ _ _
    have e3 : ∑ i, y i = 0 := by
      rw [Fin.sum_univ_three]
      -- reuse the first component
      have hy' : ∀ i, y i = (if p - x i = 0 then 0 else (w i / ‖p - x i‖) • (x i - p)) +
          (-(1 / m) * (if p - x i = 0 then w i else 0)) • s := by
        intro i
        simp only [hy]
        split_ifs <;> simp [div_eq_inv_mul, mul_comm]
      have hsy : ∑ i, y i = s + (-(1 / m) * m) • s := by
        simp only [hy', Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum, ← hs, ← hm]
      rw [← Fin.sum_univ_three, hsy]
      rcases hm0.eq_or_lt with h | h
      · have : s = 0 := norm_eq_zero.1 (le_antisymm (h ▸ hsm) (norm_nonneg s))
        rw [this, smul_zero, add_zero]
      · rw [show -(1 / m) * m = -1 by field_simp, neg_one_smul, add_neg_cancel]
    rw [e1, e2, e3, inner_zero_left, sub_zero, Fin.sum_univ_three]

/-! ### From `ℝⁿ` to the plane -/

/-- Three points of a real inner product space have a planar realization with the same pairwise
distances. -/
theorem realize3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : Fin 3 → E) :
    ∃ x' : Fin 3 → E2, ∀ i j, dist (x' i) (x' j) = dist (x i) (x j) := by
  set d01 := dist (x 0) (x 1)
  set d02 := dist (x 0) (x 2)
  set d12 := dist (x 1) (x 2)
  set g := ⟪x 1 - x 0, x 2 - x 0⟫ with hg
  have hgd : 2 * g = d01 ^ 2 + d02 ^ 2 - d12 ^ 2 := by
    have := norm_sub_sq_real (x 2 - x 0) (x 1 - x 0)
    rw [show x 2 - x 0 - (x 1 - x 0) = x 2 - x 1 by abel] at this
    simp only [d01, d02, d12, dist_eq_norm]
    rw [← norm_neg (x 0 - x 1), neg_sub, ← norm_neg (x 0 - x 2), neg_sub, ← norm_neg (x 1 - x 2),
      neg_sub, this, real_inner_comm]
    ring
  have hcs : |g| ≤ d01 * d02 := by
    have := abs_real_inner_le_norm (x 1 - x 0) (x 2 - x 0)
    simp only [d01, d02, dist_eq_norm]
    rwa [← norm_neg (x 0 - x 1), neg_sub, ← norm_neg (x 0 - x 2), neg_sub]
  -- reduce `∀ i j` to the three pairs
  suffices h : ∃ x' : Fin 3 → E2, dist (x' 0) (x' 1) = d01 ∧ dist (x' 0) (x' 2) = d02 ∧
      dist (x' 1) (x' 2) = d12 by
    obtain ⟨x', h1, h2, h3⟩ := h
    refine ⟨x', fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      dist_self] <;> first | rfl | assumption | (rw [dist_comm, h1, dist_comm]) |
        (rw [dist_comm, h2, dist_comm]) | (rw [dist_comm, h3, dist_comm])
  rcases (dist_nonneg : 0 ≤ d01).eq_or_lt with h0 | hpos
  · -- `x₀ = x₁`
    have hx : x 0 = x 1 := dist_eq_zero.1 h0.symm
    have hd01 : d01 = 0 := h0.symm
    have hd12 : d12 = d02 := by simp only [d12, d02, hx]
    refine ⟨![mkE2 0 0, mkE2 0 0, mkE2 d02 0], ?_, ?_, ?_⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons, E2_dist_eq, mkE2_zero, mkE2_one]
    · rw [hd01, show (0 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 = 0 ^ 2 by ring, Real.sqrt_sq le_rfl]
    · rw [show (0 - d02) ^ 2 + (0 - 0 : ℝ) ^ 2 = d02 ^ 2 by ring, Real.sqrt_sq dist_nonneg]
    · rw [hd12, show (0 - d02) ^ 2 + (0 - 0 : ℝ) ^ 2 = d02 ^ 2 by ring, Real.sqrt_sq dist_nonneg]
  · set c := g / d01
    have hc2 : c ^ 2 ≤ d02 ^ 2 := by
      have : |c| ≤ d02 := by
        rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; linarith
      nlinarith [abs_nonneg c, sq_abs c]
    set h := Real.sqrt (d02 ^ 2 - c ^ 2)
    have hh2 : h ^ 2 = d02 ^ 2 - c ^ 2 := Real.sq_sqrt (by linarith)
    refine ⟨![mkE2 0 0, mkE2 d01 0, mkE2 c h], ?_, ?_, ?_⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons, E2_dist_eq, mkE2_zero, mkE2_one]
    · rw [show (0 - d01) ^ 2 + (0 - 0) ^ 2 = d01 ^ 2 by ring, Real.sqrt_sq dist_nonneg]
    · rw [show (0 - c) ^ 2 + (0 - h) ^ 2 = d02 ^ 2 by nlinarith [hh2],
        Real.sqrt_sq dist_nonneg]
    · have : (d01 - c) ^ 2 + (0 - h) ^ 2 = d12 ^ 2 := by
        have hcd : c * d01 = g := div_mul_cancel₀ g hpos.ne'
        nlinarith [hh2, hgd, hcd]
      rw [this, Real.sqrt_sq dist_nonneg]

/-- The squared distance from an affine combination to a point of the family depends only on the
weights and the pairwise distances. -/
theorem dist_affineComb_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : Fin 3 → E) (l : Fin 3 → ℝ) (hl : ∑ i, l i = 1) (j : Fin 3) :
    dist (∑ i, l i • x i) (x j) ^ 2 = ∑ i, ∑ k, l i * l k *
      (dist (x i) (x j) ^ 2 + dist (x k) (x j) ^ 2 - dist (x i) (x k) ^ 2) / 2 := by
  have e1 : ∑ i, l i • x i - x j = ∑ i, l i • (x i - x j) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hl, one_smul]
  rw [dist_eq_norm, e1, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  have := norm_sub_sq_real (x i - x j) (x k - x j)
  rw [show x i - x j - (x k - x j) = x i - x k by abel] at this
  have hinner : ⟪x i - x j, x k - x j⟫ =
      (‖x i - x j‖ ^ 2 + ‖x k - x j‖ ^ 2 - ‖x i - x k‖ ^ 2) / 2 := by linarith
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hinner]
  ring

theorem dist_affineComb_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {x : Fin 3 → E} {x' : Fin 3 → F}
    (hx : ∀ i j, dist (x' i) (x' j) = dist (x i) (x j)) (l : Fin 3 → ℝ) (hl : ∑ i, l i = 1)
    (j : Fin 3) : dist (∑ i, l i • x' i) (x' j) = dist (∑ i, l i • x i) (x j) := by
  have h := dist_affineComb_sq x' l hl j
  simp only [hx] at h
  rw [← dist_affineComb_sq x l hl j] at h
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 h

/-- In the plane, some affine combination `∑ λᵢ xᵢ` has `f_w ≤ W(x)`. -/
theorem planar_fw_le {w : Fin 3 → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw : IsFlatAdmissible w)
    (x : Fin 3 → E2) : ∃ l : Fin 3 → ℝ, ∑ i, l i = 1 ∧ fw w x (∑ i, l i • x i) ≤ halfPerim x := by
  obtain ⟨p, hp⟩ := exists_fw_min hw0 x
  obtain ⟨y, hy0, hy, hfw⟩ := fw_dual hw0 x hp
  have hpW : fw w x p ≤ halfPerim x := hfw ▸ planar_dual_le hw x y hy0 hy
  -- project `p` to the affine span of the `xᵢ`
  set A := affineSpan ℝ (Set.range x)
  have : Nonempty A := ⟨⟨x 0, mem_affineSpan ℝ (Set.mem_range_self 0)⟩⟩
  set q : E2 := (EuclideanGeometry.orthogonalProjection A p : E2)
  have hqA : q ∈ A := EuclideanGeometry.orthogonalProjection_mem p
  have hq : fw w x q ≤ fw w x p := by
    unfold fw
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw0 i)
    have h := EuclideanGeometry.dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq
      (s := A) p (mem_affineSpan ℝ (Set.mem_range_self i))
    rw [dist_comm q, dist_comm p]
    have h2 : dist (x i) q ^ 2 ≤ dist (x i) p ^ 2 := by nlinarith [h]
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).1 h2
  obtain ⟨l, hl, hql⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hqA
  refine ⟨l, hl, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hl] at hql
  rw [← hql]
  exact hq.trans hpW

/-- **Lemma 4.2 (Flat inequality).** -/
theorem lemma_4_2 : Lemma4_2 := by
  intro w hw0 hw n x
  obtain ⟨x', hx'⟩ := realize3 x
  obtain ⟨l, hl, hle⟩ := planar_fw_le hw0 hw x'
  have hp : fw w x (∑ i, l i • x i) = fw w x' (∑ i, l i • x' i) := by
    unfold fw
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dist_affineComb_eq hx' l hl i]
  have hW : halfPerim x' = halfPerim x := by unfold halfPerim; rw [hx', hx', hx']
  calc FW w x ≤ fw w x (∑ i, l i • x i) :=
        ciInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact fw_nonneg hw0 x q⟩ _
    _ = fw w x' (∑ i, l i • x' i) := hp
    _ ≤ halfPerim x' := hle
    _ = halfPerim x := hW

end CapsetPaper.PartI.Euclid

end
