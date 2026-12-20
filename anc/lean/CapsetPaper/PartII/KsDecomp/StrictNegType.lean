module

public import CapsetPaper.PartII.KsDecomp.Defs
public import CapsetPaper.PartII.KsDecomp.GlueCAT0
public import CapsetPaper.Metric.Proof.RTree
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Strict negative type for Hilbert spaces and `0`-hyperbolic / real-tree metric spaces

* **Part A (Real Hilbert spaces):** elementary proof via Gaussian kernel Taylor series
  `e^{-s² ‖x - y‖²} = e^{-s² ‖x‖²} e^{-s² ‖y‖²} ∑_k ((2 s²)^k / k!) ⟨x, y⟩^k`, polynomial
  separating direction + Lagrange interpolation, and 1D FTC
  `∫_a^b 2 (1 - e^{-r² s²}) / s² ds = [-2 (1 - e^{-r² s²}) / s]_a^b + 4 r ∫_{ra}^{rb} e^{-z²} dz`
  (zero `rpow`, zero improper-integral machinery, zero spherical Crofton measure).
* **Part B (`0`-hyperbolic spaces and real trees `Geom.IsRTree`):**
  - `rTree_four_point`: every `Geom.IsRTree T` satisfies the `0`-hyperbolic four-point condition;
  - `strictNegType_of_four_point`: unified strong induction on `|S|` peeling the leaf pair `(a, b)`
    maximizing Gromov product `(a | b)_r`, proving strict negative type directly for EVERY finite
    `0`-hyperbolic metric space (and hence for every `Geom.IsRTree T` and every `c → ∞` hyperbolic
    limit without constructing tree graphs).
-/

@[expose] public section

namespace CapsetPaper.PartII.KsDecomp

open Finset BigOperators Set CapsetPaper CapsetPaper.Geom

/-! ## Part A: Real Hilbert spaces have strict negative type -/

/-- For any finite set `S ⊆ ℝ^m`, there exists `v ∈ ℝ^m` such that `x ↦ ⟨v, x⟩` is injective on `S`. -/
theorem exists_separating_dir {m : ℕ} (S : Finset (EuclideanSpace ℝ (Fin m))) :
    ∃ v : EuclideanSpace ℝ (Fin m), ∀ x ∈ S, ∀ y ∈ S, x ≠ y → inner ℝ v x ≠ inner ℝ v y := by
  classical
  -- For each distinct pair `(x, y)` in `S × S`, `P_{x, y}(X) = ∑ j, (x j - y j) X^j` is a nonzero polynomial
  let polyOf : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → Polynomial ℝ :=
    fun p => ∑ j : Fin m, Polynomial.C (p.1 j - p.2 j) * Polynomial.X ^ j.1
  let badPairs : Finset (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
    (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  let badRoots : Finset ℝ := badPairs.biUnion (fun p => (polyOf p).roots.toFinset)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset badRoots
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun j : Fin m => c ^ j.1)
  refine ⟨v, fun x hx y hy hxy heq => ?_⟩
  have hmem_pair : (x, y) ∈ badPairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
  have hne_poly : polyOf (x, y) ≠ 0 := by
    intro h0
    apply hxy; ext j
    have hcoeff := congrArg (fun P : Polynomial ℝ => P.coeff j.1) h0
    simp only [polyOf, Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow] at hcoeff
    rw [Finset.sum_eq_single j] at hcoeff
    · simp only [↓reduceIte, mul_one] at hcoeff; linarith
    · intro k _ hkj
      have hval : j.1 ≠ k.1 := fun h => hkj (Fin.ext h.symm)
      simp [hval]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have heval : (polyOf (x, y)).eval c = 0 := by
    simp only [polyOf, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have h1 : inner ℝ v x = ∑ j : Fin m, x j * c ^ j.1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, v]
    have h2 : inner ℝ v y = ∑ j : Fin m, y j * c ^ j.1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, v]
    have hdiff : ∑ j : Fin m, (x j - y j) * c ^ j.1 = inner ℝ v x - inner ℝ v y := by
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hdiff, heq, sub_self]
  have hroot : c ∈ badRoots :=
    Finset.mem_biUnion.mpr ⟨(x, y), hmem_pair,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne_poly).mpr heval)⟩
  exact hc hroot

/-- Expansion `(∑ j : Fin m, f j) ^ k = ∑ α : Fin k → Fin m, ∏ r : Fin k, f (α r)`. -/
theorem sum_pow_eq_sum_pi {m : ℕ} (f : Fin m → ℝ) :
    ∀ k : ℕ, (∑ j : Fin m, f j) ^ k = ∑ α : Fin k → Fin m, ∏ r : Fin k, f (α r)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, sum_pow_eq_sum_pi f k, Finset.sum_mul]
    let e : (Fin k → Fin m) × Fin m ≃ (Fin (k + 1) → Fin m) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun α => (fun r => α r.castSucc, α (Fin.last k))
        left_inv := fun ⟨α, j⟩ => Prod.ext (funext fun r => by simp [Fin.snoc_castSucc]) (by simp [Fin.snoc_last])
        right_inv := fun α => funext fun r => Fin.lastCases (by simp [Fin.snoc_last])
          (fun i => by simp [Fin.snoc_castSucc]) r }
    rw [← Equiv.sum_comp e]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [e]
    rw [Fin.prod_univ_castSucc]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i _ => congrArg f (by simp [Fin.snoc_castSucc]))
      (congrArg f (by simp [Fin.snoc_last]))

/-- For every `s > 0`, the Gaussian kernel `e^{-s² ‖x - y‖²}` on `ℝ^m` is strictly positive definite
on every finite set `S`. -/
theorem gaussian_strict_pos_def {m : ℕ} (S : Finset (EuclideanSpace ℝ (Fin m)))
    (w : EuclideanSpace ℝ (Fin m) → ℝ) {s : ℝ} (hs : 0 < s) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S, w x * w y * Real.exp (-(s ^ 2 * ‖x - y‖ ^ 2)) ∧
    (∑ x ∈ S, ∑ y ∈ S, w x * w y * Real.exp (-(s ^ 2 * ‖x - y‖ ^ 2)) = 0 →
      ∀ x ∈ S, w x = 0) := by
  classical
  let u : EuclideanSpace ℝ (Fin m) → ℝ := fun x => w x * Real.exp (-(s ^ 2 * ‖x‖ ^ 2))
  let term : ℕ → ℝ := fun k =>
    ((2 * s ^ 2) ^ k / (k.factorial : ℝ)) *
      ∑ α : Fin k → Fin m, (∑ x ∈ S, u x * ∏ r : Fin k, x (α r)) ^ 2
  have hterm_nn : ∀ k, 0 ≤ term k := fun k =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hterm_eq : ∀ k, term k =
      ∑ x ∈ S, ∑ y ∈ S, u x * u y * ((2 * s ^ 2 * inner ℝ x y) ^ k / (k.factorial : ℝ)) := by
    intro k
    dsimp only [term]
    have hinner : ∀ x y : EuclideanSpace ℝ (Fin m),
        (inner ℝ x y) ^ k = ∑ α : Fin k → Fin m, (∏ r : Fin k, x (α r)) * (∏ r : Fin k, y (α r)) := by
      intro x y
      have hdot : inner ℝ x y = ∑ j : Fin m, x j * y j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hdot, sum_pow_eq_sum_pi]
      refine Finset.sum_congr rfl fun α _ => Finset.prod_mul_distrib
    have hsq : ∑ α : Fin k → Fin m, (∑ x ∈ S, u x * ∏ r : Fin k, x (α r)) ^ 2 =
        ∑ x ∈ S, ∑ y ∈ S, u x * u y * (inner ℝ x y) ^ k := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hinner x y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => by ring
    rw [hsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_pow]; ring
  have hpair_hasSum : ∀ x y : EuclideanSpace ℝ (Fin m),
      HasSum (fun k : ℕ => u x * u y * ((2 * s ^ 2 * inner ℝ x y) ^ k / (k.factorial : ℝ)))
        (w x * w y * Real.exp (-(s ^ 2 * ‖x - y‖ ^ 2))) := by
    intro x y
    have hexp : HasSum (fun k : ℕ => (2 * s ^ 2 * inner ℝ x y) ^ k / (k.factorial : ℝ))
        (Real.exp (2 * s ^ 2 * inner ℝ x y)) := by
      simpa [Real.exp_eq_exp_ℝ] using
        NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (2 * s ^ 2 * inner ℝ x y)
    have hmul := hexp.mul_left (u x * u y)
    have hval : u x * u y * Real.exp (2 * s ^ 2 * inner ℝ x y) =
        w x * w y * Real.exp (-(s ^ 2 * ‖x - y‖ ^ 2)) := by
      dsimp only [u]
      rw [show w x * Real.exp (-(s ^ 2 * ‖x‖ ^ 2)) * (w y * Real.exp (-(s ^ 2 * ‖y‖ ^ 2))) *
            Real.exp (2 * s ^ 2 * inner ℝ x y) =
          w x * w y * (Real.exp (-(s ^ 2 * ‖x‖ ^ 2)) * Real.exp (-(s ^ 2 * ‖y‖ ^ 2)) *
            Real.exp (2 * s ^ 2 * inner ℝ x y)) by ring]
      rw [← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]
      congr 2; ring
    rwa [hval] at hmul
  have hsum_hasSum : HasSum term
      (∑ x ∈ S, ∑ y ∈ S, w x * w y * Real.exp (-(s ^ 2 * ‖x - y‖ ^ 2))) := by
    have h1 := hasSum_sum fun x (_ : x ∈ S) =>
      hasSum_sum fun y (_ : y ∈ S) => hpair_hasSum x y
    exact h1.congr_fun fun k => hterm_eq k
  refine ⟨hsum_hasSum.nonneg hterm_nn, fun hzero => ?_⟩
  have hall0 : ∀ k : ℕ, term k = 0 := fun k => by
    have hle : term k ≤ ∑' n, term n :=
      hsum_hasSum.summable.le_tsum k fun j _ => hterm_nn j
    rw [hsum_hasSum.tsum_eq, hzero] at hle
    exact le_antisymm hle (hterm_nn k)
  have hα0 : ∀ (k : ℕ) (α : Fin k → Fin m), ∑ x ∈ S, u x * ∏ r : Fin k, x (α r) = 0 := by
    intro k α
    have hk := hall0 k
    have hcpos : 0 < (2 * s ^ 2) ^ k / (k.factorial : ℝ) := by positivity
    have hsum0 : ∑ β : Fin k → Fin m, (∑ x ∈ S, u x * ∏ r : Fin k, x (β r)) ^ 2 = 0 :=
      (mul_eq_zero.mp hk).resolve_left (ne_of_gt hcpos)
    have hsq0 : (∑ x ∈ S, u x * ∏ r : Fin k, x (α r)) ^ 2 = 0 := by
      have hle : (∑ x ∈ S, u x * ∏ r : Fin k, x (α r)) ^ 2 ≤
          ∑ β : Fin k → Fin m, (∑ x ∈ S, u x * ∏ r : Fin k, x (β r)) ^ 2 :=
        Finset.single_le_sum (f := fun β : Fin k → Fin m => (∑ x ∈ S, u x * ∏ r : Fin k, x (β r)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ α)
      nlinarith [sq_nonneg (∑ x ∈ S, u x * ∏ r : Fin k, x (α r))]
    exact sq_eq_zero_iff.mp hsq0
  obtain ⟨v, hv⟩ := exists_separating_dir S
  have hpow0 : ∀ k : ℕ, ∑ x ∈ S, u x * (inner ℝ v x) ^ k = 0 := by
    intro k
    have hexp : ∀ x : EuclideanSpace ℝ (Fin m),
        (inner ℝ v x) ^ k = ∑ α : Fin k → Fin m, (∏ r : Fin k, v (α r)) * (∏ r : Fin k, x (α r)) := by
      intro x
      have hdot : inner ℝ v x = ∑ j : Fin m, v j * x j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hdot, sum_pow_eq_sum_pi]
      refine Finset.sum_congr rfl fun α _ => Finset.prod_mul_distrib
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun α _ => ?_
    have hfac : ∑ x ∈ S, u x * ((∏ r : Fin k, v (α r)) * ∏ r : Fin k, x (α r)) =
        (∏ r : Fin k, v (α r)) * ∑ x ∈ S, u x * ∏ r : Fin k, x (α r) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hfac, hα0 k α, mul_zero]
  have hpoly0 : ∀ P : Polynomial ℝ, ∑ x ∈ S, u x * P.eval (inner ℝ v x) = 0 := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add, mul_add, Finset.sum_add_distrib, hp, hq, add_zero]
    | monomial n c =>
      simp only [Polynomial.eval_monomial]
      have hfac : ∑ x ∈ S, u x * (c * (inner ℝ v x) ^ n) = c * ∑ x ∈ S, u x * (inner ℝ v x) ^ n := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hfac, hpow0 n, mul_zero]
  intro x hx
  let L : Polynomial ℝ := ∏ y ∈ S.erase x, (Polynomial.X - Polynomial.C (inner ℝ v y))
  have hL0 := hpoly0 L
  rw [Finset.sum_eq_single x] at hL0
  · have hLx : L.eval (inner ℝ v x) ≠ 0 := by
      simp only [L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      refine Finset.prod_ne_zero_iff.mpr fun y hy => ?_
      have ⟨hyx, hyS⟩ := Finset.mem_erase.mp hy
      exact sub_ne_zero.mpr (hv x hx y hyS (Ne.symm hyx))
    have hux : u x = 0 := (mul_eq_zero.mp hL0).resolve_right hLx
    exact (mul_eq_zero.mp hux).resolve_right (ne_of_gt (Real.exp_pos _))
  · intro y hyS hyx
    have hLy : L.eval (inner ℝ v y) = 0 := by
      simp only [L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hyx, hyS⟩) (sub_self _)
    rw [hLy, mul_zero]
  · intro hnx; exact absurd hx hnx

/-- Exact 1D FTC identity for `∫_a^b 2 (1 - e^{-r² s²}) / s² ds` (`0 < a ≤ b`, `0 ≤ r`). -/
theorem integral_gauss_kernel_eq {r a b : ℝ} (_hr : 0 ≤ r) (ha : 0 < a) (hab : a ≤ b) :
    ∫ s in a..b, 2 * (1 - Real.exp (-(r ^ 2 * s ^ 2))) / s ^ 2 =
      (-2 * (1 - Real.exp (-(r ^ 2 * b ^ 2))) / b) -
      (-2 * (1 - Real.exp (-(r ^ 2 * a ^ 2))) / a) +
      4 * r * ∫ z in (r * a)..(r * b), Real.exp (-(z ^ 2)) := by
  let F : ℝ → ℝ := fun s => -2 * (1 - Real.exp (-(r ^ 2 * s ^ 2))) / s
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt F (2 * (1 - Real.exp (-(r ^ 2 * s ^ 2))) / s ^ 2 - 4 * r ^ 2 * Real.exp (-(r ^ 2 * s ^ 2))) s := by
    intro s hs
    have hs_pos : 0 < s := by
      rw [uIcc_of_le hab] at hs; linarith [hs.1]
    have hs0 : s ≠ 0 := ne_of_gt hs_pos
    have h1 : HasDerivAt (fun t : ℝ => -(r ^ 2 * t ^ 2)) (-(r ^ 2 * (2 * s))) s := by
      have hpow : HasDerivAt (fun t : ℝ => (-r ^ 2) * t ^ 2) ((-r ^ 2) * ((2 : ℕ) * s ^ (2 - 1))) s :=
        (hasDerivAt_pow 2 s).const_mul (-r ^ 2)
      have hfun : (fun t : ℝ => -(r ^ 2 * t ^ 2)) = (fun t : ℝ => (-r ^ 2) * t ^ 2) :=
        funext fun t => by ring
      rw [hfun]
      exact hpow.congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(r ^ 2 * t ^ 2)))
        (Real.exp (-(r ^ 2 * s ^ 2)) * (-(r ^ 2 * (2 * s)))) s :=
      h1.exp
    have h3 : HasDerivAt (fun t : ℝ => -2 * (1 - Real.exp (-(r ^ 2 * t ^ 2))))
        (-2 * (0 - Real.exp (-(r ^ 2 * s ^ 2)) * (-(r ^ 2 * (2 * s))))) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub h2).const_mul (-2)
    have h4 := h3.div (hasDerivAt_id s) hs0
    refine h4.congr_deriv ?_
    dsimp only [id]
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
    field_simp [hs0, hs2]; ring
  have hcont1 : ContinuousOn (fun s : ℝ => 2 * (1 - Real.exp (-(r ^ 2 * s ^ 2))) / s ^ 2) (uIcc a b) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => ?_
    rw [uIcc_of_le hab] at hs; exact pow_ne_zero 2 (ne_of_gt (by linarith [hs.1]))
  have hcont2 : ContinuousOn (fun s : ℝ => 4 * r ^ 2 * Real.exp (-(r ^ 2 * s ^ 2))) (uIcc a b) := by
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont1.sub hcont2).intervalIntegrable)
  rw [intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable] at hftc
  have hscale : ∫ s in a..b, 4 * r ^ 2 * Real.exp (-(r ^ 2 * s ^ 2)) =
      4 * r * ∫ z in (r * a)..(r * b), Real.exp (-(z ^ 2)) := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hsub := intervalIntegral.integral_comp_mul_left
        (f := fun z : ℝ => Real.exp (-(z ^ 2))) (a := a) (b := b) hr0
      have heq : ∫ s in a..b, 4 * r ^ 2 * Real.exp (-(r ^ 2 * s ^ 2)) =
          4 * r ^ 2 * ∫ s in a..b, Real.exp (-((r * s) ^ 2)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ => by ring_nf
      rw [heq]
      change 4 * r ^ 2 * ∫ s in a..b, (fun z : ℝ => Real.exp (-(z ^ 2))) (r * s) = _
      rw [hsub, smul_eq_mul]
      field_simp [hr0]
  dsimp only [F] at hftc
  linarith

/-- Positive constant `C_G = 4 * sup_{L ≥ 0} ∫_0^L e^{-z²} dz` (no `integral_gaussian` needed!). -/
theorem exists_gauss_const :
    ∃ C : ℝ, 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, 0 < L₀ ∧
        ∀ L : ℝ, L₀ ≤ L → |4 * (∫ z in (0 : ℝ)..L, Real.exp (-(z ^ 2))) - C| < ε := by
  let g : ℝ → ℝ := fun L => 4 * ∫ z in (0 : ℝ)..L, Real.exp (-(z ^ 2))
  have hint_g : ∀ u v : ℝ, IntervalIntegrable (fun z : ℝ => Real.exp (-(z ^ 2))) MeasureTheory.volume u v :=
    fun u v => (show Continuous (fun z : ℝ => Real.exp (-(z ^ 2))) by fun_prop).intervalIntegrable u v
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    intro a ha b hb hab
    dsimp only [g]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint_g 0 a) (hint_g a b)
    have hnn : 0 ≤ ∫ z in a..b, Real.exp (-(z ^ 2)) :=
      intervalIntegral.integral_nonneg hab fun _ _ => le_of_lt (Real.exp_pos _)
    linarith
  have hg_ub : ∀ L : ℝ, 0 ≤ L → g L ≤ 8 := by
    intro L hL
    dsimp only [g]
    by_cases hL1 : L ≤ 1
    · have hle : ∫ z in (0 : ℝ)..L, Real.exp (-(z ^ 2)) ≤ ∫ _z in (0 : ℝ)..L, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on hL (hint_g 0 L) intervalIntegrable_const fun z _ => ?_
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hle
      linarith
    · push Not at hL1
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint_g 0 1) (hint_g 1 L)
      have h1 : ∫ z in (0 : ℝ)..1, Real.exp (-(z ^ 2)) ≤ 1 := by
        have hle := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
          (hint_g 0 1) intervalIntegrable_const
          (fun z _ => Real.exp_le_one_iff.mpr (by nlinarith : -(z ^ 2) ≤ 0))
        simpa using hle
      have h2 : ∫ z in (1 : ℝ)..L, Real.exp (-(z ^ 2)) ≤ 1 := by
        have hle : ∫ z in (1 : ℝ)..L, Real.exp (-(z ^ 2)) ≤ ∫ z in (1 : ℝ)..L, (1 / z ^ 2 : ℝ) := by
          refine intervalIntegral.integral_mono_on (le_of_lt hL1) (hint_g 1 L) ?_ fun z hz => ?_
          · exact (ContinuousOn.div continuousOn_const (by fun_prop) fun z hz => by
              rw [uIcc_of_le (le_of_lt hL1)] at hz; exact pow_ne_zero 2 (ne_of_gt (by linarith [hz.1]))).intervalIntegrable
          · have hpos : 0 < z ^ 2 := sq_pos_of_pos (by linarith [hz.1])
            rw [Real.exp_neg, le_div_iff₀ hpos, inv_mul_le_iff₀ (Real.exp_pos _)]
            linarith [Real.add_one_le_exp (z ^ 2)]
        have hftc : ∫ z in (1 : ℝ)..L, (1 / z ^ 2 : ℝ) = (-1 / L) - (-1 / 1) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z : ℝ => -1 / z) ?_ ?_
          · intro z hz
            rw [uIcc_of_le (le_of_lt hL1)] at hz
            have hz0 : z ≠ 0 := ne_of_gt (by linarith [hz.1])
            have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
            exact ((hasDerivAt_const z (-1 : ℝ)).div (hasDerivAt_id z) hz0).congr_deriv (by
              dsimp only [id]; field_simp [hz0, hz2]; ring)
          · exact (ContinuousOn.div continuousOn_const (by fun_prop) fun z hz => by
              rw [uIcc_of_le (le_of_lt hL1)] at hz; exact pow_ne_zero 2 (ne_of_gt (by linarith [hz.1]))).intervalIntegrable
        rw [hftc, neg_div, neg_div, div_one] at hle
        have hinv : 0 < 1 / L := by positivity
        linarith
      linarith
  let C := sSup (g '' Set.Ici 0)
  have hne : (g '' Set.Ici 0).Nonempty := ⟨g 0, 0, le_refl _, rfl⟩
  have hbdd : BddAbove (g '' Set.Ici 0) := ⟨8, by rintro _ ⟨L, hL, rfl⟩; exact hg_ub L hL⟩
  have hC_pos : 0 < C := by
    have hg1_pos : 0 < g 1 := by
      dsimp only [g]
      have hge : ∫ _z in (0 : ℝ)..1, Real.exp (-1) ≤ ∫ z in (0 : ℝ)..1, Real.exp (-(z ^ 2)) := by
        refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const (hint_g 0 1) fun z hz => ?_
        exact Real.exp_le_exp.mpr (by nlinarith [hz.1, hz.2])
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hge
      linarith [Real.exp_pos (-1)]
    exact lt_of_lt_of_le hg1_pos (le_csSup hbdd ⟨1, by norm_num, rfl⟩)
  refine ⟨C, hC_pos, fun ε hε => ?_⟩
  obtain ⟨y, ⟨L₁, hL₁, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne (show C - ε < C by linarith)
  refine ⟨max 1 L₁, by positivity, fun L hL => ?_⟩
  have hL0 : 0 ≤ L := le_trans (by norm_num) (le_trans (le_max_left 1 L₁) hL)
  have hgL_le : g L ≤ C := le_csSup hbdd ⟨L, hL0, rfl⟩
  have hgL_ge : g L₁ ≤ g L := hg_mono hL₁ hL0 ((le_max_right 1 L₁).trans hL)
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Per-pair quantitative tail bound for the Gaussian kernel integral. -/
theorem pair_gauss_err {C r a b ε D L₀ rmin : ℝ}
    (hr : 0 < r) (ha_pos : 0 < a) (hab : a ≤ b) (hε : 0 < ε) (hD_pos : 0 < D)
    (hL₀_pos : 0 < L₀) (hrmin_pos : 0 < rmin)
    (hr_ge : rmin ≤ r) (ha_le : a ≤ ε / (24 * D))
    (hb_ge1 : L₀ / rmin ≤ b) (hb_ge2 : 16 * D / ε ≤ b)
    (hL₀ : ∀ L : ℝ, L₀ ≤ L → |4 * (∫ z in (0 : ℝ)..L, Real.exp (-(z ^ 2))) - C| < ε / (4 * D)) :
    |(∫ s in a..b, 2 * (1 - Real.exp (-(r ^ 2 * s ^ 2))) / s ^ 2) - C * r| ≤
      (r ^ 2 + r + 1) * (ε / D) := by
  rw [integral_gauss_kernel_eq (le_of_lt hr) ha_pos hab]
  have hint_g : ∀ u v : ℝ, IntervalIntegrable (fun z : ℝ => Real.exp (-(z ^ 2))) MeasureTheory.volume u v :=
    fun u v => (show Continuous (fun z : ℝ => Real.exp (-(z ^ 2))) by fun_prop).intervalIntegrable u v
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint_g 0 (r * a)) (hint_g (r * a) (r * b))
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have he1 : |-2 * (1 - Real.exp (-(r ^ 2 * b ^ 2))) / b| ≤ ε / (8 * D) := by
    have h1e : 0 ≤ 1 - Real.exp (-(r ^ 2 * b ^ 2)) := by
      linarith [Real.exp_le_one_iff.mpr (show -(r ^ 2 * b ^ 2) ≤ 0 by nlinarith)]
    have h1e' : 1 - Real.exp (-(r ^ 2 * b ^ 2)) ≤ 1 := by linarith [Real.exp_pos (-(r ^ 2 * b ^ 2))]
    rw [abs_div, abs_of_pos hb_pos, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg h1e]
    calc 2 * (1 - Real.exp (-(r ^ 2 * b ^ 2))) / b ≤ 2 / b := by gcongr; linarith
      _ ≤ 2 / (16 * D / ε) := by gcongr
      _ = ε / (8 * D) := by field_simp [ne_of_gt hε, ne_of_gt hD_pos]; ring
  have he2 : |-2 * (1 - Real.exp (-(r ^ 2 * a ^ 2))) / a| ≤ r ^ 2 * (ε / (12 * D)) := by
    have h1e : 0 ≤ 1 - Real.exp (-(r ^ 2 * a ^ 2)) := by
      linarith [Real.exp_le_one_iff.mpr (show -(r ^ 2 * a ^ 2) ≤ 0 by nlinarith)]
    have h1e' : 1 - Real.exp (-(r ^ 2 * a ^ 2)) ≤ r ^ 2 * a ^ 2 := by
      linarith [Real.add_one_le_exp (-(r ^ 2 * a ^ 2))]
    rw [abs_div, abs_of_pos ha_pos, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg h1e]
    calc 2 * (1 - Real.exp (-(r ^ 2 * a ^ 2))) / a ≤ 2 * (r ^ 2 * a ^ 2) / a := by gcongr
      _ = 2 * r ^ 2 * a := by field_simp [ne_of_gt ha_pos]
      _ ≤ 2 * r ^ 2 * (ε / (24 * D)) := by gcongr
      _ = r ^ 2 * (ε / (12 * D)) := by ring
  have he3 : |4 * r * ∫ z in (0 : ℝ)..(r * a), Real.exp (-(z ^ 2))| ≤ r ^ 2 * (ε / (6 * D)) := by
    have hnn : 0 ≤ ∫ z in (0 : ℝ)..(r * a), Real.exp (-(z ^ 2)) :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ => le_of_lt (Real.exp_pos _)
    have hle : ∫ z in (0 : ℝ)..(r * a), Real.exp (-(z ^ 2)) ≤ r * a := by
      have h1 := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ r * a)
        (hint_g 0 (r * a)) intervalIntegrable_const
        (fun z _ => Real.exp_le_one_iff.mpr (by nlinarith : -(z ^ 2) ≤ 0))
      simpa using h1
    rw [abs_of_nonneg (by positivity)]
    calc 4 * r * ∫ z in (0 : ℝ)..(r * a), Real.exp (-(z ^ 2)) ≤ 4 * r * (r * a) := by gcongr
      _ = 4 * r ^ 2 * a := by ring
      _ ≤ 4 * r ^ 2 * (ε / (24 * D)) := by gcongr
      _ = r ^ 2 * (ε / (6 * D)) := by ring
  have he4 : |r * (4 * (∫ z in (0 : ℝ)..(r * b), Real.exp (-(z ^ 2))) - C)| ≤ r * (ε / (4 * D)) := by
    have hrb : L₀ ≤ r * b := by
      calc L₀ = rmin * (L₀ / rmin) := by field_simp [ne_of_gt hrmin_pos]
        _ ≤ r * b := mul_le_mul hr_ge hb_ge1 (div_nonneg (le_of_lt hL₀_pos) (le_of_lt hrmin_pos)) (le_of_lt hr)
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (le_of_lt (hL₀ (r * b) hrb)) (le_of_lt hr)
  have htot :
      ((-2 * (1 - Real.exp (-(r ^ 2 * b ^ 2))) / b) -
       (-2 * (1 - Real.exp (-(r ^ 2 * a ^ 2))) / a) +
       4 * r * (∫ z in (r * a)..(r * b), Real.exp (-(z ^ 2)))) - C * r =
      (-2 * (1 - Real.exp (-(r ^ 2 * b ^ 2))) / b) -
      (-2 * (1 - Real.exp (-(r ^ 2 * a ^ 2))) / a) +
      (r * (4 * (∫ z in (0 : ℝ)..(r * b), Real.exp (-(z ^ 2))) - C) -
       4 * r * (∫ z in (0 : ℝ)..(r * a), Real.exp (-(z ^ 2)))) := by
    have h4r : 4 * r * (∫ z in (r * a)..(r * b), Real.exp (-(z ^ 2))) =
        4 * r * (∫ z in (0 : ℝ)..(r * b), Real.exp (-(z ^ 2))) -
        4 * r * (∫ z in (0 : ℝ)..(r * a), Real.exp (-(z ^ 2))) := by
      have hs : (∫ z in (r * a)..(r * b), Real.exp (-(z ^ 2))) =
          (∫ z in (0 : ℝ)..(r * b), Real.exp (-(z ^ 2))) -
          (∫ z in (0 : ℝ)..(r * a), Real.exp (-(z ^ 2))) := by linarith
      rw [hs, mul_sub]
    rw [h4r]; ring
  rw [htot]
  have htri :
      |(-2 * (1 - Real.exp (-(r ^ 2 * b ^ 2))) / b) -
       (-2 * (1 - Real.exp (-(r ^ 2 * a ^ 2))) / a) +
       (r * (4 * (∫ z in (0 : ℝ)..(r * b), Real.exp (-(z ^ 2))) - C) -
        4 * r * ∫ z in (0 : ℝ)..(r * a), Real.exp (-(z ^ 2)))| ≤
      ε / (8 * D) + r ^ 2 * (ε / (12 * D)) + r * (ε / (4 * D)) + r ^ 2 * (ε / (6 * D)) := by
    calc |(-2 * (1 - Real.exp (-(r ^ 2 * b ^ 2))) / b) -
          (-2 * (1 - Real.exp (-(r ^ 2 * a ^ 2))) / a) +
          (r * (4 * (∫ z in (0 : ℝ)..(r * b), Real.exp (-(z ^ 2))) - C) -
           4 * r * ∫ z in (0 : ℝ)..(r * a), Real.exp (-(z ^ 2)))|
        ≤ |(-2 * (1 - Real.exp (-(r ^ 2 * b ^ 2))) / b) -
            (-2 * (1 - Real.exp (-(r ^ 2 * a ^ 2))) / a)| +
          |r * (4 * (∫ z in (0 : ℝ)..(r * b), Real.exp (-(z ^ 2))) - C) -
           4 * r * ∫ z in (0 : ℝ)..(r * a), Real.exp (-(z ^ 2))| := abs_add_le _ _
      _ ≤ |-2 * (1 - Real.exp (-(r ^ 2 * b ^ 2))) / b| +
          |-2 * (1 - Real.exp (-(r ^ 2 * a ^ 2))) / a| +
          |r * (4 * (∫ z in (0 : ℝ)..(r * b), Real.exp (-(z ^ 2))) - C)| +
          |4 * r * ∫ z in (0 : ℝ)..(r * a), Real.exp (-(z ^ 2))| := by
            linarith [abs_sub (-2 * (1 - Real.exp (-(r ^ 2 * b ^ 2))) / b)
              (-2 * (1 - Real.exp (-(r ^ 2 * a ^ 2))) / a),
              abs_sub (r * (4 * (∫ z in (0 : ℝ)..(r * b), Real.exp (-(z ^ 2))) - C))
              (4 * r * ∫ z in (0 : ℝ)..(r * a), Real.exp (-(z ^ 2)))]
      _ ≤ _ := by linarith
  have hpos_ed : 0 < ε / D := by positivity
  have hrew1 : ε / (8 * D) = (1 / 8) * (ε / D) := by ring
  have hrew2 : ε / (12 * D) = (1 / 12) * (ε / D) := by ring
  have hrew3 : ε / (4 * D) = (1 / 4) * (ε / D) := by ring
  have hrew4 : ε / (6 * D) = (1 / 6) * (ε / D) := by ring
  rw [hrew1, hrew2, hrew3, hrew4] at htri
  nlinarith [sq_nonneg r, hr]

/-- `EuclideanSpace ℝ (Fin m)` is of strict negative type. -/
theorem euclidean_strictNegType (m : ℕ) : IsStrictNegType (EuclideanSpace ℝ (Fin m)) := by
  intro S w hw
  obtain ⟨C, hC_pos, hC_lim⟩ := exists_gauss_const
  let Φ : ℝ → ℝ := fun s => ∑ x ∈ S, ∑ y ∈ S, w x * w y * Real.exp (-(s ^ 2 * ‖x - y‖ ^ 2))
  have hΦ_nn : ∀ s : ℝ, 0 < s → 0 ≤ Φ s := fun s hs => (gaussian_strict_pos_def S w hs).1
  have hΦ_cont : Continuous Φ := by
    dsimp only [Φ]
    refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => by fun_prop
  -- For any `0 < a ≤ 1/2` and `2 ≤ b`, `∫_{1/2}^2 (2 / s^2) Φ(s) ds ≤ - ∑_{x,y} w_x w_y ∫_a^b 2(1-e^{-s^2‖x-y‖^2})/s^2 ds`
  let J0 : ℝ := ∫ s in (1 / 2 : ℝ)..2, (2 / s ^ 2) * Φ s
  have hJ0_nn : 0 ≤ J0 :=
    intervalIntegral.integral_nonneg (by norm_num) fun s hs =>
      mul_nonneg (by positivity) (hΦ_nn s (by linarith [hs.1]))
  have hmain : J0 ≤ -(C * ∑ x ∈ S, ∑ y ∈ S, w x * w y * dist x y) := by
    -- Show for every `ε > 0`, `J0 ≤ -(C * sum) + ε`!
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set D := ∑ x ∈ S, ∑ y ∈ S, |w x * w y| * (dist x y ^ 2 + dist x y + 1) + 1
    have hD_pos : 0 < D := by positivity
    -- Pick `L₀` so `|4 ∫_0^L e^{-z²} dz - C| < ε / (4 * D)` for all `L ≥ L₀`
    obtain ⟨L₀, hL₀_pos, hL₀⟩ := hC_lim (ε / (4 * D)) (by positivity)
    -- Minimum nonzero distance among distinct pairs in `S`
    have hex_rmin : ∃ rmin : ℝ, 0 < rmin ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → rmin ≤ dist x y := by
      let P := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
      by_cases hP : P.Nonempty
      · obtain ⟨p0, hp0, hmin⟩ := P.exists_min_image (fun p => dist p.1 p.2) hP
        refine ⟨dist p0.1 p0.2, dist_pos.mpr (Finset.mem_filter.mp hp0).2, fun x hx y hy hxy => ?_⟩
        exact hmin (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩)
      · refine ⟨1, by norm_num, fun x hx y hy hxy => ?_⟩
        exact absurd ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩⟩ hP
    obtain ⟨rmin, hrmin_pos, hrmin_le⟩ := hex_rmin
    let a : ℝ := min (1 / 2) (ε / (24 * D))
    let b : ℝ := max 2 (max (L₀ / rmin) (16 * D / ε))
    have ha_pos : 0 < a := lt_min (by norm_num) (by positivity)
    have ha_le : a ≤ 1 / 2 := min_le_left _ _
    have hb_ge2 : 2 ≤ b := le_max_left _ _
    have hab : a ≤ b := by linarith
    -- Step 1: `J0 ≤ ∫_a^b (2 / s^2) Φ(s) ds`
    have hcont_int : ContinuousOn (fun s : ℝ => (2 / s ^ 2) * Φ s) (uIcc a b) := by
      refine ContinuousOn.mul ?_ hΦ_cont.continuousOn
      refine ContinuousOn.div continuousOn_const (by fun_prop) fun s hs => ?_
      rw [uIcc_of_le hab] at hs; exact pow_ne_zero 2 (ne_of_gt (by linarith [hs.1]))
    have hJ0_le : J0 ≤ ∫ s in a..b, (2 / s ^ 2) * Φ s := by
      have hi1 : IntervalIntegrable (fun s => (2 / s ^ 2) * Φ s) MeasureTheory.volume a (1 / 2) :=
        (hcont_int.mono (by rw [uIcc_of_le ha_le, uIcc_of_le hab]; exact Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable
      have hi2 : IntervalIntegrable (fun s => (2 / s ^ 2) * Φ s) MeasureTheory.volume (1 / 2) 2 :=
        (hcont_int.mono (by rw [uIcc_of_le (by norm_num : (1/2 : ℝ) ≤ 2), uIcc_of_le hab]; exact Set.Icc_subset_Icc ha_le hb_ge2)).intervalIntegrable
      have hi3 : IntervalIntegrable (fun s => (2 / s ^ 2) * Φ s) MeasureTheory.volume a 2 :=
        (hcont_int.mono (by rw [uIcc_of_le (by linarith : a ≤ 2), uIcc_of_le hab]; exact Set.Icc_subset_Icc_right hb_ge2)).intervalIntegrable
      have hi4 : IntervalIntegrable (fun s => (2 / s ^ 2) * Φ s) MeasureTheory.volume 2 b :=
        (hcont_int.mono (by rw [uIcc_of_le hb_ge2, uIcc_of_le hab]; exact Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable
      have h1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have h2 := intervalIntegral.integral_add_adjacent_intervals hi3 hi4
      have hnn1 : 0 ≤ ∫ s in a..(1 / 2 : ℝ), (2 / s ^ 2) * Φ s :=
        intervalIntegral.integral_nonneg ha_le fun s hs =>
          mul_nonneg (by positivity) (hΦ_nn s (by linarith [hs.1]))
      have hnn2 : 0 ≤ ∫ s in (2 : ℝ)..b, (2 / s ^ 2) * Φ s :=
        intervalIntegral.integral_nonneg hb_ge2 fun s hs =>
          mul_nonneg (by positivity) (hΦ_nn s (by linarith [hs.1]))
      dsimp only [J0]; linarith
    -- Step 2: `∫_a^b (2 / s^2) Φ(s) ds = - ∑_{x,y} w_x w_y ∫_a^b 2 (1 - e^{-s^2 ‖x-y‖^2}) / s^2 ds`
    have hkill : ∀ s : ℝ, (2 / s ^ 2) * Φ s =
        -(∑ x ∈ S, ∑ y ∈ S, w x * w y * (2 * (1 - Real.exp (-(dist x y ^ 2 * s ^ 2))) / s ^ 2)) := by
      intro s
      have hzero_const : ∑ x ∈ S, ∑ y ∈ S, w x * w y * (2 / s ^ 2) = 0 := by
        have h1 : ∑ x ∈ S, ∑ y ∈ S, w x * w y * (2 / s ^ 2) =
            (∑ x ∈ S, w x) * (∑ y ∈ S, w y) * (2 / s ^ 2) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [h1, hw, zero_mul, zero_mul]
      dsimp only [Φ]
      rw [Finset.mul_sum]
      have hsub : ∑ x ∈ S, (2 / s ^ 2) * ∑ y ∈ S, w x * w y * Real.exp (-(s ^ 2 * ‖x - y‖ ^ 2)) +
          ∑ x ∈ S, ∑ y ∈ S, w x * w y * (2 * (1 - Real.exp (-(dist x y ^ 2 * s ^ 2))) / s ^ 2) =
          ∑ x ∈ S, ∑ y ∈ S, w x * w y * (2 / s ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [dist_eq_norm, mul_comm (‖x - y‖ ^ 2) (s ^ 2)]
        ring
      linarith
    have hint_id : ∫ s in a..b, (2 / s ^ 2) * Φ s =
        -(∑ x ∈ S, ∑ y ∈ S, w x * w y *
          ∫ s in a..b, 2 * (1 - Real.exp (-(dist x y ^ 2 * s ^ 2))) / s ^ 2) := by
      simp_rw [hkill]
      rw [intervalIntegral.integral_neg]
      congr 1
      have hcont_xy : ∀ x ∈ S, ∀ y ∈ S,
          ContinuousOn (fun s => w x * w y * (2 * (1 - Real.exp (-(dist x y ^ 2 * s ^ 2))) / s ^ 2)) (uIcc a b) :=
        fun x _ y _ => ContinuousOn.mul continuousOn_const (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => by
          rw [uIcc_of_le hab] at hs; exact pow_ne_zero 2 (ne_of_gt (by linarith [hs.1])))
      have hint_xy : ∀ x ∈ S, ∀ y ∈ S,
          IntervalIntegrable (fun s => w x * w y * (2 * (1 - Real.exp (-(dist x y ^ 2 * s ^ 2))) / s ^ 2))
            MeasureTheory.volume a b := fun x hx y hy => (hcont_xy x hx y hy).intervalIntegrable
      have hint_x : ∀ x ∈ S,
          IntervalIntegrable (fun s => ∑ y ∈ S, w x * w y * (2 * (1 - Real.exp (-(dist x y ^ 2 * s ^ 2))) / s ^ 2))
            MeasureTheory.volume a b := fun x hx =>
        (continuousOn_finsetSum S fun y hy => hcont_xy x hx y hy).intervalIntegrable
      rw [intervalIntegral.integral_finsetSum hint_x]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [intervalIntegral.integral_finsetSum fun y hy => hint_xy x hx y hy]
      refine Finset.sum_congr rfl fun y _ => intervalIntegral.integral_const_mul _ _
    -- Step 3: For each `(x, y) ∈ S × S`, bound `|(∫_a^b ...) - C * dist x y| ≤ (dist^2 + dist + 1) * ε / D`
    have hpair_err : ∀ x ∈ S, ∀ y ∈ S,
        |(∫ s in a..b, 2 * (1 - Real.exp (-(dist x y ^ 2 * s ^ 2))) / s ^ 2) - C * dist x y| ≤
          (dist x y ^ 2 + dist x y + 1) * (ε / D) := by
      intro x hx y hy
      by_cases hxy : x = y
      · subst hxy
        simp only [dist_self, zero_pow (by norm_num : 2 ≠ 0), zero_mul, neg_zero, Real.exp_zero, sub_self,
          mul_zero, zero_div, intervalIntegral.integral_zero, abs_zero]
        positivity
      · exact pair_gauss_err (dist_pos.mpr hxy) ha_pos hab hε hD_pos hL₀_pos hrmin_pos
          (hrmin_le x hx y hy hxy) (min_le_right _ _)
          (le_trans (le_max_left _ _) (le_max_right _ _))
          (le_trans (le_max_right _ _) (le_max_right _ _)) hL₀
    -- Step 4: Sum `hpair_err` over `S × S`
    have hsum_err :
        |(∑ x ∈ S, ∑ y ∈ S, w x * w y *
          ∫ s in a..b, 2 * (1 - Real.exp (-(dist x y ^ 2 * s ^ 2))) / s ^ 2) -
         C * ∑ x ∈ S, ∑ y ∈ S, w x * w y * dist x y| ≤ ε := by
      have hdiff : (∑ x ∈ S, ∑ y ∈ S, w x * w y *
            ∫ s in a..b, 2 * (1 - Real.exp (-(dist x y ^ 2 * s ^ 2))) / s ^ 2) -
          C * ∑ x ∈ S, ∑ y ∈ S, w x * w y * dist x y =
          ∑ x ∈ S, ∑ y ∈ S, w x * w y *
            ((∫ s in a..b, 2 * (1 - Real.exp (-(dist x y ^ 2 * s ^ 2))) / s ^ 2) - C * dist x y) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hdiff]
      calc |∑ x ∈ S, ∑ y ∈ S, w x * w y *
              ((∫ s in a..b, 2 * (1 - Real.exp (-(dist x y ^ 2 * s ^ 2))) / s ^ 2) - C * dist x y)|
          ≤ ∑ x ∈ S, |∑ y ∈ S, w x * w y *
              ((∫ s in a..b, 2 * (1 - Real.exp (-(dist x y ^ 2 * s ^ 2))) / s ^ 2) - C * dist x y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x ∈ S, ∑ y ∈ S, |w x * w y| *
              |(∫ s in a..b, 2 * (1 - Real.exp (-(dist x y ^ 2 * s ^ 2))) / s ^ 2) - C * dist x y| := by
            refine Finset.sum_le_sum fun x _ => ?_
            calc |∑ y ∈ S, _| ≤ ∑ y ∈ S, |w x * w y * _| := Finset.abs_sum_le_sum_abs _ _
              _ = _ := Finset.sum_congr rfl fun y _ => abs_mul _ _
        _ ≤ ∑ x ∈ S, ∑ y ∈ S, |w x * w y| * ((dist x y ^ 2 + dist x y + 1) * (ε / D)) :=
            Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
              mul_le_mul_of_nonneg_left (hpair_err x hx y hy) (abs_nonneg _)
        _ = (∑ x ∈ S, ∑ y ∈ S, |w x * w y| * (dist x y ^ 2 + dist x y + 1)) * (ε / D) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => by ring
        _ ≤ D * (ε / D) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp only [D]; linarith
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hD_pos)
    rw [abs_le] at hsum_err
    linarith
  refine ⟨by nlinarith, fun hzero => ?_⟩
  rw [hzero, mul_zero, neg_zero] at hmain
  have hJ0_eq : J0 = 0 := le_antisymm hmain hJ0_nn
  -- Continuous nonnegative function `(2 / s^2) * Φ s` on `[1/2, 2]` with zero integral vanishes at `s = 1`!
  have hΦ1 : (2 / (1 : ℝ) ^ 2) * Φ 1 = 0 := by
    by_contra hne
    have hpos : 0 < (2 / (1 : ℝ) ^ 2) * Φ 1 :=
      lt_of_le_of_ne (mul_nonneg (by norm_num) (hΦ_nn 1 (by norm_num))) (Ne.symm hne)
    have hcont : ContinuousOn (fun s : ℝ => (2 / s ^ 2) * Φ s) (Icc (1 / 2) 2) := by
      refine ContinuousOn.mul ?_ hΦ_cont.continuousOn
      refine ContinuousOn.div continuousOn_const (by fun_prop) fun s hs =>
        pow_ne_zero 2 (ne_of_gt (by linarith [hs.1]))
    have hca : ContinuousAt (fun s : ℝ => (2 / s ^ 2) * Φ s) 1 := by
      refine ContinuousAt.mul ?_ hΦ_cont.continuousAt
      exact ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hca (((2 / (1 : ℝ) ^ 2) * Φ 1) / 2) (by linarith)
    let η := min (1 / 4) (δ / 2)
    have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
    have hη1 : η ≤ 1 / 4 := min_le_left _ _
    have hη2 : η ≤ δ / 2 := min_le_right _ _
    have hlb : ∀ s ∈ Icc (1 : ℝ) (1 + η), ((2 / (1 : ℝ) ^ 2) * Φ 1) / 2 ≤ (2 / s ^ 2) * Φ s := by
      intro s hs
      have hds : dist s 1 < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
      have hval := hδ hds
      rw [Real.dist_eq, abs_lt] at hval; linarith
    have hsub_int : η * (((2 / (1 : ℝ) ^ 2) * Φ 1) / 2) ≤ ∫ s in (1 : ℝ)..(1 + η), (2 / s ^ 2) * Φ s := by
      have hi : IntervalIntegrable (fun s : ℝ => (2 / s ^ 2) * Φ s) MeasureTheory.volume 1 (1 + η) :=
        (hcont.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by norm_num) (by linarith))).intervalIntegrable
      have hle := intervalIntegral.integral_mono_on (by linarith : (1 : ℝ) ≤ 1 + η)
        intervalIntegrable_const hi hlb
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hle
      exact hle
    have hJ0_ge : ∫ s in (1 : ℝ)..(1 + η), (2 / s ^ 2) * Φ s ≤ J0 := by
      have hi1 : IntervalIntegrable (fun s : ℝ => (2 / s ^ 2) * Φ s) MeasureTheory.volume (1 / 2) 1 :=
        (hcont.mono (by rw [Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc_right (by norm_num))).intervalIntegrable
      have hi2 : IntervalIntegrable (fun s : ℝ => (2 / s ^ 2) * Φ s) MeasureTheory.volume 1 (1 + η) :=
        (hcont.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by norm_num) (by linarith))).intervalIntegrable
      have hi3 : IntervalIntegrable (fun s : ℝ => (2 / s ^ 2) * Φ s) MeasureTheory.volume (1 / 2) (1 + η) :=
        (hcont.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable
      have hi4 : IntervalIntegrable (fun s : ℝ => (2 / s ^ 2) * Φ s) MeasureTheory.volume (1 + η) 2 :=
        (hcont.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable
      have h1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have h2 := intervalIntegral.integral_add_adjacent_intervals hi3 hi4
      have hnn1 : 0 ≤ ∫ s in (1 / 2 : ℝ)..1, (2 / s ^ 2) * Φ s :=
        intervalIntegral.integral_nonneg (by norm_num) fun s hs =>
          mul_nonneg (by positivity) (hΦ_nn s (by linarith [hs.1]))
      have hnn2 : 0 ≤ ∫ s in (1 + η)..2, (2 / s ^ 2) * Φ s :=
        intervalIntegral.integral_nonneg (by linarith) fun s hs =>
          mul_nonneg (by positivity) (hΦ_nn s (by linarith [hs.1]))
      dsimp only [J0]; linarith
    have hpos_prod : 0 < η * (((2 / (1 : ℝ) ^ 2) * Φ 1) / 2) := by positivity
    linarith
  have hΦ1_0 : Φ 1 = 0 := by nlinarith
  exact (gaussian_strict_pos_def S w (by norm_num : (0 : ℝ) < 1)).2 hΦ1_0

/-- Every real inner product space (in particular every real Hilbert space) is of strict negative type. -/
theorem hilbert_strictNegType (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsStrictNegType H := by
  classical
  intro S w hw
  let M : Submodule ℝ H := Submodule.span ℝ (S : Set H)
  have _ : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ S.finite_toSet
  let m := Module.finrank ℝ M
  let b : OrthonormalBasis (Fin m) ℝ M := stdOrthonormalBasis ℝ M
  let emb : H → EuclideanSpace ℝ (Fin m) := fun x =>
    if hx : x ∈ S then b.repr ⟨x, Submodule.subset_span hx⟩ else 0
  have hemb_dist : ∀ x ∈ S, ∀ y ∈ S, dist (emb x) (emb y) = dist x y := by
    intro x hx y hy
    simp only [emb, hx, hy, ↓reduceDIte]
    exact b.repr.isometry.dist_eq ⟨x, Submodule.subset_span hx⟩ ⟨y, Submodule.subset_span hy⟩
  have hemb_inj : Set.InjOn emb (S : Set H) := by
    intro x hx y hy hxy
    have h0 : dist x y = 0 := by rw [← hemb_dist x hx y hy, hxy, dist_self]
    exact dist_eq_zero.mp h0
  let S' : Finset (EuclideanSpace ℝ (Fin m)) := S.image emb
  let w' : EuclideanSpace ℝ (Fin m) → ℝ := fun p =>
    if h : ∃ x ∈ S, emb x = p then w h.choose else 0
  have hw'_eq : ∀ x ∈ S, w' (emb x) = w x := fun x hx => by
    have hex : ∃ y ∈ S, emb y = emb x := ⟨x, hx, rfl⟩
    simp only [w', hex, ↓reduceDIte]
    have heq := hemb_inj hex.choose_spec.1 hx hex.choose_spec.2
    rw [heq]
  have hw' : ∑ p ∈ S', w' p = 0 := by
    rw [Finset.sum_image hemb_inj]
    simpa only [Finset.sum_congr rfl hw'_eq] using hw
  have hsum_eq : ∑ p ∈ S', ∑ q ∈ S', w' p * w' q * dist p q =
      ∑ x ∈ S, ∑ y ∈ S, w x * w y * dist x y := by
    rw [Finset.sum_image hemb_inj]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_image hemb_inj]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hw'_eq x hx, hw'_eq y hy, hemb_dist x hx y hy]
  obtain ⟨hle, heq0⟩ := euclidean_strictNegType m S' w' hw'
  rw [hsum_eq] at hle heq0
  exact ⟨hle, fun hz x hx => by
    rw [← hw'_eq x hx]
    exact heq0 hz (emb x) (Finset.mem_image_of_mem emb hx)⟩

/-! ## Part B: `0`-hyperbolic spaces and real trees (`Geom.IsRTree`) -/

/-- `0`-hyperbolic four-point condition for a symmetric nonnegative function `d` on a finite set `S`. -/
def FourPointOn {α : Type*} (S : Finset α) (d : α → α → ℝ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ e ∈ S,
    d a b + d c e ≤ max (d a c + d b e) (d a e + d b c)

/-- Finite-set metric axioms on `S` (allows shrinking leaf distances cleanly in induction). -/
structure FiniteMetricOn {α : Type*} (S : Finset α) (d : α → α → ℝ) : Prop where
  self_zero : ∀ x ∈ S, d x x = 0
  symm : ∀ x ∈ S, ∀ y ∈ S, d x y = d y x
  pos_of_ne : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 0 < d x y
  tri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, d x z ≤ d x y + d y z
  four_pt : FourPointOn S d

theorem FiniteMetricOn.nonneg {α : Type*} {S : Finset α} {d : α → α → ℝ}
    (hd : FiniteMetricOn S d) {x y : α} (hx : x ∈ S) (hy : y ∈ S) : 0 ≤ d x y := by
  by_cases hxy : x = y
  · subst hxy; rw [hd.self_zero x hx]
  · exact le_of_lt (hd.pos_of_ne x hx y hy hxy)

/-- **Unified Buneman + leaf-peeling strict negative type theorem**:
every finite `0`-hyperbolic metric space `(S, d)` is of strict negative type. -/
theorem strictNegType_of_fourPoint {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (S : Finset α) (_hcard : S.card = n) (d : α → α → ℝ),
      FiniteMetricOn S d →
      ∀ w : α → ℝ, (∑ x ∈ S, w x = 0) →
        (∑ x ∈ S, ∑ y ∈ S, w x * w y * d x y ≤ 0) ∧
        (∑ x ∈ S, ∑ y ∈ S, w x * w y * d x y = 0 → ∀ x ∈ S, w x = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hcard d hd w hw
    by_cases hn1 : n ≤ 1
    · have hw0 : ∀ x ∈ S, w x = 0 := fun x hx => by
        have hS1 : S.card ≤ 1 := by omega
        have hS : S = {x} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hx, fun y hy => Finset.card_le_one.mp hS1 y hy x hx⟩
        rw [hS, Finset.sum_singleton] at hw; exact hw
      have h0 : ∑ x ∈ S, ∑ y ∈ S, w x * w y * d x y = 0 :=
        Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => by rw [hw0 x hx]; ring
      exact ⟨le_of_eq h0, fun _ => hw0⟩
    by_cases hn2 : n = 2
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hcard.trans hn2)
      have ha : a ∈ ({a, b} : Finset α) := Finset.mem_insert_self _ _
      have hb : b ∈ ({a, b} : Finset α) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [Finset.sum_pair hab] at hw
      have hsum : ∑ x ∈ ({a, b} : Finset α), ∑ y ∈ ({a, b} : Finset α), w x * w y * d x y =
          -2 * w a ^ 2 * d a b := by
        rw [Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab,
          hd.self_zero a ha, hd.self_zero b hb, hd.symm b hb a ha]
        have hwb : w b = -w a := by linarith
        rw [hwb]; ring
      have hdpos : 0 < d a b := hd.pos_of_ne a ha b hb hab
      rw [hsum]
      refine ⟨by nlinarith [sq_nonneg (w a)], fun hz x hx => ?_⟩
      have hwa : w a = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w a)])
      have hwb : w b = 0 := by linarith
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hwa
      · rw [Finset.mem_singleton.mp hx]; exact hwb
    -- Main inductive step: `3 ≤ n`!
    have hn3 : 3 ≤ n := by omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let Sr : Finset α := S.erase r
    have hSr_card : 2 ≤ Sr.card := by rw [Finset.card_erase_of_mem hr]; omega
    let pairs : Finset (α × α) := (Sr ×ˢ Sr).filter (fun p => p.1 ≠ p.2)
    have hpairs_ne : pairs.Nonempty := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < Sr.card)
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩⟩
    -- Gromov product `gp x y = (d r x + d r y - d x y) / 2`
    let gp : α → α → ℝ := fun x y => (d r x + d r y - d x y) / 2
    -- Ultrametric property of `gp` on `S`: `min (gp x y) (gp y z) ≤ gp x z`
    have hgp_ultra : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, min (gp x y) (gp y z) ≤ gp x z := by
      intro x hx y hy z hz
      have h4 := hd.four_pt r hr y hy x hx z hz
      have h1 := le_max_iff.mp h4
      dsimp only [gp]
      rw [min_le_iff]
      rcases h1 with h | h
      · right; linarith
      · left; linarith [hd.symm x hx y hy]
    -- Choose distinct `(a₀, b₀)` in `Sr` maximizing `gp`
    obtain ⟨⟨a₀, b₀⟩, hpab0, hmax0⟩ := pairs.exists_max_image (fun p => gp p.1 p.2) hpairs_ne
    have ha0_Sr : a₀ ∈ Sr := (Finset.mem_product.mp (Finset.mem_filter.mp hpab0).1).1
    have hb0_Sr : b₀ ∈ Sr := (Finset.mem_product.mp (Finset.mem_filter.mp hpab0).1).2
    have hab0_ne : a₀ ≠ b₀ := (Finset.mem_filter.mp hpab0).2
    have ha0_S : a₀ ∈ S := Finset.mem_of_mem_erase ha0_Sr
    have hb0_S : b₀ ∈ S := Finset.mem_of_mem_erase hb0_Sr
    -- WLOG `d r b₀ ≤ d r a₀` (so `L_a > 0`)
    have hswap : ∃ a b : α, a ∈ Sr ∧ b ∈ Sr ∧ a ≠ b ∧
        (∀ p ∈ pairs, gp p.1 p.2 ≤ gp a b) ∧ d r b ≤ d r a := by
      rcases le_total (d r b₀) (d r a₀) with hle | hle
      · exact ⟨a₀, b₀, ha0_Sr, hb0_Sr, hab0_ne, hmax0, hle⟩
      · refine ⟨b₀, a₀, hb0_Sr, ha0_Sr, hab0_ne.symm, fun p hp => ?_, hle⟩
        have hsym : gp b₀ a₀ = gp a₀ b₀ := by dsimp [gp]; rw [hd.symm b₀ hb0_S a₀ ha0_S]; ring
        rw [hsym]; exact hmax0 p hp
    obtain ⟨a, b, ha_Sr, hb_Sr, hab_ne, hmax, hdra_ge⟩ := hswap
    have ha_S : a ∈ S := Finset.mem_of_mem_erase ha_Sr
    have hb_S : b ∈ S := Finset.mem_of_mem_erase hb_Sr
    have har : a ≠ r := (Finset.mem_erase.mp ha_Sr).1
    have hbr : b ≠ r := (Finset.mem_erase.mp hb_Sr).1
    set M := gp a b
    set La := d r a - M
    set Lb := d r b - M
    have hLa_add_Lb : La + Lb = d a b := by dsimp only [La, Lb, M, gp]; ring
    have hLb_nn : 0 ≤ Lb := by
      dsimp only [Lb, M, gp]; linarith [hd.tri r hr b hb_S a ha_S, hd.symm b hb_S a ha_S]
    have hLa_pos : 0 < La := by
      have hdab : 0 < d a b := hd.pos_of_ne a ha_S b hb_S hab_ne
      dsimp only [La, Lb] at hLa_add_Lb ⊢; linarith
    -- For EVERY `x ∈ S \ {a, b}`, `gp a x = gp b x ≤ M` and `d a x - La = d b x - Lb`!
    have hgp_le : ∀ x ∈ S, x ≠ a → gp a x ≤ M := fun x hx hxa => by
      by_cases hxr : x = r
      · rw [hxr]
        have h0 : gp a r = 0 := by dsimp [gp]; rw [hd.self_zero r hr, hd.symm a ha_S r hr]; ring
        have hM_nn : 0 ≤ M := by
          dsimp [M, gp]; linarith [hd.tri a ha_S r hr b hb_S, hd.symm a ha_S r hr]
        linarith
      · exact hmax (a, x) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha_Sr, Finset.mem_erase.mpr ⟨hxr, hx⟩⟩, Ne.symm hxa⟩)
    have hgp_le_b : ∀ x ∈ S, x ≠ b → gp b x ≤ M := fun x hx hxb => by
      by_cases hxr : x = r
      · rw [hxr]
        have h0 : gp b r = 0 := by dsimp [gp]; rw [hd.self_zero r hr, hd.symm b hb_S r hr]; ring
        have hM_nn : 0 ≤ M := by
          dsimp [M, gp]; linarith [hd.tri a ha_S r hr b hb_S, hd.symm a ha_S r hr]
        linarith
      · exact hmax (b, x) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb_Sr, Finset.mem_erase.mpr ⟨hxr, hx⟩⟩, Ne.symm hxb⟩)
    have hgp_eq : ∀ x ∈ S, x ≠ a → x ≠ b → gp a x = gp b x := fun x hx hxa hxb => by
      have h1 := hgp_ultra a ha_S b hb_S x hx
      have h2 := hgp_ultra b hb_S a ha_S x hx
      have hsym : gp b a = M := by dsimp [M, gp]; rw [hd.symm b hb_S a ha_S]; ring
      rw [hsym] at h2
      have hle1 := hgp_le x hx hxa
      have hle2 := hgp_le_b x hx hxb
      rcases min_cases M (gp b x) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;>
      rcases min_cases M (gp a x) with ⟨hmin2, _⟩ | ⟨hmin2, _⟩ <;> linarith
    have hdist_rel : ∀ x ∈ S, x ≠ a → x ≠ b → d a x - La = d b x - Lb := fun x hx hxa hxb => by
      have h := hgp_eq x hx hxa hxb
      dsimp only [La, Lb, M, gp] at h ⊢; linarith
    have hdb_ge_Lb : ∀ x ∈ S, x ≠ a → x ≠ b → Lb ≤ d b x := fun x hx _ hxb => by
      have h1 := hgp_le_b x hx hxb
      have htri := hd.tri r hr x hx b hb_S
      have hsym := hd.symm x hx b hb_S
      dsimp only [Lb, M, gp] at h1 ⊢; linarith
    -- Case split: does some `x₀ ∈ S \ {a, b}` have `d b x₀ = Lb` (so `x₀` is already the Steiner point)?
    by_cases hhit : ∃ x₀ ∈ S, x₀ ≠ a ∧ x₀ ≠ b ∧ d b x₀ = Lb
    · -- Erase BOTH `a` and `b`, merging their weights into `x₀`, keeping `d` unchanged on `S'' = (S.erase a).erase b`!
      obtain ⟨x₀, hx0_S, hx0a, hx0b, hx0_eq⟩ := hhit
      have hLb_pos : 0 < Lb := hx0_eq ▸ hd.pos_of_ne b hb_S x₀ hx0_S (Ne.symm hx0b)
      have hx0_a : d a x₀ = La := by linarith [hdist_rel x₀ hx0_S hx0a hx0b]
      -- For every `x ∈ S \ {a, b}`, `d a x = La + d x₀ x` and `d b x = Lb + d x₀ x`!
      have hdx0 : ∀ x ∈ S, x ≠ a → x ≠ b → d b x = Lb + d x₀ x := by
        intro x hx hxa hxb
        have hub : d b x ≤ Lb + d x₀ x := by
          linarith [hd.tri b hb_S x₀ hx0_S x hx]
        have h4 := hd.four_pt a ha_S b hb_S x₀ hx0_S x hx
        have h1 : d a x₀ + d b x = La + d b x := by rw [hx0_a]
        have h2 : d a x + d b x₀ = La + d b x := by linarith [hdist_rel x hx hxa hxb]
        rw [h1, h2, max_self, ← hLa_add_Lb] at h4
        linarith
      let S'' : Finset α := (S.erase a).erase b
      have hx0_S'' : x₀ ∈ S'' := Finset.mem_erase.mpr ⟨hx0b, Finset.mem_erase.mpr ⟨hx0a, hx0_S⟩⟩
      have hS''_sub : S'' ⊆ S := (Finset.erase_subset b _).trans (Finset.erase_subset a S)
      have hS''_lt : S''.card < n := by
        have hb_ea : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hb_S⟩
        rw [Finset.card_erase_of_mem hb_ea, Finset.card_erase_of_mem ha_S]; omega
      let w'' : α → ℝ := fun x => if x = x₀ then w x₀ + w a + w b else w x
      have hw'' : ∑ x ∈ S'', w'' x = 0 := by
        have hsplit : ∑ x ∈ S, w x = w a + w b + ∑ x ∈ S'', w x := by
          have hb_ea : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hb_S⟩
          rw [← Finset.add_sum_erase S w ha_S, ← Finset.add_sum_erase (S.erase a) w hb_ea]; ring
        have hsum_w'' : ∑ x ∈ S'', w'' x = w a + w b + ∑ x ∈ S'', w x := by
          rw [← Finset.add_sum_erase S'' w'' hx0_S'', ← Finset.add_sum_erase S'' w hx0_S'']
          have hrest : ∑ x ∈ S''.erase x₀, w'' x = ∑ x ∈ S''.erase x₀, w x :=
            Finset.sum_congr rfl fun x hx => by
              simp [w'', (Finset.mem_erase.mp hx).1]
          simp only [w'', ↓reduceIte, hrest]; ring
        linarith
      have hquad_id : ∑ x ∈ S, ∑ y ∈ S, w x * w y * d x y =
          (∑ x ∈ S'', ∑ y ∈ S'', w'' x * w'' y * d x y) - 2 * La * w a ^ 2 - 2 * Lb * w b ^ 2 := by
        have hb_ea : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hb_S⟩
        have hsumS : ∀ f : α → ℝ, ∑ x ∈ S, f x = f a + f b + ∑ x ∈ S'', f x := fun f => by
          rw [← Finset.add_sum_erase S f ha_S, ← Finset.add_sum_erase (S.erase a) f hb_ea]; ring
        have hS''_w : ∑ x ∈ S'', w x = -(w a + w b) := by
          have := hsumS w; linarith
        have hLHS : ∑ x ∈ S, ∑ y ∈ S, w x * w y * d x y =
            2 * w a * w b * (La + Lb) +
            2 * w a * (∑ x ∈ S'', w x * (La + d x₀ x)) +
            2 * w b * (∑ x ∈ S'', w x * (Lb + d x₀ x)) +
            ∑ x ∈ S'', ∑ y ∈ S'', w x * w y * d x y := by
          rw [hsumS]; simp_rw [hsumS]
          rw [hd.self_zero a ha_S, hd.self_zero b hb_S, hd.symm b hb_S a ha_S, ← hLa_add_Lb]
          have hxa_eq : ∑ x ∈ S'', w x * w a * d x a = w a * ∑ x ∈ S'', w x * (La + d x₀ x) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => ?_
            have hxS := hS''_sub hx
            have hxb := (Finset.mem_erase.mp hx).1
            have hxa := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
            rw [hd.symm x hxS a ha_S, show d a x = La + d x₀ x by linarith [hdist_rel x hxS hxa hxb, hdx0 x hxS hxa hxb]]
            ring
          have hax_eq : ∑ x ∈ S'', w a * w x * d a x = w a * ∑ x ∈ S'', w x * (La + d x₀ x) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => ?_
            have hxS := hS''_sub hx
            have hxb := (Finset.mem_erase.mp hx).1
            have hxa := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
            rw [show d a x = La + d x₀ x by linarith [hdist_rel x hxS hxa hxb, hdx0 x hxS hxa hxb]]; ring
          have hxb_eq : ∑ x ∈ S'', w x * w b * d x b = w b * ∑ x ∈ S'', w x * (Lb + d x₀ x) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => ?_
            have hxS := hS''_sub hx
            have hxb := (Finset.mem_erase.mp hx).1
            have hxa := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
            rw [hd.symm x hxS b hb_S, hdx0 x hxS hxa hxb]; ring
          have hbx_eq : ∑ x ∈ S'', w b * w x * d b x = w b * ∑ x ∈ S'', w x * (Lb + d x₀ x) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => ?_
            have hxS := hS''_sub hx
            have hxb := (Finset.mem_erase.mp hx).1
            have hxa := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
            rw [hdx0 x hxS hxa hxb]; ring
          simp_rw [Finset.sum_add_distrib]
          rw [hxa_eq, hax_eq, hxb_eq, hbx_eq]; ring
        have hRHS : ∑ x ∈ S'', ∑ y ∈ S'', w'' x * w'' y * d x y =
            2 * (w a + w b) * (∑ x ∈ S'', w x * d x₀ x) +
            ∑ x ∈ S'', ∑ y ∈ S'', w x * w y * d x y := by
          have hw''_diff : ∀ x ∈ S'', w'' x = w x + if x = x₀ then w a + w b else 0 := fun x _ => by
            dsimp only [w'']; by_cases h : x = x₀ <;> simp [h]; ring
          have h1 : ∑ x ∈ S'', ∑ y ∈ S'', w'' x * w'' y * d x y =
              ∑ x ∈ S'', ∑ y ∈ S'', (w x + if x = x₀ then w a + w b else 0) *
                (w y + if y = x₀ then w a + w b else 0) * d x y :=
            Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
              rw [hw''_diff x hx, hw''_diff y hy]
          rw [h1]
          have hexp : ∀ x y : α,
              (w x + if x = x₀ then w a + w b else 0) * (w y + if y = x₀ then w a + w b else 0) * d x y =
              w x * w y * d x y +
              (if x = x₀ then (w a + w b) * (w y * d x₀ y) else 0) +
              (if y = x₀ then (w a + w b) * (w x * d x x₀) else 0) +
              (if x = x₀ ∧ y = x₀ then (w a + w b) ^ 2 * d x₀ x₀ else 0) := fun x y => by
            by_cases hx : x = x₀ <;> by_cases hy : y = x₀
            · rw [hx, hy]; simp only [↓reduceIte, and_self]; ring
            · rw [hx]; simp only [hy, ↓reduceIte, add_zero, and_false]; ring
            · rw [hy]; simp only [hx, ↓reduceIte, add_zero, false_and]; ring
            · simp only [hx, hy, ↓reduceIte, add_zero, false_and]
          simp_rw [hexp, Finset.sum_add_distrib, hd.self_zero x₀ hx0_S, mul_zero, ite_self,
            Finset.sum_const_zero, add_zero]
          have hs1 : ∑ x ∈ S'', ∑ y ∈ S'', (if x = x₀ then (w a + w b) * (w y * d x₀ y) else 0) =
              (w a + w b) * ∑ y ∈ S'', w y * d x₀ y := by
            rw [Finset.sum_eq_single x₀]
            · simp [Finset.mul_sum]
            · intro x _ hx; simp [hx]
            · intro h; exact absurd hx0_S'' h
          have hs2 : ∑ x ∈ S'', ∑ y ∈ S'', (if y = x₀ then (w a + w b) * (w x * d x x₀) else 0) =
              (w a + w b) * ∑ x ∈ S'', w x * d x₀ x := by
            rw [Finset.sum_comm, Finset.sum_eq_single x₀]
            · simp only [↓reduceIte, ← Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun x hx => by rw [hd.symm x (hS''_sub hx) x₀ hx0_S]
            · intro y _ hy; simp [hy]
            · intro h; exact absurd hx0_S'' h
          rw [hs1, hs2]; ring
        have hlin : ∀ L : ℝ, ∑ x ∈ S'', w x * (L + d x₀ x) = -(w a + w b) * L + ∑ x ∈ S'', w x * d x₀ x := by
          intro L
          have : ∑ x ∈ S'', w x * (L + d x₀ x) = (∑ x ∈ S'', w x) * L + ∑ x ∈ S'', w x * d x₀ x := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [this, hS''_w]
        rw [hLHS, hRHS, hlin La, hlin Lb]; ring
      have hd'' : FiniteMetricOn S'' d :=
        { self_zero := fun x hx => hd.self_zero x (hS''_sub hx)
          symm := fun x hx y hy => hd.symm x (hS''_sub hx) y (hS''_sub hy)
          pos_of_ne := fun x hx y hy hne => hd.pos_of_ne x (hS''_sub hx) y (hS''_sub hy) hne
          tri := fun x hx y hy z hz => hd.tri x (hS''_sub hx) y (hS''_sub hy) z (hS''_sub hz)
          four_pt := fun a' ha' b' hb' c' hc' e' he' =>
            hd.four_pt a' (hS''_sub ha') b' (hS''_sub hb') c' (hS''_sub hc') e' (hS''_sub he') }
      obtain ⟨hle'', heq''⟩ := ih S''.card hS''_lt S'' rfl d hd'' w'' hw''
      rw [hquad_id]
      refine ⟨by nlinarith [sq_nonneg (w a), sq_nonneg (w b)], fun hz => ?_⟩
      have hwa : w a = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w a), sq_nonneg (w b)])
      have hwb : w b = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w a), sq_nonneg (w b)])
      have hz'' : ∑ x ∈ S'', ∑ y ∈ S'', w'' x * w'' y * d x y = 0 := by
        rw [hwa, hwb] at hz; linarith
      have hw''0 := heq'' hz''
      intro x hx
      by_cases hxa : x = a
      · subst hxa; exact hwa
      by_cases hxb : x = b
      · subst hxb; exact hwb
      have hx'' : x ∈ S'' := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
      have h0 := hw''0 x hx''
      dsimp only [w''] at h0
      by_cases hxx0 : x = x₀
      · subst hxx0; simp only [↓reduceIte, hwa, hwb, add_zero] at h0; exact h0
      · simp only [hxx0, ↓reduceIte] at h0; exact h0
    · -- No `x₀ ∈ S \ {a, b}` has `d b x₀ = Lb`: shrink `b` by `Lb`, erase `a`, merge `w a` into `b`!
      push Not at hhit
      let S' : Finset α := S.erase a
      have hb_S' : b ∈ S' := Finset.mem_erase.mpr ⟨hab_ne.symm, hb_S⟩
      have hS'_sub : S' ⊆ S := Finset.erase_subset a S
      have hS'_lt : S'.card < n := by rw [Finset.card_erase_of_mem ha_S]; omega
      let c : α → α → ℝ := fun p q => if p = b ∧ q ≠ b then Lb else if p ≠ b ∧ q = b then Lb else 0
      have hc_bb : c b b = 0 := by dsimp [c]; simp
      have hc_b_ne : ∀ {y}, y ≠ b → c b y = Lb := fun h => by dsimp [c]; simp [h]
      have hc_ne_b : ∀ {x}, x ≠ b → c x b = Lb := fun h => by dsimp [c]; simp [h]
      have hc_ne_ne : ∀ {x y}, x ≠ b → y ≠ b → c x y = 0 := fun hx hy => by dsimp [c]; simp [hx, hy]
      let d' : α → α → ℝ := fun x y => d x y - c x y
      let w' : α → ℝ := fun x => if x = b then w a + w b else w x
      have hd'_self : ∀ x ∈ S', d' x x = 0 := fun x hx => by
        dsimp only [d']
        by_cases hxb : x = b
        · rw [hxb, hc_bb, hd.self_zero b hb_S, sub_zero]
        · rw [hc_ne_ne hxb hxb, hd.self_zero x (hS'_sub hx), sub_zero]
      have hd'_symm : ∀ x ∈ S', ∀ y ∈ S', d' x y = d' y x := fun x hx y hy => by
        dsimp only [d']
        rw [hd.symm x (hS'_sub hx) y (hS'_sub hy)]
        by_cases hxb : x = b <;> by_cases hyb : y = b
        · rw [hxb, hyb]
        · rw [hxb, hc_b_ne hyb, hc_ne_b hyb]
        · rw [hyb, hc_ne_b hxb, hc_b_ne hxb]
        · rw [hc_ne_ne hxb hyb, hc_ne_ne hyb hxb]
      have hd'_tri : ∀ x ∈ S', ∀ y ∈ S', ∀ z ∈ S', d' x z ≤ d' x y + d' y z := by
        intro x hx y hy z hz
        dsimp only [d']
        have htri := hd.tri x (hS'_sub hx) y (hS'_sub hy) z (hS'_sub hz)
        by_cases hxb : x = b <;> by_cases hyb : y = b <;> by_cases hzb : z = b
        · rw [hxb, hyb, hzb, hc_bb, hd.self_zero b hb_S]; linarith
        · rw [hxb, hyb, hc_bb, hc_b_ne hzb, hd.self_zero b hb_S]; linarith
        · rw [hxb, hzb, hc_bb, hc_b_ne hyb, hc_ne_b hyb, hd.self_zero b hb_S]
          have hge := hdb_ge_Lb y (hS'_sub hy) (Finset.mem_erase.mp hy).1 hyb
          rw [hd.symm y (hS'_sub hy) b hb_S]; linarith
        · rw [hxb] at htri ⊢
          rw [hc_b_ne hyb, hc_b_ne hzb, hc_ne_ne hyb hzb]; linarith
        · rw [hyb, hzb, hc_bb, hc_ne_b hxb, hd.self_zero b hb_S]; linarith
        · rw [hyb, hc_ne_ne hxb hzb, hc_ne_b hxb, hc_b_ne hzb]
          have h4 := hd.four_pt a ha_S b hb_S x (hS'_sub hx) z (hS'_sub hz)
          have hxa := (Finset.mem_erase.mp hx).1
          have hza := (Finset.mem_erase.mp hz).1
          have h1 : d a x = d b x - Lb + La := by linarith [hdist_rel x (hS'_sub hx) hxa hxb]
          have h2 : d a z = d b z - Lb + La := by linarith [hdist_rel z (hS'_sub hz) hza hzb]
          have hsym_bx : d b x = d x b := hd.symm b hb_S x (hS'_sub hx)
          rw [← hLa_add_Lb, h1, h2] at h4
          have hmax_eq : d b x - Lb + La + d b z = d b z - Lb + La + d b x := by ring
          rw [hmax_eq, max_self] at h4
          linarith
        · rw [hzb] at htri ⊢
          rw [hc_ne_b hxb, hc_ne_b hyb, hc_ne_ne hxb hyb]; linarith
        · rw [hc_ne_ne hxb hzb, hc_ne_ne hxb hyb, hc_ne_ne hyb hzb]; linarith
      have hd' : FiniteMetricOn S' d' := by
        refine ⟨hd'_self, hd'_symm, ?_, hd'_tri, ?_⟩
        · intro x hx y hy hxy
          dsimp only [d']
          by_cases hxb : x = b
          · have hby : y ≠ b := fun h => hxy (hxb.trans h.symm)
            rw [hxb, hc_b_ne hby]
            have hya := (Finset.mem_erase.mp hy).1
            have hge := hdb_ge_Lb y (hS'_sub hy) hya hby
            have hne := hhit y (hS'_sub hy) hya hby
            exact lt_of_le_of_ne (sub_nonneg.mpr hge) (fun h => hne (by linarith))
          · by_cases hyb : y = b
            · rw [hyb, hc_ne_b hxb, hd.symm x (hS'_sub hx) b hb_S]
              have hxa := (Finset.mem_erase.mp hx).1
              have hge := hdb_ge_Lb x (hS'_sub hx) hxa hxb
              have hne := hhit x (hS'_sub hx) hxa hxb
              exact lt_of_le_of_ne (sub_nonneg.mpr hge) (fun h => hne (by linarith))
            · rw [hc_ne_ne hxb hyb, sub_zero]
              exact hd.pos_of_ne x (hS'_sub hx) y (hS'_sub hy) hxy
        · -- Four-point condition for `d'`: if ≥2 of `{x, y, z, u}` equal `b`, follows from `hd'_tri`;
          -- if ≤1 equals `b`, `c` cancels identically across all 3 pairings!
          intro x hx y hy z hz u hu
          have h4 := hd.four_pt x (hS'_sub hx) y (hS'_sub hy) z (hS'_sub hz) u (hS'_sub hu)
          have hxy_eq : x = y → d' x y + d' z u ≤ max (d' x z + d' y u) (d' x u + d' y z) := fun h => by
            rw [h, hd'_self y hy, zero_add]
            exact le_trans (hd'_tri z hz y hy u hu) (by rw [hd'_symm z hz y hy]; exact le_max_left _ _)
          have hzu_eq : z = u → d' x y + d' z u ≤ max (d' x z + d' y u) (d' x u + d' y z) := fun h => by
            rw [h, hd'_self u hu, add_zero]
            exact le_trans (hd'_tri x hx u hu y hy) (by rw [hd'_symm u hu y hy]; exact le_max_left _ _)
          have hxz_eq : x = z → d' x y + d' z u ≤ max (d' x z + d' y u) (d' x u + d' y z) := fun h => by
            rw [h, hd'_symm z hz y hy, add_comm (d' y z) (d' z u)]; exact le_max_right _ _
          have hxu_eq : x = u → d' x y + d' z u ≤ max (d' x z + d' y u) (d' x u + d' y z) := fun h => by
            rw [h, hd'_symm z hz u hu, add_comm (d' u y) (d' u z), hd'_symm u hu y hy]; exact le_max_left _ _
          have hyz_eq : y = z → d' x y + d' z u ≤ max (d' x z + d' y u) (d' x u + d' y z) := fun h => by
            rw [h]; exact le_max_left _ _
          have hyu_eq : y = u → d' x y + d' z u ≤ max (d' x z + d' y u) (d' x u + d' y z) := fun h => by
            rw [h, hd'_symm z hz u hu]; exact le_max_right _ _
          by_cases hxb : x = b
          · by_cases hyb : y = b
            · exact hxy_eq (hxb.trans hyb.symm)
            · by_cases hzb : z = b
              · exact hxz_eq (hxb.trans hzb.symm)
              · by_cases hub : u = b
                · exact hxu_eq (hxb.trans hub.symm)
                · dsimp only [d']
                  rw [hxb, hc_b_ne hyb, hc_b_ne hzb, hc_b_ne hub, hc_ne_ne hzb hub, hc_ne_ne hyb hub, hc_ne_ne hyb hzb]
                  rw [hxb] at h4; rw [le_max_iff] at h4 ⊢
                  rcases h4 with h | h <;> [left; right] <;> linarith
          · by_cases hyb : y = b
            · by_cases hzb : z = b
              · exact hyz_eq (hyb.trans hzb.symm)
              · by_cases hub : u = b
                · exact hyu_eq (hyb.trans hub.symm)
                · dsimp only [d']
                  rw [hyb, hc_ne_b hxb, hc_b_ne hub, hc_b_ne hzb, hc_ne_ne hzb hub, hc_ne_ne hxb hzb, hc_ne_ne hxb hub]
                  rw [hyb] at h4; rw [le_max_iff] at h4 ⊢
                  rcases h4 with h | h <;> [left; right] <;> linarith
            · by_cases hzb : z = b
              · by_cases hub : u = b
                · exact hzu_eq (hzb.trans hub.symm)
                · dsimp only [d']
                  rw [hzb, hc_b_ne hub, hc_ne_b hxb, hc_ne_b hyb, hc_ne_ne hxb hyb, hc_ne_ne hyb hub, hc_ne_ne hxb hub]
                  rw [hzb] at h4; rw [le_max_iff] at h4 ⊢
                  rcases h4 with h | h <;> [left; right] <;> linarith
              · by_cases hub : u = b
                · dsimp only [d']
                  rw [hub, hc_ne_b hzb, hc_ne_b hyb, hc_ne_b hxb, hc_ne_ne hxb hyb, hc_ne_ne hxb hzb, hc_ne_ne hyb hzb]
                  rw [hub] at h4; rw [le_max_iff] at h4 ⊢
                  rcases h4 with h | h <;> [left; right] <;> linarith
                · dsimp only [d']
                  rw [hc_ne_ne hxb hyb, hc_ne_ne hzb hub, hc_ne_ne hxb hzb, hc_ne_ne hyb hub, hc_ne_ne hxb hub, hc_ne_ne hyb hzb]
                  simp only [sub_zero]; exact h4
      have hw' : ∑ x ∈ S', w' x = 0 := by
        have hsplit : ∑ x ∈ S, w x = w a + w b + ∑ x ∈ S'.erase b, w x := by
          rw [← Finset.add_sum_erase S w ha_S, ← Finset.add_sum_erase S' w hb_S']; ring
        have hsum_w' : ∑ x ∈ S', w' x = w a + w b + ∑ x ∈ S'.erase b, w x := by
          rw [← Finset.add_sum_erase S' w' hb_S']
          have hrest : ∑ x ∈ S'.erase b, w' x = ∑ x ∈ S'.erase b, w x :=
            Finset.sum_congr rfl fun x hx => by simp [w', (Finset.mem_erase.mp hx).1]
          simp only [w', ↓reduceIte, hrest]
        linarith
      have hquad_id : ∑ x ∈ S, ∑ y ∈ S, w x * w y * d x y =
          (∑ x ∈ S', ∑ y ∈ S', w' x * w' y * d' x y) - 2 * La * w a ^ 2 - 2 * Lb * w b ^ 2 := by
        let S'' : Finset α := S'.erase b
        have hsumS : ∀ f : α → ℝ, ∑ x ∈ S, f x = f a + f b + ∑ x ∈ S'', f x := fun f => by
          rw [← Finset.add_sum_erase S f ha_S, ← Finset.add_sum_erase S' f hb_S']; ring
        have hsumS' : ∀ f : α → ℝ, ∑ x ∈ S', f x = f b + ∑ x ∈ S'', f x := fun f => by
          rw [← Finset.add_sum_erase S' f hb_S']
        have hS''_w : ∑ x ∈ S'', w x = -(w a + w b) := by have := hsumS w; linarith
        have hLHS : ∑ x ∈ S, ∑ y ∈ S, w x * w y * d x y =
            2 * w a * w b * (La + Lb) +
            2 * w a * (∑ x ∈ S'', w x * (d' b x + La)) +
            2 * w b * (∑ x ∈ S'', w x * (d' b x + Lb)) +
            ∑ x ∈ S'', ∑ y ∈ S'', w x * w y * d' x y := by
          rw [hsumS]; simp_rw [hsumS]
          rw [hd.self_zero a ha_S, hd.self_zero b hb_S, hd.symm b hb_S a ha_S, ← hLa_add_Lb]
          have hd'bx : ∀ x ∈ S'', d' b x = d b x - Lb := fun x hx => by
            dsimp only [d']; rw [hc_b_ne (Finset.mem_erase.mp hx).1]
          have hd'xy : ∀ x ∈ S'', ∀ y ∈ S'', d' x y = d x y := fun x hx y hy => by
            dsimp only [d']; rw [hc_ne_ne (Finset.mem_erase.mp hx).1 (Finset.mem_erase.mp hy).1, sub_zero]
          have hxa_eq : ∑ x ∈ S'', w x * w a * d x a = w a * ∑ x ∈ S'', w x * (d' b x + La) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => ?_
            have hxS := hS'_sub (Finset.mem_of_mem_erase hx)
            have hxb := (Finset.mem_erase.mp hx).1
            have hxa := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
            rw [hd.symm x hxS a ha_S, hd'bx x hx, show d a x = d b x - Lb + La by linarith [hdist_rel x hxS hxa hxb]]
            ring
          have hax_eq : ∑ x ∈ S'', w a * w x * d a x = w a * ∑ x ∈ S'', w x * (d' b x + La) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => ?_
            have hxS := hS'_sub (Finset.mem_of_mem_erase hx)
            have hxb := (Finset.mem_erase.mp hx).1
            have hxa := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
            rw [hd'bx x hx, show d a x = d b x - Lb + La by linarith [hdist_rel x hxS hxa hxb]]; ring
          have hxb_eq : ∑ x ∈ S'', w x * w b * d x b = w b * ∑ x ∈ S'', w x * (d' b x + Lb) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => ?_
            have hxS := hS'_sub (Finset.mem_of_mem_erase hx)
            rw [hd.symm x hxS b hb_S, hd'bx x hx]; ring
          have hbx_eq : ∑ x ∈ S'', w b * w x * d b x = w b * ∑ x ∈ S'', w x * (d' b x + Lb) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => ?_
            rw [hd'bx x hx]; ring
          have hxy_eq : ∑ x ∈ S'', ∑ y ∈ S'', w x * w y * d x y =
              ∑ x ∈ S'', ∑ y ∈ S'', w x * w y * d' x y :=
            Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by rw [hd'xy x hx y hy]
          simp_rw [Finset.sum_add_distrib]
          rw [hxa_eq, hax_eq, hxb_eq, hbx_eq, hxy_eq]; ring
        have hRHS : ∑ x ∈ S', ∑ y ∈ S', w' x * w' y * d' x y =
            2 * (w a + w b) * (∑ x ∈ S'', w x * d' b x) +
            ∑ x ∈ S'', ∑ y ∈ S'', w x * w y * d' x y := by
          rw [hsumS']; simp_rw [hsumS']
          rw [hd'.self_zero b hb_S']
          have hwb' : w' b = w a + w b := by simp [w']
          have hwx' : ∀ x ∈ S'', w' x = w x := fun x hx => by simp [w', (Finset.mem_erase.mp hx).1]
          have hs1 : ∑ x ∈ S'', w' b * w' x * d' b x = (w a + w b) * ∑ x ∈ S'', w x * d' b x := by
            rw [hwb', Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => by rw [hwx' x hx]; ring
          have hs2 : ∑ x ∈ S'', w' x * w' b * d' x b = (w a + w b) * ∑ x ∈ S'', w x * d' b x := by
            rw [hwb', Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => by
              rw [hwx' x hx, hd'.symm x (Finset.mem_of_mem_erase hx) b hb_S']; ring
          have hs3 : ∑ x ∈ S'', ∑ y ∈ S'', w' x * w' y * d' x y =
              ∑ x ∈ S'', ∑ y ∈ S'', w x * w y * d' x y :=
            Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by rw [hwx' x hx, hwx' y hy]
          simp_rw [Finset.sum_add_distrib]
          rw [hs1, hs2, hs3]; ring
        have hlin : ∀ L : ℝ, ∑ x ∈ S'', w x * (d' b x + L) = -(w a + w b) * L + ∑ x ∈ S'', w x * d' b x := by
          intro L
          have : ∑ x ∈ S'', w x * (d' b x + L) = (∑ x ∈ S'', w x) * L + ∑ x ∈ S'', w x * d' b x := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [this, hS''_w]
        rw [hLHS, hRHS, hlin La, hlin Lb]; ring
      obtain ⟨hle', heq'⟩ := ih S'.card hS'_lt S' rfl d' hd' w' hw'
      rw [hquad_id]
      refine ⟨by nlinarith [sq_nonneg (w a), sq_nonneg (w b)], fun hz => ?_⟩
      have hwa : w a = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w a), sq_nonneg (w b)])
      have hLb_wb : Lb * w b ^ 2 = 0 := by nlinarith [sq_nonneg (w a), sq_nonneg (w b)]
      have hz' : ∑ x ∈ S', ∑ y ∈ S', w' x * w' y * d' x y = 0 := by
        rw [hwa] at hz; nlinarith
      have hw'0 := heq' hz'
      intro x hx
      by_cases hxa : x = a
      · subst hxa; exact hwa
      have hx' : x ∈ S' := Finset.mem_erase.mpr ⟨hxa, hx⟩
      have h0 := hw'0 x hx'
      dsimp only [w'] at h0
      by_cases hxb : x = b
      · subst hxb; simp only [↓reduceIte, hwa, zero_add] at h0; exact h0
      · simp only [hxb, ↓reduceIte] at h0; exact h0

/-- Every real tree (`Geom.IsRTree T`) satisfies the `0`-hyperbolic four-point condition. -/
theorem rTree_fourPoint {T : Type*} [MetricSpace T] (hT : Geom.IsRTree T) (a b c e : T) :
    dist a b + dist c e ≤ max (dist a c + dist b e) (dist a e + dist b c) := by
  -- Helper: in a real tree, for any `x, y, z`, there exists a branch point `p ∈ [x, y] ∩ [x, z] ∩ [y, z]`!
  have htripod : ∀ x y z : T, ∃ p : T,
      dist x p + dist p y = dist x y ∧
      dist x p + dist p z = dist x z ∧
      dist y p + dist p z = dist y z := by
    intro x y z
    obtain ⟨γ1, hγ1⟩ := hT.1.1 x y
    obtain ⟨γ2, hγ2⟩ := hT.1.1 x z
    let L := min (dist x y) (dist x z)
    let K : Set ℝ := {t ∈ Icc (0 : ℝ) L | γ1 t = γ2 t}
    have h0K : (0 : ℝ) ∈ K := ⟨⟨le_refl _, le_min dist_nonneg dist_nonneg⟩, hγ1.1.trans hγ2.1.symm⟩
    have hK_closed : IsClosed K := by
      have hcont1 : ContinuousOn γ1 (Icc 0 (dist x y)) :=
        (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht => by
          rw [hγ1.2.2 s hs t ht]; simp [Real.dist_eq]).continuousOn
      have hcont2 : ContinuousOn γ2 (Icc 0 (dist x z)) :=
        (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht => by
          rw [hγ2.2.2 s hs t ht]; simp [Real.dist_eq]).continuousOn
      have hsub1 : Icc (0 : ℝ) L ⊆ Icc 0 (dist x y) := Icc_subset_Icc_right (min_le_left _ _)
      have hsub2 : Icc (0 : ℝ) L ⊆ Icc 0 (dist x z) := Icc_subset_Icc_right (min_le_right _ _)
      -- `K` is the closed subset `{t ∈ [0, L] | dist (γ1 t) (γ2 t) = 0}` of compact `[0, L]`
      have heqK : K = (Icc (0 : ℝ) L) ∩ {t | dist (γ1 t) (γ2 t) = 0} := by
        ext t; simp [K, dist_eq_zero]
      have hcont_d : ContinuousOn (fun t => dist (γ1 t) (γ2 t)) (Icc 0 L) :=
        continuous_dist.comp_continuousOn ((hcont1.mono hsub1).prodMk (hcont2.mono hsub2))
      rw [heqK]
      exact hcont_d.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hK_comp : IsCompact K := isCompact_Icc.of_isClosed_subset hK_closed (fun _ ht => ht.1)
    obtain ⟨t0, ht0K, ht0_max⟩ := hK_comp.exists_isMaxOn ⟨0, h0K⟩ continuousOn_id
    let p := γ1 t0
    have ht0_y : t0 ∈ Icc (0 : ℝ) (dist x y) := ⟨ht0K.1.1, ht0K.1.2.trans (min_le_left _ _)⟩
    have ht0_z : t0 ∈ Icc (0 : ℝ) (dist x z) := ⟨ht0K.1.1, ht0K.1.2.trans (min_le_right _ _)⟩
    have hpxy : dist x p + dist p y = dist x y := by
      have h1 := hγ1.2.2 0 ⟨le_refl _, dist_nonneg⟩ t0 ht0_y
      have h2 := hγ1.2.2 t0 ht0_y (dist x y) ⟨dist_nonneg, le_refl _⟩
      rw [hγ1.1, zero_sub, abs_neg, abs_of_nonneg ht0_y.1] at h1
      rw [hγ1.2.1, show t0 - dist x y = -(dist x y - t0) by ring, abs_neg,
        abs_of_nonneg (by linarith [ht0_y.2])] at h2
      linarith
    have hpxz : dist x p + dist p z = dist x z := by
      have hpeq : p = γ2 t0 := ht0K.2
      have h1 := hγ2.2.2 0 ⟨le_refl _, dist_nonneg⟩ t0 ht0_z
      have h2 := hγ2.2.2 t0 ht0_z (dist x z) ⟨dist_nonneg, le_refl _⟩
      rw [hγ2.1, zero_sub, abs_neg, abs_of_nonneg ht0_z.1, ← hpeq] at h1
      rw [hγ2.2.1, ← hpeq, show t0 - dist x z = -(dist x z - t0) by ring, abs_neg,
        abs_of_nonneg (by linarith [ht0_z.2])] at h2
      linarith
    -- Show `geodSeg y p ∩ geodSeg p z = {p}`, so `p ∈ geodSeg y z` by `IsRTree`!
    have hinter : geodSeg y p ∩ geodSeg p z = {p} := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hqy, hqz⟩
        -- Since `q ∈ [p, y]` and `p ∈ [x, y]`, `q = γ1 (t0 + dist p q)` and similarly `q = γ2 (t0 + dist p q)`!
        have hcat := RTree_CAT0_proof T hT
        have hpy_sum : dist y q + dist q p = dist y p := by
          obtain ⟨c, hc, t, ht, rfl⟩ := hqy
          have h1 := hc.2.2 0 ⟨le_refl _, dist_nonneg⟩ t ht
          have h2 := hc.2.2 t ht (dist y p) ⟨dist_nonneg, le_refl _⟩
          rw [hc.1, zero_sub, abs_neg, abs_of_nonneg ht.1] at h1
          rw [hc.2.1, show t - dist y p = -(dist y p - t) by ring, abs_neg,
            abs_of_nonneg (by linarith [ht.2])] at h2
          linarith
        have hpz_sum : dist p q + dist q z = dist p z := by
          obtain ⟨c, hc, t, ht, rfl⟩ := hqz
          have h1 := hc.2.2 0 ⟨le_refl _, dist_nonneg⟩ t ht
          have h2 := hc.2.2 t ht (dist p z) ⟨dist_nonneg, le_refl _⟩
          rw [hc.1, zero_sub, abs_neg, abs_of_nonneg ht.1] at h1
          rw [hc.2.1, show t - dist p z = -(dist p z - t) by ring, abs_neg,
            abs_of_nonneg (by linarith [ht.2])] at h2
          linarith
        have hxq_y : dist x q + dist q y = dist x y := by
          have htri1 := dist_triangle x q y
          have htri2 := dist_triangle x p q
          rw [dist_comm y q, dist_comm q p, dist_comm y p] at hpy_sum
          linarith
        have hxq_z : dist x q + dist q z = dist x z := by
          have htri1 := dist_triangle x q z
          have htri2 := dist_triangle x p q
          linarith
        have hxq_eq : dist x q = t0 + dist p q := by
          have hx_p : dist x p = t0 := by
            have := hγ1.2.2 0 ⟨le_refl _, dist_nonneg⟩ t0 ht0_y
            rw [hγ1.1, zero_sub, abs_neg, abs_of_nonneg ht0_y.1] at this; exact this
          have htri1 := dist_triangle x p q
          have htri2 := dist_triangle q p y
          rw [dist_comm y q, dist_comm q p, dist_comm y p] at hpy_sum
          linarith
        have hq1 : q = γ1 (t0 + dist p q) := by
          rw [← hxq_eq]; exact eq_geodPath_of_dist_add hcat hγ1 hxq_y
        have hq2 : q = γ2 (t0 + dist p q) := by
          rw [← hxq_eq]; exact eq_geodPath_of_dist_add hcat hγ2 hxq_z
        have hmemK : t0 + dist p q ∈ K := by
          refine ⟨⟨by linarith [ht0K.1.1, dist_nonneg (x := p) (y := q)],
            le_min (by linarith [dist_nonneg (x := q) (y := y)]) (by linarith [dist_nonneg (x := q) (y := z)])⟩,
            hq1.symm.trans hq2⟩
        have hle_t0 : t0 + dist p q ≤ t0 := ht0_max hmemK
        have hpq0 : dist p q = 0 := le_antisymm (by linarith) dist_nonneg
        exact (dist_eq_zero.mp hpq0).symm
      · rintro rfl
        obtain ⟨c1, hc1⟩ := hT.1.1 y p
        obtain ⟨c2, hc2⟩ := hT.1.1 p z
        exact ⟨⟨c1, hc1, dist y p, ⟨dist_nonneg, le_refl _⟩, hc1.2.1⟩,
          ⟨c2, hc2, 0, ⟨le_refl _, dist_nonneg⟩, hc2.1⟩⟩
    have hp_yz : p ∈ geodSeg y z := by
      have hunion := hT.2 p y z hinter
      rw [← hunion]
      left
      obtain ⟨c1, hc1⟩ := hT.1.1 y p
      exact ⟨c1, hc1, dist y p, ⟨dist_nonneg, le_refl _⟩, hc1.2.1⟩
    obtain ⟨c3, hc3, s, hs, hcs⟩ := hp_yz
    have hpyz : dist y p + dist p z = dist y z := by
      have h1 := hc3.2.2 0 ⟨le_refl _, dist_nonneg⟩ s hs
      have h2 := hc3.2.2 s hs (dist y z) ⟨dist_nonneg, le_refl _⟩
      rw [hc3.1, hcs, zero_sub, abs_neg, abs_of_nonneg hs.1] at h1
      rw [hc3.2.1, hcs, show s - dist y z = -(dist y z - s) by ring, abs_neg,
        abs_of_nonneg (by linarith [hs.2])] at h2
      linarith
    exact ⟨p, hpxy, hpxz, hpyz⟩
  -- Now prove the four-point inequality on `{a, b, c, e}` using two branch points `p` (for `a, b, c`)
  -- and `q` (for `a, b, e`), comparing `dist a p` and `dist a q` along `[a, b]`!
  obtain ⟨p, hpab, hpac, hpbc⟩ := htripod a b c
  obtain ⟨q, hqab, hqae, hqbe⟩ := htripod a b e
  have hcat := RTree_CAT0_proof T hT
  obtain ⟨γ, hγ⟩ := hT.1.1 a b
  have hp_eq : p = γ (dist a p) := eq_geodPath_of_dist_add hcat hγ hpab
  have hq_eq : q = γ (dist a q) := eq_geodPath_of_dist_add hcat hγ hqab
  have hpq : dist p q = |dist a p - dist a q| := by
    have hp_le : dist a p ≤ dist a b := by linarith [dist_nonneg (x := p) (y := b)]
    have hq_le : dist a q ≤ dist a b := by linarith [dist_nonneg (x := q) (y := b)]
    calc dist p q = dist (γ (dist a p)) (γ (dist a q)) := by rw [← hp_eq, ← hq_eq]
      _ = |dist a p - dist a q| := hγ.2.2 (dist a p) ⟨dist_nonneg, hp_le⟩ (dist a q) ⟨dist_nonneg, hq_le⟩
  have htri_ce : dist c e ≤ dist c p + dist p q + dist q e := by
    linarith [dist_triangle c p e, dist_triangle p q e]
  rw [dist_comm c p] at htri_ce
  rw [dist_comm b p] at hpbc
  rw [dist_comm b q] at hqbe
  rw [le_max_iff]
  rcases le_total (dist a p) (dist a q) with hle | hle
  · right
    rw [abs_of_nonpos (by linarith)] at hpq
    linarith
  · left
    rw [abs_of_nonneg (by linarith)] at hpq
    linarith

/-- Every real tree (`Geom.IsRTree T`) is of strict negative type. -/
theorem rTree_strictNegType (T : Type) [MetricSpace T] (hT : Geom.IsRTree T) :
    IsStrictNegType T := by
  classical
  intro S w hw
  have hfm : FiniteMetricOn S (fun x y => dist x y) :=
    { self_zero := fun x _ => dist_self x
      symm := fun x _ y _ => dist_comm x y
      pos_of_ne := fun x _ y _ h => dist_pos.mpr h
      tri := fun x _ y _ z _ => dist_triangle x y z
      four_pt := fun a _ b _ c _ e _ => rTree_fourPoint hT a b c e }
  exact strictNegType_of_fourPoint S.card S rfl (fun x y => dist x y) hfm w hw

end CapsetPaper.PartII.KsDecomp
