module

public import CapsetPaper.PartII.KsDecomp.Defs
public import CapsetPaper.PartII.KsDecomp.StrictNegType
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Strict negative type of real hyperbolic space `HypSpace N` (`N ≥ 1`)

Elementary proof using only Lebesgue measure (`MeasureTheory.volume`) on `ℝ^{N+1}` — zero
manifolds, zero spherical surface measures, zero 2D polar Jacobians:
1. Define the Lorentz-invariant shell `hypShell N = {u : ℝ^{N+1} | 1 < -hypInner u u < 2}` and the
   open separating region `hypSepPos x y = {u ∈ hypShell N | hypInner u x < 0 < hypInner u y}`.
2. By `exists_lorentz_pair` (`|det T| = 1`) and `Measure.addHaar_preimage_linearMap`,
   `f(r) := (volume (hypSepPos (hypOrigin N) (hypAxisPt r))).toReal` is Lorentz-invariant.
3. For `r₁, r₂ > 0`, `hypSepPos p₀ p₂ = hypSepPos p₀ p₁ ⊔ hypSepPos p₁ p₂` up to the measure-zero
   hyperplane `{u | hypInner u p₁ = 0}` (`Measure.addHaar_submodule`), giving Cauchy's functional
   equation `f(r₁ + r₂) = f(r₁) + f(r₂)` with `f` monotone and `0 < f(1) < ∞`, hence
   `f(r) = f(1) * r` by a 10-line rational sandwich!
4. Integrating the cut-kernel identity over the bounded union `B_S = ⋃_{x, y ∈ S} hypSep x y`
   gives `-2 f(1) ∑_{x, y ∈ S} w_x w_y dist x y = 2 ∫_{B_S} (∑_{x ∈ S : hypInner u x > 0} w_x)² du ≥ 0`,
   and Klein-ball separating hyperplanes force `w ≡ 0` on equality.
-/

@[expose] public section

namespace CapsetPaper.PartII.KsDecomp

open Finset BigOperators Set MeasureTheory CapsetPaper

/-! ## Lorentz-invariant shell and separating sets in `ℝ^{N+1}` -/

/-- Open Lorentz shell `{u ∈ ℝ^{N+1} | 1 < spatialNormSq u - u 0 ^ 2 < 2}`. -/
def hypShell (N : ℕ) : Set (Fin (N + 1) → ℝ) :=
  {u | 1 < spatialNormSq u - u 0 ^ 2 ∧ spatialNormSq u - u 0 ^ 2 < 2}

/-- Oriented separating region `{u ∈ hypShell N | hypInner u x < 0 < hypInner u y}`. -/
def hypSepPos {N : ℕ} (x y : HypSpace N) : Set (Fin (N + 1) → ℝ) :=
  {u ∈ hypShell N | hypInner u x.val < 0 ∧ 0 < hypInner u y.val}

/-- Symmetric separating region `{u ∈ hypShell N | hypInner u x * hypInner u y < 0}`. -/
def hypSep {N : ℕ} (x y : HypSpace N) : Set (Fin (N + 1) → ℝ) :=
  {u ∈ hypShell N | hypInner u x.val * hypInner u y.val < 0}

/-- Standard point `(cosh r, sinh r, 0, …, 0) ∈ HypSpace N` (`N ≥ 1`) at distance `r ≥ 0` from `hypOrigin N`. -/
noncomputable def hypAxisPt {N : ℕ} (hN : 1 ≤ N) (r : ℝ) : HypSpace N where
  val := fun k => if k = 0 then Real.cosh r else if k = ⟨1, by omega⟩ then Real.sinh r else 0
  pos := by simp [Real.cosh_pos]
  norm_eq := by
    unfold spatialNormSq
    simp only [↓reduceIte]
    let i0 : Fin N := ⟨0, hN⟩
    rw [Finset.sum_eq_single i0]
    · have hi0s : i0.succ = ⟨1, by omega⟩ := rfl
      simp only [hi0s, ↓reduceIte]
      exact Real.cosh_sq_sub_sinh_sq r
    · intro j _ hji
      have hne1 : j.succ ≠ ⟨1, by omega⟩ := fun h => hji (Fin.ext (by
        have := congrArg Fin.val h; dsimp [i0] at this ⊢; omega))
      simp [Fin.succ_ne_zero, hne1]
    · intro h; exact absurd (Finset.mem_univ i0) h

theorem hypDist_origin_axisPt {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    dist (hypOrigin N) (hypAxisPt hN r) = r := by
  rw [hypSpace_dist_eq]
  have hin : hypInner (hypOrigin N).val (hypAxisPt hN r).val = Real.cosh r := by
    unfold hypInner hypOrigin hypAxisPt; simp
  rw [hin, arcosh_cosh hr]

theorem continuous_hypInner_left {N : ℕ} (v : Fin (N + 1) → ℝ) :
    Continuous (fun u : Fin (N + 1) → ℝ => hypInner u v) := by
  unfold hypInner
  refine Continuous.sub ((continuous_apply 0).mul continuous_const)
    (continuous_finsetSum _ fun i _ => (continuous_apply i.succ).mul continuous_const)

theorem isOpen_hypShell (N : ℕ) : IsOpen (hypShell N) := by
  have hcont : Continuous (fun u : Fin (N + 1) → ℝ => spatialNormSq u - u 0 ^ 2) := by
    unfold spatialNormSq
    exact (continuous_finsetSum _ fun i _ => (continuous_apply i.succ).pow 2).sub
      ((continuous_apply 0).pow 2)
  exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)

theorem isOpen_hypSepPos {N : ℕ} (x y : HypSpace N) : IsOpen (hypSepPos x y) :=
  (isOpen_hypShell N).inter
    ((isOpen_lt (continuous_hypInner_left x.val) continuous_const).inter
     (isOpen_lt continuous_const (continuous_hypInner_left y.val)))

theorem isOpen_hypSep {N : ℕ} (x y : HypSpace N) : IsOpen (hypSep x y) :=
  (isOpen_hypShell N).inter
    (isOpen_lt ((continuous_hypInner_left x.val).mul (continuous_hypInner_left y.val)) continuous_const)

theorem spatialNormSq_sub_eq_neg_hypInner {N : ℕ} (u : Fin (N + 1) → ℝ) :
    spatialNormSq u - u 0 ^ 2 = -hypInner u u := by
  unfold spatialNormSq hypInner
  have hsq : ∑ i : Fin N, u i.succ * u i.succ = ∑ i : Fin N, u i.succ ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [hsq]; ring

/-- Every `LorentzEquiv N` preserves Lebesgue measure (`volume`) on `Fin (N + 1) → ℝ`. -/
theorem volume_preimage_lorentz {N : ℕ} (T : LorentzEquiv N) (A : Set (Fin (N + 1) → ℝ)) :
    volume (T.toLinearEquiv ⁻¹' A) = volume A := by
  have hdet : LinearMap.det T.toLinearEquiv.toLinearMap ≠ 0 := by
    have h1 := T.abs_det_eq_one
    intro h0; rw [h0, abs_zero] at h1; norm_num at h1
  have h := Measure.addHaar_preimage_linearMap volume hdet A
  rw [abs_inv, T.abs_det_eq_one, inv_one, ENNReal.ofReal_one, one_mul] at h
  exact h

/-- `volume (hypSepPos x y) = volume (hypSepPos (hypOrigin N) (hypAxisPt hN (dist x y)))` for `x ≠ y`. -/
theorem volume_hypSepPos_eq_axis {N : ℕ} (hN : 1 ≤ N) {x y : HypSpace N} (hxy : x ≠ y) :
    volume (hypSepPos x y) = volume (hypSepPos (hypOrigin N) (hypAxisPt hN (dist x y))) := by
  obtain ⟨T, hT0, hT1⟩ := exists_lorentz_pair hN x y hxy
  have hpre : T.toLinearEquiv ⁻¹' (hypSepPos x y) =
      hypSepPos (hypOrigin N) (hypAxisPt hN (dist x y)) := by
    ext u
    simp only [Set.mem_preimage, hypSepPos, hypShell, Set.mem_ofPred_eq,
      spatialNormSq_sub_eq_neg_hypInner]
    have h1 : hypInner (T.toLinearEquiv u) (T.toLinearEquiv u) = hypInner u u :=
      T.preserves_inner u u
    have h2 : hypInner (T.toLinearEquiv u) x.val = hypInner u (hypOrigin N).val := by
      rw [← hT0, T.preserves_inner]
    have h3 : hypInner (T.toLinearEquiv u) y.val = hypInner u (hypAxisPt hN (dist x y)).val := by
      rw [← hT1]; exact T.preserves_inner u (hypAxisPt hN (dist x y)).val
    rw [h1, h2, h3]
  rw [← hpre, volume_preimage_lorentz]

/-- Negation `u ↦ -u` swaps `hypSepPos x y` and `hypSepPos y x` and preserves `volume`. -/
theorem volume_hypSepPos_symm {N : ℕ} (x y : HypSpace N) :
    volume (hypSepPos x y) = volume (hypSepPos y x) := by
  have hpre : (fun u : Fin (N + 1) → ℝ => -u) ⁻¹' (hypSepPos x y) = hypSepPos y x := by
    ext u
    simp only [Set.mem_preimage, hypSepPos, hypShell, Set.mem_ofPred_eq]
    have h1 : spatialNormSq (-u) - (-u) 0 ^ 2 = spatialNormSq u - u 0 ^ 2 := by
      unfold spatialNormSq; simp
    have h2 : ∀ v, hypInner (-u) v = -hypInner u v := fun v => by
      unfold hypInner; simp [Finset.sum_neg_distrib]; ring
    rw [h1, h2, h2]
    constructor <;> rintro ⟨hs, h1', h2'⟩ <;> exact ⟨hs, by linarith, by linarith⟩
  rw [← hpre, Measure.measure_preimage_neg]

/-- `hypSepPos (hypOrigin N) (hypAxisPt hN r)` is bounded (contained in a compact cube) for `r > 0`,
hence has finite Lebesgue measure. -/
theorem hypSepPos_axis_finite {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    volume (hypSepPos (hypOrigin N) (hypAxisPt hN r)) < ⊤ := by
  let R : ℝ := 2 * Real.cosh r + 2
  have hsub : hypSepPos (hypOrigin N) (hypAxisPt hN r) ⊆
      Set.pi Set.univ (fun _ : Fin (N + 1) => Icc (-R) R) := by
    intro u hu k _
    have ⟨⟨_, hsh2⟩, hu0_neg, huy_pos⟩ := hu
    have hu0 : u 0 < 0 := by
      unfold hypInner hypOrigin at hu0_neg; simpa using hu0_neg
    have hsh_pos : 0 < Real.sinh r := sinh_pos_of_pos hr
    have hu1_ineq : u ⟨1, by omega⟩ * Real.sinh r < u 0 * Real.cosh r := by
      have h1 : hypInner u (hypAxisPt hN r).val =
          u 0 * Real.cosh r - u ⟨1, by omega⟩ * Real.sinh r := by
        unfold hypInner hypAxisPt
        simp only [↓reduceIte]
        congr 1
        let i0 : Fin N := ⟨0, hN⟩
        rw [Finset.sum_eq_single i0]
        · have hi0s : i0.succ = ⟨1, by omega⟩ := rfl
          have h10 : (⟨1, by omega⟩ : Fin (N + 1)) ≠ 0 := fun h => by
            have := congrArg Fin.val h; norm_num at this
          simp only [hi0s, h10, ↓reduceIte]
        · intro j _ hji
          have hne1 : j.succ ≠ ⟨1, by omega⟩ := fun h => hji (Fin.ext (by
            have := congrArg Fin.val h; dsimp [i0] at this ⊢; omega))
          simp [Fin.succ_ne_zero, hne1]
        · intro h; exact absurd (Finset.mem_univ i0) h
      linarith
    have hu1_neg : u ⟨1, by omega⟩ < 0 := by
      have hch : 0 < Real.cosh r := Real.cosh_pos r
      nlinarith
    -- `u 1 ^ 2 * sinh² r > u 0 ^ 2 * cosh² r`, so `(u 1 ^ 2 - u 0 ^ 2) * sinh² r > u 0 ^ 2`!
    have hu1_le_sp : u ⟨1, by omega⟩ ^ 2 ≤ spatialNormSq u := by
      unfold spatialNormSq
      have := Finset.single_le_sum (f := fun i : Fin N => u i.succ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨0, hN⟩ : Fin N))
      exact this
    have hu0_sq : u 0 ^ 2 < 2 * Real.sinh r ^ 2 := by
      have huc : u 0 * Real.cosh r < 0 := mul_neg_of_neg_of_pos hu0 (Real.cosh_pos r)
      have hus : u ⟨1, by omega⟩ * Real.sinh r < 0 := mul_neg_of_neg_of_pos hu1_neg hsh_pos
      have h1 : (u 0 * Real.cosh r) ^ 2 < (u ⟨1, by omega⟩ * Real.sinh r) ^ 2 := by nlinarith
      have hcs := Real.cosh_sq_sub_sinh_sq r
      have h2 : u 0 ^ 2 < (u ⟨1, by omega⟩ ^ 2 - u 0 ^ 2) * Real.sinh r ^ 2 := by nlinarith
      have h3 : u ⟨1, by omega⟩ ^ 2 - u 0 ^ 2 < 2 := by linarith
      nlinarith [sq_pos_of_pos hsh_pos]
    have hsp_lt : spatialNormSq u < 2 * Real.cosh r ^ 2 := by
      have hcs := Real.cosh_sq_sub_sinh_sq r
      nlinarith
    have hR_sq : 2 * Real.cosh r ^ 2 < R ^ 2 := by
      dsimp only [R]; nlinarith [Real.cosh_pos r]
    refine Fin.cases ?_ (fun i => ?_) k
    · have : u 0 ^ 2 < R ^ 2 := by
        have hcs := Real.cosh_sq_sub_sinh_sq r; nlinarith [Real.cosh_pos r]
      exact ⟨by nlinarith [Real.cosh_pos r], by nlinarith [Real.cosh_pos r]⟩
    · have hi_le : u i.succ ^ 2 ≤ spatialNormSq u :=
        Finset.single_le_sum (f := fun j : Fin N => u j.succ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have : u i.succ ^ 2 < R ^ 2 := by linarith
      exact ⟨by nlinarith [Real.cosh_pos r], by nlinarith [Real.cosh_pos r]⟩
  calc volume (hypSepPos (hypOrigin N) (hypAxisPt hN r))
      ≤ volume (Set.pi Set.univ (fun _ : Fin (N + 1) => Icc (-R) R)) := measure_mono hsub
    _ < ⊤ := (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top

/-- `volume (hypSepPos (hypOrigin N) (hypAxisPt hN r)) > 0` for every `r > 0`. -/
theorem hypSepPos_axis_pos {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    0 < volume (hypSepPos (hypOrigin N) (hypAxisPt hN r)) := by
  refine (isOpen_hypSepPos _ _).measure_pos volume ?_
  -- Witness point: `u = (-δ, -√(3/2 + δ²), 0, …, 0)` with tiny `δ > 0` so `u 1 * sinh r < u 0 * cosh r`!
  let δ : ℝ := Real.sinh r / (2 * Real.cosh r)
  have hδ_pos : 0 < δ := div_pos (sinh_pos_of_pos hr) (by linarith [Real.cosh_pos r])
  let u : Fin (N + 1) → ℝ := fun k =>
    if k = 0 then -δ
    else if k = ⟨1, by omega⟩ then -Real.sqrt (3 / 2 + δ ^ 2)
    else 0
  refine ⟨u, ?_, ?_, ?_⟩
  · -- `u ∈ hypShell N`: `spatialNormSq u - u 0 ^ 2 = 3 / 2 ∈ (1, 2)`
    have hsp : spatialNormSq u = 3 / 2 + δ ^ 2 := by
      unfold spatialNormSq
      let i0 : Fin N := ⟨0, hN⟩
      rw [Finset.sum_eq_single i0]
      · have hi0s : i0.succ = ⟨1, by omega⟩ := rfl
        have h10 : (⟨1, by omega⟩ : Fin (N + 1)) ≠ 0 := fun h => by
          have := congrArg Fin.val h; norm_num at this
        simp only [u, hi0s, h10, ↓reduceIte, neg_sq]
        exact Real.sq_sqrt (by positivity)
      · intro j _ hji
        have hne1 : j.succ ≠ ⟨1, by omega⟩ := fun h => hji (Fin.ext (by
          have := congrArg Fin.val h; dsimp [i0] at this ⊢; omega))
        simp [u, Fin.succ_ne_zero, hne1]
      · intro h; exact absurd (Finset.mem_univ i0) h
    have hu0 : u 0 = -δ := by simp [u]
    rw [hypShell, Set.mem_ofPred_eq, hsp, hu0]
    constructor <;> linarith
  · unfold hypInner hypOrigin; simp [u, hδ_pos]
  · -- `hypInner u (hypAxisPt hN r) = -δ cosh r + √(3/2 + δ²) sinh r > 0`
    have h1 : hypInner u (hypAxisPt hN r).val =
        -δ * Real.cosh r + Real.sqrt (3 / 2 + δ ^ 2) * Real.sinh r := by
      unfold hypInner hypAxisPt
      simp only [↓reduceIte]
      have hu0 : u 0 = -δ := by simp [u]
      rw [hu0]
      let i0 : Fin N := ⟨0, hN⟩
      have hsum : ∑ i : Fin N, u i.succ * (if i.succ = 0 then Real.cosh r else if i.succ = ⟨1, by omega⟩ then Real.sinh r else 0) =
          -Real.sqrt (3 / 2 + δ ^ 2) * Real.sinh r := by
        rw [Finset.sum_eq_single i0]
        · have hi0s : i0.succ = ⟨1, by omega⟩ := rfl
          have h10 : (⟨1, by omega⟩ : Fin (N + 1)) ≠ 0 := fun h => by
            have := congrArg Fin.val h; norm_num at this
          simp only [u, hi0s, h10, ↓reduceIte]
        · intro j _ hji
          have hne1 : j.succ ≠ ⟨1, by omega⟩ := fun h => hji (Fin.ext (by
            have := congrArg Fin.val h; dsimp [i0] at this ⊢; omega))
          simp [u, Fin.succ_ne_zero, hne1]
        · intro h; exact absurd (Finset.mem_univ i0) h
      rw [hsum]; ring
    rw [h1]
    have hsq : 1 < Real.sqrt (3 / 2 + δ ^ 2) := by
      have : (1 : ℝ) ^ 2 < 3 / 2 + δ ^ 2 := by nlinarith
      nlinarith [Real.sqrt_nonneg (3 / 2 + δ ^ 2), Real.sq_sqrt (show 0 ≤ 3 / 2 + δ ^ 2 by positivity)]
    have hδc : δ * Real.cosh r = Real.sinh r / 2 := by
      dsimp only [δ]; field_simp [ne_of_gt (Real.cosh_pos r)]
    nlinarith [sinh_pos_of_pos hr]

/-- Any proper hyperplane `{u | hypInner u p = 0}` (`p ∈ HypSpace N`) has Lebesgue measure `0`. -/
theorem volume_hypPlane_zero {N : ℕ} (p : HypSpace N) :
    volume {u : Fin (N + 1) → ℝ | hypInner u p.val = 0} = 0 := by
  let L : Submodule ℝ (Fin (N + 1) → ℝ) :=
    { carrier := {u | hypInner u p.val = 0}
      zero_mem' := by unfold hypInner; simp
      add_mem' := fun {a b} ha hb => by change hypInner (a + b) p.val = 0; rw [hypInner_add_left, ha, hb, add_zero]
      smul_mem' := fun c {a} ha => by change hypInner (c • a) p.val = 0; rw [hypInner_smul_left, ha, mul_zero] }
  have hne_top : L ≠ ⊤ := by
    intro htop
    have hmem : p.val ∈ L := htop ▸ Submodule.mem_top
    have h1 : hypInner p.val p.val = 0 := hmem
    rw [hypSpace_self_inner] at h1; norm_num at h1
  exact Measure.addHaar_submodule volume L hne_top

/-- **Exact proportionality theorem**: there exists `C > 0` depending only on `N ≥ 1` such that
`(volume (hypSep x y)).toReal = C * dist x y` and `volume (hypSep x y) < ⊤` for ALL `x, y : HypSpace N`! -/
theorem exists_hypSep_volume_const {N : ℕ} (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : HypSpace N,
      volume (hypSep x y) < ⊤ ∧ (volume (hypSep x y)).toReal = C * dist x y := by
  let f : ℝ → ℝ := fun r => (volume (hypSepPos (hypOrigin N) (hypAxisPt hN r))).toReal
  have hf_fin : ∀ r : ℝ, 0 < r → volume (hypSepPos (hypOrigin N) (hypAxisPt hN r)) ≠ ⊤ :=
    fun r hr => ne_of_lt (hypSepPos_axis_finite hN hr)
  have hf_pos : ∀ r : ℝ, 0 < r → 0 < f r := fun r hr =>
    ENNReal.toReal_pos (ne_of_gt (hypSepPos_axis_pos hN hr)) (hf_fin r hr)
  -- Additive Cauchy equation `f (r₁ + r₂) = f r₁ + f r₂` for `r₁, r₂ > 0`!
  have hf_add : ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ → f (r₁ + r₂) = f r₁ + f r₂ := by
    intro r₁ r₂ hr₁ hr₂
    let p0 := hypOrigin N
    let p1 := hypAxisPt hN r₁
    let p2 := hypAxisPt hN (r₁ + r₂)
    have hp12_dist : dist p1 p2 = r₂ := by
      rw [hypSpace_dist_eq]
      have hin : hypInner p1.val p2.val = Real.cosh r₂ := by
        unfold hypInner p1 p2 hypAxisPt
        simp only [↓reduceIte]
        let i0 : Fin N := ⟨0, hN⟩
        have hsum : ∑ i : Fin N,
            (if i.succ = 0 then Real.cosh r₁ else if i.succ = ⟨1, by omega⟩ then Real.sinh r₁ else 0) *
            (if i.succ = 0 then Real.cosh (r₁ + r₂) else if i.succ = ⟨1, by omega⟩ then Real.sinh (r₁ + r₂) else 0) =
            Real.sinh r₁ * Real.sinh (r₁ + r₂) := by
          rw [Finset.sum_eq_single i0]
          · have hi0s : i0.succ = ⟨1, by omega⟩ := rfl
            have h10 : (⟨1, by omega⟩ : Fin (N + 1)) ≠ 0 := fun h => by
              have := congrArg Fin.val h; norm_num at this
            simp only [hi0s, h10, ↓reduceIte]
          · intro j _ hji
            have hne1 : j.succ ≠ ⟨1, by omega⟩ := fun h => hji (Fin.ext (by
              have := congrArg Fin.val h; dsimp [i0] at this ⊢; omega))
            simp [Fin.succ_ne_zero, hne1]
          · intro h; exact absurd (Finset.mem_univ i0) h
        rw [hsum]
        have hadd := Real.cosh_sub (r₁ + r₂) r₁
        rw [add_sub_cancel_left] at hadd
        linarith
      rw [hin, arcosh_cosh (le_of_lt hr₂)]
    have hp12_ne : p1 ≠ p2 := fun h => by rw [h, dist_self] at hp12_dist; linarith
    -- Helper evaluation `hypInner u (hypAxisPt hN t) = u 0 * cosh t - u 1 * sinh t`
    have hax_in : ∀ (u : Fin (N + 1) → ℝ) (t : ℝ),
        hypInner u (hypAxisPt hN t).val = u 0 * Real.cosh t - u ⟨1, by omega⟩ * Real.sinh t := by
      intro u t; unfold hypInner hypAxisPt; simp only [↓reduceIte]; congr 1
      let i0 : Fin N := ⟨0, hN⟩
      rw [Finset.sum_eq_single i0]
      · have hi0s : i0.succ = ⟨1, by omega⟩ := rfl
        have h10 : (⟨1, by omega⟩ : Fin (N + 1)) ≠ 0 := fun h => by
          have := congrArg Fin.val h; norm_num at this
        simp only [hi0s, h10, ↓reduceIte]
      · intro j _ hji
        have hne1 : j.succ ≠ ⟨1, by omega⟩ := fun h => hji (Fin.ext (by
          have := congrArg Fin.val h; dsimp [i0] at this ⊢; omega))
        simp [Fin.succ_ne_zero, hne1]
      · intro h; exact absurd (Finset.mem_univ i0) h
    have h0_in : ∀ u : Fin (N + 1) → ℝ, hypInner u p0.val = u 0 := fun u => by
      unfold hypInner p0 hypOrigin; simp
    -- Set identity up to the measure-zero hyperplane `H1 = {u | hypInner u p1 = 0}`:
    -- `hypSepPos p0 p2 \ H1 = hypSepPos p0 p1 ∪ hypSepPos p1 p2` (disjoint!)
    let H1 : Set (Fin (N + 1) → ℝ) := {u | hypInner u p1.val = 0}
    have hdisj : Disjoint (hypSepPos p0 p1) (hypSepPos p1 p2) := by
      rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.2.2, h2.2.1]
    have hsub1 : hypSepPos p0 p1 ⊆ hypSepPos p0 p2 := by
      intro u ⟨hsh, hu0, hu1⟩
      refine ⟨hsh, hu0, ?_⟩
      rw [h0_in] at hu0; rw [hax_in] at hu1 ⊢
      have hsh1 : 0 < Real.sinh r₁ := sinh_pos_of_pos hr₁
      have hsh2 : 0 < Real.sinh r₂ := sinh_pos_of_pos hr₂
      have hsh12 : 0 < Real.sinh (r₁ + r₂) := sinh_pos_of_pos (by linarith)
      have hid : Real.sinh (r₁ + r₂) * (u 0 * Real.cosh r₁ - u ⟨1, by omega⟩ * Real.sinh r₁) -
          Real.sinh r₁ * (u 0 * Real.cosh (r₁ + r₂) - u ⟨1, by omega⟩ * Real.sinh (r₁ + r₂)) =
          u 0 * Real.sinh r₂ := by
        rw [Real.sinh_add, Real.cosh_add]
        calc (Real.sinh r₁ * Real.cosh r₂ + Real.cosh r₁ * Real.sinh r₂) * (u 0 * Real.cosh r₁ - u ⟨1, by omega⟩ * Real.sinh r₁) -
            Real.sinh r₁ * (u 0 * (Real.cosh r₁ * Real.cosh r₂ + Real.sinh r₁ * Real.sinh r₂) -
              u ⟨1, by omega⟩ * (Real.sinh r₁ * Real.cosh r₂ + Real.cosh r₁ * Real.sinh r₂))
            = u 0 * Real.sinh r₂ * (Real.cosh r₁ ^ 2 - Real.sinh r₁ ^ 2) := by ring
          _ = u 0 * Real.sinh r₂ := by rw [Real.cosh_sq_sub_sinh_sq r₁, mul_one]
      nlinarith
    have hsub2 : hypSepPos p1 p2 ⊆ hypSepPos p0 p2 := by
      intro u ⟨hsh, hu1, hu2⟩
      refine ⟨hsh, ?_, hu2⟩
      rw [h0_in]; rw [hax_in] at hu1 hu2
      have hsh1 : 0 < Real.sinh r₁ := sinh_pos_of_pos hr₁
      have hsh2 : 0 < Real.sinh r₂ := sinh_pos_of_pos hr₂
      have hsh12 : 0 < Real.sinh (r₁ + r₂) := sinh_pos_of_pos (by linarith)
      have hid : Real.sinh (r₁ + r₂) * (u 0 * Real.cosh r₁ - u ⟨1, by omega⟩ * Real.sinh r₁) -
          Real.sinh r₁ * (u 0 * Real.cosh (r₁ + r₂) - u ⟨1, by omega⟩ * Real.sinh (r₁ + r₂)) =
          u 0 * Real.sinh r₂ := by
        rw [Real.sinh_add, Real.cosh_add]
        calc (Real.sinh r₁ * Real.cosh r₂ + Real.cosh r₁ * Real.sinh r₂) * (u 0 * Real.cosh r₁ - u ⟨1, by omega⟩ * Real.sinh r₁) -
            Real.sinh r₁ * (u 0 * (Real.cosh r₁ * Real.cosh r₂ + Real.sinh r₁ * Real.sinh r₂) -
              u ⟨1, by omega⟩ * (Real.sinh r₁ * Real.cosh r₂ + Real.cosh r₁ * Real.sinh r₂))
            = u 0 * Real.sinh r₂ * (Real.cosh r₁ ^ 2 - Real.sinh r₁ ^ 2) := by ring
          _ = u 0 * Real.sinh r₂ := by rw [Real.cosh_sq_sub_sinh_sq r₁, mul_one]
      nlinarith
    have hcov : hypSepPos p0 p2 ⊆ (hypSepPos p0 p1 ∪ hypSepPos p1 p2) ∪ H1 := by
      intro u ⟨hsh, hu0, hu2⟩
      rcases lt_trichotomy (hypInner u p1.val) 0 with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hsh, hlt, hu2⟩)
      · exact Or.inr heq
      · exact Or.inl (Or.inl ⟨hsh, hu0, hgt⟩)
    have hvol_eq : volume (hypSepPos p0 p2) = volume (hypSepPos p0 p1) + volume (hypSepPos p1 p2) := by
      apply le_antisymm
      · calc volume (hypSepPos p0 p2)
            ≤ volume ((hypSepPos p0 p1 ∪ hypSepPos p1 p2) ∪ H1) := measure_mono hcov
          _ ≤ volume (hypSepPos p0 p1 ∪ hypSepPos p1 p2) + volume H1 := measure_union_le _ _
          _ = volume (hypSepPos p0 p1) + volume (hypSepPos p1 p2) := by
              rw [volume_hypPlane_zero p1, add_zero,
                measure_union hdisj (isOpen_hypSepPos _ _).measurableSet]
      · rw [← measure_union hdisj (isOpen_hypSepPos _ _).measurableSet]
        exact measure_mono (Set.union_subset hsub1 hsub2)
    have hvol12 : volume (hypSepPos p1 p2) = volume (hypSepPos (hypOrigin N) (hypAxisPt hN r₂)) := by
      rw [volume_hypSepPos_eq_axis hN hp12_ne, hp12_dist]
    dsimp only [f]
    rw [hvol_eq, hvol12, ENNReal.toReal_add (hf_fin r₁ hr₁) (hf_fin r₂ hr₂)]
  -- Monotonicity of `f` on `(0, ∞)` and rational sandwich ⇒ `f r = f 1 * r` for all `r > 0`!
  have hf_mono : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → f r₁ ≤ f r₂ := fun r₁ r₂ hr₁ h12 => by
    have h := hf_add r₁ (r₂ - r₁) hr₁ (by linarith)
    rw [add_sub_cancel] at h
    linarith [hf_pos (r₂ - r₁) (by linarith)]
  have hf_nat : ∀ (k : ℕ) (r : ℝ), 1 ≤ k → 0 < r → f ((k : ℝ) * r) = (k : ℝ) * f r := by
    intro k r hk hr
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hk1 : 1 ≤ k := by omega
        have hkr : 0 < (k : ℝ) * r := mul_pos (by exact_mod_cast hk1) hr
        push_cast
        rw [add_mul, one_mul, hf_add _ _ hkr hr, ih hk1]; ring
  have hf_rat : ∀ (p q : ℕ), 1 ≤ p → 1 ≤ q → f ((p : ℝ) / (q : ℝ)) = ((p : ℝ) / (q : ℝ)) * f 1 := by
    intro p q hp hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hpq_pos : 0 < (p : ℝ) / (q : ℝ) := div_pos (by exact_mod_cast hp) hq_pos
    have h1 := hf_nat q ((p : ℝ) / (q : ℝ)) hq hpq_pos
    have h2 := hf_nat p 1 hp (by norm_num)
    rw [mul_div_cancel₀ _ (ne_of_gt hq_pos)] at h1
    rw [mul_one] at h2
    have h3 : (q : ℝ) * f ((p : ℝ) / (q : ℝ)) = (p : ℝ) * f 1 := by linarith
    field_simp [ne_of_gt hq_pos]; linarith
  have hf_lin : ∀ r : ℝ, 0 < r → f r = f 1 * r := by
    intro r hr
    by_contra hne
    have hdiff : 0 < |f r - f 1 * r| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨q, hq⟩ := exists_nat_gt (2 * f 1 / |f r - f 1 * r| + 1 / r + 1)
    have hq1 : 1 ≤ q := by
      have : (1 : ℝ) < (q : ℝ) := by linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (hf_pos 1 (by norm_num))) hdiff, div_pos (by norm_num : (0 : ℝ) < 1) hr]
      exact_mod_cast le_of_lt this
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    -- Let `p = ⌊q * r⌋₊` so `p / q ≤ r < (p + 1) / q` and `p ≥ 1` since `q > 1 / r`!
    let p : ℕ := Nat.floor ((q : ℝ) * r)
    have hqr_gt1 : 1 < (q : ℝ) * r := by
      have : 1 / r < (q : ℝ) := by
        linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (hf_pos 1 (by norm_num))) hdiff]
      rw [div_lt_iff₀ hr] at this; linarith
    have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr fun h0 => by
      have := Nat.lt_floor_add_one ((q : ℝ) * r)
      dsimp only [p] at h0; rw [h0] at this; norm_num at this; linarith
    have hp_le : (p : ℝ) / (q : ℝ) ≤ r := by
      rw [div_le_iff₀ hq_pos, mul_comm]; exact Nat.floor_le (by positivity)
    have hp_gt : r < ((p + 1 : ℕ) : ℝ) / (q : ℝ) := by
      rw [lt_div_iff₀ hq_pos, mul_comm]; push_cast; exact Nat.lt_floor_add_one ((q : ℝ) * r)
    have hlo : (p : ℝ) / (q : ℝ) * f 1 ≤ f r := by
      rw [← hf_rat p q hp1 hq1]
      rcases eq_or_lt_of_le hp_le with heq | hlt
      · rw [heq]
      · exact hf_mono _ _ (div_pos (by exact_mod_cast hp1) hq_pos) hlt
    have hhi : f r ≤ ((p + 1 : ℕ) : ℝ) / (q : ℝ) * f 1 := by
      rw [← hf_rat (p + 1) q (by omega) hq1]
      exact hf_mono _ _ hr hp_gt
    have habs_le : |f r - f 1 * r| ≤ f 1 / (q : ℝ) := by
      have h1 : f 1 / (q : ℝ) = ((p + 1 : ℕ) : ℝ) / (q : ℝ) * f 1 - (p : ℝ) / (q : ℝ) * f 1 := by
        push_cast; field_simp [ne_of_gt hq_pos]; ring
      have hf1_pos : 0 < f 1 := hf_pos 1 (by norm_num)
      rw [abs_le]
      exact ⟨by nlinarith, by nlinarith⟩
    have hsmall : f 1 / (q : ℝ) < |f r - f 1 * r| := by
      rw [div_lt_iff₀ hq_pos]
      have : 2 * f 1 / |f r - f 1 * r| < (q : ℝ) := by
        linarith [div_pos (by norm_num : (0 : ℝ) < 1) hr]
      have := (div_lt_iff₀ hdiff).mp this
      linarith [hf_pos 1 (by norm_num)]
    linarith
  -- Now `hypSep x y = hypSepPos x y ⊔ hypSepPos y x` (disjoint!) gives `C = 2 * f 1`!
  refine ⟨2 * f 1, by linarith [hf_pos 1 (by norm_num)], fun x y => ?_⟩
  by_cases hxy : x = y
  · subst hxy
    have hemp : hypSep x x = ∅ := by
      ext u; simp only [hypSep, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _; exact not_lt.mpr (mul_self_nonneg _)
    rw [hemp, measure_empty, dist_self, mul_zero]; exact ⟨ENNReal.zero_lt_top, by simp⟩
  · have hsep_eq : hypSep x y = hypSepPos x y ∪ hypSepPos y x := by
      ext u; simp only [hypSep, hypSepPos, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hsh, hmul⟩
        rcases mul_neg_iff.mp hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨hsh, h2, h1⟩
        · exact Or.inl ⟨hsh, h1, h2⟩
      · rintro (⟨hsh, h1, h2⟩ | ⟨hsh, h1, h2⟩)
        · exact ⟨hsh, mul_neg_of_neg_of_pos h1 h2⟩
        · exact ⟨hsh, mul_neg_of_pos_of_neg h2 h1⟩
    have hdisj : Disjoint (hypSepPos x y) (hypSepPos y x) := by
      rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.2.1, h2.2.2]
    have hvol : volume (hypSep x y) = volume (hypSepPos x y) + volume (hypSepPos y x) := by
      rw [hsep_eq, measure_union hdisj (isOpen_hypSepPos _ _).measurableSet]
    rw [volume_hypSepPos_symm y x, volume_hypSepPos_eq_axis hN hxy] at hvol
    have hfin : volume (hypSepPos (hypOrigin N) (hypAxisPt hN (dist x y))) < ⊤ :=
      hypSepPos_axis_finite hN (dist_pos.mpr hxy)
    refine ⟨by rw [hvol]; exact ENNReal.add_lt_top.mpr ⟨hfin, hfin⟩, ?_⟩
    rw [hvol, ENNReal.toReal_add (ne_of_lt hfin) (ne_of_lt hfin)]
    have hlin := hf_lin (dist x y) (dist_pos.mpr hxy)
    dsimp only [f] at hlin
    linarith

/-! ## Strict negative type of `HypSpace N` (`N ≥ 1`) -/

/-- Every real hyperbolic space `HypSpace N` (`N ≥ 1`) is of strict negative type. -/
theorem hypSpace_strictNegType (N : ℕ) (hN : 1 ≤ N) : IsStrictNegType (HypSpace N) := by
  classical
  obtain ⟨C, hC_pos, hC_vol⟩ := exists_hypSep_volume_const hN
  intro S w hw
  -- Bounded open set `B := ⋃_{x ∈ S} ⋃_{y ∈ S} hypSep x y`
  let B : Set (Fin (N + 1) → ℝ) := ⋃ x ∈ S, ⋃ y ∈ S, hypSep x y
  have hB_open : IsOpen B :=
    isOpen_biUnion fun x _ => isOpen_biUnion fun y _ => isOpen_hypSep x y
  have hB_meas : MeasurableSet B := hB_open.measurableSet
  have hB_fin : volume B < ⊤ := by
    refine lt_of_le_of_lt (measure_biUnion_finset_le S _) ?_
    rw [ENNReal.sum_lt_top]
    intro x _
    refine lt_of_le_of_lt (measure_biUnion_finset_le S _) ?_
    rw [ENNReal.sum_lt_top]
    intro y _
    exact (hC_vol x y).1
  -- Union of the finitely many hyperplanes `{u | hypInner u x.val = 0}` has measure `0`
  let Z : Set (Fin (N + 1) → ℝ) := ⋃ x ∈ S, {u | hypInner u x.val = 0}
  have hZ_zero : volume Z = 0 := by
    refine le_antisymm ?_ bot_le
    calc volume Z ≤ ∑ x ∈ S, volume {u : Fin (N + 1) → ℝ | hypInner u x.val = 0} :=
          measure_biUnion_finset_le S _
      _ = 0 := Finset.sum_eq_zero fun x _ => volume_hypPlane_zero x
  -- Cut-kernel integrand `g u = 2 * (∑ x ∈ S, if 0 < hypInner u x.val then w x else 0) ^ 2`
  let g : (Fin (N + 1) → ℝ) → ℝ := fun u =>
    2 * (∑ x ∈ S, if 0 < hypInner u x.val then w x else 0) ^ 2
  let ker : (Fin (N + 1) → ℝ) → ℝ := fun u =>
    -(∑ x ∈ S, ∑ y ∈ S, w x * w y * (hypSep x y).indicator (fun _ => (1 : ℝ)) u)
  -- Almost everywhere on `B` (namely off `Z`), `g u = ker u`!
  have hae : ∀ u ∈ B \ Z, g u = ker u := by
    intro u ⟨huB, huZ⟩
    have hu_sh : u ∈ hypShell N := by
      simp only [B, Set.mem_iUnion] at huB
      obtain ⟨_, _, _, _, hsep⟩ := huB
      exact hsep.1
    have hnz : ∀ x ∈ S, hypInner u x.val ≠ 0 := fun x hx h0 =>
      huZ (Set.mem_biUnion hx h0)
    let a : HypSpace N → ℝ := fun x => if 0 < hypInner u x.val then 1 else 0
    have hind : ∀ x ∈ S, ∀ y ∈ S,
        (hypSep x y).indicator (fun _ => (1 : ℝ)) u = (a x - a y) ^ 2 := by
      intro x hx y hy
      by_cases hx_pos : 0 < hypInner u x.val <;> by_cases hy_pos : 0 < hypInner u y.val
      · have hnot : u ∉ hypSep x y := fun h => by linarith [mul_pos hx_pos hy_pos, h.2]
        simp [Set.indicator_of_notMem hnot, a, hx_pos, hy_pos]
      · have hy_neg : hypInner u y.val < 0 := lt_of_le_of_ne (le_of_not_gt hy_pos) (hnz y hy)
        have hmem : u ∈ hypSep x y := ⟨hu_sh, mul_neg_of_pos_of_neg hx_pos hy_neg⟩
        simp [Set.indicator_of_mem hmem, a, hx_pos, hy_pos]
      · have hx_neg : hypInner u x.val < 0 := lt_of_le_of_ne (le_of_not_gt hx_pos) (hnz x hx)
        have hmem : u ∈ hypSep x y := ⟨hu_sh, mul_neg_of_neg_of_pos hx_neg hy_pos⟩
        simp [Set.indicator_of_mem hmem, a, hx_pos, hy_pos]
      · have hx_neg : hypInner u x.val < 0 := lt_of_le_of_ne (le_of_not_gt hx_pos) (hnz x hx)
        have hy_neg : hypInner u y.val < 0 := lt_of_le_of_ne (le_of_not_gt hy_pos) (hnz y hy)
        have hnot : u ∉ hypSep x y := fun h => by linarith [mul_pos_of_neg_of_neg hx_neg hy_neg, h.2]
        simp [Set.indicator_of_notMem hnot, a, hx_pos, hy_pos]
    dsimp only [ker]
    have hsum1 : ∑ x ∈ S, ∑ y ∈ S, w x * w y * (hypSep x y).indicator (fun _ => (1 : ℝ)) u =
        ∑ x ∈ S, ∑ y ∈ S, w x * w y * (a x - a y) ^ 2 :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by rw [hind x hx y hy]
    rw [hsum1]
    have hexp : ∑ x ∈ S, ∑ y ∈ S, w x * w y * (a x - a y) ^ 2 =
        (∑ y ∈ S, w y) * (∑ x ∈ S, w x * a x ^ 2) +
        (∑ x ∈ S, w x) * (∑ y ∈ S, w y * a y ^ 2) -
        2 * (∑ x ∈ S, w x * a x) ^ 2 := by
      have hs1 : ∑ x ∈ S, ∑ y ∈ S, w y * (w x * a x ^ 2) = (∑ y ∈ S, w y) * (∑ x ∈ S, w x * a x ^ 2) := by
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      have hs2 : ∑ x ∈ S, ∑ y ∈ S, w x * (w y * a y ^ 2) = (∑ x ∈ S, w x) * (∑ y ∈ S, w y * a y ^ 2) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      have hs3 : ∑ x ∈ S, ∑ y ∈ S, 2 * (w x * a x * (w y * a y)) = 2 * (∑ x ∈ S, w x * a x) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      have hterm_eq : ∑ x ∈ S, ∑ y ∈ S, (w y * (w x * a x ^ 2) + w x * (w y * a y ^ 2) - 2 * (w x * a x * (w y * a y))) =
          (∑ x ∈ S, ∑ y ∈ S, w y * (w x * a x ^ 2)) + (∑ x ∈ S, ∑ y ∈ S, w x * (w y * a y ^ 2)) -
          (∑ x ∈ S, ∑ y ∈ S, 2 * (w x * a x * (w y * a y))) := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hlin : ∑ x ∈ S, ∑ y ∈ S, (w x * w y * (a x - a y) ^ 2) =
          ∑ x ∈ S, ∑ y ∈ S, (w y * (w x * a x ^ 2) + w x * (w y * a y ^ 2) - 2 * (w x * a x * (w y * a y))) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      rw [hlin, hterm_eq, hs1, hs2, hs3]
    rw [hexp, hw, zero_mul, zero_add, zero_sub, neg_neg]
    dsimp only [g, a]
    congr 2
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  -- Integrate `ker` over `B` = `-C * ∑_{x, y ∈ S} w x * w y * dist x y`
  have hint_ind : ∀ x ∈ S, ∀ y ∈ S,
      IntegrableOn (fun u => w x * w y * (hypSep x y).indicator (fun _ => (1 : ℝ)) u) B volume := by
    intro x _ y _
    refine Integrable.const_mul ?_ _
    refine IntegrableOn.mono_set ?_ (Set.Subset.refl B)
    have hint_all : Integrable ((hypSep x y).indicator (fun _ => (1 : ℝ))) volume :=
      (integrable_indicator_iff (isOpen_hypSep x y).measurableSet).mpr
        (integrableOn_const (hs := (hC_vol x y).1.ne))
    exact hint_all.integrableOn
  have hint_ker : IntegrableOn ker B volume :=
    (integrable_finsetSum S fun x hx =>
      integrable_finsetSum S fun y hy => hint_ind x hx y hy).neg
  have hint_ker_eq : ∫ u in B, ker u = -(C * ∑ x ∈ S, ∑ y ∈ S, w x * w y * dist x y) := by
    dsimp only [ker]
    rw [integral_neg, integral_finsetSum S fun x hx =>
      integrable_finsetSum S fun y hy => hint_ind x hx y hy]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [integral_finsetSum S fun y hy => hint_ind x hx y hy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [integral_const_mul]
    have hsub : hypSep x y ⊆ B :=
      (Set.subset_biUnion_of_mem (u := fun y' => hypSep x y') hy).trans
      (Set.subset_biUnion_of_mem (u := fun x' => ⋃ y' ∈ S, hypSep x' y') hx)
    have hind_int : ∫ u in B, (hypSep x y).indicator (fun _ => (1 : ℝ)) u =
        (volume (hypSep x y)).toReal := by
      rw [setIntegral_indicator (isOpen_hypSep x y).measurableSet,
        Set.inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def]
    rw [hind_int, (hC_vol x y).2]; ring
  -- `∫ u in B, g u = ∫ u in B, ker u` because `g = ker` a.e. on `B`!
  have hae_eq : g =ᵐ[volume.restrict B] ker := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hB_meas]
    have hZ_ae : ∀ᵐ u ∂volume, u ∉ Z := by
      rw [ae_iff]
      have hset : {a : Fin (N + 1) → ℝ | ¬ a ∉ Z} = Z := by ext a; simp
      rw [hset]; exact hZ_zero
    filter_upwards [hZ_ae] with u huZ huB
    exact hae u ⟨huB, huZ⟩
  have hint_g_eq : ∫ u in B, g u = -(C * ∑ x ∈ S, ∑ y ∈ S, w x * w y * dist x y) := by
    rw [integral_congr_ae hae_eq, hint_ker_eq]
  have hg_nn : ∀ u, 0 ≤ g u := fun u => mul_nonneg (by norm_num) (sq_nonneg _)
  have hint_g_nn : 0 ≤ ∫ u in B, g u := setIntegral_nonneg hB_meas fun u _ => hg_nn u
  refine ⟨by nlinarith, fun hzero => ?_⟩
  rw [hzero, mul_zero, neg_zero] at hint_g_eq
  -- Since `g ≥ 0` and `∫_B g = 0`, `g = 0` a.e. on `B`, hence at EVERY point of the open set `B \ Z`!
  have hint_g_int : IntegrableOn g B volume := hint_ker.congr_fun_ae hae_eq.symm
  have hg_ae0 : ∀ᵐ u ∂(volume.restrict B), g u = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hg_nn) hint_g_int).mp hint_g_eq
  -- On every open subset `U ⊆ B \ Z` where `g` is constant `c`, if `U.Nonempty` then `c = 0`!
  have hconst_zero : ∀ u ∈ hypShell N, (∀ x ∈ S, hypInner u x.val ≠ 0) →
      ∑ x ∈ S, (if 0 < hypInner u x.val then w x else 0) = 0 := by
    intro u hu_sh hnz
    by_cases hsep : ∃ x ∈ S, ∃ y ∈ S, hypInner u x.val * hypInner u y.val < 0
    · obtain ⟨x0, hx0, y0, hy0, hxy0⟩ := hsep
      -- Open neighborhood `U` of `u` inside `B` where the signs of all `hypInner · x` stay identical to `u`'s!
      let U : Set (Fin (N + 1) → ℝ) :=
        hypSep x0 y0 ∩ ⋂ x ∈ S, if 0 < hypInner u x.val then {v | 0 < hypInner v x.val}
          else {v | hypInner v x.val < 0}
      have hU_open : IsOpen U := by
        refine (isOpen_hypSep x0 y0).inter (isOpen_biInter_finset fun x _ => ?_)
        split_ifs
        · exact isOpen_lt continuous_const (continuous_hypInner_left x.val)
        · exact isOpen_lt (continuous_hypInner_left x.val) continuous_const
      have huU : u ∈ U := by
        refine ⟨⟨hu_sh, hxy0⟩, Set.mem_iInter₂.mpr fun x hx => ?_⟩
        by_cases hp : 0 < hypInner u x.val
        · simp [hp]
        · simp [hp, lt_of_le_of_ne (le_of_not_gt hp) (hnz x hx)]
      have hUB : U ⊆ B := fun v hv =>
        Set.mem_biUnion hx0 (Set.mem_biUnion hy0 hv.1)
      have hU_pos : 0 < volume.restrict B U := by
        rw [Measure.restrict_apply hU_open.measurableSet, Set.inter_eq_left.mpr hUB]
        exact hU_open.measure_pos volume ⟨u, huU⟩
      -- Pick a point `v ∈ U` where `g v = 0`!
      have hex_v : ∃ v ∈ U, g v = 0 := by
        by_contra hnone
        push Not at hnone
        have hsub : U ⊆ {v | g v ≠ 0} := hnone
        have h0 : volume.restrict B {v | g v ≠ 0} = 0 := by
          simpa [ae_iff] using hg_ae0
        have := le_trans (measure_mono hsub) (le_of_eq h0)
        exact absurd (lt_of_lt_of_le hU_pos this) (lt_irrefl 0)
      obtain ⟨v, hvU, hgv⟩ := hex_v
      have hsame : ∑ x ∈ S, (if 0 < hypInner u x.val then w x else 0) =
          ∑ x ∈ S, (if 0 < hypInner v x.val then w x else 0) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hvx := Set.mem_iInter₂.mp hvU.2 x hx
        by_cases hp : 0 < hypInner u x.val
        · simp only [hp, ↓reduceIte] at hvx ⊢
          have hvpos : 0 < hypInner v x.val := hvx
          simp [hvpos]
        · simp only [hp, ↓reduceIte] at hvx ⊢
          have hvneg : ¬ 0 < hypInner v x.val := not_lt.mpr (le_of_lt hvx)
          simp [hvneg]
      rw [hsame]
      dsimp only [g] at hgv
      exact sq_eq_zero_iff.mp (by linarith)
    · -- All `hypInner u x.val` (`x ∈ S`) have the SAME sign!
      push Not at hsep
      by_cases hS : S.Nonempty
      · obtain ⟨x0, hx0⟩ := hS
        by_cases hp : 0 < hypInner u x0.val
        · have hall : ∀ x ∈ S, 0 < hypInner u x.val := fun x hx => by
            by_contra hle
            have hneg : hypInner u x.val < 0 := lt_of_le_of_ne (le_of_not_gt hle) (hnz x hx)
            linarith [hsep x0 hx0 x hx, mul_neg_of_pos_of_neg hp hneg]
          rw [Finset.sum_congr rfl fun x hx => ite_eq_left (hall x hx)]; exact hw
        · have hall : ∀ x ∈ S, ¬ 0 < hypInner u x.val := fun x hx hpx => by
            have hneg : hypInner u x0.val < 0 := lt_of_le_of_ne (le_of_not_gt hp) (hnz x0 hx0)
            linarith [hsep x0 hx0 x hx, mul_neg_of_neg_of_pos hneg hpx]
          exact Finset.sum_eq_zero fun x hx => ite_eq_right (hall x hx)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
  -- Now separate the Klein-ball projections `p(x) := x' / x₀ ∈ B^N ⊂ ℝ^N` by parallel hyperplanes!
  let klein : HypSpace N → EuclideanSpace ℝ (Fin N) :=
    fun x => WithLp.toLp 2 (fun i : Fin N => x.val i.succ / x.val 0)
  have hklein_norm : ∀ x : HypSpace N, ‖klein x‖ < 1 := fun x => by
    have hsq : ‖klein x‖ ^ 2 < 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ i : Fin N, ‖(klein x) i‖ ^ 2 = spatialNormSq x.val / x.val 0 ^ 2 := by
        unfold spatialNormSq
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [klein, Real.norm_eq_abs, sq_abs, div_pow]
      rw [h1, div_lt_iff₀ (sq_pos_of_pos x.pos)]
      linarith [x.norm_eq]
    nlinarith [norm_nonneg (klein x)]
  have hklein_inj : Function.Injective klein := by
    intro x y hxy
    have hx_eq : ∀ i : Fin N, x.val i.succ / x.val 0 = y.val i.succ / y.val 0 := fun i =>
      congrFun (congrArg WithLp.ofLp hxy) i
    have hsp_eq : spatialNormSq x.val / x.val 0 ^ 2 = spatialNormSq y.val / y.val 0 ^ 2 := by
      unfold spatialNormSq; rw [Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by rw [← div_pow, ← div_pow, hx_eq i]
    have h0eq : x.val 0 = y.val 0 := by
      have h1 : 1 / x.val 0 ^ 2 = 1 / y.val 0 ^ 2 := by
        have hx1 : spatialNormSq x.val / x.val 0 ^ 2 = 1 - 1 / x.val 0 ^ 2 := by
          have := x.norm_eq; field_simp [ne_of_gt x.pos]; linarith
        have hy1 : spatialNormSq y.val / y.val 0 ^ 2 = 1 - 1 / y.val 0 ^ 2 := by
          have := y.norm_eq; field_simp [ne_of_gt y.pos]; linarith
        linarith
      have hsq : x.val 0 ^ 2 = y.val 0 ^ 2 := by
        have := congrArg Inv.inv h1; simpa using this
      nlinarith [x.pos, y.pos]
    ext k
    refine Fin.cases h0eq (fun i => ?_) k
    have hi := hx_eq i
    rw [h0eq] at hi
    exact (div_left_inj' (ne_of_gt y.pos)).mp hi
  -- Pick a unit direction `dir ∈ ℝ^N` (`‖dir‖ = 1`) such that `t_x := ⟨dir, klein x⟩ ∈ (-1, 1)` are pairwise distinct!
  let KS : Finset (EuclideanSpace ℝ (Fin N)) := S.image klein
  obtain ⟨v0, hv0⟩ := exists_separating_dir KS
  have hv_ex : ∃ dir : EuclideanSpace ℝ (Fin N), ‖dir‖ = 1 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → inner ℝ dir (klein x) ≠ inner ℝ dir (klein y) := by
    by_cases hv0_z : v0 = 0
    · -- Only possible if `S.card ≤ 1`!
      let e0 : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
      refine ⟨e0, by simp [e0], fun x hx y hy hxy => ?_⟩
      exfalso
      exact hv0 (klein x) (Finset.mem_image_of_mem _ hx) (klein y) (Finset.mem_image_of_mem _ hy)
        (fun h => hxy (hklein_inj h)) (by simp [hv0_z])
    · have hnv0 : 0 < ‖v0‖ := norm_pos_iff.mpr hv0_z
      refine ⟨‖v0‖⁻¹ • v0, by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv0),
        inv_mul_cancel₀ (ne_of_gt hnv0)], fun x hx y hy hxy heq => ?_⟩
      rw [inner_smul_left, inner_smul_left] at heq
      simp only [conj_trivial] at heq
      exact hv0 (klein x) (Finset.mem_image_of_mem _ hx) (klein y) (Finset.mem_image_of_mem _ hy)
        (fun h => hxy (hklein_inj h)) (mul_left_cancel₀ (inv_ne_zero (ne_of_gt hnv0)) heq)
  obtain ⟨dir, hdir_norm, hdir_sep⟩ := hv_ex
  let proj : HypSpace N → ℝ := fun x => inner ℝ dir (klein x)
  have hproj_lt : ∀ x : HypSpace N, |proj x| < 1 := fun x => by
    calc |proj x| ≤ ‖dir‖ * ‖klein x‖ := abs_real_inner_le_norm dir (klein x)
      _ = ‖klein x‖ := by rw [hdir_norm, one_mul]
      _ < 1 := hklein_norm x
  -- For EVERY `t ∈ (-1, 1)` not equal to any `proj x` (`x ∈ S`), construct `u ∈ hypShell N`
  -- with `hypInner u x.val > 0 ↔ proj x < t`!
  have hcut_zero : ∀ t : ℝ, |t| < 1 → (∀ x ∈ S, proj x ≠ t) →
      ∑ x ∈ S, (if proj x < t then w x else 0) = 0 := by
    intro t ht hnt
    have hdenom : 0 < 1 - t ^ 2 := by rw [abs_lt] at ht; nlinarith
    let c : ℝ := Real.sqrt (3 / (2 * (1 - t ^ 2)))
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    let u : Fin (N + 1) → ℝ := fun k => Fin.cases (c * t) (fun i => c * dir i) k
    have hu_sh : u ∈ hypShell N := by
      have hsp : spatialNormSq u = c ^ 2 := by
        unfold spatialNormSq
        have h1 : ∑ i : Fin N, (c * dir i) ^ 2 = c ^ 2 * ∑ i : Fin N, dir i ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        have h2 : ∑ i : Fin N, dir i ^ 2 = ‖dir‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => by
            simp only [Real.norm_eq_abs, sq_abs]
        simp only [u, Fin.cases_succ, h1, h2, hdir_norm, one_pow, mul_one]
      have hu0 : u 0 = c * t := rfl
      have hdiff : spatialNormSq u - u 0 ^ 2 = 3 / 2 := by
        rw [hsp, hu0]
        have hc2 : c ^ 2 = 3 / (2 * (1 - t ^ 2)) := Real.sq_sqrt (by positivity)
        rw [show c ^ 2 - (c * t) ^ 2 = c ^ 2 * (1 - t ^ 2) by ring, hc2]
        field_simp [ne_of_gt hdenom]
      rw [hypShell, Set.mem_ofPred_eq, hdiff]; constructor <;> norm_num
    have hu_in : ∀ x : HypSpace N, hypInner u x.val = c * x.val 0 * (t - proj x) := fun x => by
      unfold hypInner
      have hu0 : u 0 = c * t := rfl
      have hsum : ∑ i : Fin N, u i.succ * x.val i.succ = c * x.val 0 * proj x := by
        have hdot : proj x = ∑ i : Fin N, dir i * (x.val i.succ / x.val 0) := by
          dsimp only [proj, klein]
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [dotProduct, star_trivial]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [hdot, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [u, Fin.cases_succ]
        field_simp [ne_of_gt x.pos]
      rw [hu0, hsum]; ring
    have hnz : ∀ x ∈ S, hypInner u x.val ≠ 0 := fun x hx => by
      rw [hu_in]
      exact mul_ne_zero (mul_ne_zero (ne_of_gt hc_pos) (ne_of_gt x.pos)) (sub_ne_zero.mpr (hnt x hx).symm)
    have h0 := hconst_zero u hu_sh hnz
    calc ∑ x ∈ S, (if proj x < t then w x else 0)
        = ∑ x ∈ S, (if 0 < hypInner u x.val then w x else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hiff : 0 < hypInner u x.val ↔ proj x < t := by
            rw [hu_in]
            have hcx : 0 < c * x.val 0 := mul_pos hc_pos x.pos
            constructor
            · intro h; nlinarith
            · intro h; exact mul_pos hcx (by linarith)
          by_cases h1 : proj x < t <;> by_cases h2 : 0 < hypInner u x.val
          · rw [ite_eq_left h1, ite_eq_left h2]
          · exact absurd (hiff.mpr h1) h2
          · exact absurd (hiff.mp h2) h1
          · rw [ite_eq_right h1, ite_eq_right h2]
      _ = 0 := h0
  -- For any `x ∈ S`, compare `t₁` just below `proj x` and `t₂` just above `proj x` to isolate `w x = 0`!
  intro x hx
  let others : Finset ℝ := (S.erase x).image proj
  -- Gap `δ > 0` separating `proj x` from `{-1, 1}` and all `{proj y : y ∈ S \ {x}}`
  let bounds : Finset ℝ := insert 1 (others.image fun r => |r - proj x|)
  have hbounds_pos : ∀ b ∈ bounds, 0 < b := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · norm_num
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
      have ⟨hyx, hyS⟩ := Finset.mem_erase.mp hy
      exact abs_pos.mpr (sub_ne_zero.mpr (hdir_sep y hyS x hx hyx))
  let δ : ℝ := min ((1 - |proj x|) / 2) ((bounds.inf' (Finset.insert_nonempty _ _) id) / 2)
  have hδ_pos : 0 < δ := by
    refine lt_min ?_ ?_
    · linarith [hproj_lt x]
    · have hinf : 0 < bounds.inf' (Finset.insert_nonempty _ _) id :=
        (Finset.lt_inf'_iff _).mpr hbounds_pos
      linarith
  have hδ_sep : ∀ y ∈ S, y ≠ x → δ < |proj y - proj x| := fun y hy hyx => by
    have hmem : |proj y - proj x| ∈ bounds :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
        (Finset.mem_erase.mpr ⟨hyx, hy⟩)))
    have hle : bounds.inf' (Finset.insert_nonempty _ _) id ≤ |proj y - proj x| :=
      Finset.inf'_le id hmem
    have h1 : δ ≤ (bounds.inf' (Finset.insert_nonempty _ _) id) / 2 := min_le_right _ _
    have hpos := hbounds_pos _ hmem
    linarith
  let t1 : ℝ := proj x - δ
  let t2 : ℝ := proj x + δ
  have ht1 : |t1| < 1 := by
    have h1 : δ ≤ (1 - |proj x|) / 2 := min_le_left _ _
    have hsub : |proj x - δ| ≤ |proj x| + |δ| := abs_sub _ _
    rw [abs_of_pos hδ_pos] at hsub
    dsimp only [t1]; linarith [hproj_lt x]
  have ht2 : |t2| < 1 := by
    have h1 : δ ≤ (1 - |proj x|) / 2 := min_le_left _ _
    have hadd : |proj x + δ| ≤ |proj x| + |δ| := abs_add_le _ _
    rw [abs_of_pos hδ_pos] at hadd
    dsimp only [t2]; linarith [hproj_lt x]
  have hnt1 : ∀ y ∈ S, proj y ≠ t1 := fun y hy h => by
    by_cases hyx : y = x
    · subst hyx; dsimp [t1] at h; linarith
    · have := hδ_sep y hy hyx
      rw [h] at this; dsimp [t1] at this; rw [show proj x - δ - proj x = -δ by ring, abs_neg,
        abs_of_pos hδ_pos] at this; linarith
  have hnt2 : ∀ y ∈ S, proj y ≠ t2 := fun y hy h => by
    by_cases hyx : y = x
    · subst hyx; dsimp [t2] at h; linarith
    · have := hδ_sep y hy hyx
      rw [h] at this; dsimp [t2] at this; rw [show proj x + δ - proj x = δ by ring,
        abs_of_pos hδ_pos] at this; linarith
  have hsum1 := hcut_zero t1 ht1 hnt1
  have hsum2 := hcut_zero t2 ht2 hnt2
  have hdiff : (∑ y ∈ S, if proj y < t2 then w y else 0) -
      (∑ y ∈ S, if proj y < t1 then w y else 0) = w x := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single x]
    · have h1 : proj x < t2 := by dsimp [t2]; linarith
      have h2 : ¬ proj x < t1 := by dsimp [t1]; linarith
      simp [h1, h2]
    · intro y hyS hyx
      have hsep := hδ_sep y hyS hyx
      have hiff : proj y < t2 ↔ proj y < t1 := by
        dsimp [t1, t2]
        rcases lt_or_gt_of_ne (hdir_sep y hyS x hx hyx) with hlt | hgt
        · rw [abs_of_neg (by linarith)] at hsep
          exact ⟨fun _ => by linarith, fun _ => by linarith⟩
        · rw [abs_of_pos (by linarith)] at hsep
          exact ⟨fun h => by linarith, fun h => by linarith⟩
      simp [hiff]
    · intro h; exact absurd hx h
  linarith

end CapsetPaper.PartII.KsDecomp
