module

public import CapsetPaper.Metric.Proof.CAT0Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Complete metric spaces with midpoints are geodesic

`isGeodesicSpace_of_midpoints`: if `X` is complete and every two points have a midpoint, `X` is
a geodesic space.  Dyadic construction: `dyadicPath mid x y n k` (`k ≤ 2ⁿ`) by successive
midpoints, with consecutive distances `D/2ⁿ`; a chain argument gives
`d(c n k, c n j) = |k - j| D/2ⁿ`; then `γ(t) = lim c n ⌊t 2ⁿ⌋`.
-/

@[expose] public section

namespace CapsetPaper.Geom

open Set Filter Topology

variable {X : Type*} [MetricSpace X]

/-- Successive midpoints. -/
def dyadicPath (mid : X → X → X) (x y : X) : ℕ → ℕ → X
  | 0, k => if k = 0 then x else y
  | n + 1, k => if k % 2 = 0 then dyadicPath mid x y n (k / 2)
      else mid (dyadicPath mid x y n (k / 2)) (dyadicPath mid x y n (k / 2 + 1))

variable (mid : X → X → X) (x y : X)

theorem dyadicPath_zero (n : ℕ) : dyadicPath mid x y n 0 = x := by
  induction n with
  | zero => simp [dyadicPath]
  | succ n ih => simp [dyadicPath, ih]

theorem dyadicPath_top (n : ℕ) : dyadicPath mid x y n (2 ^ n) = y := by
  induction n with
  | zero => simp [dyadicPath]
  | succ n ih =>
    simp only [dyadicPath, pow_succ, Nat.mul_mod_left, ite_true]
    rw [Nat.mul_div_cancel _ two_pos, ih]

theorem dyadicPath_even (n k : ℕ) : dyadicPath mid x y (n + 1) (2 * k) = dyadicPath mid x y n k := by
  simp [dyadicPath]

/-- The chain argument: equal consecutive distances and the right endpoint distance force all
distances. -/
theorem dist_chain {p : ℕ → X} {δ : ℝ} {N : ℕ} (hcons : ∀ i < N, dist (p i) (p (i + 1)) = δ)
    (hend : dist (p 0) (p N) = N * δ) {k j : ℕ} (hkj : k ≤ j) (hjN : j ≤ N) :
    dist (p k) (p j) = (j - k : ℝ) * δ := by
  have hup : ∀ a b : ℕ, a ≤ b → b ≤ N → dist (p a) (p b) ≤ (b - a : ℝ) * δ := by
    intro a b hab hbN
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have h1 := ih (Nat.le_of_succ_le hbN)
      have h2 := hcons b (Nat.lt_of_succ_le hbN)
      have := dist_triangle (p a) (p b) (p (b + 1))
      push_cast
      linarith
  have h1 := hup 0 k (Nat.zero_le _) (hkj.trans hjN)
  have h2 := hup j N hjN (le_refl _)
  have h3 := hup k j hkj hjN
  have := dist_triangle (p 0) (p k) (p N)
  have := dist_triangle (p k) (p j) (p N)
  push_cast at h1 h2
  refine le_antisymm h3 ?_
  nlinarith

variable {mid} (hmid : ∀ a b : X, IsMidpoint (mid a b) a b)
include hmid

theorem dyadicPath_consec (n : ℕ) : ∀ k < 2 ^ n,
    dist (dyadicPath mid x y n k) (dyadicPath mid x y n (k + 1)) = dist x y / 2 ^ n := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by simpa using hk
    subst this
    simp [dyadicPath]
  | succ n ih =>
    intro k hk
    rcases Nat.even_or_odd k with ⟨i, hi⟩ | ⟨i, hi⟩
    · -- `k = 2i`
      have hk2 : k = 2 * i := by omega
      subst hk2
      have hi' : i < 2 ^ n := by rw [pow_succ] at hk; omega
      have e1 : dyadicPath mid x y (n + 1) (2 * i) = dyadicPath mid x y n i := dyadicPath_even mid x y n i
      have e2 : dyadicPath mid x y (n + 1) (2 * i + 1) =
          mid (dyadicPath mid x y n i) (dyadicPath mid x y n (i + 1)) := by
        simp only [dyadicPath]
        rw [ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega]
      rw [e1, e2, (hmid _ _).1, ih i hi', pow_succ]
      ring
    · -- `k = 2i + 1`
      subst hi
      have hi' : i < 2 ^ n := by rw [pow_succ] at hk; omega
      have e1 : dyadicPath mid x y (n + 1) (2 * i + 1) =
          mid (dyadicPath mid x y n i) (dyadicPath mid x y n (i + 1)) := by
        simp only [dyadicPath]
        rw [ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega]
      have e2 : dyadicPath mid x y (n + 1) (2 * i + 1 + 1) = dyadicPath mid x y n (i + 1) := by
        rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring]
        exact dyadicPath_even mid x y n (i + 1)
      rw [e1, e2, (hmid _ _).2, ih i hi', pow_succ]
      ring

theorem dyadicPath_dist (n : ℕ) {k j : ℕ} (hk : k ≤ 2 ^ n) (hj : j ≤ 2 ^ n) :
    dist (dyadicPath mid x y n k) (dyadicPath mid x y n j) = |(k : ℝ) - j| * (dist x y / 2 ^ n) := by
  have hcons := dyadicPath_consec x y hmid n
  have hend : dist (dyadicPath mid x y n 0) (dyadicPath mid x y n (2 ^ n)) =
      ((2 ^ n : ℕ) : ℝ) * (dist x y / 2 ^ n) := by
    rw [dyadicPath_zero, dyadicPath_top]; push_cast; field_simp
  rcases le_total k j with h | h
  · rw [dist_chain hcons hend h hj, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]
  · rw [dist_comm, dist_chain hcons hend h hk, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]

omit hmid in
theorem floor_two_mul_bounds {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    2 * ⌊t * 2 ^ n⌋₊ ≤ ⌊t * 2 ^ (n + 1)⌋₊ ∧ ⌊t * 2 ^ (n + 1)⌋₊ ≤ 2 * ⌊t * 2 ^ n⌋₊ + 1 := by
  have h0 : 0 ≤ t * 2 ^ n := by positivity
  have e : t * 2 ^ (n + 1) = 2 * (t * 2 ^ n) := by rw [pow_succ]; ring
  constructor
  · rw [e]
    apply Nat.le_floor
    push_cast
    have := Nat.floor_le h0
    linarith
  · rw [e]
    have h1 := Nat.lt_floor_add_one (t * 2 ^ n)
    have h2 : ⌊2 * (t * 2 ^ n)⌋₊ < 2 * ⌊t * 2 ^ n⌋₊ + 2 := by
      apply Nat.floor_lt (by positivity) |>.2
      push_cast; linarith
    omega

omit hmid in
theorem tendsto_floor_div (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => (⌊s * 2 ^ n⌋₊ : ℝ) / 2 ^ n) atTop (𝓝 s) := by
  have hup : ∀ n : ℕ, (⌊s * 2 ^ n⌋₊ : ℝ) / 2 ^ n ≤ s := fun n => by
    rw [div_le_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)
  have hlo : ∀ n : ℕ, s - 1 / 2 ^ n ≤ (⌊s * 2 ^ n⌋₊ : ℝ) / 2 ^ n := fun n => by
    rw [le_div_iff₀ (by positivity), sub_mul, one_div, inv_mul_cancel₀ (by positivity)]
    have := Nat.lt_floor_add_one (s * 2 ^ n); linarith
  have h1 : Tendsto (fun n : ℕ => s - 1 / 2 ^ n) atTop (𝓝 s) := by
    have : Tendsto (fun n : ℕ => (1 : ℝ) / 2 ^ n) atTop (𝓝 0) := by
      simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using tendsto_const_nhds.sub this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds hlo hup

omit hmid in
/-- **A complete metric space in which every two points have a midpoint is geodesic.** -/
theorem isGeodesicSpace_of_midpoints [CompleteSpace X] (hmid' : ∀ a b : X, ∃ m, IsMidpoint m a b) :
    IsGeodesicSpace X := by
  choose md hmd using hmid'
  intro x y
  set D := dist x y with hD
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hD0 | hDpos
  · have hxy : x = y := dist_eq_zero.1 hD0.symm
    subst hxy
    refine ⟨fun _ => x, rfl, rfl, ?_⟩
    intro a ha b hb
    rw [dist_self] at ha hb
    rw [le_antisymm ha.2 ha.1, le_antisymm hb.2 hb.1, dist_self, sub_zero, abs_zero]
  · let a : ℝ → ℕ → X := fun t n => dyadicPath md x y n ⌊t * 2 ^ n⌋₊
    have hfl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ n : ℕ, ⌊t * 2 ^ n⌋₊ ≤ 2 ^ n := fun t ht n => by
      apply Nat.floor_le_of_le
      push_cast
      nlinarith [ht.2, (by positivity : (0 : ℝ) ≤ 2 ^ n)]
    have hdist : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ n : ℕ, dist (a s n) (a t n) =
        |(⌊s * 2 ^ n⌋₊ : ℝ) / 2 ^ n - (⌊t * 2 ^ n⌋₊ : ℝ) / 2 ^ n| * D := by
      intro s hs t ht n
      rw [dyadicPath_dist x y hmd n (hfl s hs n) (hfl t ht n), ← sub_div, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
      ring
    have hcauchy : ∀ t ∈ Icc (0 : ℝ) 1, CauchySeq (a t) := by
      intro t ht
      apply cauchySeq_of_le_geometric_two (C := D)
      intro n
      have hb := floor_two_mul_bounds ht.1 n
      have e : a t n = dyadicPath md x y (n + 1) (2 * ⌊t * 2 ^ n⌋₊) :=
        (dyadicPath_even md x y n _).symm
      rw [e]
      have hk1 : 2 * ⌊t * 2 ^ n⌋₊ ≤ 2 ^ (n + 1) := by have := hfl t ht n; rw [pow_succ]; omega
      rw [dyadicPath_dist x y hmd (n + 1) hk1 (hfl t ht (n + 1))]
      have habs : |((2 * ⌊t * 2 ^ n⌋₊ : ℕ) : ℝ) - (⌊t * 2 ^ (n + 1)⌋₊ : ℝ)| ≤ 1 := by
        rw [abs_le]
        constructor
        · have : (⌊t * 2 ^ (n + 1)⌋₊ : ℝ) ≤ ((2 * ⌊t * 2 ^ n⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_le.2 hb.2
          push_cast at this ⊢; linarith
        · have : ((2 * ⌊t * 2 ^ n⌋₊ : ℕ) : ℝ) ≤ (⌊t * 2 ^ (n + 1)⌋₊ : ℝ) := Nat.cast_le.2 hb.1
          linarith
      calc |((2 * ⌊t * 2 ^ n⌋₊ : ℕ) : ℝ) - (⌊t * 2 ^ (n + 1)⌋₊ : ℝ)| * (D / 2 ^ (n + 1))
          ≤ 1 * (D / 2 ^ (n + 1)) := mul_le_mul_of_nonneg_right habs (by positivity)
        _ = D / 2 / 2 ^ n := by rw [pow_succ]; ring
    have hlim : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z, Tendsto (a t) atTop (𝓝 z) :=
      fun t ht => cauchySeq_tendsto_of_complete (hcauchy t ht)
    choose γ hγ using hlim
    let g : ℝ → X := fun t => if h : t ∈ Icc (0 : ℝ) 1 then γ t h else x
    have hgd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (g s) (g t) = |s - t| * D := by
      intro s hs t ht
      simp only [g, dite_eq_left hs, dite_eq_left ht]
      have h1 := (hγ s hs).dist (hγ t ht)
      have h2 : Tendsto (fun n => dist (a s n) (a t n)) atTop (𝓝 (|s - t| * D)) := by
        simp_rw [hdist s hs t ht]
        exact (((tendsto_floor_div s hs.1).sub (tendsto_floor_div t ht.1)).abs).mul_const D
      exact tendsto_nhds_unique h1 h2
    have hg0 : g 0 = x := by
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
      simp only [g, dite_eq_left h0]
      have : a 0 = fun _ => x := by
        funext n; show dyadicPath md x y n ⌊(0 : ℝ) * 2 ^ n⌋₊ = x
        rw [zero_mul, Nat.floor_zero, dyadicPath_zero]
      have h := hγ 0 h0
      rw [this] at h
      exact tendsto_nhds_unique h tendsto_const_nhds
    have hg1 : g 1 = y := by
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
      simp only [g, dite_eq_left h1]
      have : a 1 = fun _ => y := by
        funext n; show dyadicPath md x y n ⌊(1 : ℝ) * 2 ^ n⌋₊ = y
        rw [one_mul, show ((2 : ℝ) ^ n) = ((2 ^ n : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast,
          dyadicPath_top]
      have h := hγ 1 h1
      rw [this] at h
      exact tendsto_nhds_unique h tendsto_const_nhds
    refine ⟨fun τ => g (τ / D), by simp only [zero_div]; exact hg0, ?_, ?_⟩
    · show g (D / D) = y
      rw [div_self hDpos.ne']; exact hg1
    · intro τ hτ τ' hτ'
      have hm : ∀ u ∈ Icc (0 : ℝ) D, u / D ∈ Icc (0 : ℝ) 1 := fun u hu =>
        ⟨div_nonneg hu.1 hDpos.le, (div_le_one hDpos).2 hu.2⟩
      show dist (g (τ / D)) (g (τ' / D)) = |τ - τ'|
      rw [hgd _ (hm τ hτ) _ (hm τ' hτ'), ← sub_div, abs_div, abs_of_pos hDpos,
        div_mul_cancel₀ _ hDpos.ne']

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.isGeodesicSpace_of_midpoints
