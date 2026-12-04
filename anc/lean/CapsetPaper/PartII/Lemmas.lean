module

public import CapsetPaper.PartII.Statements

/-!
# Part II: basic lemmas (Lemma 8.14, `ω`, `C(d)`, `L`)

* `lemma_8_13 : Lemma_8_13` — the difference form of Ptolemy's inequality.
* `IsPseudometric.nonneg`.
* `ωQ` — `ω` over `ℚ`, with `ω_ratCast`; `ω_smul` (homogeneity); `ω_succ_one_one`.
* `le_Cq`, `Cq_nonneg`, `dist_le_Cq` — mass rows and `d(u,v) ≤ C(d)`.
* `le_L` — `ω(w(π)) ≤ L(G)` for every `π`.
-/

@[expose] public section

namespace CapsetPaper.PartII

open Finset

/-! ### Pseudometrics -/

theorem IsPseudometric.nonneg {X : Type*} {d : X → X → ℝ} (hd : IsPseudometric d) (x y : X) :
    0 ≤ d x y := by
  have h := hd.triangle x y x
  rw [hd.self_eq_zero, hd.symm y x] at h
  linarith

/-! ### Lemma 8.14 -/

/-- **Lemma 8.14** (difference form of Ptolemy's inequality). -/
theorem lemma_8_13 : Lemma_8_13 := by
  intro X d hd hP a b c e μ r μ' r' h hac hbc hab
  obtain ⟨hac1, hac2⟩ := hac
  obtain ⟨hbc1, hbc2⟩ := hbc
  have hce : 0 ≤ d c e := hd.nonneg c e
  -- the two increments are bounded by `d(c,e)`
  have hα1 : d a e - d a c ≤ d c e := by linarith [hd.triangle a c e]
  have hα2 : -(d a e - d a c) ≤ d c e := by
    have := hd.triangle a e c
    rw [hd.symm e c] at this
    linarith
  have hβ1 : d b e - d b c ≤ d c e := by linarith [hd.triangle b c e]
  have hβ2 : -(d b e - d b c) ≤ d c e := by
    have := hd.triangle b e c
    rw [hd.symm e c] at this
    linarith
  -- Ptolemy's inequality for `a, c, b, e`
  have hpt := hP a c b e
  rw [hd.symm c b] at hpt
  have key : d a c * (d b e - d b c) - d b c * (d a e - d a c) ≤ h * d c e := by
    have : d a b * d c e ≤ h * d c e := mul_le_mul_of_nonneg_right hab hce
    nlinarith
  have p1 : (μ - d a c) * (d b e - d b c) ≤ r * d c e := by
    have h1 : |μ - d a c| ≤ r := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |d b e - d b c| ≤ d c e := abs_le.2 ⟨by linarith, by linarith⟩
    calc (μ - d a c) * (d b e - d b c) ≤ |(μ - d a c) * (d b e - d b c)| := le_abs_self _
      _ = |μ - d a c| * |d b e - d b c| := abs_mul _ _
      _ ≤ r * d c e := mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have p2 : -((μ' - d b c) * (d a e - d a c)) ≤ r' * d c e := by
    have h1 : |μ' - d b c| ≤ r' := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |d a e - d a c| ≤ d c e := abs_le.2 ⟨by linarith, by linarith⟩
    calc -((μ' - d b c) * (d a e - d a c)) ≤ |(μ' - d b c) * (d a e - d a c)| := neg_le_abs _
      _ = |μ' - d b c| * |d a e - d a c| := abs_mul _ _
      _ ≤ r' * d c e := mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have hid : μ * (d b e - d b c) - μ' * (d a e - d a c) =
      (d a c * (d b e - d b c) - d b c * (d a e - d a c)) + (μ - d a c) * (d b e - d b c) -
        (μ' - d b c) * (d a e - d a c) := by ring
  rw [hid]
  nlinarith

/-! ### `ω` -/

/-- `ω` over `ℚ` (the same formula as `ω`). -/
def ωQ (x y z : ℚ) : ℚ :=
  let a := max x (max y z)
  let c := min x (min y z)
  let b := x + y + z - a - c
  if (a + b) * c > a * b then (x * y + y * z + z * x) ^ 2 / (4 * x * y * z) else a + b

theorem ω_ratCast (x y z : ℚ) : ω (x : ℝ) (y : ℝ) (z : ℝ) = ((ωQ x y z : ℚ) : ℝ) := by
  simp only [ω, ωQ]
  rw [← Rat.cast_max, ← Rat.cast_max, ← Rat.cast_min, ← Rat.cast_min]
  split_ifs with h₁ h₂ h₂
  · push_cast; ring
  · exfalso; apply h₂; exact_mod_cast h₁
  · exfalso; apply h₁; exact_mod_cast h₂
  · push_cast; ring

theorem ω_natCast (x y z : ℕ) : ω (x : ℝ) (y : ℝ) (z : ℝ) = ((ωQ x y z : ℚ) : ℝ) := by
  have := ω_ratCast (x : ℚ) (y : ℚ) (z : ℚ)
  push_cast at this
  exact this

/-- `ω(m+1, 1, 1) = (2m+3)²/(4(m+1))` for `m ≥ 1`. -/
theorem ω_succ_one_one (m : ℝ) (hm : 1 ≤ m) :
    ω (m + 1) 1 1 = (2 * m + 3) ^ 2 / (4 * (m + 1)) := by
  simp only [ω]
  have h1 : max (m + 1) (max 1 1) = m + 1 := by
    rw [max_self]; exact max_eq_left (by linarith)
  have h2 : min (m + 1) (min 1 1) = 1 := by
    rw [min_self]; exact min_eq_right (by linarith)
  rw [h1, h2]
  rw [ite_eq_left (by nlinarith)]
  ring

/-- Positive homogeneity of `ω`. -/
theorem ω_smul (t x y z : ℝ) (ht : 0 < t) : ω (t * x) (t * y) (t * z) = t * ω x y z := by
  simp only [ω]
  rw [← mul_max_of_nonneg _ _ ht.le, ← mul_max_of_nonneg _ _ ht.le,
    ← mul_min_of_nonneg _ _ ht.le, ← mul_min_of_nonneg _ _ ht.le]
  set a := max x (max y z)
  set c := min x (min y z)
  have hcond : (t * a + (t * x + t * y + t * z - t * a - t * c)) * (t * c) > t * a *
      (t * x + t * y + t * z - t * a - t * c) ↔
      (a + (x + y + z - a - c)) * c > a * (x + y + z - a - c) := by
    constructor
    · intro h
      have : t ^ 2 * ((a + (x + y + z - a - c)) * c) > t ^ 2 * (a * (x + y + z - a - c)) := by
        nlinarith
      exact lt_of_mul_lt_mul_left this (by positivity)
    · intro h
      have : t ^ 2 * ((a + (x + y + z - a - c)) * c) > t ^ 2 * (a * (x + y + z - a - c)) :=
        mul_lt_mul_of_pos_left h (by positivity)
      nlinarith
  by_cases h : (a + (x + y + z - a - c)) * c > a * (x + y + z - a - c)
  · rw [ite_eq_left (hcond.2 h), ite_eq_left h]
    by_cases hxyz : x * y * z = 0
    · have : 4 * (t * x) * (t * y) * (t * z) = 0 := by
        have : 4 * (t * x) * (t * y) * (t * z) = 4 * t ^ 3 * (x * y * z) := by ring
        rw [this, hxyz, mul_zero]
      rw [this, div_zero]
      have : 4 * x * y * z = 0 := by rw [show 4 * x * y * z = 4 * (x * y * z) by ring, hxyz, mul_zero]
      rw [this, div_zero, mul_zero]
    · have h4 : 4 * x * y * z ≠ 0 := by
        rw [show 4 * x * y * z = 4 * (x * y * z) by ring]
        exact mul_ne_zero (by norm_num) hxyz
      field_simp
  · rw [ite_eq_right (fun h' => h (hcond.1 h')), ite_eq_right h]
    ring

/-! ### `C(d)` -/

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem probVec_le_one {w : V → ℝ} (hw : w ∈ probVec V) (v : V) : w v ≤ 1 := by
  obtain ⟨h0, h1⟩ := hw
  rw [← h1]
  exact Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ v)

omit [DecidableEq V] in
theorem bddAbove_Cq_set (d : V → V → ℝ) :
    BddAbove ((fun w : V → ℝ => ∑ u, ∑ v, w u * w v * d u v) '' probVec V) := by
  refine ⟨∑ u, ∑ v, |d u v|, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  have hu := probVec_le_one hw u
  have hv := probVec_le_one hw v
  have hu0 := hw.1 u
  have hv0 := hw.1 v
  calc w u * w v * d u v ≤ |w u * w v * d u v| := le_abs_self _
    _ = w u * w v * |d u v| := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hu0 hv0)]
    _ ≤ 1 * 1 * |d u v| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact mul_le_mul hu hv hv0 zero_le_one
    _ = |d u v| := by ring

omit [DecidableEq V] in
/-- Mass rows: `2 ∑_{u,v} λ_u λ_v d(u,v) ≤ C(d)` for every probability vector `λ`. -/
theorem le_Cq (d : V → V → ℝ) {w : V → ℝ} (hw : w ∈ probVec V) :
    2 * ∑ u, ∑ v, w u * w v * d u v ≤ Cq d := by
  unfold Cq
  have := le_csSup (bddAbove_Cq_set d) ⟨w, hw, rfl⟩
  linarith

theorem Cq_nonneg {d : V → V → ℝ} (hd : ∀ u v, 0 ≤ d u v) : 0 ≤ Cq d := by
  unfold Cq
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · have : probVec V = ∅ := by
      ext w
      simp [probVec]
    rw [this, Set.image_empty, Real.sSup_empty, mul_zero]
  · have hw : (fun v => if v = v₀ then (1 : ℝ) else 0) ∈ probVec V := by
      refine ⟨fun v => ?_, ?_⟩
      · show 0 ≤ (if v = v₀ then (1 : ℝ) else 0)
        split_ifs <;> norm_num
      · simp
    have := le_csSup (bddAbove_Cq_set d) ⟨_, hw, rfl⟩
    have h0 : 0 ≤ ∑ u, ∑ v, (if u = v₀ then (1 : ℝ) else 0) * (if v = v₀ then (1 : ℝ) else 0) *
        d u v := Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
          split_ifs <;> simp [hd]
    linarith

/-- `d(u,v) ≤ C(d)` for a pseudometric (mass `½` at `u` and at `v`). -/
theorem dist_le_Cq {d : V → V → ℝ} (hd : IsPseudometric d) (u v : V) : d u v ≤ Cq d := by
  by_cases huv : u = v
  · subst huv
    rw [hd.self_eq_zero]
    exact Cq_nonneg hd.nonneg
  · let w : V → ℝ := fun x => (if x = u then 1 / 2 else 0) + (if x = v then 1 / 2 else 0)
    have hw : w ∈ probVec V := by
      refine ⟨fun x => by simp only [w]; split_ifs <;> norm_num, ?_⟩
      simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
    have h := le_Cq d hw
    have hsum : ∑ x, ∑ y, w x * w y * d x y = d u v / 2 := by
      simp only [w, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, zero_mul, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hd.self_eq_zero, hd.self_eq_zero, hd.symm v u]
      ring
    rw [hsum] at h
    linarith

/-! ### `L` -/

theorem le_L (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → Fin 3) :
    ω (crossWeight G π 0 1) (crossWeight G π 0 2) (crossWeight G π 1 2) ≤ L G :=
  Finset.le_sup' (fun π : V → Fin 3 =>
    ω (crossWeight G π 0 1) (crossWeight G π 0 2) (crossWeight G π 1 2)) (Finset.mem_univ π)

end CapsetPaper.PartII

end
