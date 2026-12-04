module

public import CapsetPaper.Tensor.Strassen.Abstract.Basic

/-!
# Total Strassen preorders give monotone semiring homomorphisms to `ℝ≥0`

For a Strassen preorder `P` put `φ_P(x) = inf {m / n | n x ≤ m}` (`m, n ∈ ℕ`, `n ≥ 1`).  If `P` is
total, every rational `m / n` lies in the upper cut `{n x ≤ m}` or in the lower cut `{m ≤ n x}`,
and `φ_P` is a monotone semiring homomorphism `S → ℝ≥0` (`totalHom`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace CapsetPaper.Strassen

open NNReal

universe v

variable {S : Type v} [CommSemiring S]

/-- The upper cut of `x`: the numbers `m / n` (`m, n ∈ ℕ`, `n ≥ 1`) with `n x ≤ m`. -/
def upperCut (P : S → S → Prop) (x : S) : Set ℝ :=
  {q | ∃ m n : ℕ, 0 < n ∧ q = (m : ℝ) / n ∧ P ((n : S) * x) m}

/-- `φ_P(x) = inf {m / n | n x ≤ m}`. -/
noncomputable def phi (P : S → S → Prop) (x : S) : ℝ := sInf (upperCut P x)

theorem upperCut_bddBelow (P : S → S → Prop) (x : S) : BddBelow (upperCut P x) :=
  ⟨0, by rintro _ ⟨m, n, -, rfl, -⟩; positivity⟩

namespace IsStrassen

variable {P : S → S → Prop} (hP : IsStrassen P)
include hP

theorem upperCut_nonempty (x : S) : (upperCut P x).Nonempty := by
  obtain ⟨N, hN⟩ := hP.le_nat x
  exact ⟨(N : ℝ) / ((1 : ℕ) : ℝ), N, 1, Nat.one_pos, rfl, by simpa using hN⟩

theorem phi_nonneg (x : S) : 0 ≤ phi P x :=
  le_csInf (hP.upperCut_nonempty x) (by rintro _ ⟨m, n, -, rfl, -⟩; positivity)

/-- Lower and upper cuts are ordered. -/
theorem cut_le {x : S} {m n m' n' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    (h₁ : P ((n : S) * x) m) (h₂ : P (m' : S) ((n' : S) * x)) :
    (m' : ℝ) / n' ≤ (m : ℝ) / n := by
  have a1 := hP.toIsCompat.mul_left (n : S) h₂
  have a2 := hP.toIsCompat.mul_left (n' : S) h₁
  have a3 : P ((n * m' : ℕ) : S) ((n' * m : ℕ) : S) := by
    push_cast
    exact hP.toIsCompat.trans' a1 a2 (by ring)
  have a4 : ((n * m' : ℕ) : ℝ) ≤ ((n' * m : ℕ) : ℝ) := by exact_mod_cast hP.nat_le a3
  push_cast at a4
  rw [div_le_div_iff₀ (by exact_mod_cast hn') (by exact_mod_cast hn)]
  linarith

omit hP in
theorem phi_le {x : S} {m n : ℕ} (hn : 0 < n) (h : P ((n : S) * x) m) :
    phi P x ≤ (m : ℝ) / n :=
  csInf_le (upperCut_bddBelow P x) ⟨m, n, hn, rfl, h⟩

theorem le_phi {x : S} {m n : ℕ} (hn : 0 < n) (h : P (m : S) ((n : S) * x)) :
    (m : ℝ) / n ≤ phi P x :=
  le_csInf (hP.upperCut_nonempty x) (by
    rintro _ ⟨m', n', hn', rfl, h'⟩
    exact hP.cut_le hn' hn h' h)

theorem phi_mono {x y : S} (h : P x y) : phi P x ≤ phi P y :=
  le_csInf (hP.upperCut_nonempty y) (by
    rintro _ ⟨m, n, hn, rfl, h'⟩
    exact phi_le hn (hP.trans _ _ _ (hP.toIsCompat.mul_left _ h) h'))

theorem phi_natCast (k : ℕ) : phi P (k : S) = k := by
  apply le_antisymm
  · have := phi_le (x := (k : S)) (m := k) (n := 1) Nat.one_pos (by simpa using hP.refl (k : S))
    simpa using this
  · have := hP.le_phi (x := (k : S)) (m := k) (n := 1) Nat.one_pos (by simpa using hP.refl (k : S))
    simpa using this

section Total

variable (htot : ∀ x y, P x y ∨ P y x)
include htot

theorem total_lower {x : S} {m n : ℕ} (hn : 0 < n) (h : (m : ℝ) / n < phi P x) :
    P (m : S) ((n : S) * x) :=
  (htot ((n : S) * x) m).resolve_left fun h' => absurd (phi_le hn h') (not_le.2 h)

theorem total_upper {x : S} {m n : ℕ} (hn : 0 < n) (h : phi P x < (m : ℝ) / n) :
    P ((n : S) * x) m :=
  (htot ((n : S) * x) m).resolve_right fun h' => absurd (hP.le_phi hn h') (not_le.2 h)

theorem total_le_nat {x : S} {N : ℕ} (h : phi P x < N) : P x N := by
  have := hP.total_upper htot (x := x) (m := N) (n := 1) Nat.one_pos (by simpa using h)
  simpa using this

theorem phi_add (x y : S) : phi P (x + y) = phi P x + phi P y := by
  have hc := hP.toIsCompat
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    set ε := phi P (x + y) - phi P x - phi P y with hε
    obtain ⟨m₁, n₁, hn₁, h₁, h₁'⟩ := exists_nat_div_btwn (hP.phi_nonneg x)
      (show phi P x < phi P x + ε / 2 by linarith)
    obtain ⟨m₂, n₂, hn₂, h₂, h₂'⟩ := exists_nat_div_btwn (hP.phi_nonneg y)
      (show phi P y < phi P y + ε / 2 by linarith)
    have a3 : P (((n₁ * n₂ : ℕ) : S) * (x + y)) ((n₂ * m₁ + n₁ * m₂ : ℕ) : S) := by
      have := hc.add_both (hc.mul_left (n₂ : S) (hP.total_upper htot hn₁ h₁))
        (hc.mul_left (n₁ : S) (hP.total_upper htot hn₂ h₂))
      push_cast
      exact hc.congr this (by ring) (by ring)
    have a4 := phi_le (Nat.mul_pos hn₁ hn₂) a3
    have e : ((n₂ * m₁ + n₁ * m₂ : ℕ) : ℝ) / ((n₁ * n₂ : ℕ) : ℝ) =
        (m₁ : ℝ) / n₁ + (m₂ : ℝ) / n₂ := by
      have : (n₁ : ℝ) ≠ 0 := by exact_mod_cast hn₁.ne'
      have : (n₂ : ℝ) ≠ 0 := by exact_mod_cast hn₂.ne'
      push_cast
      field_simp
    rw [e] at a4
    linarith
  · by_contra hlt
    push Not at hlt
    have hx' : phi P x ≤ phi P (x + y) :=
      hP.phi_mono (hc.le_add_of_nonneg hP.nonneg x y)
    have hy' : phi P y ≤ phi P (x + y) :=
      hP.phi_mono (hc.congr (hc.le_add_of_nonneg hP.nonneg y x) rfl (add_comm y x))
    have hx0 : 0 < phi P x := by
      rcases (hP.phi_nonneg x).eq_or_lt with h | h
      · rw [← h] at hlt; linarith
      · exact h
    have hy0 : 0 < phi P y := by
      rcases (hP.phi_nonneg y).eq_or_lt with h | h
      · rw [← h] at hlt; linarith
      · exact h
    set ε := phi P x + phi P y - phi P (x + y) with hε
    obtain ⟨m₁, n₁, hn₁, h₁, h₁'⟩ := exists_nat_div_btwn (le_max_left 0 (phi P x - ε / 2))
      (max_lt hx0 (by linarith))
    obtain ⟨m₂, n₂, hn₂, h₂, h₂'⟩ := exists_nat_div_btwn (le_max_left 0 (phi P y - ε / 2))
      (max_lt hy0 (by linarith))
    have h₁'' := lt_of_le_of_lt (le_max_right _ _) h₁
    have h₂'' := lt_of_le_of_lt (le_max_right _ _) h₂
    have a3 : P ((n₂ * m₁ + n₁ * m₂ : ℕ) : S) (((n₁ * n₂ : ℕ) : S) * (x + y)) := by
      have := hc.add_both (hc.mul_left (n₂ : S) (hP.total_lower htot hn₁ h₁'))
        (hc.mul_left (n₁ : S) (hP.total_lower htot hn₂ h₂'))
      push_cast
      exact hc.congr this (by ring) (by ring)
    have a4 := hP.le_phi (Nat.mul_pos hn₁ hn₂) a3
    have e : ((n₂ * m₁ + n₁ * m₂ : ℕ) : ℝ) / ((n₁ * n₂ : ℕ) : ℝ) =
        (m₁ : ℝ) / n₁ + (m₂ : ℝ) / n₂ := by
      have : (n₁ : ℝ) ≠ 0 := by exact_mod_cast hn₁.ne'
      have : (n₂ : ℝ) ≠ 0 := by exact_mod_cast hn₂.ne'
      push_cast
      field_simp
    rw [e] at a4
    linarith

theorem phi_mul (x y : S) : phi P (x * y) = phi P x * phi P y := by
  have hc := hP.toIsCompat
  have hx := hP.phi_nonneg x
  have hy := hP.phi_nonneg y
  have hxy := hP.phi_nonneg (x * y)
  have e : ∀ m₁ n₁ m₂ n₂ : ℕ, 0 < n₁ → 0 < n₂ →
      ((m₁ * m₂ : ℕ) : ℝ) / ((n₁ * n₂ : ℕ) : ℝ) = (m₁ : ℝ) / n₁ * ((m₂ : ℝ) / n₂) := by
    intro m₁ n₁ m₂ n₂ hn₁ hn₂
    have : (n₁ : ℝ) ≠ 0 := by exact_mod_cast hn₁.ne'
    have : (n₂ : ℝ) ≠ 0 := by exact_mod_cast hn₂.ne'
    push_cast
    field_simp
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    obtain ⟨m₁, n₁, hn₁, h₁, h₁'⟩ : ∃ m₁ n₁ : ℕ, 0 < n₁ ∧ phi P x < (m₁ : ℝ) / n₁ ∧
        (m₁ : ℝ) / n₁ * phi P y < phi P (x * y) := by
      rcases hy.eq_or_lt with h0 | hpos
      · obtain ⟨m₁, n₁, hn₁, h₁, -⟩ := exists_nat_div_btwn hx (lt_add_one (phi P x))
        refine ⟨m₁, n₁, hn₁, h₁, ?_⟩
        rw [← h0] at hlt ⊢
        simpa using hlt
      · obtain ⟨m₁, n₁, hn₁, h₁, h₁'⟩ := exists_nat_div_btwn hx
          (show phi P x < phi P (x * y) / phi P y by rw [lt_div_iff₀ hpos]; exact hlt)
        exact ⟨m₁, n₁, hn₁, h₁, by rwa [lt_div_iff₀ hpos] at h₁'⟩
    have hu : 0 < (m₁ : ℝ) / n₁ := lt_of_le_of_lt hx h₁
    obtain ⟨m₂, n₂, hn₂, h₂, h₂'⟩ := exists_nat_div_btwn hy
      (show phi P y < phi P (x * y) / ((m₁ : ℝ) / n₁) by
        rw [lt_div_iff₀ hu]; linarith)
    rw [lt_div_iff₀ hu] at h₂'
    have a3 : P (((n₁ * n₂ : ℕ) : S) * (x * y)) ((m₁ * m₂ : ℕ) : S) := by
      have := hc.mul_both (hP.total_upper htot hn₁ h₁) (hP.total_upper htot hn₂ h₂)
      push_cast
      exact hc.congr this (by ring) (by ring)
    have a4 := phi_le (Nat.mul_pos hn₁ hn₂) a3
    rw [e m₁ n₁ m₂ n₂ hn₁ hn₂] at a4
    linarith
  · by_contra hlt
    push Not at hlt
    have hxpos : 0 < phi P x := by
      rcases hx.eq_or_lt with h0 | h
      · rw [← h0, zero_mul] at hlt; linarith
      · exact h
    have hypos : 0 < phi P y := by
      rcases hy.eq_or_lt with h0 | h
      · rw [← h0, mul_zero] at hlt; linarith
      · exact h
    obtain ⟨m₁, n₁, hn₁, h₁, h₁'⟩ := exists_nat_div_btwn (div_nonneg hxy hy)
      (show phi P (x * y) / phi P y < phi P x by rw [div_lt_iff₀ hypos]; exact hlt)
    rw [div_lt_iff₀ hypos] at h₁
    have hl : 0 < (m₁ : ℝ) / n₁ := by
      by_contra hle
      push Not at hle
      nlinarith
    obtain ⟨m₂, n₂, hn₂, h₂, h₂'⟩ := exists_nat_div_btwn (div_nonneg hxy hl.le)
      (show phi P (x * y) / ((m₁ : ℝ) / n₁) < phi P y by
        rw [div_lt_iff₀ hl]; linarith)
    rw [div_lt_iff₀ hl] at h₂
    have a3 : P ((m₁ * m₂ : ℕ) : S) (((n₁ * n₂ : ℕ) : S) * (x * y)) := by
      have := hc.mul_both (hP.total_lower htot hn₁ h₁') (hP.total_lower htot hn₂ h₂')
      push_cast
      exact hc.congr this (by ring) (by ring)
    have a4 := hP.le_phi (Nat.mul_pos hn₁ hn₂) a3
    rw [e m₁ n₁ m₂ n₂ hn₁ hn₂] at a4
    linarith

/-- The monotone semiring homomorphism `φ_P : S → ℝ≥0` of a total Strassen preorder. -/
noncomputable def totalHom : S →+* ℝ≥0 where
  toFun x := ⟨phi P x, hP.phi_nonneg x⟩
  map_one' := by
    apply NNReal.eq
    show phi P 1 = 1
    have := hP.phi_natCast 1
    rwa [Nat.cast_one, Nat.cast_one] at this
  map_mul' x y := NNReal.eq (hP.phi_mul htot x y)
  map_zero' := by
    apply NNReal.eq
    show phi P 0 = 0
    have := hP.phi_natCast 0
    rwa [Nat.cast_zero, Nat.cast_zero] at this
  map_add' x y := NNReal.eq (hP.phi_add htot x y)

theorem totalHom_coe (x : S) : (hP.totalHom htot x : ℝ) = phi P x := rfl

theorem totalHom_mono {x y : S} (h : P x y) : hP.totalHom htot x ≤ hP.totalHom htot y := by
  rw [← NNReal.coe_le_coe, totalHom_coe, totalHom_coe]
  exact hP.phi_mono h

end Total

end IsStrassen

end CapsetPaper.Strassen

end
