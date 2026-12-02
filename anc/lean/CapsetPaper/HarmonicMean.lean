module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Range of the derivative of `D*`: the harmonic-sum quantity `H`

For `a₁, a₂, a₃ > 0` let `H = (a₁⁻¹ + a₂⁻¹ + a₃⁻¹)⁻¹`.  Then `0 < H ≤ a₁` (indeed `H < a₁`),
hence `0 ≤ 1 - (H/a₁)² ≤ 1` (indeed `0 < 1 - (H/a₁)² < 1`).  Only these algebraic facts are
formalized (no calculus).
-/

@[expose] public section

namespace CapsetPaper.HarmonicMean

/-- `H a₁ a₂ a₃ = (a₁⁻¹ + a₂⁻¹ + a₃⁻¹)⁻¹`. -/
noncomputable def H (a₁ a₂ a₃ : ℝ) : ℝ := (a₁⁻¹ + a₂⁻¹ + a₃⁻¹)⁻¹

theorem H_def (a₁ a₂ a₃ : ℝ) : H a₁ a₂ a₃ = (a₁⁻¹ + a₂⁻¹ + a₃⁻¹)⁻¹ := rfl

/-- `0 < H`. -/
theorem H_pos {a₁ a₂ a₃ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) : 0 < H a₁ a₂ a₃ := by
  unfold H
  positivity

/-- `H < a₁` (strict). -/
theorem H_lt {a₁ a₂ a₃ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) : H a₁ a₂ a₃ < a₁ := by
  unfold H
  have hlt : a₁⁻¹ < a₁⁻¹ + a₂⁻¹ + a₃⁻¹ := by
    have : 0 < a₂⁻¹ := inv_pos.mpr h₂
    have : 0 < a₃⁻¹ := inv_pos.mpr h₃
    linarith
  calc (a₁⁻¹ + a₂⁻¹ + a₃⁻¹)⁻¹ < (a₁⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr h₁) hlt
    _ = a₁ := inv_inv a₁

/-- **`0 < H ≤ a₁`**, as stated in the paper. -/
theorem H_pos_le {a₁ a₂ a₃ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    0 < H a₁ a₂ a₃ ∧ H a₁ a₂ a₃ ≤ a₁ :=
  ⟨H_pos h₁ h₂ h₃, (H_lt h₁ h₂ h₃).le⟩

/-- Strict version: `0 < 1 - (H/a₁)² < 1`. -/
theorem one_sub_sq_mem_Ioo {a₁ a₂ a₃ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    0 < 1 - (H a₁ a₂ a₃ / a₁) ^ 2 ∧ 1 - (H a₁ a₂ a₃ / a₁) ^ 2 < 1 := by
  have hpos : 0 < H a₁ a₂ a₃ / a₁ := div_pos (H_pos h₁ h₂ h₃) h₁
  have hlt : H a₁ a₂ a₃ / a₁ < 1 := (div_lt_one h₁).mpr (H_lt h₁ h₂ h₃)
  constructor
  · nlinarith
  · nlinarith

/-- **`0 ≤ 1 - (H/a₁)² ≤ 1`**, as stated in the paper (the derivative of `D*` lies in `[0, 1]`). -/
theorem one_sub_sq_mem_Icc {a₁ a₂ a₃ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    0 ≤ 1 - (H a₁ a₂ a₃ / a₁) ^ 2 ∧ 1 - (H a₁ a₂ a₃ / a₁) ^ 2 ≤ 1 :=
  have h := one_sub_sq_mem_Ioo h₁ h₂ h₃
  ⟨h.1.le, h.2.le⟩

end CapsetPaper.HarmonicMean

end

#print axioms CapsetPaper.HarmonicMean.H_pos_le
#print axioms CapsetPaper.HarmonicMean.H_lt
#print axioms CapsetPaper.HarmonicMean.one_sub_sq_mem_Ioo
#print axioms CapsetPaper.HarmonicMean.one_sub_sq_mem_Icc
