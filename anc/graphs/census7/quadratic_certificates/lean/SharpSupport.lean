import CertSupport
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
namespace G
set_option maxHeartbeats 0
set_option maxRecDepth 50000

noncomputable def indicator (k v : Fin 3) : ℝ := if v = k then 1 else 0
noncomputable def cut (k a b : Fin 3) : ℝ :=
  indicator k a + indicator k b - 2 * indicator k a * indicator k b
noncomputable def tripod (r : Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  if a = b then 0 else r a + r b

theorem ind_idem (k v : Fin 3) : (indicator k v)^2 = indicator k v := by
  by_cases h : v = k <;> simp [indicator,h]

theorem ind_total (v : Fin 3) :
    indicator 0 v + indicator 1 v + indicator 2 v = 1 := by
  fin_cases v <;> norm_num [indicator]

theorem tripod_decompose (r : Fin 3 → ℝ) (a b : Fin 3) :
    tripod r a b = r 0 * cut 0 a b + r 1 * cut 1 a b + r 2 * cut 2 a b := by
  fin_cases a <;> fin_cases b <;> norm_num [tripod,cut,indicator] <;> ring

theorem tripod_mass (r : Fin 3 → ℝ)
    (hsharp : ∀ A B C T : ℝ, A+B+C=T →
      4*(r 0*A*(T-A)+r 1*B*(T-B)+r 2*C*(T-C)) ≤ T^2)
    (v0 v1 v2 v3 v4 v5 v6 : Fin 3) (a b c d e f g : ℝ) :
    4 * a * b * tripod r v0 v1 +
      4 * a * c * tripod r v0 v2 +
      4 * a * d * tripod r v0 v3 +
      4 * a * e * tripod r v0 v4 +
      4 * a * f * tripod r v0 v5 +
      4 * a * g * tripod r v0 v6 +
      4 * b * c * tripod r v1 v2 +
      4 * b * d * tripod r v1 v3 +
      4 * b * e * tripod r v1 v4 +
      4 * b * f * tripod r v1 v5 +
      4 * b * g * tripod r v1 v6 +
      4 * c * d * tripod r v2 v3 +
      4 * c * e * tripod r v2 v4 +
      4 * c * f * tripod r v2 v5 +
      4 * c * g * tripod r v2 v6 +
      4 * d * e * tripod r v3 v4 +
      4 * d * f * tripod r v3 v5 +
      4 * d * g * tripod r v3 v6 +
      4 * e * f * tripod r v4 v5 +
      4 * e * g * tripod r v4 v6 +
      4 * f * g * tripod r v5 v6 ≤ (a + b + c + d + e + f + g)^2 := by
  let T := a + b + c + d + e + f + g
  let w (k : Fin 3) := a * indicator k v0 + b * indicator k v1 + c * indicator k v2 + d * indicator k v3 + e * indicator k v4 + f * indicator k v5 + g * indicator k v6
  have hc (k : Fin 3) :
      a * b * cut k v0 v1 +
      a * c * cut k v0 v2 +
      a * d * cut k v0 v3 +
      a * e * cut k v0 v4 +
      a * f * cut k v0 v5 +
      a * g * cut k v0 v6 +
      b * c * cut k v1 v2 +
      b * d * cut k v1 v3 +
      b * e * cut k v1 v4 +
      b * f * cut k v1 v5 +
      b * g * cut k v1 v6 +
      c * d * cut k v2 v3 +
      c * e * cut k v2 v4 +
      c * f * cut k v2 v5 +
      c * g * cut k v2 v6 +
      d * e * cut k v3 v4 +
      d * f * cut k v3 v5 +
      d * g * cut k v3 v6 +
      e * f * cut k v4 v5 +
      e * g * cut k v4 v6 +
      f * g * cut k v5 v6 = w k * (T-w k) := by
    calc
      _ = w k * (T-w k) - (a^2 * (indicator k v0 - (indicator k v0)^2) + b^2 * (indicator k v1 - (indicator k v1)^2) + c^2 * (indicator k v2 - (indicator k v2)^2) + d^2 * (indicator k v3 - (indicator k v3)^2) + e^2 * (indicator k v4 - (indicator k v4)^2) + f^2 * (indicator k v5 - (indicator k v5)^2) + g^2 * (indicator k v6 - (indicator k v6)^2)) := by
        dsimp [w,T]
        unfold cut
        ring
      _ = _ := by simp only [ind_idem, sub_self, mul_zero, add_zero, sub_zero]
  have hs : w 0 + w 1 + w 2 = T := by
    dsimp [w,T]
    linear_combination a * ind_total v0 + b * ind_total v1 + c * ind_total v2 + d * ind_total v3 + e * ind_total v4 + f * ind_total v5 + g * ind_total v6
  calc
    _ = 4 * (r 0 * (a * b * cut 0 v0 v1 +
      a * c * cut 0 v0 v2 +
      a * d * cut 0 v0 v3 +
      a * e * cut 0 v0 v4 +
      a * f * cut 0 v0 v5 +
      a * g * cut 0 v0 v6 +
      b * c * cut 0 v1 v2 +
      b * d * cut 0 v1 v3 +
      b * e * cut 0 v1 v4 +
      b * f * cut 0 v1 v5 +
      b * g * cut 0 v1 v6 +
      c * d * cut 0 v2 v3 +
      c * e * cut 0 v2 v4 +
      c * f * cut 0 v2 v5 +
      c * g * cut 0 v2 v6 +
      d * e * cut 0 v3 v4 +
      d * f * cut 0 v3 v5 +
      d * g * cut 0 v3 v6 +
      e * f * cut 0 v4 v5 +
      e * g * cut 0 v4 v6 +
      f * g * cut 0 v5 v6) +
          r 1 * (a * b * cut 1 v0 v1 +
      a * c * cut 1 v0 v2 +
      a * d * cut 1 v0 v3 +
      a * e * cut 1 v0 v4 +
      a * f * cut 1 v0 v5 +
      a * g * cut 1 v0 v6 +
      b * c * cut 1 v1 v2 +
      b * d * cut 1 v1 v3 +
      b * e * cut 1 v1 v4 +
      b * f * cut 1 v1 v5 +
      b * g * cut 1 v1 v6 +
      c * d * cut 1 v2 v3 +
      c * e * cut 1 v2 v4 +
      c * f * cut 1 v2 v5 +
      c * g * cut 1 v2 v6 +
      d * e * cut 1 v3 v4 +
      d * f * cut 1 v3 v5 +
      d * g * cut 1 v3 v6 +
      e * f * cut 1 v4 v5 +
      e * g * cut 1 v4 v6 +
      f * g * cut 1 v5 v6) +
          r 2 * (a * b * cut 2 v0 v1 +
      a * c * cut 2 v0 v2 +
      a * d * cut 2 v0 v3 +
      a * e * cut 2 v0 v4 +
      a * f * cut 2 v0 v5 +
      a * g * cut 2 v0 v6 +
      b * c * cut 2 v1 v2 +
      b * d * cut 2 v1 v3 +
      b * e * cut 2 v1 v4 +
      b * f * cut 2 v1 v5 +
      b * g * cut 2 v1 v6 +
      c * d * cut 2 v2 v3 +
      c * e * cut 2 v2 v4 +
      c * f * cut 2 v2 v5 +
      c * g * cut 2 v2 v6 +
      d * e * cut 2 v3 v4 +
      d * f * cut 2 v3 v5 +
      d * g * cut 2 v3 v6 +
      e * f * cut 2 v4 v5 +
      e * g * cut 2 v4 v6 +
      f * g * cut 2 v5 v6)) := by
      simp only [tripod_decompose]
      ring
    _ = 4*(r 0*w 0*(T-w 0)+r 1*w 1*(T-w 1)+r 2*w 2*(T-w 2)) := by
      rw [hc 0,hc 1,hc 2]
      ring
    _ ≤ _ := hsharp (w 0) (w 1) (w 2) T hs

theorem tripod_bounds (r : Fin 3 → ℝ) (hr : ∀ k, 0 ≤ r k)
    (hd : ∀ a b, tripod r a b ≤ 1)
    (hsharp : ∀ A B C T : ℝ, A+B+C=T →
      4*(r 0*A*(T-A)+r 1*B*(T-B)+r 2*C*(T-C)) ≤ T^2) :
    Bounds (tripod r) 1 := by
  constructor
  · intro a b
    by_cases h : a = b
    · subst b; rfl
    · simp [tripod,h,Ne.symm h,add_comm]
  · intro a b
    unfold tripod
    split
    · exact le_rfl
    · exact add_nonneg (hr a) (hr b)
  · exact hd
  · intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      norm_num [tripod] <;> linarith [hr 0,hr 1,hr 2]
  · intro a b c d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [tripod] <;> nlinarith only [hr 0,hr 1,hr 2,
        sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2),
        mul_nonneg (hr 0) (hr 1), mul_nonneg (hr 0) (hr 2), mul_nonneg (hr 1) (hr 2)]
  · intro v0 v1 v2 v3 v4 v5 v6 a b c d e f g
    simpa using tripod_mass r hsharp v0 v1 v2 v3 v4 v5 v6 (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ) (e : ℝ) (f : ℝ) (g : ℝ)
end G
