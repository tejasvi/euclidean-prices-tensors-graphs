module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# The tree criterion: a one-variable AM-GM bound

For `b ≤ 1` and `t > 0`,
`t/(1+t) - (1-b)·t ≤ (1 - √(1-b))²`,
with equality at `t = 1/√(1-b) - 1` (which is `> 0` when `0 < b < 1`).

Proof.  Put `s = √(1-b)`, so `s² = 1 - b`.  For `1 + t ≠ 0`,
`t/(1+t) - s²·t = (1-s)² - (s(1+t) - 1)²/(1+t)`  (`key_identity`),
and the subtracted term is `≥ 0` for `t > -1`; it vanishes exactly when `1 + t = 1/s`.

Corollary (`tree_criterion_of_le`): if `(1 - √(1-b))² ≤ 1 - a` then
`t/(1+t) ≤ (1-a) + (1-b)·t` for all `t > 0`; for `0 < b < 1` this is an equivalence
(`tree_criterion_iff`).
-/

@[expose] public section

namespace CapsetPaper.TreeCriterion

/-- The key identity behind the AM-GM step. -/
theorem key_identity (s t : ℝ) (ht : 1 + t ≠ 0) :
    t / (1 + t) - s ^ 2 * t = (1 - s) ^ 2 - (s * (1 + t) - 1) ^ 2 / (1 + t) := by
  field_simp
  ring

/-- **Tree criterion, inequality.**  For `b ≤ 1` (in particular for `0 < b < 1`) and `t > 0`:
`t/(1+t) - (1-b)·t ≤ (1 - √(1-b))²`. -/
theorem tree_criterion {b t : ℝ} (hb : b ≤ 1) (ht : 0 < t) :
    t / (1 + t) - (1 - b) * t ≤ (1 - √(1 - b)) ^ 2 := by
  have hs : √(1 - b) ^ 2 = 1 - b := Real.sq_sqrt (by linarith)
  have h1t : 0 < 1 + t := by linarith
  have key := key_identity (√(1 - b)) t h1t.ne'
  rw [hs] at key
  have hnn : 0 ≤ (√(1 - b) * (1 + t) - 1) ^ 2 / (1 + t) := by positivity
  linarith

/-- **Tree criterion, equality case.**  For `0 < b < 1` the point `t₀ = 1/√(1-b) - 1` is
positive and attains the bound: `t₀/(1+t₀) - (1-b)·t₀ = (1 - √(1-b))²`. -/
theorem tree_criterion_eq {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    0 < 1 / √(1 - b) - 1 ∧
      (1 / √(1 - b) - 1) / (1 + (1 / √(1 - b) - 1)) - (1 - b) * (1 / √(1 - b) - 1) =
        (1 - √(1 - b)) ^ 2 := by
  have hpos : 0 < 1 - b := by linarith
  have hs : √(1 - b) ^ 2 = 1 - b := Real.sq_sqrt hpos.le
  have hs0 : 0 < √(1 - b) := Real.sqrt_pos.mpr hpos
  set s := √(1 - b) with hsdef
  have hs1 : s < 1 := by nlinarith
  have hsne : s ≠ 0 := hs0.ne'
  constructor
  · rw [sub_pos, lt_div_iff₀ hs0]
    linarith
  · rw [← hs, show (1 : ℝ) + (1 / s - 1) = 1 / s by ring]
    field_simp

/-- The bound is the maximum over `t > 0` (for `0 < b < 1`). -/
theorem tree_criterion_isGreatest {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    IsGreatest ((fun t : ℝ => t / (1 + t) - (1 - b) * t) '' Set.Ioi 0)
      ((1 - √(1 - b)) ^ 2) := by
  obtain ⟨hpos, heq⟩ := tree_criterion_eq hb0 hb1
  refine ⟨⟨_, hpos, heq⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact tree_criterion hb1.le ht

/-- **Corollary.**  If `(1 - √(1-b))² ≤ 1 - a` (and `b ≤ 1`, e.g. `0 < b < 1`), then
`t/(1+t) ≤ (1-a) + (1-b)·t` for all `t > 0`. -/
theorem tree_criterion_of_le {a b : ℝ} (hb : b ≤ 1) (hab : (1 - √(1 - b)) ^ 2 ≤ 1 - a) :
    ∀ t : ℝ, 0 < t → t / (1 + t) ≤ (1 - a) + (1 - b) * t := by
  intro t ht
  have := tree_criterion hb ht
  linarith

/-- For `0 < b < 1` the criterion is sharp: the linear bound holds for all `t > 0` iff
`(1 - √(1-b))² ≤ 1 - a`. -/
theorem tree_criterion_iff {a b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    (∀ t : ℝ, 0 < t → t / (1 + t) ≤ (1 - a) + (1 - b) * t) ↔
      (1 - √(1 - b)) ^ 2 ≤ 1 - a := by
  refine ⟨fun h => ?_, tree_criterion_of_le hb1.le⟩
  obtain ⟨hpos, heq⟩ := tree_criterion_eq hb0 hb1
  have := h _ hpos
  linarith

end CapsetPaper.TreeCriterion

end

#print axioms CapsetPaper.TreeCriterion.tree_criterion
#print axioms CapsetPaper.TreeCriterion.tree_criterion_eq
#print axioms CapsetPaper.TreeCriterion.tree_criterion_isGreatest
#print axioms CapsetPaper.TreeCriterion.tree_criterion_of_le
#print axioms CapsetPaper.TreeCriterion.tree_criterion_iff
