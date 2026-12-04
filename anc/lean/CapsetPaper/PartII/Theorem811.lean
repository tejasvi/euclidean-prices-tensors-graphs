module

public import CapsetPaper.PartII.Box.Data.C7bar.Graph
public import CapsetPaper.PartII.Box.Data.C9bar.Graph
public import CapsetPaper.PartII.Box.Data.C11bar.Graph
public import CapsetPaper.PartII.Box.Data.C13bar.Graph
public import CapsetPaper.PartII.Box.Data.C15bar.Graph
public import CapsetPaper.PartII.Lemma89

/-!
# Theorem 8.12 (i)

Every Ptolemaic pseudometric `d` on `ℤ/(2m+1)`, `m ∈ {3,4,5,6,7}`, satisfies
`∑_{E(C̄_{2m+1})} d ≤ L_m C(d)`: the box certificates of `graphs/cbar/` (kernel-checked in
`PartII.Box.Data.C7bar`, `C9bar`, `C11bar`, `C13bar`, `C15bar`) via the soundness theorem
of `PartII.Box`.
-/

@[expose] public section

namespace CapsetPaper.PartII

/-- **Theorem 8.12 (i)**. -/
theorem theorem_8_11_i : Theorem_8_11_i := by
  intro m hm d hd hpt
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · have h := Box.Data.C7bar.ptolemaic_bound d hd hpt
    have hL : ((Box.Data.C7bar.Lc : ℚ) : ℝ) = Lm 3 := by
      norm_num [Box.Data.C7bar.Lc, Lm]
    rw [hL] at h
    exact h
  · have h := Box.Data.C9bar.ptolemaic_bound d hd hpt
    have hL : ((Box.Data.C9bar.Lc : ℚ) : ℝ) = Lm 4 := by
      norm_num [Box.Data.C9bar.Lc, Lm]
    rw [hL] at h
    exact h
  · have h := Box.Data.C11bar.ptolemaic_bound d hd hpt
    have hL : ((Box.Data.C11bar.Lc : ℚ) : ℝ) = Lm 5 := by
      norm_num [Box.Data.C11bar.Lc, Lm]
    rw [hL] at h
    exact h
  · have h := Box.Data.C13bar.ptolemaic_bound d hd hpt
    have hL : ((Box.Data.C13bar.Lc : ℚ) : ℝ) = Lm 6 := by
      norm_num [Box.Data.C13bar.Lc, Lm]
    rw [hL] at h
    exact h
  · have h := Box.Data.C15bar.ptolemaic_bound d hd hpt
    have hL : ((Box.Data.C15bar.Lc : ℚ) : ℝ) = Lm 7 := by
      norm_num [Box.Data.C15bar.Lc, Lm]
    rw [hL] at h
    exact h

end CapsetPaper.PartII

end
