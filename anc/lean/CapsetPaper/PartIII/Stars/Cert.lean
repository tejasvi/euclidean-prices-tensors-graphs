module

public import CapsetPaper.PartIII.Stars.Defs

/-!
# Theorem 9.13: the certificate

The 42 patterns of Table 7 are pairwise compatible, with `(c_0, …, c_5) = (37, 0, 3, 2, 0, 0)`.
The pairwise check runs on the rows of `starTable` (`pairsOK`, `compatB`) and is evaluated by the
kernel (`decide`; no native code). `compatB_sound` turns a positive test into `Compatible`.
-/

@[expose] public section

namespace CapsetPaper.Shannon

open Finset

/-- Two letters of the paper's labelling of `C̄_9` are separated: `a - b ≡ ±4 (mod 9)`. -/
def sepB (a b : ℕ) : Bool := (a + 9 - b) % 9 == 4 || (a + 9 - b) % 9 == 5

/-- The Boolean compatibility test of two rows (letters `0, …, 8`, `9` for a star). -/
def compatB (l m : List ℕ) : Bool :=
  (List.finRange 6).any fun i =>
    decide (l.getD i 9 < 9) && decide (m.getD i 9 < 9) && sepB (l.getD i 9) (m.getD i 9)

/-- Every ordered pair of distinct rows passes `compatB`. -/
def pairsOK (T : List (List ℕ)) : Bool := T.all fun l => T.all fun m => l == m || compatB l m

/-- The pairwise check of Table 7, evaluated by the kernel. -/
theorem pairsOK_starTable : pairsOK starTable = true := by decide

theorem sepB_sound : ∀ a < 9, ∀ b < 9, sepB a b = true →
    ((a : ZMod 9) - (b : ZMod 9) = 4 ∨ (a : ZMod 9) - (b : ZMod 9) = -4) := by
  decide

theorem half_nine : ((half 9 : ℕ) : ZMod 9) = 4 := by decide

theorem compatB_sound (l m : List ℕ) (h : compatB l m = true) :
    Compatible (toPattern l) (toPattern m) := by
  unfold compatB at h
  obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨⟨hl, hm⟩, hs⟩ := hi
  refine ⟨i, ((l.getD i 9 : ℕ) : ZMod 9), ((m.getD i 9 : ℕ) : ZMod 9), ?_, ?_, ?_⟩
  · simp only [toPattern, ite_eq_left hl]
  · simp only [toPattern, ite_eq_left hm]
  · rw [half_nine]
    exact sepB_sound _ hl _ hm hs

theorem mem_starFamily {P : Pattern 9 6} (h : P ∈ starFamily) :
    ∃ l ∈ starTable, toPattern l = P := by
  unfold starFamily at h
  rw [List.mem_toFinset, List.mem_map] at h
  exact h

/-- The 42 patterns of Table 7 are pairwise compatible. -/
theorem starFamily_compatible :
    ∀ P ∈ starFamily, ∀ Q ∈ starFamily, P ≠ Q → Compatible P Q := by
  intro P hP Q hQ hPQ
  obtain ⟨l, hl, rfl⟩ := mem_starFamily hP
  obtain ⟨m, hm, rfl⟩ := mem_starFamily hQ
  have hlm : l ≠ m := fun e => hPQ (e ▸ rfl)
  have hall := pairsOK_starTable
  unfold pairsOK at hall
  have h1 := (List.all_eq_true.mp hall) l hl
  have h2 := (List.all_eq_true.mp h1) m hm
  have hne : (l == m) = false := by simpa using hlm
  rw [hne, Bool.false_or] at h2
  exact compatB_sound l m h2

theorem starFamily_card : starFamily.card = 42 := by decide

theorem starFamily_counts :
    starCount starFamily 0 = 37 ∧ starCount starFamily 1 = 0 ∧ starCount starFamily 2 = 3 ∧
      starCount starFamily 3 = 2 ∧ starCount starFamily 4 = 0 ∧ starCount starFamily 5 = 0 := by
  decide

end CapsetPaper.Shannon
