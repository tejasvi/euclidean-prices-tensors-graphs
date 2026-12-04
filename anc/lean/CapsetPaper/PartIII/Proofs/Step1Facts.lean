module

public import CapsetPaper.PartIII.Proofs.Step1

/-!
# Part III proofs: the in-text facts of Step 1 (`Fact_step1_q7`, `Fact_step1_q9`)

The representatives of the programs are admissible and pairwise inequivalent (finite checks), and
every admissible profile is a representative composed with a dihedral map (`step1_classify_*`).
-/

@[expose] public section

namespace CapsetPaper.Shannon

open Finset

lemma window_sum_eq_range {n : ℕ} (a : ZMod (2 * n + 1) → ℕ) (t : ZMod (2 * n + 1)) :
    ∑ j ∈ window (2 * n + 1) t, a j = ∑ x ∈ range n, a (t + (x : ZMod (2 * n + 1))) :=
  sum_window t a

theorem fact_step1_q7 : Fact_step1_q7 := by
  refine ⟨fun i => ⟨?_, fun t => ?_⟩, ?_, fun a ha => step1_classify_q7 a ha⟩
  · revert i; unfold profileOfList; decide
  · change ∑ j ∈ window (2 * 3 + 1) t, profileOfList (2 * 3 + 1) (reps7.get i) j ≤ 8
    rw [window_sum_eq_range]
    revert i t; unfold profileOfList; decide
  · intro i j f r h
    by_contra hij
    have key : ∀ (i j : Fin reps7.length) (f : Bool) (r : ZMod 7), i ≠ j →
        ∃ x : ZMod 7, profileOfList 7 (reps7.get i) x ≠ profileOfList 7 (reps7.get j) (dihedral f r x) := by
      unfold profileOfList dihedral; decide
    obtain ⟨x, hx⟩ := key i j f r hij
    exact hx (congrFun h x)

/-- The inequivalence check for `q = 9`, split by the first representative. -/
def ineq9 (i : Fin reps9.length) : Prop :=
  ∀ (j : Fin reps9.length) (f : Bool) (r : ZMod 9), i ≠ j →
    ∃ x : ZMod 9, profileOfList 9 (reps9.get i) x ≠ profileOfList 9 (reps9.get j) (dihedral f r x)

instance (i : Fin reps9.length) : Decidable (ineq9 i) := by
  unfold ineq9 profileOfList dihedral; infer_instance

lemma ineq9_all : ∀ i : Fin reps9.length, ineq9 i := by
  decide +kernel

theorem fact_step1_q9 : Fact_step1_q9 := by
  refine ⟨fun i => ⟨?_, fun t => ?_⟩, ?_, fun a ha => step1_classify_q9 a ha⟩
  · revert i; unfold profileOfList; decide
  · change ∑ j ∈ window (2 * 4 + 1) t, profileOfList (2 * 4 + 1) (reps9.get i) j ≤ 8
    rw [window_sum_eq_range]
    revert i t; unfold profileOfList; decide
  · intro i j f r h
    by_contra hij
    obtain ⟨x, hx⟩ := ineq9_all i j f r hij
    exact hx (congrFun h x)

end CapsetPaper.Shannon
