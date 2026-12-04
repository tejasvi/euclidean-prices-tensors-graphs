module

public import CapsetPaper.PartI.Statements

/-!
# Lemma 6.1 (Coverage) and the bridge to Stage 1

* `lemma_6_1_bridge : Lemma6_1_bridge` — Stage 1's list `Staircase.P` is the list of the points of
  Table 2 (`certTable`) with `a² + b² < 9/10`, in order.  The filter is evaluated by
  `decide +kernel` (exact rational arithmetic); the 21 decimals are compared by `norm_num`.
* `lemma_6_1 : Lemma6_1` — from `Staircase.staircase_covers_quarter_disk` and the bridge.
-/

@[expose] public section

namespace CapsetPaper.PartI.Euclid

open CapsetPaper.CompHyp.ConeCert

/-- The filter of Table 2 by `a² + b² < 9/10` keeps exactly the first 21 points. -/
theorem certTable_filter :
    certTable.filter (fun p => decide (p.1 ^ 2 + p.2.1 ^ 2 < 9 / 10)) = certTable.take 21 := by
  decide +kernel

/-- **Bridge** for Lemma 6.1. -/
theorem lemma_6_1_bridge : Lemma6_1_bridge := by
  unfold Lemma6_1_bridge table1Below09
  rw [certTable_filter]
  simp only [certTable, Staircase.P, List.take, List.map]
  norm_num

/-- **Lemma 6.1 (Coverage).** -/
theorem lemma_6_1 : Lemma6_1 := by
  intro a b ha hb h
  obtain ⟨pq, hpq, hcov⟩ := Staircase.staircase_covers_quarter_disk a b ha hb h
  rw [lemma_6_1_bridge, table1Below09, List.mem_map] at hpq
  obtain ⟨p, hp, rfl⟩ := hpq
  rw [List.mem_filter] at hp
  refine ⟨p, hp.1, ?_, hcov⟩
  have h9 : p.1 ^ 2 + p.2.1 ^ 2 < 9 / 10 := of_decide_eq_true hp.2
  exact_mod_cast h9

end CapsetPaper.PartI.Euclid

end
