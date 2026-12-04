module

public import CapsetPaper.PartII.Box.Data.K1K3K2.Base

/-! `K1K3K2_F015_e01_edge_sym_merged.jsonl`: shared data -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CapsetPaper.PartII.Box.Data.K1K3K2.F0

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census
open CapsetPaper.PartII.Box.Data.K1K3K2

def ctx : Ctx where
  n := 6
  adj := adj
  ke := 0
  L := Lc

def chains : List (ℕ × ℕ × ℕ) := [(0, 2, 3), (0, 3, 4)]

theorem hN : ctx.N = (pairsList ctx.n).length := by decide

theorem hN4 : ctx.N < 4096 := by decide

def perms : List (List ℕ) := [[0, 1, 2, 3, 4, 5], [0, 1, 2, 4, 3, 5], [0, 1, 3, 2, 4, 5], [0, 1, 3, 4, 2, 5], [0, 1, 4, 2, 3, 5], [0, 1, 4, 3, 2, 5]]

theorem perms_ok : perms.all (fun τ => autOK 6 adj τ &&
    ((decide (τ.getD 0 0 = 0) && decide (τ.getD 1 0 = 1)) ||
      (decide (τ.getD 0 0 = 1) && decide (τ.getD 1 0 = 0)))) = true := by decide +kernel

theorem chains_ok : chains.all (fun t => decide (t.1 < 6) && decide (t.2.1 < 6) &&
    decide (t.2.2 < 6)) = true := by decide

theorem sort_ok (d : Fin 6 → Fin 6 → ℝ) : ∃ τ ∈ perms, ∀ t ∈ chains,
    dpair 6 d (τ.getD t.1 0, τ.getD t.2.1 0) ≤ dpair 6 d (τ.getD t.1 0, τ.getD t.2.2 0) := by
  rcases le_total (dpair 6 d (0, 2)) (dpair 6 d (0, 3)) with h0 | h0 <;>
  rcases le_total (dpair 6 d (0, 2)) (dpair 6 d (0, 4)) with h1 | h1 <;>
  rcases le_total (dpair 6 d (0, 3)) (dpair 6 d (0, 4)) with h2 | h2
  · refine ⟨[0, 1, 2, 3, 4, 5], by decide, ?_⟩
    intro t ht
    simp only [chains, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · show dpair 6 d (0, 2) ≤ dpair 6 d (0, 3); linarith
    · show dpair 6 d (0, 3) ≤ dpair 6 d (0, 4); linarith
  · refine ⟨[0, 1, 2, 4, 3, 5], by decide, ?_⟩
    intro t ht
    simp only [chains, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · show dpair 6 d (0, 2) ≤ dpair 6 d (0, 4); linarith
    · show dpair 6 d (0, 4) ≤ dpair 6 d (0, 3); linarith
  · refine ⟨[0, 1, 2, 3, 4, 5], by decide, ?_⟩
    intro t ht
    simp only [chains, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · show dpair 6 d (0, 2) ≤ dpair 6 d (0, 3); linarith
    · show dpair 6 d (0, 3) ≤ dpair 6 d (0, 4); linarith
  · refine ⟨[0, 1, 4, 2, 3, 5], by decide, ?_⟩
    intro t ht
    simp only [chains, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · show dpair 6 d (0, 4) ≤ dpair 6 d (0, 2); linarith
    · show dpair 6 d (0, 2) ≤ dpair 6 d (0, 3); linarith
  · refine ⟨[0, 1, 3, 2, 4, 5], by decide, ?_⟩
    intro t ht
    simp only [chains, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · show dpair 6 d (0, 3) ≤ dpair 6 d (0, 2); linarith
    · show dpair 6 d (0, 2) ≤ dpair 6 d (0, 4); linarith
  · refine ⟨[0, 1, 2, 3, 4, 5], by decide, ?_⟩
    intro t ht
    simp only [chains, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · show dpair 6 d (0, 2) ≤ dpair 6 d (0, 3); linarith
    · show dpair 6 d (0, 3) ≤ dpair 6 d (0, 4); linarith
  · refine ⟨[0, 1, 3, 4, 2, 5], by decide, ?_⟩
    intro t ht
    simp only [chains, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · show dpair 6 d (0, 3) ≤ dpair 6 d (0, 4); linarith
    · show dpair 6 d (0, 4) ≤ dpair 6 d (0, 2); linarith
  · refine ⟨[0, 1, 4, 3, 2, 5], by decide, ?_⟩
    intro t ht
    simp only [chains, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · show dpair 6 d (0, 4) ≤ dpair 6 d (0, 3); linarith
    · show dpair 6 d (0, 3) ≤ dpair 6 d (0, 2); linarith

end CapsetPaper.PartII.Box.Data.K1K3K2.F0

end
