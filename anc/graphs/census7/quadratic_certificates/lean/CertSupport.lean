import Geometry
namespace G
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem mass_coords {α : Type} {ρ : α → α → ℝ} {z : ℝ}
    (H : Bounds ρ z) (v0 v1 v2 v3 v4 v5 v6 : α)
    (a b c d e f g : ℕ) :
    0 ≤ ev (coords ρ z v0 v1 v2 v3 v4 v5 v6) (fullMass a b c d e f g) := by
  simp [fullMass, ev, coords]
  linarith only [H.mass v0 v1 v2 v3 v4 v5 v6 a b c d e f g]

theorem min_mem (a : ℝ) (l : List ℝ) :
    ∃ m ∈ a :: l, ∀ t ∈ a :: l, m ≤ t := by
  induction l generalizing a with
  | nil => exact ⟨a, by simp, by simp⟩
  | cons b l ih =>
    obtain ⟨m, hm, hmin⟩ := ih b
    by_cases h : a ≤ m
    · refine ⟨a, by simp, ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact le_rfl
      · exact h.trans (hmin t ht)
    · refine ⟨m, List.mem_cons.mpr (Or.inr hm), ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact le_of_lt (lt_of_not_ge h)
      · exact hmin t ht
end G
