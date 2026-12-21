module

public import CapsetPaper.PartII.Seven.AllCerts

/-!
# Theorem 8.34 (i)

For each of the 752 connected graphs on seven vertices with status bipartite or certified in
`graphs/census7/`, `∑_E d ≤ L(G) C(d)` for every pseudometric `d`.
-/

@[expose] public section

namespace CapsetPaper.PartII.Seven

open CapsetPaper.PartII

/-- **Theorem 8.34 (i)**. -/
theorem part_i {k : ℕ} (hk : k ∈ metricIdx) {d : Fin 7 → Fin 7 → ℝ} (hd : IsPseudometric d) :
    edgeSum (g7 k) d ≤ L (g7 k) * Cq d := by
  rw [← allCerts_idx, List.mem_map] at hk
  obtain ⟨p, hp, rfl⟩ := hk
  exact certsOK_sound allCerts_ok hp hd

end CapsetPaper.PartII.Seven

end
