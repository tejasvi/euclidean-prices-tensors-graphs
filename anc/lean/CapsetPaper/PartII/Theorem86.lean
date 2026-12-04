module

public import CapsetPaper.PartII.Data.CensusBounds

/-!
# Theorem 8.6(i), metric part

`theorem_8_6_i_pseudometric`: every connected graph with at most six vertices that is not in
Table 5 satisfies `∑_E d ≤ L(G) C(d)` for every pseudometric `d` on `V(G)` (the second assertion of
Theorem 8.6(i)).  Proof: transport to `Fin k`, the census (`Census.census1`–`census6`), and the
census bounds (2-colourings and the 104 identity certificates of `graphs/census6/`).
-/

@[expose] public section

namespace CapsetPaper.PartII

open Census

theorem bound_transport {k : ℕ}
    (hb : ∀ (G : SimpleGraph (Fin k)) [DecidableRel G.Adj], G.Connected → ¬ InTable5 G →
      ∀ {d : Fin k → Fin k → ℝ}, IsPseudometric d → edgeSum G d ≤ L G * Cq d)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hk : Fintype.card V = k) (hT : ¬ InTable5 G)
    {d : V → V → ℝ} (hd : IsPseudometric d) : edgeSum G d ≤ L G * Cq d := by
  classical
  let e := Fintype.equivFinOfCardEq hk
  let φ := SimpleGraph.Iso.map e G
  have hG' : (G.map e.toEmbedding).Connected := φ.connected_iff.1 hG
  have hT' : ¬ InTable5 (G.map e.toEmbedding) := fun h => hT (InTable5.of_iso φ h)
  exact ineq_of_iso φ (hb _ hG' hT' (hd.comp _))

/-- **Theorem 8.6(i), second assertion**: for every connected graph with at most six vertices not
in Table 5, `∑_{e∈E} d(e) ≤ L(G) C(d)` for all pseudometrics `d` on `V(G)`. -/
theorem theorem_8_6_i_pseudometric (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hV : Fintype.card V ≤ 6) (hT : ¬ InTable5 G)
    (d : V → V → ℝ) (hd : IsPseudometric d) : edgeSum G d ≤ L G * Cq d := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 hG.nonempty
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k := ⟨_, rfl⟩
  rw [hk] at hV hpos
  interval_cases k
  · exact bound_transport (fun G _ hG hT _ hd => bound_fin1 G hG hT hd) V G hG hk hT hd
  · exact bound_transport (fun G _ hG hT _ hd => bound_fin2 G hG hT hd) V G hG hk hT hd
  · exact bound_transport (fun G _ hG hT _ hd => bound_fin3 G hG hT hd) V G hG hk hT hd
  · exact bound_transport (fun G _ hG hT _ hd => bound_fin4 G hG hT hd) V G hG hk hT hd
  · exact bound_transport (fun G _ hG hT _ hd => bound_fin5 G hG hT hd) V G hG hk hT hd
  · exact bound_transport (fun G _ hG hT _ hd => bound_fin6 G hG hT hd) V G hG hk hT hd

end CapsetPaper.PartII

end
