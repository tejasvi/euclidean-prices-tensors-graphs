module

public import CapsetPaper.PartII.Seven.Main
public import CapsetPaper.PartII.Seven.Subadd7

/-!
# Theorem 8.34 (iii) for all graphs named in the paper

`theorem_8_34_iii_of : … → Theorem_8_34_iii`: `τ(G) = L(G)` over every field under (H1),
(H5), (H6), (H13), (H14) for the graphs in (i) and (ii), for `G7.816 = C̄₇`, for the three graphs
`G7.27`, `G7.225`, `G7.768` (subadditivity of `τ` over an edge partition, `tau_le_add`), and for the
eleven graphs of Corollary 8.32: every graph of the census except the 27 of `openIdx`
(`census_cover`, in `Seven/Cover.lean`).
-/

@[expose] public section

namespace CapsetPaper.PartII.Seven

open CapsetPaper.PartII SimpleGraph

universe u

/-- **Theorem 8.34 (iii)** (`gr:thm:seven`), all graphs. -/
def Theorem_8_34_iii : Prop :=
  ∀ (K : Type u) [Field K], H_calc K → H_geod K → H_cat K → H_rect K → H_zhou K →
    ∀ k ∈ metricIdx ++ boxIdx ++ cbar7Idx ++ subaddIdx ++ degTwoIdx,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Nonempty (G ≃g g7 k) → tau K G = L G

/-- **Theorem 8.34 (iii)** from Propositions 8.2 and 8.4, `L ≤ κ` and `κ ≤ κ_P`. -/
theorem theorem_8_34_iii_of (h82 : Proposition_8_2.{u}) (h84 : Proposition_8_4.{u})
    (hLk : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.Nonempty → L G ≤ kappa G)
    (hkP : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      kappa G ≤ kappaP G) :
    Theorem_8_34_iii.{u} := by
  intro K _ hcalc hgeod hcat hR hZ k hk V _ _ G _ ⟨φ⟩
  have h3 := theorem_8_34_iii_partial_of h82 h84 hLk hkP K hcalc hgeod hcat hR hZ k
  simp only [List.mem_append] at hk h3
  rcases hk with (((hm | hb) | hc) | hs) | h2
  · exact h3 (Or.inl (Or.inl (Or.inl hm))) V G ⟨φ⟩
  · exact h3 (Or.inl (Or.inl (Or.inr hb))) V G ⟨φ⟩
  · exact h3 (Or.inl (Or.inr hc)) V G ⟨φ⟩
  · obtain ⟨E₁, E₂, B₁, B₂, hpart, hdisj, hb₁, hb₂, hB₁, hB₂, hL⟩ := subadd_data hs
    exact tau_eq_of_partition h82 h84 hkP hcalc hgeod hcat hR hZ φ E₁ E₂ B₁ B₂ hpart hdisj hb₁ hb₂
      hB₁ hB₂ hL
  · exact h3 (Or.inr h2) V G ⟨φ⟩

end CapsetPaper.PartII.Seven

end
