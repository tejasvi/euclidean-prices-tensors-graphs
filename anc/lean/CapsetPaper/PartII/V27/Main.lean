module

public import CapsetPaper.PartII.V27.CensusV8
public import CapsetPaper.PartII.Seven.Full
import CapsetPaper.PartII.V27.Box8.G240.Graph
import CapsetPaper.PartII.V27.Box8.G275.Graph
import CapsetPaper.PartII.V27.Box8.G358.Graph
import CapsetPaper.PartII.V27.Box8.G446q.Graph
import CapsetPaper.PartII.V27.Box8.G471.Graph
import CapsetPaper.PartII.V27.Box8.G473.Graph
import CapsetPaper.PartII.V27.Box8.G487.Graph
import CapsetPaper.PartII.V27.Box8.G521.Graph
import CapsetPaper.PartII.V27.Box8.G620.Graph
import CapsetPaper.PartII.V27.Box8.G729.Graph
import CapsetPaper.PartII.V27.Box8.G732.Graph
import CapsetPaper.PartII.V27.Box8.G734.Graph
import CapsetPaper.PartII.V27.Box8.G751.Graph
import CapsetPaper.PartII.V27.Box8.G752.Graph
import CapsetPaper.PartII.V27.Box8.G756.Graph
import CapsetPaper.PartII.V27.Box8.G757.Graph
import CapsetPaper.PartII.V27.Box8.G761.Graph
import CapsetPaper.PartII.V27.Box8.G771.Graph
import CapsetPaper.PartII.V27.Box8.G777.Graph
import CapsetPaper.PartII.V27.Box8.G780.Graph
import CapsetPaper.PartII.V27.Box8.G781.Graph
import CapsetPaper.PartII.V27.Box8.G793.Graph
import CapsetPaper.PartII.V27.Box8.G804.Graph
import CapsetPaper.PartII.V27.Box8.G813.Graph

/-!
# Theorem 8.34 (ii) and (iii) for the census partition of version 8 (Lean 2.7)

`g7 k` is graph `G7.k` of the census (`Seven.g7`); "`G` is one of the graphs" is read up to isomorphism,
`Nonempty (G ≃g g7 k)`, as in package 2.6.

* `theorem_8_34_ii_v8 : Theorem_8_34_ii_v8`: the 83 graphs of `boxIdxV8`. For every graph except `G7.30`, `G7.40`,
  `G7.145`, `G7.382` (`Seven.boxCatIdx`), every Ptolemaic pseudometric satisfies `∑_E d ≤ L(G) C(d)`; for those four,
  every configuration in a CAT(0) space. The 59 graphs of package 2.6 come from `Seven.theorem_8_34_ii`; the 24 graphs
  of `newBoxIdxV8` from the box certificates of version 8 (`Box8.G<k>.bound`, checked by `V27.GBox`).
* `theorem_8_34_iii_v8_of : … → Theorem_8_34_iii_v8`: `τ(G) = L(G)` over every field under (H1), (H5), (H6), (H13),
  (H14) for the 850 graphs of parts (i)–(iii) of version 8 (every census graph except the three of `openIdxV8`,
  `census_cover_v8`). It takes Propositions 8.2 and 8.4 and the facts `L ≤ κ` and `κ ≤ κ_P` as arguments, exactly as
  `Seven.theorem_8_34_iii_of`; the closed form is `V27/Closed.lean`.
-/

@[expose] public section

namespace CapsetPaper.PartII.V27

open CapsetPaper.PartII SimpleGraph

universe u

/-- **Theorem 8.34 (ii)** (`gr:thm:seven`), version 8. -/
def Theorem_8_34_ii_v8 : Prop :=
  ∀ k ∈ boxIdxV8, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Nonempty (G ≃g Seven.g7 k) →
      (k ∉ Seven.boxCatIdx → ∀ d : V → V → ℝ, IsPseudometric d → IsPtolemaic d → edgeSum G d ≤ L G * Cq d) ∧
      (k ∈ Seven.boxCatIdx → ∀ d : V → V → ℝ, IsCAT0Config d → edgeSum G d ≤ L G * Cq d)

/-- **Theorem 8.34 (iii)** (`gr:thm:seven`), version 8. -/
def Theorem_8_34_iii_v8 : Prop :=
  ∀ (K : Type u) [Field K], H_calc K → H_geod K → H_cat K → H_rect K → H_zhou K →
    ∀ k ∈ metricIdxV8 ++ boxIdxV8 ++ cbar7IdxV8 ++ subaddIdxV8 ++ degTwoIdxV8,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Nonempty (G ≃g Seven.g7 k) → tau K G = L G

theorem newBoxIdxV8_not_cat : ∀ k ∈ newBoxIdxV8, k ∉ Seven.boxCatIdx := by decide +kernel

/-- The 24 graphs added in versions 7 and 8: every Ptolemaic pseudometric satisfies `∑_E d ≤ L(G) C(d)`. -/
theorem part_ii_v8 {k : ℕ} (hk : k ∈ newBoxIdxV8) {d : Fin 7 → Fin 7 → ℝ} (hd : IsPseudometric d)
    (hpt : IsPtolemaic d) : edgeSum (Seven.g7 k) d ≤ L (Seven.g7 k) * Cq d := by
  simp only [newBoxIdxV8, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [Box8.G240.bound hd hpt, Box8.G275.bound hd hpt, Box8.G358.bound hd hpt, Box8.G446q.bound hd hpt,
    Box8.G471.bound hd hpt, Box8.G473.bound hd hpt, Box8.G487.bound hd hpt, Box8.G521.bound hd hpt,
    Box8.G620.bound hd hpt, Box8.G729.bound hd hpt, Box8.G732.bound hd hpt, Box8.G734.bound hd hpt,
    Box8.G751.bound hd hpt, Box8.G752.bound hd hpt, Box8.G756.bound hd hpt, Box8.G757.bound hd hpt,
    Box8.G761.bound hd hpt, Box8.G771.bound hd hpt, Box8.G777.bound hd hpt, Box8.G780.bound hd hpt,
    Box8.G781.bound hd hpt, Box8.G793.bound hd hpt, Box8.G804.bound hd hpt, Box8.G813.bound hd hpt]

/-- **Theorem 8.34 (ii)**, version 8. -/
theorem theorem_8_34_ii_v8 : Theorem_8_34_ii_v8 := by
  intro k hk V _ _ G _ ⟨φ⟩
  rcases boxIdxV8_split k hk with h | h
  · exact Seven.theorem_8_34_ii k h V G ⟨φ⟩
  · exact ⟨fun _ d hd hpt => ineq_of_iso φ (part_ii_v8 h (hd.comp φ.symm) (hpt.comp φ.symm)),
      fun hc => absurd hc (newBoxIdxV8_not_cat k h)⟩

theorem iii_split : ∀ k ∈ metricIdxV8 ++ boxIdxV8 ++ cbar7IdxV8 ++ subaddIdxV8 ++ degTwoIdxV8,
    k ∈ Seven.metricIdx ++ Seven.boxIdx ++ Seven.cbar7Idx ++ Seven.subaddIdx ++ Seven.degTwoIdx ∨
      k ∈ newBoxIdxV8 := by
  decide +kernel

/-- **Theorem 8.34 (iii)**, version 8, from Propositions 8.2 and 8.4, `L ≤ κ` and `κ ≤ κ_P` (the hypotheses of
`Seven.theorem_8_34_iii_of`). -/
theorem theorem_8_34_iii_v8_of (h82 : Proposition_8_2.{u}) (h84 : Proposition_8_4.{u})
    (hLk : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.Nonempty → L G ≤ kappa G)
    (hkP : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      kappa G ≤ kappaP G) :
    Theorem_8_34_iii_v8.{u} := by
  intro K _ hcalc hgeod hcat hR hZ k hk V _ _ G _ ⟨φ⟩
  rcases iii_split k hk with h | h
  · exact Seven.theorem_8_34_iii_of h82 h84 hLk hkP K hcalc hgeod hcat hR hZ k h V G ⟨φ⟩
  · have hb : k ∈ boxIdxV8 := (newBoxIdxV8_sub k h).1
    refine le_antisymm ((h84.1 K hcalc hgeod hcat hZ V G).trans ((hkP V G).trans ?_)) (h82.1 K hR V G)
    exact OddCycle.kappaOver_le_of G _ (fun _ hd => hd.1) (Seven.L_nonneg' G)
      (fun d hd => (theorem_8_34_ii_v8 k hb V G ⟨φ⟩).1 (newBoxIdxV8_not_cat k h) d hd.1 hd.2)

end CapsetPaper.PartII.V27

end
