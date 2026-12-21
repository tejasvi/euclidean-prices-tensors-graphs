import CapsetPaper.PartII.OddCycle.Main

/-!
Shape check of the integration terms of `CapsetPaper/V26/Closed.lean`: the four package theorems
`Colour.L_le_kappa`, `Colour.kappa_le_kappaP`, `prop_8_2`, `prop_8_4` are replaced by arguments with
exactly their types, and the same terms elaborate against them.
-/

namespace CapsetPaper.PartII.IntegrationShape

open CapsetPaper.PartII

universe u

theorem corollary_8_32_shape
    (L_le_kappa : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.edgeFinset.Nonempty → L G ≤ kappa G)
    (kappa_le_kappaP : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], kappa G ≤ kappaP G) :
    Corollary_8_32 :=
  corollary_8_32_of (fun _ _ _ G _ hE => L_le_kappa G hE)
    (fun _ _ _ G _ => kappa_le_kappaP G)

theorem corollary_8_32_tau_shape (prop_8_2 : Proposition_8_2.{u})
    (prop_8_4 : Proposition_8_4.{u})
    (L_le_kappa : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.edgeFinset.Nonempty → L G ≤ kappa G)
    (kappa_le_kappaP : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], kappa G ≤ kappaP G) :
    Corollary_8_32_tau.{u} :=
  corollary_8_32_tau_of prop_8_2 prop_8_4 (fun _ _ _ G _ hE => L_le_kappa G hE)
    (fun _ _ _ G _ => kappa_le_kappaP G)

theorem theorem_H15_discharge_shape (prop_8_2 : Proposition_8_2.{u})
    (prop_8_4 : Proposition_8_4.{u})
    (L_le_kappa : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.edgeFinset.Nonempty → L G ≤ kappa G)
    (kappa_le_kappaP : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], kappa G ≤ kappaP G) :
    Theorem_H15_Discharge.{u} :=
  theorem_H15_discharge_of prop_8_2 prop_8_4 (fun _ _ _ G _ hE => L_le_kappa G hE)
    (fun _ _ _ G _ => kappa_le_kappaP G)

end CapsetPaper.PartII.IntegrationShape

#print axioms CapsetPaper.PartII.IntegrationShape.corollary_8_32_shape
#print axioms CapsetPaper.PartII.IntegrationShape.corollary_8_32_tau_shape
#print axioms CapsetPaper.PartII.IntegrationShape.theorem_H15_discharge_shape
