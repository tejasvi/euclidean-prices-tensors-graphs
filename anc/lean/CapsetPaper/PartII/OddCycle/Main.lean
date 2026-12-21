module

public import CapsetPaper.PartII.OddCycle.H15

/-!
# Theorem 8.31, Corollary 8.32 and the discharge of `(H15)`: exported theorems

* `theorem_8_31 : Theorem_8_31` — unconditional.
* `corollary_8_32_of : … → Corollary_8_32` — from `L ≤ κ` and `κ ≤ κ_P` (in the Paper II package:
  `L_le_kappa`, `kappa_le_kappaP`).
* `corollary_8_32_tau_of`, `theorem_H15_discharge_of` — further from Propositions 8.2 and 8.4
  (`prop_8_2`, `prop_8_4`).
-/

@[expose] public section

namespace CapsetPaper.PartII

universe u

/-- **Theorem 8.31** (`gr:thm:degtwo`). -/
theorem theorem_8_31 : Theorem_8_31 := OddCycle.oddCycle_bound_main

/-- **Corollary 8.32** (`gr:cor:degtwo`, geometric part). -/
theorem corollary_8_32_of
    (hLk : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.Nonempty → L G ≤ kappa G)
    (hkP : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      kappa G ≤ kappaP G) :
    Corollary_8_32 :=
  OddCycle.degtwo_eq_of hLk hkP

/-- **Corollary 8.32** (`gr:cor:degtwo`, spectral part). -/
theorem corollary_8_32_tau_of (h82 : Proposition_8_2.{u}) (h84 : Proposition_8_4.{u})
    (hLk : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.Nonempty → L G ≤ kappa G)
    (hkP : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      kappa G ≤ kappaP G) :
    Corollary_8_32_tau.{u} :=
  OddCycle.degtwo_tau_of h82 h84 hLk hkP

/-- **Discharge of `(H15)`** (`H_wclg`). -/
theorem theorem_H15_discharge_of (h82 : Proposition_8_2.{u}) (h84 : Proposition_8_4.{u})
    (hLk : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.Nonempty → L G ≤ kappa G)
    (hkP : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      kappa G ≤ kappaP G) :
    Theorem_H15_Discharge.{u} :=
  OddCycle.wclg_of h82 h84 hLk hkP

end CapsetPaper.PartII
