import CapsetPaper.PartII.Prop82
import CapsetPaper.PartII.Prop84
import CapsetPaper.PartII.Colour.Main
import CapsetPaper.PartII.TheoremC
import CapsetPaper.PartII.Cor87
import CapsetPaper.PartII.OddCycle.Main
import CapsetPaper.PartII.Seven.Main
import CapsetPaper.PartII.Seven.Full

/-! Paper II Lean package v2.6: closed forms of the theorems of package version 2.6 that take the package's own
results as arguments.  `corollary_8_32_of`, `corollary_8_32_tau_of`, `theorem_H15_discharge_of`,
`theorem_8_34_iii_of` and `theorem_8_34_iii_partial_of` take Propositions 8.2 and 8.4 and the two facts
`L ≤ κ` (graphs with an edge) and `κ ≤ κ_P` as arguments, so that their modules do not import the box
certificates; here they are applied to the package's proofs `CapsetPaper.prop_8_2`, `CapsetPaper.prop_8_4`,
`Colour.L_le_kappa` and `Colour.kappa_le_kappaP`.

With `theorem_H15_discharge`, the hypothesis (H15) `H_wclg K` of `TheoremC` and of `Corollary_8_7` follows from
the hypotheses those statements already take; `TheoremC_noH15` and `Corollary_8_7_noH15` are the two statements
without it, proved from `theoremC`, `corollary_8_7` and `theorem_H15_discharge`. -/

namespace CapsetPaper.PartII

universe u

theorem corollary_8_32 : Corollary_8_32 :=
  corollary_8_32_of (fun _ _ _ G _ hE => Colour.L_le_kappa G hE)
    (fun _ _ _ G _ => Colour.kappa_le_kappaP G)

theorem corollary_8_32_tau : Corollary_8_32_tau.{u} :=
  corollary_8_32_tau_of.{u} CapsetPaper.prop_8_2.{u} CapsetPaper.prop_8_4.{u}
    (fun _ _ _ G _ hE => Colour.L_le_kappa G hE) (fun _ _ _ G _ => Colour.kappa_le_kappaP G)

theorem theorem_H15_discharge : Theorem_H15_Discharge.{u} :=
  theorem_H15_discharge_of.{u} CapsetPaper.prop_8_2.{u} CapsetPaper.prop_8_4.{u}
    (fun _ _ _ G _ hE => Colour.L_le_kappa G hE) (fun _ _ _ G _ => Colour.kappa_le_kappaP G)

/-- **Theorem C without (H15)** (package version 2.6): the statement `TheoremC` with the premise `H_wclg K`
removed. -/
def TheoremC_noH15 : Prop :=
  ∀ (K : Type u) [Field K], H_calc K → H_geod K → H_cat K → H_rect K → H_zhou K →
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V ≤ 6 → tau K G = L G) ∧
      tau K (cycleCompl 7) = 81 / 8 ∧ tau K (cycleCompl 9) = 363 / 20 ∧
      tau K (cycleCompl 11) = 169 / 6 ∧ tau K (cycleCompl 13) = 1125 / 28 ∧
      tau K (cycleCompl 15) = 867 / 16

theorem theoremC_noH15 : TheoremC_noH15.{u} := by
  intro K _ hc hg hcat hr hz
  exact CapsetPaper.theoremC.{u} K hc hg hcat hr hz (theorem_H15_discharge.{u} K hc hg hcat hr hz)

/-- **Corollary 8.7 without (H15)** (package version 2.6): the statement `Corollary_8_7` with the premise
`IsWCLGCase G → H_wclg K` removed. -/
def Corollary_8_7_noH15 : Prop :=
  ∀ (K : Type u) [Field K], H_calc K → H_geod K → H_cat K → H_rect K → H_zhou K →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V ≤ 6 → tau K G = L G

theorem corollary_8_7_noH15 : Corollary_8_7_noH15.{u} := by
  intro K _ hc hg hcat hr hz V _ _ G _ hV
  exact CapsetPaper.corollary_8_7.{u} K hc hg hcat hr hz V G hV
    (fun _ => theorem_H15_discharge.{u} K hc hg hcat hr hz)

end CapsetPaper.PartII

namespace CapsetPaper.PartII.Seven

universe u

theorem theorem_8_34_iii : Theorem_8_34_iii.{u} :=
  theorem_8_34_iii_of.{u} CapsetPaper.prop_8_2.{u} CapsetPaper.prop_8_4.{u}
    (fun _ _ _ G _ hE => Colour.L_le_kappa G hE) (fun _ _ _ G _ => Colour.kappa_le_kappaP G)

theorem theorem_8_34_iii_partial : Theorem_8_34_iii_partial.{u} :=
  theorem_8_34_iii_partial_of.{u} CapsetPaper.prop_8_2.{u} CapsetPaper.prop_8_4.{u}
    (fun _ _ _ G _ hE => Colour.L_le_kappa G hE) (fun _ _ _ G _ => Colour.kappa_le_kappaP G)

end CapsetPaper.PartII.Seven
