import CapsetPaper.PartII.Prop82
import CapsetPaper.PartII.Prop84
import CapsetPaper.PartII.Random.RandomGraph
import CapsetPaper.PartII.Colour.ResistanceMain
import CapsetPaper.PartII.LineHard.Hardness
import CapsetPaper.PartII.LineHard.EulerPetersen
import CapsetPaper.PartII.LineHard.ClassTwo
import CapsetPaper.PartII.Clique.Families
import CapsetPaper.PartII.Clique.Petersen
import CapsetPaper.PartII.Clique.CoverRainbow
import CapsetPaper.PartII.KsDecomp.PtolemyJ73

/-! Paper II Lean package v2.5: closed forms of the `_tau_of` theorems added in version 2.5.
Each `X_tau_of` takes the frozen statements `Proposition_8_2` and/or `Proposition_8_4` as premises
(so that its module does not import the box certificates); here they are discharged by the
package's proofs `CapsetPaper.prop_8_2` and `CapsetPaper.prop_8_4` (PartII/Prop82.lean, Prop84.lean). -/

namespace CapsetPaper.PartII

universe u

theorem proposition_8_17_tau : Proposition_8_17_tau.{u} :=
  proposition_8_17_tau_of.{u} CapsetPaper.prop_8_4.{u}

theorem proposition_8_25_tau : Proposition_8_25_tau.{u} :=
  proposition_8_25_tau_of.{u} CapsetPaper.prop_8_4.{u}

theorem corollary_8_28_tau : Corollary_8_28_tau.{u} :=
  corollary_8_28_tau_of.{u} CapsetPaper.prop_8_2.{u} CapsetPaper.prop_8_4.{u}

theorem corollary_8_29_tau : Corollary_8_29_tau.{u} :=
  corollary_8_29_tau_of.{u} CapsetPaper.prop_8_2.{u} CapsetPaper.prop_8_4.{u}

theorem corollary_8_30_tau : Corollary_8_30_tau.{u} :=
  corollary_8_30_tau_of.{u} CapsetPaper.prop_8_2.{u} CapsetPaper.prop_8_4.{u}

theorem example_line_evenEuler_tau : Example_Line_EvenEuler_tau.{u} :=
  example_line_evenEuler_tau_of.{u} CapsetPaper.prop_8_2.{u} CapsetPaper.prop_8_4.{u}

theorem example_line_mod4_1_tau : Example_Line_Mod4_1_tau.{u} :=
  example_line_mod4_1_tau_of.{u} CapsetPaper.prop_8_2.{u} CapsetPaper.prop_8_4.{u}

theorem example_line_mod4_3_tau : Example_Line_Mod4_3_tau.{u} :=
  example_line_mod4_3_tau_of.{u} CapsetPaper.prop_8_2.{u} CapsetPaper.prop_8_4.{u}

theorem example_line_classTwo_tau : Example_Line_ClassTwo_tau.{u} :=
  example_line_classTwo_tau_of.{u} CapsetPaper.prop_8_2.{u} CapsetPaper.prop_8_4.{u}

theorem example_latin_tau : Example_Latin_tau.{u} :=
  example_latin_tau_of.{u} CapsetPaper.prop_8_2.{u} CapsetPaper.prop_8_4.{u}

theorem example_line_classOne_tau : Example_Line_ClassOne_tau.{u} :=
  example_line_classOne_tau_of.{u} CapsetPaper.prop_8_2.{u} CapsetPaper.prop_8_4.{u}

theorem example_johnson3_tau : Example_Johnson3_tau.{u} :=
  example_johnson3_tau_of.{u} CapsetPaper.prop_8_2.{u} CapsetPaper.prop_8_4.{u}

theorem example_paley_sq_tau : Example_Paley_sq_tau.{u} :=
  example_paley_sq_tau_of.{u} CapsetPaper.prop_8_2.{u} CapsetPaper.prop_8_4.{u}

theorem proposition_8_22_tau : Proposition_8_22_tau.{u} :=
  proposition_8_22_tau_of.{u} CapsetPaper.prop_8_2.{u} CapsetPaper.prop_8_4.{u}

theorem corollary_8_21_tau : Corollary_8_21_tau.{u} :=
  corollary_8_21_tau_of.{u} CapsetPaper.prop_8_2.{u} CapsetPaper.prop_8_4.{u}

theorem theorem_ks_J73Full_tau : Theorem_Ks_J73Full_tau.{u} :=
  theorem_ks_J73Full_tau_of.{u} CapsetPaper.prop_8_4.{u}

end CapsetPaper.PartII
