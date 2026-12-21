import CapsetPaper.V26.All

open Lean Meta Elab Command

/-- `#audit_exact S t`: is `type(t)` alpha-equivalent to `∀ params, S params`? -/
elab "#audit_exact " s:ident t:ident : command => liftTermElabM do
  let env ← getEnv
  let sN := s.getId
  let tN := t.getId
  let some sci := env.find? sN | throwError "AUDIT NOSTMT {sN}"
  let some tci := env.find? tN | throwError "AUDIT NOTHM {tN}"
  let isThm := match tci with | .thmInfo _ => true | _ => false
  if sci.levelParams.length != tci.levelParams.length then
    logInfo m!"AUDIT LEVELS-DIFFER {sN} {sci.levelParams} {tN} {tci.levelParams}"
  let lvls := sci.levelParams.map Level.param
  let tty := tci.type.instantiateLevelParams tci.levelParams (lvls.take tci.levelParams.length)
  let expected ← forallTelescope sci.type fun xs _ => mkForallFVars xs (mkAppN (mkConst sN lvls) xs)
  let exact := tty == expected
  let dq ← withTransparency .all <| isDefEq tty expected
  let tag := if exact && isThm then "EXACT" else if dq then "DEFEQ-ONLY" else "MISMATCH"
  logInfo m!"AUDIT {tag} {sN} := {tN} (theorem? {isThm})"
  if !exact then
    logInfo m!"AUDIT   expected: {expected}\n   actual: {tty}"

#audit_exact CapsetPaper.PartII.Corollary_8_32 CapsetPaper.PartII.corollary_8_32
#audit_exact CapsetPaper.PartII.Corollary_8_32_tau CapsetPaper.PartII.corollary_8_32_tau
#audit_exact CapsetPaper.PartII.Corollary_8_7_noH15 CapsetPaper.PartII.corollary_8_7_noH15
#audit_exact CapsetPaper.PartII.Seven.Theorem_8_34_i CapsetPaper.PartII.Seven.theorem_8_34_i
#audit_exact CapsetPaper.PartII.Seven.Theorem_8_34_ii CapsetPaper.PartII.Seven.theorem_8_34_ii
#audit_exact CapsetPaper.PartII.Seven.Theorem_8_34_iii CapsetPaper.PartII.Seven.theorem_8_34_iii
#audit_exact CapsetPaper.PartII.Seven.Theorem_8_34_iii_partial CapsetPaper.PartII.Seven.theorem_8_34_iii_partial
#audit_exact CapsetPaper.PartII.TheoremC_noH15 CapsetPaper.PartII.theoremC_noH15
#audit_exact CapsetPaper.PartII.Theorem_8_31 CapsetPaper.PartII.OddCycle.oddCycle_bound_main
#audit_exact CapsetPaper.PartII.Theorem_H15_Discharge CapsetPaper.PartII.theorem_H15_discharge

#print axioms CapsetPaper.PartII.corollary_8_32
#print axioms CapsetPaper.PartII.corollary_8_32_tau
#print axioms CapsetPaper.PartII.corollary_8_7_noH15
#print axioms CapsetPaper.PartII.Seven.theorem_8_34_i
#print axioms CapsetPaper.PartII.Seven.theorem_8_34_ii
#print axioms CapsetPaper.PartII.Seven.theorem_8_34_iii
#print axioms CapsetPaper.PartII.Seven.theorem_8_34_iii_partial
#print axioms CapsetPaper.PartII.theoremC_noH15
#print axioms CapsetPaper.PartII.OddCycle.oddCycle_bound_main
#print axioms CapsetPaper.PartII.theorem_H15_discharge

