import CapsetPaper.V25.All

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

#audit_exact CapsetPaper.PartII.Corollary_8_21 CapsetPaper.PartII.corollary_8_21
#audit_exact CapsetPaper.PartII.Corollary_8_21_tau CapsetPaper.PartII.corollary_8_21_tau
#audit_exact CapsetPaper.PartII.Corollary_8_28 CapsetPaper.PartII.corollary_8_28
#audit_exact CapsetPaper.PartII.Corollary_8_28_tau CapsetPaper.PartII.corollary_8_28_tau
#audit_exact CapsetPaper.PartII.Corollary_8_29_reduction CapsetPaper.PartII.corollary_8_29_reduction
#audit_exact CapsetPaper.PartII.Corollary_8_29_tau CapsetPaper.PartII.corollary_8_29_tau
#audit_exact CapsetPaper.PartII.Corollary_8_30_reduction CapsetPaper.PartII.corollary_8_30_reduction
#audit_exact CapsetPaper.PartII.Corollary_8_30_tau CapsetPaper.PartII.corollary_8_30_tau
#audit_exact CapsetPaper.PartII.Corollary_Ks_J73 CapsetPaper.PartII.corollary_ks_J73
#audit_exact CapsetPaper.PartII.Corollary_Ks_LineOdd CapsetPaper.PartII.corollary_ks_lineOdd
#audit_exact CapsetPaper.PartII.Example_Johnson3 CapsetPaper.PartII.example_johnson3
#audit_exact CapsetPaper.PartII.Example_Johnson3_tau CapsetPaper.PartII.example_johnson3_tau
#audit_exact CapsetPaper.PartII.Example_Latin CapsetPaper.PartII.example_latin
#audit_exact CapsetPaper.PartII.Example_Latin_tau CapsetPaper.PartII.example_latin_tau
#audit_exact CapsetPaper.PartII.Example_Line_ClassOne CapsetPaper.PartII.example_line_classOne
#audit_exact CapsetPaper.PartII.Example_Line_ClassOne_tau CapsetPaper.PartII.example_line_classOne_tau
#audit_exact CapsetPaper.PartII.Example_Line_ClassTwo CapsetPaper.PartII.example_line_classTwo
#audit_exact CapsetPaper.PartII.Example_Line_ClassTwo_tau CapsetPaper.PartII.example_line_classTwo_tau
#audit_exact CapsetPaper.PartII.Example_Line_EvenEuler CapsetPaper.PartII.example_line_evenEuler
#audit_exact CapsetPaper.PartII.Example_Line_EvenEuler_tau CapsetPaper.PartII.example_line_evenEuler_tau
#audit_exact CapsetPaper.PartII.Example_Line_Mod4_1 CapsetPaper.PartII.example_line_mod4_1
#audit_exact CapsetPaper.PartII.Example_Line_Mod4_1_tau CapsetPaper.PartII.example_line_mod4_1_tau
#audit_exact CapsetPaper.PartII.Example_Line_Mod4_3 CapsetPaper.PartII.example_line_mod4_3
#audit_exact CapsetPaper.PartII.Example_Line_Mod4_3_tau CapsetPaper.PartII.example_line_mod4_3_tau
#audit_exact CapsetPaper.PartII.Example_Paley_sq CapsetPaper.PartII.example_paley_sq
#audit_exact CapsetPaper.PartII.Example_Paley_sq_tau CapsetPaper.PartII.example_paley_sq_tau
#audit_exact CapsetPaper.PartII.Fact_subcubic_resistance CapsetPaper.PartII.fact_subcubic_resistance
#audit_exact CapsetPaper.PartII.Lemma_8_16 CapsetPaper.PartII.lemma_8_16
#audit_exact CapsetPaper.PartII.Lemma_8_26 CapsetPaper.PartII.lemma_8_26
#audit_exact CapsetPaper.PartII.Lemma_8_33 CapsetPaper.PartII.lemma_8_33
#audit_exact CapsetPaper.PartII.Lemma_8_36 CapsetPaper.PartII.lemma_8_36
#audit_exact CapsetPaper.PartII.Lemma_Ks_Mat33 CapsetPaper.PartII.lemma_ks_mat33
#audit_exact CapsetPaper.PartII.Lemma_Ks_SixPtPtolemy CapsetPaper.PartII.lemma_ks_sixPtPtolemy
#audit_exact CapsetPaper.PartII.Lemma_Ks_StrictNegType CapsetPaper.PartII.lemma_ks_strictNegType
#audit_exact CapsetPaper.PartII.Lemma_Ks_TriangleFreeQuad CapsetPaper.PartII.lemma_ks_triangleFreeQuad
#audit_exact CapsetPaper.PartII.Proposition_8_17 CapsetPaper.PartII.proposition_8_17
#audit_exact CapsetPaper.PartII.Proposition_8_17_tau CapsetPaper.PartII.proposition_8_17_tau
#audit_exact CapsetPaper.PartII.Proposition_8_20 CapsetPaper.PartII.proposition_8_20
#audit_exact CapsetPaper.PartII.Proposition_8_22 CapsetPaper.PartII.proposition_8_22
#audit_exact CapsetPaper.PartII.Proposition_8_22_tau CapsetPaper.PartII.proposition_8_22_tau
#audit_exact CapsetPaper.PartII.Proposition_8_25 CapsetPaper.PartII.proposition_8_25
#audit_exact CapsetPaper.PartII.Proposition_8_25_tau CapsetPaper.PartII.proposition_8_25_tau
#audit_exact CapsetPaper.PartII.Proposition_8_27 CapsetPaper.PartII.proposition_8_27
#audit_exact CapsetPaper.PartII.Proposition_Ks_CubicalCAT0 CapsetPaper.PartII.proposition_ks_cubicalCAT0
#audit_exact CapsetPaper.PartII.Proposition_Ks_LK6Rigidity CapsetPaper.PartII.proposition_ks_LK6Rigidity
#audit_exact CapsetPaper.PartII.Proposition_Ks_StarProd CapsetPaper.PartII.proposition_ks_starProd
#audit_exact CapsetPaper.PartII.Remark_8_19 CapsetPaper.PartII.remark_8_19
#audit_exact CapsetPaper.PartII.Theorem_8_18 CapsetPaper.PartII.theorem_8_18
#audit_exact CapsetPaper.PartII.Theorem_Cubic_L_Bound CapsetPaper.PartII.theorem_cubic_L_bound
#audit_exact CapsetPaper.PartII.Theorem_Ks_ConverseFailure CapsetPaper.PartII.theorem_ks_converseFailure
#audit_exact CapsetPaper.PartII.Theorem_Ks_J73Full CapsetPaper.PartII.theorem_ks_J73Full
#audit_exact CapsetPaper.PartII.Theorem_Ks_J73Full_tau CapsetPaper.PartII.theorem_ks_J73Full_tau
#audit_exact CapsetPaper.PartII.Theorem_Ks_StrictNegType_Equiv CapsetPaper.PartII.theorem_ks_strictNegType_equiv
#audit_exact CapsetPaper.Shannon.Cor_9_18 CapsetPaper.Shannon.cor_9_18
#audit_exact CapsetPaper.Shannon.Fact_zhuF_one CapsetPaper.Shannon.fact_zhuF_one
#audit_exact CapsetPaper.Shannon.Lemma_9_12 CapsetPaper.Shannon.lemma_9_12
#audit_exact CapsetPaper.Shannon.Lemma_9_15 CapsetPaper.Shannon.lemma_9_15
#audit_exact CapsetPaper.Shannon.Remark_9_14 CapsetPaper.Shannon.remark_9_14
#audit_exact CapsetPaper.Shannon.Thm_9_13 CapsetPaper.Shannon.thm_9_13
#audit_exact CapsetPaper.Shannon.Thm_9_16 CapsetPaper.Shannon.thm_9_16
#audit_exact CapsetPaper.Shannon.Thm_9_17 CapsetPaper.Shannon.thm_9_17

#print axioms CapsetPaper.PartII.corollary_8_21
#print axioms CapsetPaper.PartII.corollary_8_21_tau
#print axioms CapsetPaper.PartII.corollary_8_28
#print axioms CapsetPaper.PartII.corollary_8_28_tau
#print axioms CapsetPaper.PartII.corollary_8_29_reduction
#print axioms CapsetPaper.PartII.corollary_8_29_tau
#print axioms CapsetPaper.PartII.corollary_8_30_reduction
#print axioms CapsetPaper.PartII.corollary_8_30_tau
#print axioms CapsetPaper.PartII.corollary_ks_J73
#print axioms CapsetPaper.PartII.corollary_ks_lineOdd
#print axioms CapsetPaper.PartII.example_johnson3
#print axioms CapsetPaper.PartII.example_johnson3_tau
#print axioms CapsetPaper.PartII.example_latin
#print axioms CapsetPaper.PartII.example_latin_tau
#print axioms CapsetPaper.PartII.example_line_classOne
#print axioms CapsetPaper.PartII.example_line_classOne_tau
#print axioms CapsetPaper.PartII.example_line_classTwo
#print axioms CapsetPaper.PartII.example_line_classTwo_tau
#print axioms CapsetPaper.PartII.example_line_evenEuler
#print axioms CapsetPaper.PartII.example_line_evenEuler_tau
#print axioms CapsetPaper.PartII.example_line_mod4_1
#print axioms CapsetPaper.PartII.example_line_mod4_1_tau
#print axioms CapsetPaper.PartII.example_line_mod4_3
#print axioms CapsetPaper.PartII.example_line_mod4_3_tau
#print axioms CapsetPaper.PartII.example_paley_sq
#print axioms CapsetPaper.PartII.example_paley_sq_tau
#print axioms CapsetPaper.PartII.fact_subcubic_resistance
#print axioms CapsetPaper.PartII.lemma_8_16
#print axioms CapsetPaper.PartII.lemma_8_26
#print axioms CapsetPaper.PartII.lemma_8_33
#print axioms CapsetPaper.PartII.lemma_8_36
#print axioms CapsetPaper.PartII.lemma_ks_mat33
#print axioms CapsetPaper.PartII.lemma_ks_sixPtPtolemy
#print axioms CapsetPaper.PartII.lemma_ks_strictNegType
#print axioms CapsetPaper.PartII.lemma_ks_triangleFreeQuad
#print axioms CapsetPaper.PartII.proposition_8_17
#print axioms CapsetPaper.PartII.proposition_8_17_tau
#print axioms CapsetPaper.PartII.proposition_8_20
#print axioms CapsetPaper.PartII.proposition_8_22
#print axioms CapsetPaper.PartII.proposition_8_22_tau
#print axioms CapsetPaper.PartII.proposition_8_25
#print axioms CapsetPaper.PartII.proposition_8_25_tau
#print axioms CapsetPaper.PartII.proposition_8_27
#print axioms CapsetPaper.PartII.proposition_ks_cubicalCAT0
#print axioms CapsetPaper.PartII.proposition_ks_LK6Rigidity
#print axioms CapsetPaper.PartII.proposition_ks_starProd
#print axioms CapsetPaper.PartII.remark_8_19
#print axioms CapsetPaper.PartII.theorem_8_18
#print axioms CapsetPaper.PartII.theorem_cubic_L_bound
#print axioms CapsetPaper.PartII.theorem_ks_converseFailure
#print axioms CapsetPaper.PartII.theorem_ks_J73Full
#print axioms CapsetPaper.PartII.theorem_ks_J73Full_tau
#print axioms CapsetPaper.PartII.theorem_ks_strictNegType_equiv
#print axioms CapsetPaper.Shannon.cor_9_18
#print axioms CapsetPaper.Shannon.fact_zhuF_one
#print axioms CapsetPaper.Shannon.lemma_9_12
#print axioms CapsetPaper.Shannon.lemma_9_15
#print axioms CapsetPaper.Shannon.remark_9_14
#print axioms CapsetPaper.Shannon.thm_9_13
#print axioms CapsetPaper.Shannon.thm_9_16
#print axioms CapsetPaper.Shannon.thm_9_17

