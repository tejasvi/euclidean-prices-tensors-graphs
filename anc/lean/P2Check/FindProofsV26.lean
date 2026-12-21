import CapsetPaper.V26.All

/-!
List the frozen statements and every theorem whose conclusion is one of them, with the statements
and hypotheses among its premises.  Output lines (to standard output, run with
`lake env lean P2Check/FindProofsV26.lean`, after `lake build CapsetPaper.V26.All`):
`STMT <name> <module> | <hypotheses> | <statements>`, `HYP <name> <module>`,
`PROOF <thm> <stmt> <module> | <statement premises> | <all propositional premises>`.
Read by `tools/axioms/gen_typecheck_v25.py` and `tools/axioms/gen_typecheck_v26.py`.
-/

open Lean Meta Elab Command

def stmtModules : Array Name := #[`CapsetPaper.PartI.Statements, `CapsetPaper.PartII.Statements,
  `CapsetPaper.PartIII.Statements, `CapsetPaper.Metric.Library, `CapsetPaper.Spectral.Point,
  `CapsetPaper.Spectral.MeanWidth, `CapsetPaper.Tensor.Basic,
  `CapsetPaper.PartII.Colour.Statements]

/-- frozen statements that live outside the statement files above (the last two are the
statements added in version 2 of the paper, in `PartII/PropLStatement.lean` and `PartII/Conj103.lean`) -/
def extraStmts : Array Name := #[`CapsetPaper.Geom.CAT0_iff_comparison, `CapsetPaper.TauSpec,
  `CapsetPaper.PartII.Proposition_L, `CapsetPaper.PartII.Conj_10_3_evidence,
  -- statements added in package version 2.5
  `CapsetPaper.PartII.Corollary_8_21,
  `CapsetPaper.PartII.Corollary_8_21_tau,
  `CapsetPaper.PartII.Corollary_8_28,
  `CapsetPaper.PartII.Corollary_8_28_tau,
  `CapsetPaper.PartII.Corollary_8_29_reduction,
  `CapsetPaper.PartII.Corollary_8_29_tau,
  `CapsetPaper.PartII.Corollary_8_30_reduction,
  `CapsetPaper.PartII.Corollary_8_30_tau,
  `CapsetPaper.PartII.Corollary_Ks_J73,
  `CapsetPaper.PartII.Corollary_Ks_LineOdd,
  `CapsetPaper.PartII.Example_Johnson3,
  `CapsetPaper.PartII.Example_Johnson3_tau,
  `CapsetPaper.PartII.Example_Latin,
  `CapsetPaper.PartII.Example_Latin_tau,
  `CapsetPaper.PartII.Example_Line_ClassOne,
  `CapsetPaper.PartII.Example_Line_ClassOne_tau,
  `CapsetPaper.PartII.Example_Line_ClassTwo,
  `CapsetPaper.PartII.Example_Line_ClassTwo_tau,
  `CapsetPaper.PartII.Example_Line_EvenEuler,
  `CapsetPaper.PartII.Example_Line_EvenEuler_tau,
  `CapsetPaper.PartII.Example_Line_Mod4_1,
  `CapsetPaper.PartII.Example_Line_Mod4_1_tau,
  `CapsetPaper.PartII.Example_Line_Mod4_3,
  `CapsetPaper.PartII.Example_Line_Mod4_3_tau,
  `CapsetPaper.PartII.Example_Paley_sq,
  `CapsetPaper.PartII.Example_Paley_sq_tau,
  `CapsetPaper.PartII.Fact_subcubic_resistance,
  `CapsetPaper.PartII.Lemma_8_16,
  `CapsetPaper.PartII.Lemma_8_26,
  `CapsetPaper.PartII.Lemma_8_33,
  `CapsetPaper.PartII.Lemma_8_36,
  `CapsetPaper.PartII.Lemma_Ks_Mat33,
  `CapsetPaper.PartII.Lemma_Ks_SixPtPtolemy,
  `CapsetPaper.PartII.Lemma_Ks_StrictNegType,
  `CapsetPaper.PartII.Lemma_Ks_TriangleFreeQuad,
  `CapsetPaper.PartII.Proposition_8_17,
  `CapsetPaper.PartII.Proposition_8_17_tau,
  `CapsetPaper.PartII.Proposition_8_20,
  `CapsetPaper.PartII.Proposition_8_22,
  `CapsetPaper.PartII.Proposition_8_22_tau,
  `CapsetPaper.PartII.Proposition_8_25,
  `CapsetPaper.PartII.Proposition_8_25_tau,
  `CapsetPaper.PartII.Proposition_8_27,
  `CapsetPaper.PartII.Proposition_Ks_CubicalCAT0,
  `CapsetPaper.PartII.Proposition_Ks_LK6Rigidity,
  `CapsetPaper.PartII.Proposition_Ks_StarProd,
  `CapsetPaper.PartII.Remark_8_19,
  `CapsetPaper.PartII.Theorem_8_18,
  `CapsetPaper.PartII.Theorem_Cubic_L_Bound,
  `CapsetPaper.PartII.Theorem_Ks_ConverseFailure,
  `CapsetPaper.PartII.Theorem_Ks_J73Full,
  `CapsetPaper.PartII.Theorem_Ks_J73Full_tau,
  `CapsetPaper.PartII.Theorem_Ks_StrictNegType_Equiv,
  `CapsetPaper.Shannon.Cor_9_18,
  `CapsetPaper.Shannon.Fact_zhuF_one,
  `CapsetPaper.Shannon.Lemma_9_12,
  `CapsetPaper.Shannon.Lemma_9_15,
  `CapsetPaper.Shannon.Remark_9_14,
  `CapsetPaper.Shannon.Thm_9_13,
  `CapsetPaper.Shannon.Thm_9_16,
  `CapsetPaper.Shannon.Thm_9_17,
  -- statements added in package version 2.6
  `CapsetPaper.PartII.Theorem_8_31,
  `CapsetPaper.PartII.Corollary_8_32,
  `CapsetPaper.PartII.Corollary_8_32_tau,
  `CapsetPaper.PartII.Theorem_H15_Discharge,
  `CapsetPaper.PartII.TheoremC_noH15,
  `CapsetPaper.PartII.Corollary_8_7_noH15,
  `CapsetPaper.PartII.Seven.Theorem_8_34_i,
  `CapsetPaper.PartII.Seven.Theorem_8_34_ii,
  `CapsetPaper.PartII.Seven.Theorem_8_34_iii,
  `CapsetPaper.PartII.Seven.Theorem_8_34_iii_partial]

def hypModules : Array Name := #[`CapsetPaper.Hyp.PartI, `CapsetPaper.Hyp.PartII,
  `CapsetPaper.CompHyp.ConeCert, `CapsetPaper.CompHyp.Search4D, `CapsetPaper.CompHyp.B45]

partial def concl (e : Expr) : Expr :=
  match e with
  | .forallE _ _ b _ => concl b
  | .mdata _ b => concl b
  | e => e

partial def binderTypes (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  match e with
  | .forallE _ t b _ => binderTypes b (acc.push t)
  | .mdata _ b => binderTypes b acc
  | _ => acc

elab "#find_proofs" : command => do
  let env ← getEnv
  let modOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let mut stmts : NameSet := {}
  let mut hyps : NameSet := {}
  for (n, ci) in env.constants.map₁.toList do
    if let .defnInfo _ := ci then
      if let some m := modOf n then
        if !n.isInternal && concl ci.type == .sort .zero then
          if stmtModules.contains m || extraStmts.contains n then
            stmts := stmts.insert n
          else if hypModules.contains m then
            hyps := hyps.insert n
            logInfo m!"HYP {n} {m}"
  for n in stmts.toList do
    if let some ci := env.find? n then
      let used := (ci.value?.map (·.getUsedConstants)).getD #[]
      let hs := used.filter fun c => hyps.contains c
      let ss := used.filter fun c => stmts.contains c && c != n
      logInfo m!"STMT {n} {(modOf n).getD `unknown} | {hs.toList} | {ss.toList}"
  for (n, ci) in env.constants.map₁.toList do
    if let .thmInfo _ := ci then
      if n.isInternal then continue
      let c := concl ci.type
      if let some h := c.getAppFn.constName? then
        if stmts.contains h then
          let prem := (binderTypes ci.type).filterMap fun t =>
            match (concl t).getAppFn.constName? with
            | some p => if stmts.contains p || hyps.contains p then some p else none
            | none => none
          -- all Prop-valued explicit premises, pretty-printed
          let pp ← liftTermElabM do
            Meta.forallTelescope ci.type fun xs _ => do
              let mut acc : Array String := #[]
              for x in xs do
                let t ← Meta.inferType x
                if ← Meta.isProp t then
                  let bi ← x.fvarId!.getBinderInfo
                  if !bi.isInstImplicit then
                    acc := acc.push (toString (← Meta.ppExpr t))
              return acc
          let m := (modOf n).getD `unknown
          logInfo m!"PROOF {n} {h} {m} | {prem.toList} | {pp.toList}"

#find_proofs
