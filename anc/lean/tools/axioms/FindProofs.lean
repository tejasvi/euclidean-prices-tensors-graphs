import CapsetPaper
import CapsetPaper.PartI.Proof.All

/-!
List the frozen statements and every theorem whose conclusion is one of them, with the statements
and hypotheses among its premises.  Output lines (to standard output, run with
`lake env lean tools/axioms/FindProofs.lean`):
`STMT <name> <module> | <hypotheses> | <statements>`, `HYP <name> <module>`,
`PROOF <thm> <stmt> <module> | <statement premises> | <all propositional premises>`.
Read by `gen_allchecks.py`, `gen_typecheck.py` and `gen_readme_table.py`.
-/

open Lean Meta Elab Command

def stmtModules : Array Name := #[`CapsetPaper.PartI.Statements, `CapsetPaper.PartII.Statements,
  `CapsetPaper.PartIII.Statements, `CapsetPaper.Metric.Library, `CapsetPaper.Spectral.Point,
  `CapsetPaper.Spectral.MeanWidth, `CapsetPaper.Tensor.Basic,
  `CapsetPaper.PartII.Colour.Statements]

/-- frozen statements that live outside the statement files above (the last two are the
statements added in version 2 of the paper, in `PartII/PropLStatement.lean` and `PartII/Conj103.lean`) -/
def extraStmts : Array Name := #[`CapsetPaper.Geom.CAT0_iff_comparison, `CapsetPaper.TauSpec,
  `CapsetPaper.PartII.Proposition_L, `CapsetPaper.PartII.Conj_10_3_evidence]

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
