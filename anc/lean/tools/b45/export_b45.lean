import CapsetPaper.CompHyp.B45
/-! Export the 71 formulas `Cnf.toDimacs (b45Formula p)` to `tools/b45/export/<id>.cnf` (compiled
evaluation).  Run it through `tools/b45/check_b45_export.sh`, which re-extracts the shipped archive,
runs this file, and compares the exports with the archive and with the hashes of
`lrat_certificates.txt`. -/
open CapsetPaper CapsetPaper.Shannon CapsetPaper.Dimacs
#eval show IO Unit from do
  for p in b45Params do
    IO.FS.writeFile s!"tools/b45/export/{p.id}.cnf" (b45Formula p).toDimacs
  IO.println s!"exported {b45Params.length} formulas"

/-! Second check (semantic level): parse each shipped file (extracted to
`tools/b45/cnf_extract/b45_cnfs/<id>.cnf`) with `Dimacs.parseDimacs` and compare the clause list
and the number of variables with `b45Formula p`. -/
#eval show IO Unit from do
  let mut ok := 0
  for p in b45Params do
    let txt ← IO.FS.readFile s!"tools/b45/cnf_extract/b45_cnfs/{p.id}.cnf"
    match parseDimacs txt with
    | some F =>
      if F.numVars == (b45Formula p).numVars && F.clauses == (b45Formula p).clauses then ok := ok + 1
      else IO.println s!"DIFFERENT {p.id}"
    | none => IO.println s!"PARSE FAILURE {p.id}"
  IO.println s!"parsed and equal: {ok} of {b45Params.length}"
