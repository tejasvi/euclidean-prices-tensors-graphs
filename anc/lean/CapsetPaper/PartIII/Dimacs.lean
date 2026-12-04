module

public import Mathlib.Data.Int.Basic

/-!
# CNF formulas and the DIMACS text format

Semantics of propositional formulas in conjunctive normal form (used by the computational
hypothesis `B45Unsat`, `CapsetPaper.CompHyp.B45`, which is stated on the formulas produced by
`CapsetPaper.PartIII.GoodboxCnf`), and a parser for the DIMACS CNF text format.  The parser is not
used by any statement; it serves the reproducibility check `tools/b45/export_b45.lean`, which
parses the 71 shipped DIMACS files and compares them with the generated formulas.

* A *literal* is a nonzero integer: `v > 0` stands for the variable `v`, `-v` for its negation.
* A *clause* is a list of literals (a disjunction); a *formula* is a list of clauses
  (a conjunction).
* An assignment `τ : ℕ → Bool` satisfies the literal `l` if `l > 0` and `τ |l| = true`, or
  `l < 0` and `τ |l| = false`.

The DIMACS format (as written by `goodbox_mu2.py` with `DUMP=<file>`, lines 45-48): an optional
block of comment lines starting with `c`, a header line `p cnf V C`, and then the clauses, each a
sequence of nonzero integers terminated by `0`, separated by whitespace (the files have one clause
per line).  `parseDimacs` is strict: it fails (returns `none`) unless the header is exactly
`p cnf V C`, every other token is an integer, the last clause is terminated by `0`, the number of
clauses is `C`, and every literal is nonzero with variable at most `V`.
-/

@[expose] public section

namespace CapsetPaper.Dimacs

/-- A CNF formula: the declared number of variables and the list of clauses. -/
structure Cnf where
  numVars : ℕ
  clauses : List (List Int)

/-- The assignment `τ` satisfies the literal `l` (`l > 0`: variable `l` true; `l < 0`: variable
`-l` false; the literal `0` is never satisfied). -/
def LitHolds (τ : ℕ → Bool) (l : Int) : Prop :=
  (0 < l ∧ τ l.natAbs = true) ∨ (l < 0 ∧ τ l.natAbs = false)

/-- `τ` satisfies every clause of `F` (each clause has a satisfied literal). -/
def Cnf.Holds (F : Cnf) (τ : ℕ → Bool) : Prop := ∀ C ∈ F.clauses, ∃ l ∈ C, LitHolds τ l

/-- `F` is satisfiable. -/
def Cnf.Satisfiable (F : Cnf) : Prop := ∃ τ : ℕ → Bool, F.Holds τ

/-! ## Parser -/

/-- Whitespace characters of the format: space, tab, carriage return, newline. -/
def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

/-- Split a character list at the characters satisfying `p` (the separators are dropped, empty
pieces are kept).  `cur` is the current piece (reversed), `acc` the finished pieces (reversed). -/
def splitByAux (p : Char → Bool) : List Char → List Char → List (List Char) → List (List Char)
  | [], cur, acc => (cur.reverse :: acc).reverse
  | c :: cs, cur, acc =>
    if p c then splitByAux p cs [] (cur.reverse :: acc) else splitByAux p cs (c :: cur) acc

/-- Split a character list at the characters satisfying `p` (empty pieces are kept). -/
def splitBy (p : Char → Bool) (cs : List Char) : List (List Char) := splitByAux p cs [] []

/-- The whitespace-separated words of a character list (the nonempty pieces between whitespace
characters, in order). -/
def words (cs : List Char) : List (List Char) := (splitBy isWs cs).filter fun w => !w.isEmpty

/-- The value of a nonempty list of decimal digits. -/
def natOfDigits : List Char → Option ℕ
  | [] => none
  | cs => cs.foldl (fun acc c => acc.bind fun n =>
      if c.isDigit then some (10 * n + (c.toNat - '0'.toNat)) else none) (some 0)

/-- An integer token: an optional `-` followed by decimal digits. -/
def intOfToken : List Char → Option Int
  | '-' :: cs => (natOfDigits cs).map fun n => -(n : Int)
  | cs => (natOfDigits cs).map fun n => (n : Int)

/-- Group a list of integers into clauses terminated by `0`; fails if the last clause is not
terminated.  `cur` is the current clause (reversed), `acc` the finished clauses (reversed). -/
def clausesAux : List Int → List Int → List (List Int) → Option (List (List Int))
  | [], [], acc => some acc.reverse
  | [], _ :: _, _ => none
  | l :: ls, cur, acc =>
    if l == 0 then clausesAux ls [] (cur.reverse :: acc) else clausesAux ls (l :: cur) acc

/-- Parse a DIMACS CNF text.  Comment lines (first character `c`) are dropped; the first remaining
line must be the header `p cnf V C`; all remaining tokens must be integers forming `C` clauses,
each terminated by `0`, with literals `l ≠ 0`, `|l| ≤ V`. -/
def parseDimacs (s : String) : Option Cnf :=
  let ls := (splitBy (· == '\n') s.toList).filter fun l => l.head? != some 'c'
  match ls with
  | [] => none
  | hd :: body =>
    match words hd with
    | [['p'], ['c', 'n', 'f'], v, c] =>
      match natOfDigits v, natOfDigits c, (body.flatMap words).mapM intOfToken with
      | some nv, some nc, some ints =>
        match clausesAux ints [] [] with
        | some cls =>
          if cls.length = nc ∧ cls.all (fun C => C.all fun l => l != 0 && l.natAbs ≤ nv) then
            some ⟨nv, cls⟩
          else none
        | none => none
      | _, _, _ => none
    | _ => none

end CapsetPaper.Dimacs
