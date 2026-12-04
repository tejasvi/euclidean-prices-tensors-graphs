module

public import CapsetPaper.PartIII.Dimacs

/-!
# The CNF encoding of Zhu's boxes `B(n^k)` (Section 9.5): a Lean copy of `goodbox_mu2.py`

`goodboxCnf n k s fix` is the formula that `shannon/src/goodbox_mu2.py` writes with
`python goodbox_mu2.py n k "s_1 … s_k"` and the environment variables `FIX=<units>` and
`DUMP=<file>` (lines 1-49 of the script), as a `Dimacs.Cnf`: the same variables, the same clauses
in the same order, and the same header `p cnf <top> <number of clauses>`.  `Cnf.toDimacs` prints
it exactly as the script does (lines 45-48), so the text can be compared byte for byte with the
shipped files (`tools/b45/export_b45.lean`, `tools/b45/check_b45_export.sh`).

## Variables (script lines 11-13)

* `M[c][i][v]` (class `c ∈ {0, …, 2^k - 1}`, coordinate `i < k`, value `v ≤ n`) is variable
  `1 + c k (n+1) + i (n+1) + v` ("`μ_{c,i} = v`"; `v = 0` is unused and forced false).  The class
  `c` stands for the vector `(c_0, …, c_{k-1}) ∈ {0,1}^k` of its binary digits.
* then one variable `e` per pair `c < d` and coordinate `i` with `c_i ≠ d_i` (in this order), and
  then the variables of the totalizers.

## Clauses (in order)

1. (lines 15-19) for each class `c` and coordinate `i`: `μ_{c,i}` takes at least one value in
   `1..n`, at most one (all pairs), `M[c][i][0]` is false; then for `c`: condition (i),
   some `μ_{c,i} = n`;
2. (lines 20-27) condition (ii): for each pair `c < d`, for each coordinate `i` with `c_i ≠ d_i`, a
   new variable `e` with the clauses `e ∧ μ_{c,i} = a → μ_{d,i} ∈ {n - a, n + 1 - a}` for
   `a = 1..n`, and then the clause "some `e`";
3. (line 28) `μ_0 = s` (unit clauses);
4. (lines 30-31) the units of `FIX` (`(c, i, v)`: `μ_{c,i} = v`);
5. (lines 32-44) for each class `c ≥ 1`: the totalizers (PySAT `ITotalizer`, upper bound `k`) of
   the literals `μ_{c,i} = v` (`i < k`) for `v = 1..n-1`, and the clauses saying
   `sort(μ_c) ≥_lex s` in terms of the counts `N_v = |{i : μ_{c,i} = v}|`:
   `(N_1, …, N_{n-1}) ≤_lex (cnt_s(1), …, cnt_s(n-1))`.

The totalizer is PySAT's incremental totalizer (`ITotalizer`, `itot_new` in PySAT's
`cardenc/itot.hh`): leaves in a queue; repeatedly the first two trees `a`, `b` are merged into a
node with `|a| + |b|` fresh output variables `o_1, o_2, …` ("at least `j` inputs true"), with the
clauses `b_j → o_j`, then `a_i → o_i`, then `a_i ∧ b_j → o_{i+j}` (`i, j ≥ 1`, in the order `i`
then `j`).  With upper bound `k` equal to the number of inputs no output is truncated, which is the
only case the script uses; `itotUntruncated` implements exactly this case.
-/

@[expose] public section

namespace CapsetPaper.Dimacs

/-- Print a formula in DIMACS exactly as `goodbox_mu2.py` does (lines 46-48):
`p cnf <numVars> <number of clauses>` and then one line `l_1 l_2 … l_m 0` per clause. -/
def Cnf.toDimacs (F : Cnf) : String :=
  s!"p cnf {F.numVars} {F.clauses.length}\n" ++
    String.join (F.clauses.map fun C => " ".intercalate (C.map toString) ++ " 0\n")

end CapsetPaper.Dimacs

namespace CapsetPaper.Shannon.Goodbox

open CapsetPaper.Dimacs

/-! ## PySAT's totalizer, untruncated case -/

/-- The clauses of one totalizer node with outputs `ov` and children outputs `av` (first popped)
and `bv` (second popped), untruncated (`|ov| = |av| + |bv|`), in PySAT's order (`itot_new_ua`):
`[-b_j, o_j]`, then `[-a_i, o_i]`, then `[-a_i, -b_j, o_{i+j}]` for `i = 1..|av|`, `j = 1..|bv|`. -/
def nodeClauses (ov av bv : List Int) : List (List Int) :=
  (bv.zip ov).map (fun p => [-p.1, p.2]) ++
  (av.zip ov).map (fun p => [-p.1, p.2]) ++
  (List.range av.length).flatMap fun i => (List.range bv.length).map fun j =>
    [-(av.getD i 0), -(bv.getD j 0), ov.getD (i + j + 1) 0]

/-- The queue loop of PySAT's totalizer construction: while the queue has at least two trees,
pop `a` and `b`, create a node with `|a| + |b|` fresh variables `top+1, …` and push it at the back.
Returns (outputs of the root, new top, clauses).  `fuel` bounds the number of merges. -/
def itotLoop : ℕ → List (List Int) → ℕ → List (List Int) → List Int × ℕ × List (List Int)
  | 0, q, top, acc => (q.headD [], top, acc)
  | _ + 1, [], top, acc => ([], top, acc)
  | _ + 1, [r], top, acc => (r, top, acc)
  | fuel + 1, a :: b :: rest, top, acc =>
    let m := a.length + b.length
    let ov := (List.range m).map fun j => ((top + 1 + j : ℕ) : Int)
    itotLoop fuel (rest ++ [ov]) (top + m) (acc ++ nodeClauses ov a b)

/-- `ITotalizer(lits, ubound = len(lits), top_id = top)`: returns `(rhs, top_id, clauses)`, where
`rhs[j]` (`j = 0, 1, …`) is the output "at least `j+1` of `lits` are true". -/
def itotUntruncated (lits : List Int) (top : ℕ) : List Int × ℕ × List (List Int) :=
  itotLoop lits.length (lits.map fun l => [l]) top []

/-! ## The generator -/

/-- `M[c][i][v] = 1 + c k (n+1) + i (n+1) + v` (script line 13). -/
def mVar (n k c i v : ℕ) : Int := ((1 + c * (k * (n + 1)) + i * (n + 1) + v : ℕ) : Int)

/-- Part 1 (script lines 15-19): value constraints and condition (i). -/
def partValues (n k : ℕ) : List (List Int) :=
  (List.range (2 ^ k)).flatMap fun c =>
    ((List.range k).flatMap fun i =>
      [(List.range n).map fun v => mVar n k c i (v + 1)] ++
      (((List.range n).flatMap fun a => ((List.range n).filter (a < ·)).map fun b => (a, b)).map
        fun p => [-(mVar n k c i (p.1 + 1)), -(mVar n k c i (p.2 + 1))]) ++
      [[-(mVar n k c i 0)]]) ++
    [(List.range k).map fun i => mVar n k c i n]

/-- The clauses of one pair `c < d` (script lines 21-27), starting at variable `top`: returns
(new top, clauses). -/
def pairClauses (n k c d top : ℕ) : ℕ × List (List Int) :=
  let diff := (List.range k).filter fun i => (Nat.testBit c i != Nat.testBit d i)
  let cls := (List.range diff.length).flatMap fun t =>
    let i := diff.getD t 0
    let e : Int := ((top + 1 + t : ℕ) : Int)
    (List.range n).map fun a =>
      [-e, -(mVar n k c i (a + 1))] ++
        (((List.range n).map (· + 1)).filter fun b => a + 1 + b == n || a + 1 + b == n + 1).map
          fun b => mVar n k d i b
  let es := (List.range diff.length).map fun t => ((top + 1 + t : ℕ) : Int)
  (top + diff.length, cls ++ [es])

/-- All pairs `c < d` of classes, in the order of `itertools.combinations(range(2^k), 2)`. -/
def classPairs (k : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 ^ k)).flatMap fun c => ((List.range (2 ^ k)).filter (c < ·)).map fun d => (c, d)

/-- Part 2 (script lines 20-27): condition (ii); returns (new top, clauses). -/
def partPairs (n k top : ℕ) : ℕ × List (List Int) :=
  (classPairs k).foldl (fun st p =>
    let r := pairClauses n k p.1 p.2 st.1
    (r.1, st.2 ++ r.2)) (top, [])

/-- The lexicographic clauses of one class `c ≥ 1` (script lines 34-44), starting at variable
`top`: totalizers for `v = 1..n-1`, then the clauses of `sort(μ_c) ≥_lex s`.  Returns
(new top, clauses). -/
def lexClauses (n k : ℕ) (s : List ℕ) (c top : ℕ) : ℕ × List (List Int) :=
  -- totalizers for v = 1 .. n-1 (rhs[v] = outputs)
  let tots : ℕ × List (List Int) × List (List Int) :=
    (List.range (n - 1)).foldl (fun st v =>
      let r := itotUntruncated ((List.range k).map fun i => mVar n k c i (v + 1)) st.1
      (r.2.1, st.2.1 ++ r.2.2, st.2.2 ++ [r.1])) (top, [], [])
  let rhs : List (List Int) := tots.2.2
  -- prefix loop (lines 38-44)
  let lex : List Int × List (List Int) :=
    (List.range (n - 1)).foldl (fun st v =>
      let cv := s.count (v + 1)
      let r := rhs.getD v []
      let cl := if cv + 1 ≤ k then [st.1.map (fun p => -p) ++ [-(r.getD cv 0)]] else []
      let pre := if cv = 0 then st.1 else st.1 ++ [r.getD (cv - 1) 0]
      (pre, st.2 ++ cl)) ([], [])
  (tots.1, tots.2.1 ++ lex.2)

/-- The formula of `goodbox_mu2.py n k "s" ` with `FIX = fix` (`fix` lists the units
`(class, coordinate, value)`), as dumped with `DUMP` (script lines 9-49). -/
def goodboxCnf (n k : ℕ) (s : List ℕ) (fix : List (ℕ × ℕ × ℕ)) : Cnf :=
  let top0 := 2 ^ k * (k * (n + 1))
  let p2 := partPairs n k top0
  let fixed := (List.range k).map fun i => [mVar n k 0 i (s.getD i 0)]
  let units := fix.map fun u => [mVar n k u.1 u.2.1 u.2.2]
  let p5 := (List.range (2 ^ k - 1)).foldl (fun st c =>
    let r := lexClauses n k s (c + 1) st.1
    (r.1, st.2 ++ r.2)) (p2.1, [])
  ⟨p5.1, partValues n k ++ p2.2 ++ fixed ++ units ++ p5.2⟩

end CapsetPaper.Shannon.Goodbox
