module

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Part III (Section 9): definitions

Definitions for Section 9 of the paper ("Odd-cycle complements in the Shannon spectrum"):
odd cycles in the paper's Cayley labeling, their complements, strong products and powers,
independence number, Shannon capacity, separation, windows, profiles, the pair count `F_i`,
the record set of Theorem 9.1, orthant type (Definition 9.9), and Zhu's boxes and skeletons.

Count matrices and their canonical form (Steps 1-4 of Section 9.4) are in
`CapsetPaper.PartIII.CountMatrix`.

## Conventions (paper, Sections 2.5 and 9.2)

* Graphs are finite and simple. `α(G)` is Mathlib's `SimpleGraph.indepNum`, the largest size of an
  independent set (`SimpleGraph.IsIndepSet`).
* The paper writes `q = 2n+1` and uses the labeling in which `C_q` is the Cayley graph of `Z_q`
  with connection set `{±n}` ("Multiplication by `n` maps `{±1}` onto `{±n}` in `Z_q`, so `C_q` is
  the Cayley graph of `Z_q` with connection set `{±n}`. We use this labeling throughout.").
  Here `Cq q` and `Cbar q` are defined in exactly this labeling, with `n = q / 2` (so `n` is the `n`
  of `q = 2n+1` for odd `q`).  The relation to the standard cycle `SimpleGraph.cycleGraph q`
  (connection set `{±1}`) is the in-text fact `Fact_Cq_labeling` in
  `CapsetPaper.PartIII.Statements`: the two graphs are isomorphic (via multiplication by `n`).
* The paper uses the symbols `C_q`, `C̄_q` only for odd `q = 2n+1 ≥ 7`; the definitions below accept
  every `q`, but all statements use them only for odd `q`.
* Coordinates: the paper numbers coordinates `1, …, d`; Lean uses `Fin d = {0, …, d-1}`, so the
  paper's coordinate `i` is Lean's `i - 1`.
* Residues: `ZMod q` with representatives `0, …, q-1` (`ZMod.val`), as in the paper and programs.
-/

@[expose] public section

namespace CapsetPaper.Shannon

open SimpleGraph Finset
open scoped Pointwise

/-! ## Odd cycles in the paper's labeling, complements -/

/-- The paper's `n` for `q = 2n+1`: `half q = q / 2` (floor). -/
abbrev half (q : ℕ) : ℕ := q / 2

/-- The paper's `C_q` (Section 9.2): the Cayley graph of `Z_q` with connection set `{±n}`, where
`q = 2n+1` and `n = q / 2`.  Two vertices `x ≠ y` are adjacent iff `x - y ∈ {n, -n}`.

This is Mathlib's `circulantGraph` on `ZMod q` with jump set `{n, -n}`.  It is isomorphic to the
standard cycle `SimpleGraph.cycleGraph q` (jumps `{±1}`) by multiplication by `n`; see
`Fact_Cq_labeling`. -/
def Cq (q : ℕ) : SimpleGraph (ZMod q) :=
  circulantGraph ({((half q : ℕ) : ZMod q), -((half q : ℕ) : ZMod q)} : Set (ZMod q))

/-- The paper's `C̄_q = \overline{C}_q`: the complement of `C_q` (in the paper's labeling).  Two
distinct vertices are adjacent iff they do NOT differ by `±n`; equivalently (paper, Section 9.2)
"two distinct vertices of `C̄_q` are non-adjacent exactly when they differ by `±n`". -/
def Cbar (q : ℕ) : SimpleGraph (ZMod q) := (Cq q)ᶜ

/-! ## Strong product and strong powers -/

/-- The `d`-th strong power `G^{⊠d}` on the vertex set `V^d = (Fin d → V)`: distinct `x`, `y` are
adjacent iff in every coordinate `i`, `x i = y i` or `x i ~ y i`.  (This is the `d`-fold strong
product `G ⊠ ⋯ ⊠ G` of the paper (Section 2.5), up to the canonical identification of
`V × ⋯ × V` with `Fin d → V`; for `d = 0` it is the one-vertex graph.  The binary strong product
is not defined separately: the paper uses `⊠` only through the powers `G^{⊠d}`.) -/
def strongPow {V : Type*} (G : SimpleGraph V) (d : ℕ) : SimpleGraph (Fin d → V) where
  Adj x y := x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i)
  symm := ⟨fun _ _ ⟨hne, h⟩ =>
    ⟨hne.symm, fun i => (h i).elim (fun e => Or.inl e.symm) (fun a => Or.inr a.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-! ## Shannon capacity -/

/-- The Shannon capacity (paper, Section 2.5): `Θ(G) = sup_d α(G^{⊠d})^{1/d}`, the supremum over
`d ≥ 1` (here `d : ℕ+`), with `α = SimpleGraph.indepNum` and the real power `x ^ (1/d)`.

For a finite graph the family is bounded above by the number of vertices, so the `iSup` in `ℝ`
is the least upper bound. -/
noncomputable def shannonCapacity {V : Type*} (G : SimpleGraph V) : ℝ :=
  ⨆ d : ℕ+, ((strongPow G (d : ℕ)).indepNum : ℝ) ^ ((1 : ℝ) / ((d : ℕ) : ℝ))

/-! ## Separation, nearness, windows, profiles -/

/-- Coordinate `i` *separates* `x, y ∈ Z_q^d` if `x_i - y_i ≡ ±n` (paper, Section 9.2), with
`n = q / 2`. -/
def Separates {q d : ℕ} (i : Fin d) (x y : Fin d → ZMod q) : Prop :=
  x i - y i = ((half q : ℕ) : ZMod q) ∨ x i - y i = -((half q : ℕ) : ZMod q)

/-- `x` and `y` are *near* in coordinate `i` if coordinate `i` does not separate them
(paper, Section 9.2: "Otherwise `x` and `y` are near in coordinate `i`."). -/
def Near {q d : ℕ} (i : Fin d) (x y : Fin d → ZMod q) : Prop := ¬ Separates i x y

instance {q d : ℕ} (i : Fin d) (x y : Fin d → ZMod q) : Decidable (Separates i x y) := by
  unfold Separates; infer_instance

instance {q d : ℕ} (i : Fin d) (x y : Fin d → ZMod q) : Decidable (Near i x y) := by
  unfold Near; infer_instance

/-- The window `{t, t+1, …, t+n-1}` of `n = q / 2` cyclically consecutive residues starting at
`t`. -/
def window (q : ℕ) (t : ZMod q) : Finset (ZMod q) :=
  (Finset.range (half q)).image (fun i : ℕ => t + (i : ZMod q))

/-- A *window* is a set of `n` cyclically consecutive residues (paper, Section 9.2). -/
def IsWindow (q : ℕ) (W : Finset (ZMod q)) : Prop := ∃ t : ZMod q, W = window q t

/-- The *profile* of `P ⊆ Z_q^d` in coordinate `i`: `a_j = |{x ∈ P : x_i = j}|`
(paper, Section 9.2). -/
def profile {q d : ℕ} (P : Finset (Fin d → ZMod q)) (i : Fin d) (j : ZMod q) : ℕ :=
  (P.filter (fun x => x i = j)).card

/-- `F_i(P)`: the number of (unordered) pairs of points of `P` separated by coordinate `i`
(paper, Section 9.2).  A pair is a 2-element subset `{x, y}` of `P`. -/
def sepPairs {q d : ℕ} (P : Finset (Fin d → ZMod q)) (i : Fin d) : ℕ :=
  ((P.powersetCard 2).filter (fun s => ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Separates i x y)).card

/-! ## The record set of Theorem 9.1 (Section 9.3) -/

/-- `g = (3,2,2,1,1) ∈ Z_7^5` (Section 9.3). -/
def gRec : Fin 5 → ZMod 7 := ![3, 2, 2, 1, 1]

/-- The code `C ≤ Z_7^5` "generated by `g`" (Section 9.3): the additive subgroup
`{k g : k ∈ Z_7}` generated by `g`.

Version 2 of the paper calls `C` "the cyclic group generated by `g`" (version 1: "the cyclic code
generated by `g`").  Its proof of Theorem 9.1 ("the six
nonzero multiples of `g` are …", `|P| = 35 = 5 · 7`) shows that `C` is the cyclic group
`⟨g⟩ = {k g}` of order 7; it is not the smallest code closed under cyclic shifts of
coordinates (which would be larger). -/
def CRec : AddSubgroup (Fin 5 → ZMod 7) := AddSubgroup.zmultiples gRec

/-- The five coset representatives
`R = {(0,0,0,0,0), (0,0,1,0,3), (0,0,3,1,0), (0,3,0,0,1), (0,3,2,1,5)}` (Section 9.3). -/
def RRec : Finset (Fin 5 → ZMod 7) :=
  {![0, 0, 0, 0, 0], ![0, 0, 1, 0, 3], ![0, 0, 3, 1, 0], ![0, 3, 0, 0, 1], ![0, 3, 2, 1, 5]}

/-- The record set `P = R + C ⊆ Z_7^5` (Section 9.3, Table 6). -/
def PRec : Set (Fin 5 → ZMod 7) := (RRec : Set (Fin 5 → ZMod 7)) + (CRec : Set (Fin 5 → ZMod 7))

/-! ## Orthant type (Definition 9.9) -/

/-- The orthant `O_c ⊆ Z_q^k` for `c ∈ {0,1}^k` (Definition 9.9): the `x` with
`x_i ∈ {1, …, n}` when `c_i = 0` and `x_i ∈ {n+1, …, 2n}` when `c_i = 1` (residues in
`{0, …, q-1}`, `n = q / 2`). -/
def orthant (q : ℕ) {k : ℕ} (c : Fin k → Fin 2) : Set (Fin k → ZMod q) :=
  {x | ∀ i, (c i = 0 → 1 ≤ (x i).val ∧ (x i).val ≤ half q) ∧
            (c i = 1 → half q + 1 ≤ (x i).val ∧ (x i).val ≤ 2 * half q)}

/-- Definition 9.9: an independent set of `C̄_q^{⊠k}` is of *orthant type* if it has the form
`{0} ∪ {x_c : c ∈ {0,1}^k}` with `x_c ∈ O_c`.  Here `{0,1}^k = (Fin k → Fin 2)`.

`IsOrthantType q k P` includes the independence of `P` in `C̄_q^{⊠k}`. -/
def IsOrthantType (q k : ℕ) (P : Finset (Fin k → ZMod q)) : Prop :=
  (strongPow (Cbar q) k).IsIndepSet (P : Set (Fin k → ZMod q)) ∧
  ∃ x : (Fin k → Fin 2) → (Fin k → ZMod q),
    (∀ c, x c ∈ orthant q c) ∧ (P : Set (Fin k → ZMod q)) = {0} ∪ Set.range x

/-- The conditions (i), (ii) of Section 9.5 on `μ : {0,1}^k → {1,…,n}^k` (values are
natural numbers in `[1, n]`):
(i) every `μ_c` has an entry equal to `n`;
(ii) for all `c ≠ d` there is a coordinate `i` with `c_i ≠ d_i` and `μ_{c,i} + μ_{d,i} ∈ {n, n+1}`.
The paper shows (text before Lemma 9.10) that these say exactly that the orthant-type set
with `x_{c,i} = μ_{c,i}` (`c_i = 0`) and `x_{c,i} = -μ_{c,i}` (`c_i = 1`) is independent. -/
def ZhuMu (n k : ℕ) (μ : (Fin k → Fin 2) → Fin k → ℕ) : Prop :=
  (∀ c i, 1 ≤ μ c i ∧ μ c i ≤ n) ∧
  (∀ c, ∃ i, μ c i = n) ∧
  (∀ c d, c ≠ d → ∃ i, c i ≠ d i ∧ (μ c i + μ d i = n ∨ μ c i + μ d i = n + 1))

/-! ## Zhu's boxes, skeletons, good boxes (Section 9.5, after [Zhu25, Section 2]) -/

/-- Zhu's box `B(n_1, …, n_k) = ∏_i {1, …, 2 n_i} ⊆ ℤ^k`. -/
def zhuBox {k : ℕ} (ns : Fin k → ℕ) : Set (Fin k → ℤ) :=
  {s | ∀ i, 1 ≤ s i ∧ s i ≤ 2 * (ns i : ℤ)}

/-- The boundary of `B(n_1, …, n_k)`: the points of the box with some coordinate `i` equal to `1`
or `2 n_i`. -/
def zhuBoundary {k : ℕ} (ns : Fin k → ℕ) : Set (Fin k → ℤ) :=
  {s | s ∈ zhuBox ns ∧ ∃ i, s i = 1 ∨ s i = 2 * (ns i : ℤ)}

/-- A *skeleton* of `B(n_1, …, n_k)`: a set of `2^k` boundary points, every two (distinct) of
which differ by exactly one in some coordinate. -/
def IsSkeleton {k : ℕ} (ns : Fin k → ℕ) (S : Finset (Fin k → ℤ)) : Prop :=
  S.card = 2 ^ k ∧ (∀ s ∈ S, s ∈ zhuBoundary ns) ∧
  ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∃ i, |s i - t i| = 1

/-- The box `B(n_1, …, n_k)` is *good* if it has a skeleton. -/
def IsGoodBox {k : ℕ} (ns : Fin k → ℕ) : Prop := ∃ S : Finset (Fin k → ℤ), IsSkeleton ns S

/-- The cubical box `B(n^k) = B(n, …, n)` (`k` sides equal to `n`). -/
abbrev cubeSides (n k : ℕ) : Fin k → ℕ := fun _ => n

end CapsetPaper.Shannon
