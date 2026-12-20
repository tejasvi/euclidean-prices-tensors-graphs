module

public import CapsetPaper.PartIII.Stars.Defs

/-!
# Section 9.6: Zhu's expansions and mergeable patterns (definitions, Lemma 9.15)

Boxes and skeletons as in Section 9.5 (`zhuBox`, `IsSkeleton`), here with the coordinates indexed by
an arbitrary finite type `ι`, because Zhu's expansion `E_j` replaces one coordinate by two:
* `InBoxOn ns x`: `x ∈ ∏_i {1, …, 2 n_i}`; `OnBdryAt ns x i`: `x_i ∈ {1, 2 n_i}`;
* `IsSkelOn ns S`: a skeleton (`2^{|ι|}` boundary points, any two of which differ by exactly one
  in some coordinate); for `ι = Fin k` this is `IsSkeleton` (`isSkelOn_fin_iff` in the proofs);
* `IsMergeable ns S P J`: a mergeable pattern of `S` with star set `J`, and `IsCompatFamily`: a
  compatible family of disjoint mergeable patterns, indexed by a type `κ` (text before
  Lemma 9.15);
* `expPt`, `expSet`, `expSides`, `expStars`, `expFamP`, `expFamJ`: the expansion `E_j` of
  Lemma 9.15 (a), with the new coordinates `Sum.inr 0` (side `a + 1`) and `Sum.inr 1` (side `2a`);
* `redPt`, `redSides`: the reduction `D_j` of Lemma 9.15 (b);
* `Lemma_9_15`: Lemma 9.15.
-/

@[expose] public section

namespace CapsetPaper.Shannon

open Finset

section Boxes

variable {ι : Type} [DecidableEq ι]

/-- `x` lies in the box `∏_i {1, …, 2 n_i}`. -/
def InBoxOn (ns : ι → ℕ) (x : ι → ℤ) : Prop := ∀ i, 1 ≤ x i ∧ x i ≤ 2 * (ns i : ℤ)

/-- `x` lies on the boundary of the box in coordinate `i`: `x_i = 1` or `x_i = 2 n_i`. -/
def OnBdryAt (ns : ι → ℕ) (x : ι → ℤ) (i : ι) : Prop := x i = 1 ∨ x i = 2 * (ns i : ℤ)

/-- A skeleton of the box with sides `ns` (Section 9.5): `2^{|ι|}` boundary points, every two of
which differ by exactly one in some coordinate. -/
def IsSkelOn [Fintype ι] (ns : ι → ℕ) (S : Finset (ι → ℤ)) : Prop :=
  S.card = 2 ^ Fintype.card ι ∧ (∀ x ∈ S, InBoxOn ns x ∧ ∃ i, OnBdryAt ns x i) ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i, |x i - y i| = 1

/-- A *mergeable pattern* of `S` with star set `J` (text before Lemma 9.15): a set `P ⊆ S` of
`2^{|J|}` points that agree outside `J`, such that some point of `P` lies on the boundary in a
coordinate outside `J`, and every point of `S \ P` differs by exactly one from every point of `P` in
some coordinate outside `J`. -/
def IsMergeable (ns : ι → ℕ) (S P : Finset (ι → ℤ)) (J : Finset ι) : Prop :=
  P ⊆ S ∧ P.card = 2 ^ J.card ∧ (∀ x ∈ P, ∀ y ∈ P, ∀ i ∉ J, x i = y i) ∧
    (∃ x ∈ P, ∃ i ∉ J, OnBdryAt ns x i) ∧
    ∀ y ∈ S, y ∉ P → ∀ x ∈ P, ∃ i ∉ J, |y i - x i| = 1

/-- A *compatible family* of disjoint mergeable patterns `P k` with star sets `J k`, `k ∈ κ`: any
two members differ by exactly one in a coordinate outside both star sets. -/
def IsCompatFamily {κ : Type} (ns : ι → ℕ) (S : Finset (ι → ℤ)) (P : κ → Finset (ι → ℤ))
    (J : κ → Finset ι) : Prop :=
  (∀ k, IsMergeable ns S (P k) (J k)) ∧ (∀ k l, k ≠ l → Disjoint (P k) (P l)) ∧
    ∀ k l, k ≠ l → ∃ i, i ∉ J k ∧ i ∉ J l ∧ ∀ x ∈ P k, ∀ y ∈ P l, |x i - y i| = 1

/-! ## The expansion `E_j` -/

/-- The coordinates after expanding coordinate `j`: the other coordinates, then two new ones. -/
abbrev ExpCoord (j : ι) : Type := {i : ι // i ≠ j} ⊕ Fin 2

/-- The sides after expanding coordinate `j` of side `a = n_j`: `n_{-j}`, `a + 1`, `2a`. -/
def expSides (ns : ι → ℕ) (j : ι) : ExpCoord j → ℕ
  | Sum.inl i => ns i
  | Sum.inr 0 => ns j + 1
  | Sum.inr 1 => 2 * ns j

/-- The values in the two new coordinates: `(t, 2t)` for `b = false` and `(t + 2, 2t - 1)` for
`b = true`. -/
def expVal : Bool → Fin 2 → ℤ → ℤ
  | false, 0, t => t
  | false, 1, t => 2 * t
  | true, 0, t => t + 2
  | true, 1, t => 2 * t - 1

/-- The two images `(x_{-j}, t, 2t)` (`b = false`) and `(x_{-j}, t + 2, 2t - 1)` (`b = true`) of a
point `x`, where `t = x_j`. -/
def expPt (j : ι) (b : Bool) (x : ι → ℤ) : ExpCoord j → ℤ
  | Sum.inl i => x i
  | Sum.inr s => expVal b s (x j)

/-- `E_j(S)`. -/
def expSet [Fintype ι] (j : ι) (S : Finset (ι → ℤ)) : Finset (ExpCoord j → ℤ) :=
  S.image (expPt j false) ∪ S.image (expPt j true)

/-- The star set of the image of a pattern with star set `J`: `J` if `j ∉ J`, and `J \ {j}`
together with the two new coordinates if `j ∈ J`. -/
def expStars (j : ι) (J : Finset ι) : Finset (ExpCoord j) :=
  (J.subtype (· ≠ j)).map Function.Embedding.inl ∪
    (if j ∈ J then {Sum.inr 0, Sum.inr 1} else ∅)

/-- The index type of the image family: two images of each pattern whose star set avoids `j`,
one image of each other pattern. -/
abbrev ExpIdx {κ : Type} (J : κ → Finset ι) (j : ι) : Type :=
  ({k : κ // j ∉ J k} × Bool) ⊕ {k : κ // j ∈ J k}

/-- The image family under `E_j`: the images of `P` under `x ↦ (x_{-j}, t, 2t)` and
`x ↦ (x_{-j}, t + 2, 2t - 1)` if `j ∉ J(P)`, and `E_j(P)` if `j ∈ J(P)`. -/
def expFamP [Fintype ι] {κ : Type} (P : κ → Finset (ι → ℤ)) (J : κ → Finset ι) (j : ι) :
    ExpIdx J j → Finset (ExpCoord j → ℤ)
  | Sum.inl (k, b) => (P k.1).image (expPt j b)
  | Sum.inr k => expSet j (P k.1)

/-- The star sets of the image family. -/
def expFamJ {κ : Type} (J : κ → Finset ι) (j : ι) : ExpIdx J j → Finset (ExpCoord j)
  | Sum.inl (k, _) => expStars j (J k.1)
  | Sum.inr k => expStars j (J k.1)

/-! ## The reduction `D_j` -/

/-- `v ↦ v - 2` if `v > 2a - 2`, else `v`. -/
def redVal (a : ℕ) (v : ℤ) : ℤ := if 2 * (a : ℤ) - 2 < v then v - 2 else v

/-- `D_j`: replace `x_j` by `x_j - 2` whenever `x_j > 2a - 2`, `a = n_j`. -/
def redPt (ns : ι → ℕ) (j : ι) (x : ι → ℤ) : ι → ℤ := Function.update x j (redVal (ns j) (x j))

/-- The sides after `D_j`: `n_j` replaced by `n_j - 1`. -/
def redSides (ns : ι → ℕ) (j : ι) : ι → ℕ := Function.update ns j (ns j - 1)

end Boxes

/-- **Lemma 9.15** (label `sh:lem:chain`):

"Let $S$ be a skeleton of $B(n_1,\dots,n_k)$ with a compatible family $\mathcal P$ of mergeable
patterns, and let $a=n_j$.
(a) Let $E_j(S)$ consist of the points $(x_{-j},t,2t)$ and $(x_{-j},t+2,2t-1)$ for $x\in S$ and
$t=x_j$, where $x_{-j}$ omits coordinate $j$. Then $E_j(S)$ is a skeleton of the box with sides
$n_{-j},a+1,2a$. The images of a pattern $P\in\mathcal P$ with star set $J$ form two mergeable
patterns with star set $J$ if $j\notin J$, and one mergeable pattern with star set
$J\setminus\{j\}$ together with the two new coordinates if $j\in J$. These patterns form a
compatible family.
(b) If $a\ge2$, let $D_j(S)$ be obtained by replacing $x_j$ with $x_j-2$ whenever $x_j>2a-2$. Then
$D_j(S)$ is a skeleton of the box with $n_j$ replaced by $a-1$, and the images of the members of
$\mathcal P$ form a compatible family with the same star sets."

Formal reading: the coordinates form a finite type `ι` (the paper's `{1, …, k}` is `ι = Fin k`),
and the family is indexed by a type `κ`. In (a) the new coordinates are `Sum.inr 0` (side `a + 1`)
and `Sum.inr 1` (side `2a`), and the image family is `expFamP`, `expFamJ`, indexed by `ExpIdx`.
In (b) the members of the image family are the images `D_j(P)`, with the same star sets. -/
def Lemma_9_15 : Prop :=
  (∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] (ns : ι → ℕ) (S : Finset (ι → ℤ))
      (P : κ → Finset (ι → ℤ)) (J : κ → Finset ι) (j : ι),
    IsSkelOn ns S → IsCompatFamily ns S P J →
      IsSkelOn (expSides ns j) (expSet j S) ∧
        IsCompatFamily (expSides ns j) (expSet j S) (expFamP P J j) (expFamJ J j)) ∧
  (∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] (ns : ι → ℕ) (S : Finset (ι → ℤ))
      (P : κ → Finset (ι → ℤ)) (J : κ → Finset ι) (j : ι),
    2 ≤ ns j → IsSkelOn ns S → IsCompatFamily ns S P J →
      IsSkelOn (redSides ns j) (S.image (redPt ns j)) ∧
        IsCompatFamily (redSides ns j) (S.image (redPt ns j)) (fun k => (P k).image (redPt ns j))
          J)

end CapsetPaper.Shannon
