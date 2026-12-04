module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Sym.Sym2

/-!
# Tensors on a finite set of parties

The paper's §2.1 (following [E, §2.1]): "Fix a field `𝕜` and a finite set `J` of parties.  A
tensor on `J` has one finite-dimensional vector space at each party.  We write `X ≤ Y` if local
linear maps take `Y` to `X` (restriction).  Direct sum `⊕` and tensor product `⊗` are taken
partywise, and `⟨r⟩ = ∑_{s=1}^r ⊗_{j∈J} e_s` is the unit tensor of size `r`."

[E, §2.1] says "We use bases throughout", so a tensor is a coefficient array: a finite local
basis (index type) `idx j` at each party `j` and a coefficient `coeff i ∈ K` for every choice
`i = (i_j)_j` of basis indices.

* `Tensor K J` — tensors on the party set `J` over `K` (local index types in `Type`).
* `X ≤ Y` (`Tensor.Restricts`) — restriction; `X.tmul Y` — tensor product (factors grouped at
  each party); `X.dsum Y` — direct sum (separate blocks at each party); `unit r` — `⟨r⟩`.
* `T.tpow m` — `T^{⊗m}`; `bigTmul` — the tensor product of a finite family.
* `T.group x` — the tensor on `J` obtained from a tensor `T` with legs `ι` by placing leg `i`
  at party `x i` and grouping the legs at each party ([E, §2.2] "placement").
* `T.extendTrivial` — the tensor on `J ∪ {p}` (`Option J`, `p = none`) with a trivial
  (one-dimensional) leg at the new party `p` ([E, §3.1], the embedding `ι`).
* `T.map f` — coefficientwise image (scalar extension along a field embedding).
* `diag P q` — `Δ_S(q)` for `S = {j | P j}`: one `q`-valued label shared by the parties of `S`,
  one-dimensional spaces elsewhere; `wire e q` — the wire `E_{ab}(q) = Δ_{{a,b}}(q)` for
  `e = s(a, b)`.
* `rank`, `flatRank`, `localRank`, `asymptoticRank` — tensor rank `R`, flattening ranks,
  local ranks `r_j` and the asymptotic rank `R̃`.
* `mmTensor i j k` — the matrix multiplication tensor whose three wires have dimensions
  `i, j, k`.
* `zariskiClosure` — Zariski closure in a fixed coordinate space (a fixed tensor format).

Conventions.  Parties and legs are types in `Type` (with `Fintype` where needed); every
construction is the literal coefficient formula.  Where the paper identifies isomorphic tensors
(e.g. `T(G,n)^{⊗m} ≅ T(G,n^m)`), the Lean objects are restriction-equivalent, which is all that
spectral points and ranks see.
-/

@[expose] public section

namespace CapsetPaper

universe u

/-- A **tensor on the party set `J`** over `K` (the paper's §2.1, [E, §2.1]): a finite local
basis `idx j` at every party `j` (so the local space at `j` is `K^{idx j}`) and the coefficient
array `coeff : (∏_j idx j) → K`.  A tensor with *legs* `ι` (a tensor with one index for each
`i ∈ ι`, as in a placement) is the same thing as a `Tensor K ι`. -/
structure Tensor (K : Type u) (J : Type) : Type (max u 1) where
  /-- the local basis (index type) at party `j` -/
  idx : J → Type
  /-- local bases are finite -/
  [fintype : ∀ j, Fintype (idx j)]
  /-- the coefficient array -/
  coeff : ((j : J) → idx j) → K

attribute [instance] Tensor.fintype

namespace Tensor

variable {K : Type u} {J : Type}

/-- `T` is **nonzero**: some coefficient is nonzero. -/
def Nonzero [Zero K] (T : Tensor K J) : Prop := ∃ i, T.coeff i ≠ 0

/-- The tensor with given local dimensions `n j` (local bases `Fin (n j)`) and coefficient array
`c`: an element of `⊗_j K^{n j}`. -/
def ofArray (n : J → ℕ) (c : ((j : J) → Fin (n j)) → K) : Tensor K J where
  idx j := Fin (n j)
  coeff := c

/-- **Restriction** `X ≤ Y` (the paper's §2.1, [E, §2.1]): local linear maps `A_j : K^{Y.idx j} →
K^{X.idx j}`, one at each party, take `Y` to `X`:
`X_i = ∑_{i'} (∏_j (A_j)_{i_j, i'_j}) Y_{i'}`. -/
def Restricts [CommSemiring K] [Fintype J] [DecidableEq J] (X Y : Tensor K J) : Prop :=
  ∃ A : (j : J) → Matrix (X.idx j) (Y.idx j) K,
    ∀ i : (j : J) → X.idx j,
      X.coeff i = ∑ i' : (j : J) → Y.idx j, (∏ j, A j (i j) (i' j)) * Y.coeff i'

/-- `X ≤ Y` is restriction (`Y` restricts to `X`). -/
instance [CommSemiring K] [Fintype J] [DecidableEq J] : LE (Tensor K J) := ⟨Restricts⟩

/-- **Tensor product** `X ⊗ Y`, taken partywise: the local basis at `j` is `X.idx j × Y.idx j`
(the corresponding factors are grouped at each party) and
`(X ⊗ Y)_{(i,i')} = X_i Y_{i'}`. -/
def tmul [Mul K] (X Y : Tensor K J) : Tensor K J where
  idx j := X.idx j × Y.idx j
  coeff i := X.coeff (fun j => (i j).1) * Y.coeff (fun j => (i j).2)

/-- **Direct sum** `X ⊕ Y`, taken partywise: the local basis at `j` is `X.idx j ⊕ Y.idx j`, and
the two summands occupy separate blocks: the coefficient at `i` is `X_a` if `i = (inl a_j)_j`,
`Y_b` if `i = (inr b_j)_j`, and `0` otherwise.  (For `J = ∅` both cases occur at the unique
index and the coefficient is `X_∅ + Y_∅`, the sum of the two scalars.) -/
noncomputable def dsum [AddMonoid K] (X Y : Tensor K J) : Tensor K J where
  idx j := X.idx j ⊕ Y.idx j
  coeff i := by
    classical
    exact (if h : ∀ j, (i j).isLeft then X.coeff (fun j => (i j).getLeft (h j)) else 0) +
      (if h : ∀ j, (i j).isRight then Y.coeff (fun j => (i j).getRight (h j)) else 0)

/-- The **unit tensor** `⟨r⟩ = ∑_{s=1}^r ⊗_{j∈J} e_s` (the paper's §2.1; [E]'s `Δ_J(r)`):
local bases `Fin r`, coefficient `∑_s ∏_j [i_j = s]`. -/
def unit [CommSemiring K] [Fintype J] (r : ℕ) : Tensor K J where
  idx _ := Fin r
  coeff i := ∑ s : Fin r, ∏ j, if i j = s then (1 : K) else 0

/-- The **tensor power** `T^{⊗m}`: the `m`-fold tensor product with the factors grouped at each
party; local basis `Fin m → T.idx j`, coefficient `∏_{k<m} T_{(i_j k)_j}`.  (`T^{⊗0}` has
one-element local bases and coefficient `1`.) -/
def tpow [CommMonoid K] (T : Tensor K J) (m : ℕ) : Tensor K J where
  idx j := Fin m → T.idx j
  coeff i := ∏ k : Fin m, T.coeff (fun j => i j k)

/-- The **tensor product of a finite family** `⊗_{e∈E} T_e`, taken partywise: local basis
`∏_e (T e).idx j`, coefficient `∏_e (T e)_{(i_j e)_j}`. -/
def bigTmul [CommMonoid K] {E : Type} [Fintype E] [DecidableEq E] (T : E → Tensor K J) :
    Tensor K J where
  idx j := (e : E) → (T e).idx j
  coeff i := ∏ e, (T e).coeff (fun j => i j e)

/-- **Placement** ([E, §2.2]): a tensor `T` with legs `ι`, leg `i` placed at the party `x i`;
"we group the indices at each party".  The local basis at `j` is the product of the bases of
the legs placed at `j` (one-element if there are none). -/
def group {ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq J] (T : Tensor K ι) (x : ι → J) :
    Tensor K J where
  idx j := (i : {i : ι // x i = j}) → T.idx i.1
  coeff g := T.coeff (fun i => g (x i) ⟨i, rfl⟩)

/-- The **trivial extension** to the party set `J ∪ {p}` (`Option J`, with `p = none`): a
one-element local basis at the new party `p` ("old tensors embedded by the trivial leg at `p`",
[E, §3.1]). -/
def extendTrivial (T : Tensor K J) : Tensor K (Option J) where
  idx o := match o with
    | none => Unit
    | some j => T.idx j
  fintype o := match o with
    | none => inferInstanceAs (Fintype Unit)
    | some j => inferInstanceAs (Fintype (T.idx j))
  coeff i := T.coeff (fun j => i (some j))

/-- Coefficientwise image of a tensor under `f : K → K'` (for a field embedding `k → K`, the
same tensor regarded over `K`). -/
def map {K' : Type*} (f : K → K') (T : Tensor K J) : Tensor K' J where
  idx := T.idx
  coeff i := f (T.coeff i)

/-- The **shared label** `Δ_S(q)` for `S = {j | P j}` (the paper's §2.2, [E, §2.2]): "the tensor
sharing one `q`-valued label among the parties in `S`, with one-dimensional spaces elsewhere".
Local basis `Fin q` at the parties of `S` and `Fin 1` elsewhere; coefficient
`∑_{s<q} ∏_{j∈S} [i_j = s]`.  -/
def diag [CommSemiring K] [Fintype J] (P : J → Prop) [DecidablePred P] (q : ℕ) : Tensor K J where
  idx j := Fin (if P j then q else 1)
  coeff i := ∑ s : Fin q, ∏ j, if P j then (if ((i j : ℕ) = (s : ℕ)) then (1 : K) else 0) else 1

/-- The **wire** `E_{ab}(q) = Δ_{{a,b}}(q)` for `e = s(a, b)` (the paper's §8.1, [E, §2.2]): the
identity matrix of size `q` shared by `a` and `b`, one-dimensional spaces elsewhere.  (For
`a = b` it is a nonzero local vector, as in [E, §2.2].) -/
def wire [CommSemiring K] [Fintype J] [DecidableEq J] (e : Sym2 J) (q : ℕ) : Tensor K J :=
  diag (· ∈ e) q

/-- A tensor is **simple** (rank at most one): `T = ⊗_j v_j`. -/
def IsSimple [CommMonoid K] [Fintype J] (T : Tensor K J) : Prop :=
  ∃ v : (j : J) → T.idx j → K, ∀ i, T.coeff i = ∏ j, v j (i j)

/-- **Tensor rank** `R(T)`: the least number of simple tensors with sum `T`. -/
noncomputable def rank [CommSemiring K] [Fintype J] (T : Tensor K J) : ℕ :=
  sInf {r : ℕ | ∃ v : Fin r → (j : J) → T.idx j → K, ∀ i, T.coeff i = ∑ s, ∏ j, v s j (i j)}

/-- The **flattening** of `T` along the cut `(A, J ∖ A)`: the matrix with rows indexed by the
basis indices at the parties of `A` and columns by those at the other parties. -/
def flatten [DecidableEq J] (A : Finset J) (T : Tensor K J) :
    Matrix ((j : A) → T.idx j) ((j : {j // j ∉ A}) → T.idx j) K :=
  fun a b => T.coeff (fun j => if h : j ∈ A then a ⟨j, h⟩ else b ⟨j, h⟩)

/-- The **flattening rank** along the cut `(A, J ∖ A)`: the rank of `T.flatten A`. -/
noncomputable def flatRank [Field K] [Fintype J] [DecidableEq J] (A : Finset J) (T : Tensor K J) :
    ℕ :=
  (T.flatten A).rank

/-- The **local rank** `r_j(T)`: the rank of the flattening separating party `j` from the
others (the paper's §1: "the ranks of the three flattenings"). -/
noncomputable def localRank [Field K] [Fintype J] [DecidableEq J] (j : J) (T : Tensor K J) : ℕ :=
  T.flatRank {j}

/-- The **asymptotic rank** `R̃(T)`.  The paper (§1) defines `R̃(T) = lim_{m→∞} R(T^{⊗m})^{1/m}`,
"the limit exists by submultiplicativity".  Following Fekete's lemma in the submultiplicative
form of Mathlib (`Submultiplicative.lim`, same formula), we define `R̃(T)` as the infimum
`inf_{m ≥ 1} R(T^{⊗m})^{1/m}`; that the sequence converges to it is the statement
`AsymptoticRankIsLimit` below, to be proved (it is a form difference only). -/
noncomputable def asymptoticRank [CommSemiring K] [Fintype J] (T : Tensor K J) : ℝ :=
  sInf ((fun m : ℕ => ((T.tpow m).rank : ℝ) ^ ((m : ℝ)⁻¹)) '' Set.Ici 1)

/-- Statement (to be proved; Fekete's lemma): `R(T^{⊗m})^{1/m} → R̃(T)` for every tensor on a
nonempty party set, i.e. `R̃` as defined above is the paper's limit.  The empty party set is
excluded: there tensors are scalars and the "simple tensors" are the empty products `1`, so
`R(c) = min {r | (r : K) = c}` (`0` if there is none); for `c = −1` over `ℚ` the sequence
`R(c^m)^{1/m}` alternates between `0` and `1` and has no limit.  No numbered result uses the empty
party set (the paper's party sets have at least two parties). -/
def AsymptoticRankIsLimit (K : Type u) [CommSemiring K] (J : Type) [Fintype J] [Nonempty J] :
    Prop :=
  ∀ T : Tensor K J, Filter.Tendsto (fun m : ℕ => ((T.tpow m).rank : ℝ) ^ ((m : ℝ)⁻¹))
    Filter.atTop (nhds T.asymptoticRank)

/-- The **matrix multiplication tensor whose three wires have dimensions `i, j, k`**: the tensor
on three parties `0, 1, 2` given by `E_{01}(i) ⊗ E_{02}(j) ⊗ E_{12}(k)` (the paper's (H13)
and proof of Proposition 8.2).  `mmTensor n n n` is the tensor `T_n` of `n × n` matrix
multiplication (H12). -/
def mmTensor [CommSemiring K] (i j k : ℕ) : Tensor K (Fin 3) :=
  ((wire s(0, 1) i).tmul (wire s(0, 2) j)).tmul (wire s(1, 2) k)

end Tensor

/-- **Zariski closure** of a set `A` of points of the coordinate space `K^ι` (a fixed tensor
format is the coordinate space `K^{∏_j Fin (n j)}`): the points at which every polynomial in the
coordinates that vanishes on `A` also vanishes (same form as Paper I's `matZariskiClosure`). -/
def zariskiClosure {K : Type u} [CommSemiring K] {ι : Type*} (A : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ p : MvPolynomial ι K, (∀ a ∈ A, MvPolynomial.eval a p = 0) → MvPolynomial.eval x p = 0}

end CapsetPaper

end
