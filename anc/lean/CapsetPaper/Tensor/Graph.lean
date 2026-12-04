module

public import CapsetPaper.Tensor.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Graph tensors and the exponent `τ(G)`

The paper's §8.1: "For distinct parties `a, b` of a finite set `V` and `q ≥ 1`, the wire
`E_{ab}(q) = Δ_{{a,b}}(q)` is the identity matrix of size `q` shared by `a` and `b`, with
one-dimensional spaces at the other parties.  For a graph `G = (V, E)` we write
`T(G,n) = ⊗_{ab∈E} E_{ab}(n)` (`n ≥ 2`), a tensor on the party set `V`."

§1.2 / §8: "Its asymptotic rank is `n^{τ(G)}` for a graph invariant `τ(G)`".

* `graphTensor K G n` — `T(G,n)`, the tensor product over the edges of `G` of the wires
  `E_e(n)` (`Tensor.bigTmul`).
* `tau K G` — `τ(G)` over the field `K`, defined as `log₂ R̃(T(G,2))`, i.e. by
  `R̃(T(G,2)) = 2^{τ(G)}`.  That `R̃(T(G,n)) = n^{τ(G)}` for every `n ≥ 2` (the paper's
  "In particular `τ(G)` does not depend on `n`") is the statement `TauSpec`, to be proved
  (elementary: `T(G,n)^{⊗m} ≅ T(G,n^m)` and wire restrictions `E(q) ≤ E(q')` for `q ≤ q'`).
-/

@[expose] public section

namespace CapsetPaper

open Tensor

universe u

variable (K : Type u) [Field K] {V : Type} [Fintype V] [DecidableEq V]

/-- The **graph tensor** `T(G,n) = ⊗_{ab∈E} E_{ab}(n)` (the paper's §8.1; [CVZ19graph]): a
tensor on the party set `V`, the tensor product (partywise) of the `n`-dimensional wires along
the edges of `G`. -/
def graphTensor (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) : Tensor K V :=
  Tensor.bigTmul (fun e : G.edgeSet => Tensor.wire e.1 n)

/-- **`τ(G)`** over `K` (the paper's §1.2 and §8.1): the exponent with
`R̃(T(G,n)) = n^{τ(G)}`.  Defined with `n = 2`: `τ(G) = log₂ R̃(T(G,2))`; independence of `n`
is `TauSpec`.  (Form note: the paper writes the defining relation for an arbitrary `n ≥ 2`.) -/
noncomputable def tau (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  Real.logb 2 (graphTensor K G 2).asymptoticRank

/-- Statement (to be proved): `R̃(T(G,n)) = n^{τ(G)}` for every `n ≥ 2` and every graph on a
finite vertex type (the paper's "Its asymptotic rank is `n^{τ(G)}`"). -/
def TauSpec : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ),
    2 ≤ n → (graphTensor K G n).asymptoticRank = (n : ℝ) ^ tau K G

end CapsetPaper

end
