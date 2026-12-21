module

public import CapsetPaper.Tensor.GraphLemmas

/-!
# Subadditivity of `τ` over edge partitions (Theorem 8.34 (iii))

The paper's proof of Theorem 8.34 (iii): "If `E(G) = E₁ ⊔ E₂`, then `T(G,n)` is the tensor product of
the graph tensors of `(V,E₁)` and `(V,E₂)`, so `τ(G) ≤ τ(V,E₁) + τ(V,E₂)`."

* `rank_tmul_le` — `R(X ⊗ Y) ≤ R(X) R(Y)`.
* `tpow_tmul_le` — `(X ⊗ Y)^{⊗m} ≤ X^{⊗m} ⊗ Y^{⊗m}`.
* `asymptoticRank_tmul_le` — `R̃(X ⊗ Y) ≤ R̃(X) R̃(Y)`.

(In the namespace `CapsetPaper.PartII.Seven`, so that they cannot clash with later additions to the
package's tensor library.)
* `graphTensor_le_tmul` — `T(G,n) ≤ T(G₁,n) ⊗ T(G₂,n)` when the edges of `G` are partitioned into
  those of `G₁` and `G₂`.
* `tau_le_add` — then `τ(G) ≤ τ(G₁) + τ(G₂)`.
-/

@[expose] public section

namespace CapsetPaper.PartII.Seven

open Filter Topology CapsetPaper CapsetPaper.Tensor

universe u

section Semiring

variable {K : Type u} {J : Type}

variable [CommSemiring K] [Fintype J]

/-- `R(X ⊗ Y) ≤ R(X) R(Y)`. -/
theorem rank_tmul_le [Nonempty J] [DecidableEq J] (X Y : Tensor K J) :
    (X.tmul Y).rank ≤ X.rank * Y.rank := by
  obtain ⟨v, hv⟩ := exists_decomp_rank X
  obtain ⟨w, hw⟩ := exists_decomp_rank Y
  refine rank_le_of_hasDecomp ⟨fun s j (x : X.idx j × Y.idx j) =>
    v (finProdFinEquiv.symm s).1 j x.1 * w (finProdFinEquiv.symm s).2 j x.2,
    fun (i : (j : J) → X.idx j × Y.idx j) => ?_⟩
  show X.coeff (fun j => (i j).1) * Y.coeff (fun j => (i j).2) = ∑ s, ∏ j,
    (v (finProdFinEquiv.symm s).1 j (i j).1 * w (finProdFinEquiv.symm s).2 j (i j).2)
  rw [hv, hw, Finset.sum_mul_sum]
  conv_rhs => rw [← Equiv.sum_comp finProdFinEquiv]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Equiv.symm_apply_apply, Finset.prod_mul_distrib]

/-- `(X ⊗ Y)^{⊗m} ≤ X^{⊗m} ⊗ Y^{⊗m}` (regrouping the factors at each party). -/
theorem tpow_tmul_le [DecidableEq J] (X Y : Tensor K J) (m : ℕ) :
    (X.tmul Y).tpow m ≤ (X.tpow m).tmul (Y.tpow m) := by
  refine le_of_maps (X := (X.tmul Y).tpow m) (Y := (X.tpow m).tmul (Y.tpow m))
    (fun j (x : Fin m → X.idx j × Y.idx j) => ((fun t => (x t).1), (fun t => (x t).2)))
    (fun (i : (j : J) → Fin m → X.idx j × Y.idx j) => ?_)
  show ∏ t, (X.coeff (fun j => (i j t).1) * Y.coeff (fun j => (i j t).2)) =
    (∏ t, X.coeff (fun j => (i j t).1)) * ∏ t, Y.coeff (fun j => (i j t).2)
  exact Finset.prod_mul_distrib

/-- `R̃(X ⊗ Y) ≤ R̃(X) R̃(Y)`. -/
theorem asymptoticRank_tmul_le [Nonempty J] [DecidableEq J] (X Y : Tensor K J) :
    (X.tmul Y).asymptoticRank ≤ X.asymptoticRank * Y.asymptoticRank := by
  refine ge_of_tendsto ((tendsto_asymptoticRank X).mul (tendsto_asymptoticRank Y)) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : m ≠ 0 := by omega
  refine (asymptoticRank_le_rpow (X.tmul Y) hm0).trans ?_
  rw [← Real.mul_rpow (Nat.cast_nonneg ((X.tpow m).rank)) (Nat.cast_nonneg ((Y.tpow m).rank))]
  refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  have h1 := rank_mono (tpow_tmul_le X Y m)
  have h2 := rank_tmul_le (X.tpow m) (Y.tpow m)
  exact_mod_cast h1.trans h2

end Semiring

section Graph

variable (K : Type u) [Field K] {V : Type} [Fintype V] [DecidableEq V]

/-- `T(G,n) ≤ T(G₁,n) ⊗ T(G₂,n)` when every edge of `G` is an edge of exactly one of `G₁`, `G₂`. -/
theorem graphTensor_le_tmul (G G₁ G₂ : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (hsup : ∀ u v, G.Adj u v ↔ G₁.Adj u v ∨ G₂.Adj u v)
    (hdis : ∀ u v, G₁.Adj u v → ¬ G₂.Adj u v) (n : ℕ) :
    graphTensor K G n ≤ (graphTensor K G₁ n).tmul (graphTensor K G₂ n) := by
  classical
  have hE : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ G₁.edgeSet ∨ e ∈ G₂.edgeSet := by
    intro e
    induction e using Sym2.ind with
    | h u v => simp only [SimpleGraph.mem_edgeSet]; exact hsup u v
  have hD : ∀ e : Sym2 V, e ∈ G₁.edgeSet → e ∉ G₂.edgeSet := by
    intro e
    induction e using Sym2.ind with
    | h u v => simp only [SimpleGraph.mem_edgeSet]; exact hdis u v
  have h1 : ∀ e : Sym2 V, e ∈ G₁.edgeSet → e ∈ G.edgeSet := fun e h => (hE e).2 (Or.inl h)
  have h2 : ∀ e : Sym2 V, e ∈ G₂.edgeSet → e ∈ G.edgeSet := fun e h => (hE e).2 (Or.inr h)
  refine le_of_maps (X := graphTensor K G n) (Y := (graphTensor K G₁ n).tmul (graphTensor K G₂ n))
    (fun j (x : (e : G.edgeSet) → (Tensor.wire (K := K) e.1 n).idx j) =>
      ((fun e => x ⟨e.1, h1 e.1 e.2⟩), (fun e => x ⟨e.1, h2 e.1 e.2⟩)))
    (fun (i : (j : V) → (e : G.edgeSet) → (Tensor.wire (K := K) e.1 n).idx j) => ?_)
  let f : Sym2 V → K := fun s =>
    if hs : s ∈ G.edgeSet then (Tensor.wire (K := K) s n).coeff (fun j => i j ⟨s, hs⟩) else 1
  show ∏ e : G.edgeSet, (Tensor.wire (K := K) e.1 n).coeff (fun j => i j e) =
    (∏ e : G₁.edgeSet, (Tensor.wire (K := K) e.1 n).coeff (fun j => i j ⟨e.1, h1 e.1 e.2⟩)) *
      ∏ e : G₂.edgeSet, (Tensor.wire (K := K) e.1 n).coeff (fun j => i j ⟨e.1, h2 e.1 e.2⟩)
  have e0 : ∀ e : G.edgeSet, (Tensor.wire (K := K) e.1 n).coeff (fun j => i j e) = f e.1 :=
    fun e => by simp [f, e.2]
  have e1 : ∀ e : G₁.edgeSet,
      (Tensor.wire (K := K) e.1 n).coeff (fun j => i j ⟨e.1, h1 e.1 e.2⟩) = f e.1 :=
    fun e => by simp [f, h1 e.1 e.2]
  have e2 : ∀ e : G₂.edgeSet,
      (Tensor.wire (K := K) e.1 n).coeff (fun j => i j ⟨e.1, h2 e.1 e.2⟩) = f e.1 :=
    fun e => by simp [f, h2 e.1 e.2]
  rw [Fintype.prod_congr _ _ e0, Fintype.prod_congr _ _ e1, Fintype.prod_congr _ _ e2,
    ← Finset.prod_subtype G.edgeFinset (fun e => SimpleGraph.mem_edgeFinset) f,
    ← Finset.prod_subtype G₁.edgeFinset (fun e => SimpleGraph.mem_edgeFinset) f,
    ← Finset.prod_subtype G₂.edgeFinset (fun e => SimpleGraph.mem_edgeFinset) f]
  have hU : G.edgeFinset = G₁.edgeFinset ∪ G₂.edgeFinset := by
    ext e
    rw [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeFinset]
    exact hE e
  have hdisj : Disjoint G₁.edgeFinset G₂.edgeFinset :=
    Finset.disjoint_left.mpr fun e he1 he2 =>
      hD e (SimpleGraph.mem_edgeFinset.mp he1) (SimpleGraph.mem_edgeFinset.mp he2)
  rw [hU, Finset.prod_union hdisj]

/-- **Subadditivity of `τ`** over an edge partition: `τ(G) ≤ τ(G₁) + τ(G₂)`. -/
theorem tau_le_add [Nonempty V] (G G₁ G₂ : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (hsup : ∀ u v, G.Adj u v ↔ G₁.Adj u v ∨ G₂.Adj u v)
    (hdis : ∀ u v, G₁.Adj u v → ¬ G₂.Adj u v) :
    tau K G ≤ tau K G₁ + tau K G₂ := by
  have hG := one_le_asymptoticRank (graphTensor_nonzero K G (show 1 ≤ 2 by norm_num))
  have hG₁ := one_le_asymptoticRank (graphTensor_nonzero K G₁ (show 1 ≤ 2 by norm_num))
  have hG₂ := one_le_asymptoticRank (graphTensor_nonzero K G₂ (show 1 ≤ 2 by norm_num))
  have hmul := Real.logb_mul (b := 2) (ne_of_gt (lt_of_lt_of_le one_pos hG₁))
    (ne_of_gt (lt_of_lt_of_le one_pos hG₂))
  unfold tau
  rw [← hmul]
  refine Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le one_pos hG) ?_
  exact (asymptoticRank_mono (graphTensor_le_tmul K G G₁ G₂ hsup hdis 2)).trans
    (asymptoticRank_tmul_le _ _)

end Graph

end CapsetPaper.PartII.Seven

end
