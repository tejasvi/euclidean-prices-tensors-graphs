module

public import CapsetPaper.PartII.Prop84

/-!
# Restricting to a vertex subset containing all edges

For `S ⊆ V` containing every non-isolated vertex of `G`, and the induced graph `G'` on `S`:
* `edgeSum_restrict`: `∑_{E(G)} d = ∑_{E(G')} d|_S`;
* `Cq_restrict_le`: `C(d|_S) ≤ C(d)`;
* `L_restrict`: `L(G) = L(G')`.
Used for graphs with isolated vertices (Corollary 8.7).
-/

@[expose] public section

namespace CapsetPaper.PartII

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `C(d|_p) ≤ C(d)` (a probability vector on `{v // p v}` extends by zero). -/
theorem Cq_restrict_le (p : V → Prop) [DecidablePred p] {d : V → V → ℝ} (hd : IsPseudometric d) :
    Cq (fun a b : {v // p v} => d a b) ≤ Cq d := by
  classical
  rcases isEmpty_or_nonempty {v // p v} with hS | hS
  · have : probVec {v // p v} = ∅ := by
      ext w; simp [probVec]
    unfold Cq
    rw [this, Set.image_empty, Real.sSup_empty, mul_zero]
    exact Cq_nonneg hd.nonneg
  refine Cq_le_of_forall fun w hw => ?_
  let w' : V → ℝ := fun v => if h : p v then w ⟨v, h⟩ else 0
  have hsum : ∀ f : V → ℝ, (∀ v, ¬ p v → f v = 0) → ∑ v, f v = ∑ a : {v // p v}, f a := by
    intro f hf
    rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rfl
    · exact hf v h
  have hw' : w' ∈ probVec V := by
    refine ⟨fun v => ?_, ?_⟩
    · simp only [w']; split_ifs <;> simp [hw.1]
    · rw [← hw.2, hsum w' (fun v hv => by simp [w', hv])]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [w', v.2]
  have h := le_Cq d hw'
  have e : ∑ u, ∑ v, w' u * w' v * d u v = ∑ a : {v // p v}, ∑ b : {v // p v}, w a * w b * d a b := by
    rw [hsum _ (fun u hu => by
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [w', hu])]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsum _ (fun v hv => by simp [w', hv])]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [w', a.2, b.2]
  rw [e] at h
  exact h

section Induce

variable (G : SimpleGraph V) [DecidableRel G.Adj]

instance : DecidablePred (· ∈ nonIsolated G) := fun v =>
  inferInstanceAs (Decidable (∃ w, G.Adj v w))

/-- The graph on the non-isolated vertices. -/
abbrev G' : SimpleGraph (nonIsolated G) := G.induce (nonIsolated G)

instance : DecidableRel (G' G).Adj := fun a b => inferInstanceAs (Decidable (G.Adj a b))

omit [DecidableEq V] in
/-- Edges of `G'` are the edges of `G`. -/
theorem map_edgeFinset_G' :
    (G' G).edgeFinset.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ =
      G.edgeFinset := by
  ext e
  simp only [Finset.mem_map, SimpleGraph.mem_edgeFinset, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | h a b => simpa using he'
  · intro he
    induction e using Sym2.ind with
    | h a b =>
      refine ⟨s(⟨a, b, he⟩, ⟨b, a, he.symm⟩), ?_, rfl⟩
      simpa using he

omit [DecidableEq V] in
theorem edgeSum_G' (d : V → V → ℝ) :
    edgeSum (G' G) (fun a b => d a b) = edgeSum G d := by
  unfold edgeSum
  rw [← map_edgeFinset_G' G, Finset.sum_map]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | h a b => rfl

omit [DecidableEq V] in
theorem crossWeight_G' (π : V → Fin 3) (i j : Fin 3) :
    crossWeight (G' G) (fun a => π a) i j = crossWeight G π i j := by
  unfold crossWeight
  rw [← map_edgeFinset_G' G, Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro e _
  induction e using Sym2.ind with
  | h a b => simp [Function.comp]

theorem L_G' : L (G' G) = L G := by
  apply le_antisymm
  · unfold L
    refine Finset.sup'_le _ _ fun π' _ => ?_
    let π : V → Fin 3 := fun v => if h : v ∈ nonIsolated G then π' ⟨v, h⟩ else 0
    have hπ : (fun a : nonIsolated G => π a) = π' := by
      funext a; simp [π, a.2]
    have h := le_L G π
    rw [← crossWeight_G' G π, ← crossWeight_G' G π, ← crossWeight_G' G π, hπ] at h
    exact h
  · unfold L
    refine Finset.sup'_le _ _ fun π _ => ?_
    have h := le_L (G' G) (fun a => π a)
    rw [crossWeight_G', crossWeight_G', crossWeight_G'] at h
    exact h

end Induce

end CapsetPaper.PartII

end
