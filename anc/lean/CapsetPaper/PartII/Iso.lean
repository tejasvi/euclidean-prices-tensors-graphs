module

public import CapsetPaper.PartII.Lemmas

/-!
# Invariance under graph isomorphisms, and bipartite graphs

* `edgeSum_iso`, `Cq_equiv`, `L_iso` — `∑_E d`, `C(d)` and `L(G)` are invariant under graph
  isomorphisms (relabelling the pseudometric).
* `ineq_of_iso` — the inequality `∑_E d ≤ L(G) C(d)` transfers along isomorphisms.
* `bound_of_colouring` — a graph with a proper 2-colouring satisfies `∑_E d ≤ L(G) C(d)` for every
  pseudometric (`d(u,v) ≤ C(d)` and `L(G) ≥ |E|`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace CapsetPaper.PartII

open Finset

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem IsPseudometric.comp {d : W → W → ℝ} (hd : IsPseudometric d) (f : V → W) :
    IsPseudometric (fun a b => d (f a) (f b)) :=
  ⟨fun _ => hd.self_eq_zero _, fun _ _ => hd.symm _ _, fun _ _ _ => hd.triangle _ _ _⟩

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem IsPtolemaic.comp {d : W → W → ℝ} (hd : IsPtolemaic d) (f : V → W) :
    IsPtolemaic (fun a b => d (f a) (f b)) := fun _ _ _ _ => hd _ _ _ _

variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem edgeSum_iso (φ : G ≃g H) (d : W → W → ℝ) :
    edgeSum G (fun a b => d (φ a) (φ b)) = edgeSum H d := by
  unfold edgeSum
  refine Finset.sum_nbij' (fun e => e.map φ) (fun e => e.map φ.symm) ?_ ?_ ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | h a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.map_mk] at he ⊢
      exact φ.map_adj_iff.2 he
  · intro e he
    induction e using Sym2.ind with
    | h a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.map_mk] at he ⊢
      exact φ.symm.map_adj_iff.2 he
  · intro e _
    induction e using Sym2.ind with
    | h a b => simp
  · intro e _
    induction e using Sym2.ind with
    | h a b => simp
  · intro e _
    induction e using Sym2.ind with
    | h a b => simp

theorem Cq_equiv (f : V ≃ W) (d : W → W → ℝ) : Cq (fun a b => d (f a) (f b)) = Cq d := by
  unfold Cq
  congr 2
  ext t
  constructor
  · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
    refine ⟨fun x => w (f.symm x), ⟨fun x => hw0 _, ?_⟩, ?_⟩
    · rw [← hw1]; exact Equiv.sum_comp f.symm w
    · simp only
      rw [← Equiv.sum_comp f]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Equiv.sum_comp f]
      simp
  · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
    refine ⟨fun a => w (f a), ⟨fun a => hw0 _, ?_⟩, ?_⟩
    · rw [← hw1]; exact Equiv.sum_comp f w
    · simp only
      rw [← Equiv.sum_comp f]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Equiv.sum_comp f]

theorem crossWeight_iso (φ : G ≃g H) (π : W → Fin 3) (i j : Fin 3) :
    crossWeight G (π ∘ φ) i j = crossWeight H π i j := by
  unfold crossWeight
  refine Finset.card_nbij' (fun e => e.map φ) (fun e => e.map φ.symm) ?_ ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | h a b =>
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, Sym2.map_mk, Function.comp] at he ⊢
      exact ⟨φ.map_adj_iff.2 he.1, he.2⟩
  · intro e he
    induction e using Sym2.ind with
    | h a b =>
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, Sym2.map_mk, Function.comp] at he ⊢
      refine ⟨φ.symm.map_adj_iff.2 he.1, ?_⟩
      simpa using he.2
  · intro e _
    induction e using Sym2.ind with
    | h a b => simp
  · intro e _
    induction e using Sym2.ind with
    | h a b => simp

theorem L_iso (φ : G ≃g H) : L G = L H := by
  unfold L
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun π _ => ?_
    have h : ∀ i j, crossWeight G π i j = crossWeight H (π ∘ φ.symm) i j := by
      intro i j
      have := crossWeight_iso φ (π ∘ φ.symm) i j
      have e : (π ∘ φ.symm) ∘ φ = π := by ext a; simp
      rw [e] at this
      exact this
    rw [h, h, h]
    exact Finset.le_sup' (fun π : W → Fin 3 =>
      ω (crossWeight H π 0 1) (crossWeight H π 0 2) (crossWeight H π 1 2)) (Finset.mem_univ _)
  · refine Finset.sup'_le _ _ fun π _ => ?_
    have := Finset.le_sup' (fun π : V → Fin 3 =>
      ω (crossWeight G π 0 1) (crossWeight G π 0 2) (crossWeight G π 1 2))
      (Finset.mem_univ (π ∘ φ))
    simp only [crossWeight_iso] at this
    exact this

/-- The inequality `∑_E d ≤ L(G) C(d)` transfers along an isomorphism. -/
theorem ineq_of_iso (φ : G ≃g H) {d : V → V → ℝ}
    (h : edgeSum H (fun x y => d (φ.symm x) (φ.symm y)) ≤
      L H * Cq (fun x y => d (φ.symm x) (φ.symm y))) :
    edgeSum G d ≤ L G * Cq d := by
  have e1 := edgeSum_iso φ (fun x y => d (φ.symm x) (φ.symm y))
  have e2 := Cq_equiv φ.toEquiv (fun x y => d (φ.symm x) (φ.symm y))
  simp only [RelIso.coe_fn_toEquiv] at e2
  have hd : (fun a b => d (φ.symm (φ a)) (φ.symm (φ b))) = d := by
    ext a b; simp
  simp only [hd] at e1 e2
  rw [e1, e2, L_iso φ]
  exact h

/-! ### Bipartite graphs -/

theorem ω_x_zero_zero (x : ℝ) (hx : 0 ≤ x) : ω x 0 0 = x := by
  unfold ω
  simp [max_eq_left hx, min_eq_right hx]

/-- A graph with a proper 2-colouring satisfies `∑_E d ≤ L(G) C(d)` for every pseudometric. -/
theorem bound_of_colouring (c : V → Fin 2) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {d : V → V → ℝ} (hd : IsPseudometric d) : edgeSum G d ≤ L G * Cq d := by
  have h1 : edgeSum G d ≤ G.edgeFinset.card * Cq d := by
    unfold edgeSum
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun e he => ?_
    induction e using Sym2.ind with
    | h a b =>
      simp only [Sym2.lift_mk]
      rw [hd.symm b a]
      linarith [dist_le_Cq hd a b]
  let π : V → Fin 3 := fun v => ⟨c v, by omega⟩
  have hw01 : crossWeight G π 0 1 = G.edgeFinset.card := by
    unfold crossWeight
    rw [Finset.filter_true_of_mem]
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have hne : (c a : ℕ) ≠ (c b : ℕ) := fun h => hc a b he (Fin.ext h)
      have ha2 := (c a).isLt
      have hb2 := (c b).isLt
      simp only [Sym2.map_mk, π, Sym2.eq_iff, Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
  have hw02 : crossWeight G π 0 2 = 0 := by
    unfold crossWeight
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _
    induction e using Sym2.ind with
    | h a b =>
      simp only [Sym2.map_mk, π, Sym2.eq_iff]
      intro h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · have := congrArg Fin.val h; simp at this; omega
      · have := congrArg Fin.val h; simp at this; omega
  have hw12 : crossWeight G π 1 2 = 0 := by
    unfold crossWeight
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _
    induction e using Sym2.ind with
    | h a b =>
      simp only [Sym2.map_mk, π, Sym2.eq_iff]
      intro h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · have := congrArg Fin.val h; simp at this; omega
      · have := congrArg Fin.val h; simp at this; omega
  have hL := le_L G π
  rw [hw01, hw02, hw12, Nat.cast_zero, ω_x_zero_zero _ (Nat.cast_nonneg _)] at hL
  have hC := Cq_nonneg hd.nonneg
  calc edgeSum G d ≤ G.edgeFinset.card * Cq d := h1
    _ ≤ L G * Cq d := mul_le_mul_of_nonneg_right hL hC

/-! ### Isomorphisms from equal adjacency, and `InTable5` -/

/-- The identity isomorphism between two graphs with the same adjacency. -/
def isoOfAdj {G H : SimpleGraph V} (h : ∀ u v, G.Adj u v ↔ H.Adj u v) : G ≃g H where
  toEquiv := Equiv.refl V
  map_rel_iff' := fun {a b} => (h a b).symm

theorem ineq_congr {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : ∀ u v, G.Adj u v ↔ H.Adj u v) {d : V → V → ℝ} (hH : edgeSum H d ≤ L H * Cq d) :
    edgeSum G d ≤ L G * Cq d := by
  have e : (fun x y => d ((isoOfAdj h).symm x) ((isoOfAdj h).symm y)) = d := rfl
  exact ineq_of_iso (isoOfAdj h) (by rw [e]; exact hH)

theorem InTable5.of_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (h : InTable5 H) :
    InTable5 G := by
  unfold InTable5 at h ⊢
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (h.map fun ψ => φ.trans ψ)
  · exact Or.inr (Or.inl (h.map fun ψ => φ.trans ψ))
  · exact Or.inr (Or.inr (Or.inl (h.map fun ψ => φ.trans ψ)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h.map fun ψ => φ.trans ψ))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.map fun ψ => φ.trans ψ)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.map fun ψ => φ.trans ψ))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.map fun ψ => φ.trans ψ)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (h.map fun ψ => φ.trans ψ))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (h.map fun ψ => φ.trans ψ)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (h.map fun ψ => φ.trans ψ)))))))))

end CapsetPaper.PartII

end
