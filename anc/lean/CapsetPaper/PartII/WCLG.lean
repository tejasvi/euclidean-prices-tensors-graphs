module

public import CapsetPaper.Hyp.PartII

/-!
# Applying (H15) to a graph whose non-isolated part is a triangle with bipartite pieces

`wclg_tau`: if `G.induce (nonIsolated G) ≃g T`, where `T` on `Fin n` consists of the triangle
`0, 1, 2` and of bipartite pieces (edge lists with `2`-colourings) meeting the triangle in at most
one vertex, with pairwise disjoint vertex sets off the triangle, covering all vertices and edges,
and some triangle vertex meets no piece, then (H15) gives `τ(G) = L(G)`.  The cycle is the image
of the triangle; the subgraphs are the images of the pieces and the isolated vertices of `G`.
The conditions on `T` are decidable and checked by `decide` for the three graphs of
Corollary 8.7.
-/

@[expose] public section

namespace CapsetPaper

open SimpleGraph PartII

universe u

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The vertex set of a piece. -/
def pieceVerts {n : ℕ} (es : List (Fin n × Fin n)) (x : Fin n) : Prop := ∃ e ∈ es, x = e.1 ∨ x = e.2

instance {n : ℕ} (es : List (Fin n × Fin n)) : DecidablePred (pieceVerts es) := by
  unfold pieceVerts; infer_instance

/-- The subgraph of `G` spanned by the images of the edges `es` of `T`. -/
def pieceSub {n : ℕ} {T : SimpleGraph (Fin n)} (G : SimpleGraph V) (f : T ↪g G)
    (es : List (Fin n × Fin n)) (hes : ∀ e ∈ es, T.Adj e.1 e.2) : G.Subgraph where
  verts := {v | ∃ e ∈ es, v = f e.1 ∨ v = f e.2}
  Adj a b := ∃ e ∈ es, (a = f e.1 ∧ b = f e.2) ∨ (a = f e.2 ∧ b = f e.1)
  adj_sub := by
    rintro a b ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact f.map_rel_iff.2 (hes e he)
    · exact (f.map_rel_iff.2 (hes e he)).symm
  edge_vert := by
    rintro a b ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨e, he, Or.inl rfl⟩
    · exact ⟨e, he, Or.inr rfl⟩
  symm := ⟨by
    rintro a b ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem pieceSub_colorable {n : ℕ} [NeZero n] {T : SimpleGraph (Fin n)} (G : SimpleGraph V)
    (f : T ↪g G) (es : List (Fin n × Fin n)) (hes : ∀ e ∈ es, T.Adj e.1 e.2) (col : Fin n → Fin 2)
    (hcol : ∀ e ∈ es, col e.1 ≠ col e.2) : (pieceSub G f es hes).coe.Colorable 2 := by
  have hinv : ∀ x, Function.invFun f (f x) = x := Function.leftInverse_invFun f.injective
  refine ⟨SimpleGraph.Coloring.mk (fun v => col (Function.invFun f v.1)) ?_⟩
  intro v w hab
  have hab' : (pieceSub G f es hes).Adj v.1 w.1 := hab
  obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hab'
  · show col (Function.invFun f v.1) ≠ col (Function.invFun f w.1)
    rw [h1, h2, hinv, hinv]; exact hcol e he
  · show col (Function.invFun f v.1) ≠ col (Function.invFun f w.1)
    rw [h1, h2, hinv, hinv]; exact (hcol e he).symm

/-- The triangle `a → b → c → a`. -/
def triWalk {n : ℕ} {T : SimpleGraph (Fin n)} {a b c : Fin n} (hab : T.Adj a b) (hbc : T.Adj b c)
    (hca : T.Adj c a) : T.Walk a a :=
  Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))

theorem triWalk_isCycle {n : ℕ} {T : SimpleGraph (Fin n)} {a b c : Fin n} (hab : T.Adj a b)
    (hbc : T.Adj b c) (hca : T.Adj c a) : (triWalk hab hbc hca).IsCycle := by
  have h1 := T.ne_of_adj hab
  have h2 := T.ne_of_adj hbc
  have h3 := T.ne_of_adj hca
  unfold triWalk
  rw [Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [Walk.isPath_def]
    simp [h2, h3, Ne.symm h1]
  · simp [h1, h2, Ne.symm h1, Ne.symm h3]

instance (G : SimpleGraph V) [DecidableRel G.Adj] : DecidablePred (· ∈ nonIsolated G) := fun v =>
  inferInstanceAs (Decidable (∃ w, G.Adj v w))

set_option maxHeartbeats 800000 in
/-- **(H15) for a triangle with bipartite pieces.** -/
theorem wclg_tau {K : Type u} [Field K] (hW : H_wclg K) {n : ℕ} (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : G.induce (nonIsolated G) ≃g T) {a b c : Fin n} (hab : T.Adj a b) (hbc : T.Adj b c)
    (hca : T.Adj c a) (pieces : List (List (Fin n × Fin n) × (Fin n → Fin 2)))
    (hpe : ∀ p ∈ pieces, ∀ e ∈ p.1, T.Adj e.1 e.2)
    (hcol : ∀ p ∈ pieces, ∀ e ∈ p.1, p.2 e.1 ≠ p.2 e.2)
    (hmeet : ∀ p ∈ pieces, ∀ x y : Fin n, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
      pieceVerts p.1 x → pieceVerts p.1 y → x = y)
    (hdisj : ∀ i j : Fin pieces.length, i ≠ j → ∀ x : Fin n, ¬ (x = a ∨ x = b ∨ x = c) →
      pieceVerts (pieces.get i).1 x → ¬ pieceVerts (pieces.get j).1 x)
    (hedge : ∀ x y : Fin n, T.Adj x y → ((x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c)) ∨
      ∃ p ∈ pieces, ∃ e ∈ p.1, (x = e.1 ∧ y = e.2) ∨ (x = e.2 ∧ y = e.1))
    (hcover : ∀ x : Fin n, (x = a ∨ x = b ∨ x = c) ∨ ∃ p ∈ pieces, pieceVerts p.1 x)
    (x0 : Fin n) (hx0 : x0 = a ∨ x0 = b ∨ x0 = c)
    (hfree : ∀ p ∈ pieces, ∀ e ∈ p.1, x0 ≠ e.1 ∧ x0 ≠ e.2) :
    tau K G = L G := by
  classical
  have : NeZero n := ⟨by have := a.2; omega⟩
  let f : T ↪g G := (Embedding.induce (nonIsolated G)).comp φ.symm.toEmbedding
  have hf : ∀ x, f x = (φ.symm x : V) := fun x => rfl
  have hrange : ∀ v, v ∈ nonIsolated G → ∃ x, f x = v := fun v hv =>
    ⟨φ ⟨v, hv⟩, by rw [hf]; simp⟩
  have hfmem : ∀ x, f x ∈ nonIsolated G := fun x => (φ.symm x).2
  have hfinj : Function.Injective f := f.injective
  have hab' := T.ne_of_adj hab
  have hbc' := T.ne_of_adj hbc
  have hca' := T.ne_of_adj hca
  let cT := triWalk hab hbc hca
  let cw : G.Walk (f a) (f a) := cT.map f.toHom
  have hsupp : ∀ v, v ∈ cw.support ↔ v = f a ∨ v = f b ∨ v = f c := by
    intro v
    simp only [cw, cT, triWalk, Walk.support_map, Walk.support_cons, Walk.support_nil,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h | h | h) <;> simp_all
    · rintro (h | h | h) <;> simp_all
  have hsuppT : ∀ x, f x ∈ cw.support ↔ (x = a ∨ x = b ∨ x = c) := by
    intro x
    rw [hsupp]
    simp only [hfinj.eq_iff]
  let ι := Fin pieces.length ⊕ {v : V // v ∉ nonIsolated G}
  let B : ι → G.Subgraph := Sum.elim
    (fun i => pieceSub G f (pieces.get i).1 (hpe _ (List.get_mem _ _)))
    (fun v => G.singletonSubgraph v.1)
  have hpv : ∀ (i : Fin pieces.length) v, v ∈ (B (Sum.inl i)).verts ↔
      ∃ x, v = f x ∧ pieceVerts (pieces.get i).1 x := by
    intro i v
    show (∃ e ∈ (pieces.get i).1, v = f e.1 ∨ v = f e.2) ↔ _
    constructor
    · rintro ⟨e, he, h | h⟩
      · exact ⟨e.1, h, e, he, Or.inl rfl⟩
      · exact ⟨e.2, h, e, he, Or.inr rfl⟩
    · rintro ⟨x, rfl, e, he, rfl | rfl⟩
      · exact ⟨e, he, Or.inl rfl⟩
      · exact ⟨e, he, Or.inr rfl⟩
  refine (hW V G (f a) cw ι B ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1
  · exact (Walk.isCycle_map_iff_of_injective hfinj).2 (triWalk_isCycle hab hbc hca)
  · show Odd (cT.map f.toHom).length
    rw [Walk.length_map]
    exact ⟨1, rfl⟩
  · rintro (i | v)
    · exact pieceSub_colorable G f (pieces.get i).1 (hpe _ (List.get_mem _ _)) (pieces.get i).2
        (hcol _ (List.get_mem _ _))
    · refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
      intro x y hxy
      exact False.elim hxy
  · rintro (i | v)
    · intro p hp q hq
      obtain ⟨hp1, hp2⟩ := hp
      obtain ⟨hq1, hq2⟩ := hq
      obtain ⟨x, rfl, hx⟩ := (hpv i p).1 hp1
      obtain ⟨y, rfl, hy⟩ := (hpv i q).1 hq1
      have hx' := (hsuppT x).1 hp2
      have hy' := (hsuppT y).1 hq2
      rw [hmeet _ (List.get_mem _ _) x y hx' hy' hx hy]
    · exact Set.Subsingleton.anti Set.subsingleton_singleton Set.inter_subset_left
  · rintro (i | v) (j | w) hij
    · rw [Set.disjoint_left]
      rintro p ⟨hp1, hp2⟩ ⟨hq1, -⟩
      obtain ⟨x, rfl, hx⟩ := (hpv i p).1 hp1
      obtain ⟨y, hy, hy'⟩ := (hpv j (f x)).1 hq1
      have hxy : x = y := hfinj hy
      subst hxy
      have hne : i ≠ j := fun h => hij (by rw [h])
      exact hdisj i j hne x (fun h => hp2 ((hsuppT x).2 h)) hx hy'
    · rw [Set.disjoint_left]
      rintro p ⟨hp1, -⟩ ⟨hq1, -⟩
      obtain ⟨x, rfl, -⟩ := (hpv i p).1 hp1
      have : f x = w.1 := hq1
      exact w.2 (this ▸ hfmem x)
    · rw [Set.disjoint_left]
      rintro p ⟨hp1, -⟩ ⟨hq1, -⟩
      obtain ⟨x, rfl, -⟩ := (hpv j p).1 hq1
      have : f x = v.1 := hp1
      exact v.2 (this ▸ hfmem x)
    · rw [Set.disjoint_left]
      rintro p ⟨hp1, -⟩ ⟨hq1, -⟩
      have h1 : p = v.1 := hp1
      have h2 : p = w.1 := hq1
      exact hij (congrArg Sum.inr (Subtype.ext (h1.symm.trans h2)))
  · ext e
    induction e using Sym2.ind with
    | h v w =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · intro hvw
        obtain ⟨x, rfl⟩ := hrange v ⟨w, hvw⟩
        obtain ⟨y, rfl⟩ := hrange w ⟨f x, hvw.symm⟩
        have hT : T.Adj x y := f.map_rel_iff.1 hvw
        rcases hedge x y hT with ⟨hx, hy⟩ | ⟨p, hp, e, he, hxy⟩
        · left
          simp only [cw, cT, triWalk, Walk.edges_map, Walk.edges_cons, Walk.edges_nil,
            List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Sym2.map_mk]
          have hne : x ≠ y := T.ne_of_adj hT
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            first
              | exact absurd rfl hne
              | (left; rfl)
              | (left; exact Sym2.eq_swap)
              | (right; left; rfl)
              | (right; left; exact Sym2.eq_swap)
              | (right; right; rfl)
              | (right; right; exact Sym2.eq_swap)
        · right
          obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp
          refine ⟨Sum.inl i, ?_⟩
          show s(f x, f y) ∈ (pieceSub G f (pieces.get i).1 (hpe _ (List.get_mem _ _))).edgeSet
          rw [Subgraph.mem_edgeSet]
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
      · rintro (h | ⟨i, h⟩)
        · exact Walk.edges_subset_edgeSet cw h
        · exact (B i).edgeSet_subset h
  · intro v
    by_cases hv : v ∈ nonIsolated G
    · obtain ⟨x, rfl⟩ := hrange v hv
      rcases hcover x with hx | ⟨p, hp, hx⟩
      · left; exact (hsuppT x).2 hx
      · right
        obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp
        exact ⟨Sum.inl i, (hpv i (f x)).2 ⟨x, rfl, hx⟩⟩
    · right
      exact ⟨Sum.inr ⟨v, hv⟩, rfl⟩
  · refine ⟨f x0, (hsuppT x0).2 hx0, ?_⟩
    rintro (i | v) w hadj
    · obtain ⟨e, he, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := hadj
      · exact (hfree _ (List.get_mem _ _) e he).1 (hfinj h1)
      · exact (hfree _ (List.get_mem _ _) e he).2 (hfinj h1)
    · exact hadj

end CapsetPaper

end
