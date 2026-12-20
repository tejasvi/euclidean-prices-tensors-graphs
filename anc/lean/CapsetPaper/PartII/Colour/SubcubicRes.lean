module

public import CapsetPaper.PartII.Colour.ResistanceDefs
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Subcubic resistance: vertex resistance equals edge resistance (`[FMS18, Theorem 7(iii)]`)

Proves `Fact_subcubic_resistance` unconditionally: for every finite simple graph `X` with maximum
degree at most `3`, `vertexResistance X = edgeResistance X`.
* `vertexResistance_le_edgeResistance`: picking one endpoint of each deleted edge deletes at most
  `|F|` vertices and removes all edges of `F`.
* `deg_le_two_at_most_one_other_deg_le_one`: in a graph of max degree `≤ 2`, a vertex of degree `≤ 1`
  cannot reach two distinct other vertices of degree `≤ 1` (the path to the first is closed under
  adjacency, so any second such vertex lies in the interior of the path and has degree `≥ 2`).
* `one_vertex_edge_delete`: if `Y` has max degree `≤ 3` and `Y - {v}` is `3`-edge-colourable, then
  deleting at most one edge incident to `v` leaves a `3`-edge-colourable graph (using a Kempe
  component swap when `v` has three neighbours all missing the same colour).
* `edgeResistance_le_vertexResistance`: induction on `|S|` using `one_vertex_edge_delete`.
* `vstar`, `vstarDecomp`, `isTriangleDecomposition_vstar`, `betaTri_vstarDecomp_eq_vertexResistance`:
  for every cubic graph `X`, the stars at vertices of `X` form a triangle decomposition of `Λ(X)` of
  size `|V(X)|`, with `betaTri (vstarDecomp X) = vertexResistance X`.
-/

@[expose] public section

namespace CapsetPaper.PartII.Colour

open Finset SimpleGraph CapsetPaper.PartII

/-! ## Edge-colourings as functions on `Sym2 W` -/

/-- A proper `3`-edge-colouring of `G` given as a map `c : Sym2 W → Fin 3`. -/
def IsProperEdgeCol {W : Type} (G : SimpleGraph W) (c : Sym2 W → Fin 3) : Prop :=
  ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)

theorem lineGraph_colorable_iff_properEdgeCol {W : Type} (G : SimpleGraph W) :
    G.lineGraph.Colorable 3 ↔ ∃ c : Sym2 W → Fin 3, IsProperEdgeCol G c := by
  classical
  constructor
  · rintro ⟨C⟩
    refine ⟨fun e => if h : e ∈ G.edgeSet then C ⟨e, h⟩ else 0, fun u v w huv huw hvw => ?_⟩
    have h1 : s(u, v) ∈ G.edgeSet := huv
    have h2 : s(u, w) ∈ G.edgeSet := huw
    simp only [h1, h2, ↓reduceDIte]
    have hadj : G.lineGraph.Adj ⟨s(u, v), h1⟩ ⟨s(u, w), h2⟩ := by
      rw [SimpleGraph.lineGraph_adj_iff_exists]
      refine ⟨fun h => ?_, u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u w⟩
      have heq := congrArg Subtype.val h
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨-, h⟩ | ⟨h1', _⟩
      · exact hvw h
      · exact G.ne_of_adj huw h1'
    exact C.valid hadj
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun e : G.edgeSet => c e.1) fun {e f} hef => ?_⟩
    rw [SimpleGraph.lineGraph_adj_iff_exists] at hef
    obtain ⟨hne, u, hue, huf⟩ := hef
    rcases e with ⟨e, he⟩
    rcases f with ⟨f, hf⟩
    induction e using Sym2.ind with
    | h a b =>
      induction f using Sym2.ind with
      | h x y =>
        change c s(a, b) ≠ c s(x, y)
        have hab : G.Adj a b := he
        have hxy : G.Adj x y := hf
        simp only [Sym2.mem_iff] at hue huf
        rcases hue with rfl | rfl <;> rcases huf with rfl | rfl
        · exact hc u b y hab hxy fun h => hne (Subtype.ext (show s(u, b) = s(u, y) by rw [h]))
        · rw [Sym2.eq_swap (a := x) (b := u)]
          exact hc u b x hab hxy.symm fun h => hne (Subtype.ext (show s(u, b) = s(x, u) by rw [h, Sym2.eq_swap]))
        · rw [Sym2.eq_swap (a := a) (b := u)]
          exact hc u a y hab.symm hxy fun h => hne (Subtype.ext (show s(a, u) = s(u, y) by rw [h, Sym2.eq_swap]))
        · rw [Sym2.eq_swap (a := a) (b := u), Sym2.eq_swap (a := x) (b := u)]
          exact hc u a x hab.symm hxy.symm fun h => hne (Subtype.ext (show s(a, u) = s(x, u) by rw [h]))

/-- A proper `3`-edge-colouring of `X.induce {v | v ∉ S}` as a map on `Sym2 W`. -/
theorem induce_colorable_iff {W : Type} (X : SimpleGraph W) (S : Finset W) :
    (X.induce {v : W | v ∉ S}).lineGraph.Colorable 3 ↔
      ∃ c : Sym2 W → Fin 3, ∀ u v w, u ∉ S → v ∉ S → w ∉ S →
        X.Adj u v → X.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w) := by
  classical
  rw [lineGraph_colorable_iff_properEdgeCol]
  constructor
  · rintro ⟨c, hc⟩
    let c' : Sym2 W → Fin 3 :=
      Sym2.lift ⟨fun u v =>
        if h : u ∉ S ∧ v ∉ S then c s(⟨u, h.1⟩, ⟨v, h.2⟩) else 0,
        fun u v => by
          by_cases h : u ∉ S ∧ v ∉ S
          · have h' : v ∉ S ∧ u ∉ S := ⟨h.2, h.1⟩
            dsimp only
            rw [dite_eq_left h, dite_eq_left h', Sym2.eq_swap]
          · have h' : ¬ (v ∉ S ∧ u ∉ S) := fun ⟨hv, hu⟩ => h ⟨hu, hv⟩
            dsimp only
            rw [dite_eq_right h, dite_eq_right h']⟩
    refine ⟨c', fun u v w hu hv hw huv huw hvw => ?_⟩
    have h1 : c' s(u, v) = c s(⟨u, hu⟩, ⟨v, hv⟩) := by simp [c', hu, hv]
    have h2 : c' s(u, w) = c s(⟨u, hu⟩, ⟨w, hw⟩) := by simp [c', hu, hw]
    rw [h1, h2]
    exact hc ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huv huw (fun h => hvw (congrArg Subtype.val h))
  · rintro ⟨c, hc⟩
    refine ⟨Sym2.lift ⟨fun u v => c s(u.1, v.1), fun u v => by dsimp only; rw [Sym2.eq_swap]⟩,
      fun u v w huv huw hvw => ?_⟩
    exact hc u.1 v.1 w.1 u.2 v.2 w.2 huv huw (fun h => hvw (Subtype.ext h))

/-! ## `vertexResistance X ≤ edgeResistance X` -/

theorem edgeSet_nonempty_min {W : Type} [Fintype W] [DecidableEq W] (X : SimpleGraph W)
    [DecidableRel X.Adj] :
    ∃ k, ∃ F : Finset (Sym2 W), F.card = k ∧
      (X.deleteEdges (F : Set (Sym2 W))).lineGraph.Colorable 3 := by
  refine ⟨X.edgeFinset.card, X.edgeFinset, rfl, ?_⟩
  rw [lineGraph_colorable_iff_properEdgeCol]
  refine ⟨fun _ => 0, fun u v _ huv _ _ => ?_⟩
  rw [SimpleGraph.deleteEdges_adj] at huv
  exact absurd (SimpleGraph.mem_edgeFinset.mpr huv.1) huv.2

theorem vertexSet_nonempty_min {W : Type} [Fintype W] (X : SimpleGraph W) :
    ∃ k, ∃ S : Finset W, S.card = k ∧ (X.induce {v : W | v ∉ S}).lineGraph.Colorable 3 := by
  refine ⟨Fintype.card W, Finset.univ, Finset.card_univ, ?_⟩
  have : IsEmpty {v : W | v ∉ (Finset.univ : Finset W)} := ⟨fun ⟨v, hv⟩ => hv (Finset.mem_univ v)⟩
  have : IsEmpty (X.induce {v : W | v ∉ (Finset.univ : Finset W)}).edgeSet :=
    ⟨fun ⟨e, _⟩ => by induction e using Sym2.ind with | h a _ => exact isEmptyElim a⟩
  exact ⟨SimpleGraph.Coloring.ofIsEmpty⟩

theorem vertexResistance_le_edgeResistance {W : Type} [Fintype W] [DecidableEq W]
    (X : SimpleGraph W) [DecidableRel X.Adj] : vertexResistance X ≤ edgeResistance X := by
  classical
  have hne : {k : ℕ | ∃ F : Finset (Sym2 W), F.card = k ∧
      (X.deleteEdges (F : Set (Sym2 W))).lineGraph.Colorable 3}.Nonempty := by
    obtain ⟨k, h⟩ := edgeSet_nonempty_min X
    exact ⟨k, h⟩
  obtain ⟨F, hFcard, hFcol⟩ := Nat.sInf_mem hne
  rw [lineGraph_colorable_iff_properEdgeCol] at hFcol
  obtain ⟨c, hc⟩ := hFcol
  let S : Finset W := F.image (fun e => e.out.1)
  have hScard : S.card ≤ F.card := Finset.card_image_le
  have hScol : (X.induce {v : W | v ∉ S}).lineGraph.Colorable 3 := by
    rw [induce_colorable_iff]
    refine ⟨c, fun u v w hu hv hw huv huw hvw => ?_⟩
    have hnotF : ∀ a b, a ∉ S → b ∉ S → s(a, b) ∉ F := by
      intro a b ha hb hmem
      have hp : s(a, b).out.1 ∈ S := Finset.mem_image_of_mem _ hmem
      have hmem2 : s(a, b).out.1 ∈ s(a, b) := Sym2.out_fst_mem _
      rw [Sym2.mem_iff] at hmem2
      rcases hmem2 with h | h
      · exact ha (h ▸ hp)
      · exact hb (h ▸ hp)
    exact hc u v w (SimpleGraph.deleteEdges_adj.mpr ⟨huv, hnotF u v hu hv⟩)
      (SimpleGraph.deleteEdges_adj.mpr ⟨huw, hnotF u w hu hw⟩) hvw
  have hle : vertexResistance X ≤ S.card := Nat.sInf_le ⟨S, rfl, hScol⟩
  change F.card = edgeResistance X at hFcard
  omega

/-! ## Connected components of a max-degree-`≤ 2` graph -/

/-- Every interior vertex of a simple path `p : H.Walk x y` has two distinct neighbours on `p`. -/
theorem path_interior_two_neighbors {W : Type} [DecidableEq W] {H : SimpleGraph W} {x y : W}
    (p : H.Walk x y) (hp : p.IsPath) {u : W} (hu : u ∈ p.support) (hux : u ≠ x) (huy : u ≠ y) :
    ∃ a b : W, a ∈ p.support ∧ b ∈ p.support ∧ a ≠ b ∧ H.Adj u a ∧ H.Adj u b := by
  let p1 := p.takeUntil u hu
  let p2 := p.dropUntil u hu
  have hspec := SimpleGraph.Walk.take_spec p hu
  have hnodup : p.support.Nodup := hp.support_nodup
  cases h2 : p2 with
  | nil => exact absurd rfl huy
  | @cons _ b _ hub p2' =>
    cases h1 : p1.reverse with
    | nil =>
      have hlen := congrArg SimpleGraph.Walk.length h1
      simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at hlen
      exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero hlen).symm hux
    | @cons _ a _ hua p1' =>
      have ha1 : a ∈ p1.support := by
        have h1m : a ∈ p1.reverse.support := by rw [h1]; simp
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1m
      have ha_mem : a ∈ p.support := SimpleGraph.Walk.support_takeUntil_subset_support p hu ha1
      have hb_mem : b ∈ p.support := by
        have h2m : b ∈ p2.support := by rw [h2]; simp
        exact SimpleGraph.Walk.support_dropUntil_subset_support p hu h2m
      have hab : a ≠ b := by
        intro heq
        subst heq
        have hsup : p.support = p1.support ++ p2.support.tail := by
          have h := congrArg SimpleGraph.Walk.support hspec
          rw [SimpleGraph.Walk.support_append] at h
          exact h.symm
        have ha2 : a ∈ p2.support.tail := by
          rw [h2]
          simp [SimpleGraph.Walk.support_cons]
        rw [hsup, List.nodup_append] at hnodup
        exact hnodup.2.2 a ha1 a ha2 rfl
      exact ⟨a, b, ha_mem, hb_mem, hab, hua, hub⟩

/-- In a graph `H` of max degree `≤ 2`, a vertex `x` of degree `≤ 1` cannot reach two distinct other
vertices `y, z` of degree `≤ 1`. -/
theorem deg_le_two_at_most_one_other_deg_le_one {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hdeg : ∀ v, H.degree v ≤ 2) {x y z : W}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : H.degree x ≤ 1) (hy : H.degree y ≤ 1) (hz : H.degree z ≤ 1)
    (hry : H.Reachable x y) (hrz : H.Reachable x z) : False := by
  obtain ⟨q⟩ := hry
  let P := q.toPath
  have hp : P.1.IsPath := P.2
  have hclosed : ∀ u ∈ P.1.support, ∀ w, H.Adj u w → w ∈ P.1.support := by
    intro u hu w huw
    by_cases hux : u = x
    · subst hux
      cases hP : P.1 with
      | nil => exact absurd rfl hxy
      | @cons _ v _ hxv p' =>
        have hsub : ({v, w} : Finset W) ⊆ H.neighborFinset u := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hxv
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr huw
        have hwv : w = v := by
          by_contra hne
          have h2 : ({v, w} : Finset W).card = 2 := by
            rw [Finset.card_insert_of_notMem (by simpa using Ne.symm hne), Finset.card_singleton]
          have := Finset.card_le_card hsub
          have : (H.neighborFinset u).card ≤ 1 := hx
          omega
        subst hwv
        simp [SimpleGraph.Walk.support_cons]
    · by_cases huy : u = y
      · subst huy
        have hrev : P.1.reverse.support = P.1.support.reverse := SimpleGraph.Walk.support_reverse P.1
        cases hpr : P.1.reverse with
        | nil =>
          have hlen := congrArg SimpleGraph.Walk.length hpr
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at hlen
          exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero hlen) hxy
        | @cons _ v _ hyv p' =>
          have hsub : ({v, w} : Finset W) ⊆ H.neighborFinset u := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hyv
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr huw
          have hwv : w = v := by
            by_contra hne
            have h2 : ({v, w} : Finset W).card = 2 := by
              rw [Finset.card_insert_of_notMem (by simpa using Ne.symm hne), Finset.card_singleton]
            have := Finset.card_le_card hsub
            have : (H.neighborFinset u).card ≤ 1 := hy
            omega
          subst hwv
          have hv_mem : w ∈ P.1.reverse.support := by rw [hpr]; simp
          rw [hrev, List.mem_reverse] at hv_mem
          exact hv_mem
      · obtain ⟨a, b, ha, hb, hab, hua, hub⟩ := path_interior_two_neighbors P.1 hp hu hux huy
        have hsub : ({a, b} : Finset W) ⊆ H.neighborFinset u := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hua
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hub
        have hcard2 : ({a, b} : Finset W).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simpa using hab), Finset.card_singleton]
        have heq : ({a, b} : Finset W) = H.neighborFinset u :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard2]; exact hdeg u)
        have hw : w ∈ ({a, b} : Finset W) := heq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr huw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact ha
        · exact hb
  have hwalk_mem : ∀ {a b : W} (r : H.Walk a b), a ∈ P.1.support → b ∈ P.1.support := by
    intro a b r
    induction r with
    | nil => exact id
    | @cons u₁ u₂ u₃ hu r' ih => exact fun hu₁ => ih (hclosed u₁ hu₁ u₂ hu)
  obtain ⟨rz⟩ := hrz
  have hz_mem : z ∈ P.1.support := hwalk_mem rz (SimpleGraph.Walk.start_mem_support P.1)
  obtain ⟨a, b, -, -, hab, hza, hzb⟩ :=
    path_interior_two_neighbors P.1 hp hz_mem hxz.symm hyz.symm
  have hsub : ({a, b} : Finset W) ⊆ H.neighborFinset z := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hza
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hzb
  have hcard2 : ({a, b} : Finset W).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simpa using hab), Finset.card_singleton]
  have := Finset.card_le_card hsub
  have : (H.neighborFinset z).card ≤ 1 := hz
  omega

/-! ## Single-vertex Kempe step for subcubic graphs -/

/-- Swap two colours `k₀ ↔ k₁` in `Fin 3`. -/
def swapFin3 (k₀ k₁ k : Fin 3) : Fin 3 := if k = k₀ then k₁ else if k = k₁ then k₀ else k

theorem swapFin3_invol (k₀ k₁ k : Fin 3) : swapFin3 k₀ k₁ (swapFin3 k₀ k₁ k) = k := by
  revert k₀ k₁ k
  decide

theorem swapFin3_inj (k₀ k₁ : Fin 3) : Function.Injective (swapFin3 k₀ k₁) := fun a b h => by
  have := congrArg (swapFin3 k₀ k₁) h
  rwa [swapFin3_invol, swapFin3_invol] at this

theorem swapFin3_self_left (k₀ k₁ : Fin 3) : swapFin3 k₀ k₁ k₀ = k₁ := by simp [swapFin3]

/-- Colour `c` misses `k` at vertex `u` inside `Y - {v}`. -/
def MissesAt {W : Type} (Y : SimpleGraph W) (v : W) (c : Sym2 W → Fin 3) (u : W) (k : Fin 3) : Prop :=
  ∀ w, w ≠ v → Y.Adj u w → c s(u, w) ≠ k

/-- In a subcubic graph `Y`, every neighbour `u` of `v` misses at least one colour in `Y - {v}`. -/
theorem exists_missing_col {W : Type} [Fintype W] [DecidableEq W] (Y : SimpleGraph W)
    [DecidableRel Y.Adj] (hsub : ∀ x, Y.degree x ≤ 3) {v u : W} (hvu : Y.Adj v u)
    (c : Sym2 W → Fin 3) : ∃ k : Fin 3, MissesAt Y v c u k := by
  let N : Finset W := (Y.neighborFinset u).erase v
  have hv_mem : v ∈ Y.neighborFinset u := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvu.symm
  have hNcard : N.card ≤ 2 := by
    have h1 : N.card = (Y.neighborFinset u).card - 1 := Finset.card_erase_of_mem hv_mem
    have h2 : (Y.neighborFinset u).card ≤ 3 := hsub u
    omega
  let used : Finset (Fin 3) := N.image (fun w => c s(u, w))
  have hucard : used.card ≤ 2 := le_trans Finset.card_image_le hNcard
  have hne : (Finset.univ \ used).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, hk⟩ := hne
  refine ⟨k, fun w hw huw hEq => ?_⟩
  have hwN : w ∈ N := Finset.mem_erase.mpr ⟨hw, (SimpleGraph.mem_neighborFinset _ _ _).mpr huw⟩
  exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_image.mpr ⟨w, hwN, hEq⟩)

/-- Extend a proper `3`-edge-colouring of `Y - {v}` to `Y - F` when every surviving neighbour of `v`
is `u₁` (missing `k₁`). -/
theorem extend_one_edge {W : Type} [DecidableEq W] {Y : SimpleGraph W} {v : W}
    {c : Sym2 W → Fin 3} (hc : ∀ a b w, a ≠ v → b ≠ v → w ≠ v →
      Y.Adj a b → Y.Adj a w → b ≠ w → c s(a, b) ≠ c s(a, w))
    {u₁ : W} {k₁ : Fin 3} (hm₁ : MissesAt Y v c u₁ k₁)
    {F : Finset (Sym2 W)} (hF : ∀ w, Y.Adj v w → s(v, w) ∉ F → w = u₁) :
    (Y.deleteEdges (F : Set (Sym2 W))).lineGraph.Colorable 3 := by
  rw [lineGraph_colorable_iff_properEdgeCol]
  let c' : Sym2 W → Fin 3 := fun e => if e = s(v, u₁) then k₁ else c e
  have hc'_other : ∀ a b, a ≠ v → b ≠ v → c' s(a, b) = c s(a, b) := by
    intro a b ha hb
    have h1 : s(a, b) ≠ s(v, u₁) := by
      rw [ne_eq, Sym2.eq_iff]; rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> contradiction
    simp [c', h1]
  refine ⟨c', fun a b w hab haw hbw => ?_⟩
  rw [SimpleGraph.deleteEdges_adj] at hab haw
  by_cases hav : a = v
  · subst hav
    have hb1 := hF b hab.1 hab.2
    have hw1 := hF w haw.1 haw.2
    exact absurd (hb1.trans hw1.symm) hbw
  · by_cases hbv : b = v
    · subst hbv
      have hwv : w ≠ b := fun h => hbw h.symm
      have ha1 : a = u₁ := hF a hab.1.symm (by rw [Sym2.eq_swap]; exact hab.2)
      subst ha1
      rw [Sym2.eq_swap, hc'_other a w hav hwv]
      simp only [c', ↓reduceIte]
      exact (hm₁ w hwv haw.1).symm
    · by_cases hwv : w = v
      · subst hwv
        have ha1 : a = u₁ := hF a haw.1.symm (by rw [Sym2.eq_swap]; exact haw.2)
        subst ha1
        rw [hc'_other a b hav hbv, Sym2.eq_swap (a := a) (b := w)]
        simp only [c', ↓reduceIte]
        exact hm₁ b hbv hab.1
      · rw [hc'_other a b hav hbv, hc'_other a w hav hwv]
        exact hc a b w hav hbv hwv hab.1 haw.1 hbw

/-- Extend a proper `3`-edge-colouring of `Y - {v}` to `Y - F` when every surviving neighbour of `v`
is `u₁` (missing `k₁`) or `u₂` (missing `k₂`), with `u₁ ≠ u₂` and `k₁ ≠ k₂`. -/
theorem extend_two_edges {W : Type} [DecidableEq W] {Y : SimpleGraph W} {v : W}
    {c : Sym2 W → Fin 3} (hc : ∀ a b w, a ≠ v → b ≠ v → w ≠ v →
      Y.Adj a b → Y.Adj a w → b ≠ w → c s(a, b) ≠ c s(a, w))
    {u₁ u₂ : W} (hu₁v : u₁ ≠ v) (hu₂v : u₂ ≠ v) (hu₁₂ : u₁ ≠ u₂)
    {k₁ k₂ : Fin 3} (hk₁₂ : k₁ ≠ k₂)
    (hm₁ : MissesAt Y v c u₁ k₁) (hm₂ : MissesAt Y v c u₂ k₂)
    {F : Finset (Sym2 W)} (hF : ∀ w, Y.Adj v w → s(v, w) ∉ F → w = u₁ ∨ w = u₂) :
    (Y.deleteEdges (F : Set (Sym2 W))).lineGraph.Colorable 3 := by
  rw [lineGraph_colorable_iff_properEdgeCol]
  let c' : Sym2 W → Fin 3 := fun e =>
    if e = s(v, u₁) then k₁ else if e = s(v, u₂) then k₂ else c e
  have hne12 : s(v, u₂) ≠ s(v, u₁) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact hu₁₂ h.symm
    · exact hu₁v h.symm
  have hc'_other : ∀ a b, a ≠ v → b ≠ v → c' s(a, b) = c s(a, b) := by
    intro a b ha hb
    have h1 : s(a, b) ≠ s(v, u₁) := by
      rw [ne_eq, Sym2.eq_iff]; rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> contradiction
    have h2 : s(a, b) ≠ s(v, u₂) := by
      rw [ne_eq, Sym2.eq_iff]; rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> contradiction
    simp [c', h1, h2]
  have hc'_u1 : c' s(v, u₁) = k₁ := by simp [c']
  have hc'_u2 : c' s(v, u₂) = k₂ := by simp [c', hne12]
  refine ⟨c', fun a b w hab haw hbw => ?_⟩
  rw [SimpleGraph.deleteEdges_adj] at hab haw
  by_cases hav : a = v
  · subst hav
    rcases hF b hab.1 hab.2 with rfl | rfl <;> rcases hF w haw.1 haw.2 with rfl | rfl
    · exact absurd rfl hbw
    · rw [hc'_u1, hc'_u2]; exact hk₁₂
    · rw [hc'_u2, hc'_u1]; exact hk₁₂.symm
    · exact absurd rfl hbw
  · by_cases hbv : b = v
    · subst hbv
      have hwv : w ≠ b := fun h => hbw h.symm
      rw [hc'_other a w hav hwv, Sym2.eq_swap]
      rcases hF a hab.1.symm (by rw [Sym2.eq_swap]; exact hab.2) with rfl | rfl
      · rw [hc'_u1]; exact (hm₁ w hwv haw.1).symm
      · rw [hc'_u2]; exact (hm₂ w hwv haw.1).symm
    · by_cases hwv : w = v
      · subst hwv
        rw [hc'_other a b hav hbv, Sym2.eq_swap (a := a) (b := w)]
        rcases hF a haw.1.symm (by rw [Sym2.eq_swap]; exact haw.2) with rfl | rfl
        · rw [hc'_u1]; exact hm₁ b hbv hab.1
        · rw [hc'_u2]; exact hm₂ b hbv hab.1
      · rw [hc'_other a b hav hbv, hc'_other a w hav hwv]
        exact hc a b w hav hbv hwv hab.1 haw.1 hbw

/-- Single-vertex Kempe lemma: if `Y` is subcubic and `Y - {v}` is `3`-edge-colourable, then
deleting at most one edge leaves `Y` `3`-edge-colourable. -/
theorem one_vertex_edge_delete {W : Type} [Fintype W] [DecidableEq W] (Y : SimpleGraph W)
    [DecidableRel Y.Adj] (hsub : ∀ x, Y.degree x ≤ 3) (v : W)
    (hcol : (Y.induce {u : W | u ≠ v}).lineGraph.Colorable 3) :
    ∃ F : Finset (Sym2 W), F.card ≤ 1 ∧ (Y.deleteEdges (F : Set (Sym2 W))).lineGraph.Colorable 3 := by
  classical
  have hset : ({u : W | u ∉ ({v} : Finset W)} : Set W) = {u : W | u ≠ v} := by ext; simp
  have hcol' : (Y.induce {u : W | u ∉ ({v} : Finset W)}).lineGraph.Colorable 3 := hset.symm ▸ hcol
  rw [induce_colorable_iff] at hcol'
  obtain ⟨c, hc⟩ := hcol'
  have hc' : ∀ a b w, a ≠ v → b ≠ v → w ≠ v →
      Y.Adj a b → Y.Adj a w → b ≠ w → c s(a, b) ≠ c s(a, w) :=
    fun a b w ha hb hw => hc a b w (by simpa using ha) (by simpa using hb) (by simpa using hw)
  have hdegv : (Y.neighborFinset v).card ≤ 3 := hsub v
  -- Case split on `deg_Y(v) ∈ {0, 1, 2, 3}`
  rcases Nat.lt_or_eq_of_le hdegv with hlt3 | h3
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt3) with hlt2 | h2
    · -- `deg_Y(v) ≤ 1`: delete `∅`!
      by_cases h0 : (Y.neighborFinset v).card = 0
      · refine ⟨∅, by simp, ?_⟩
        rw [lineGraph_colorable_iff_properEdgeCol]
        refine ⟨c, fun a b w hab haw hbw => ?_⟩
        rw [SimpleGraph.deleteEdges_adj] at hab haw
        have hno : ∀ u, ¬ Y.Adj v u := fun u hu => by
          have := Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr hu⟩
          omega
        exact hc' a b w (fun h => hno b (h ▸ hab.1)) (fun h => hno a (h ▸ hab.1.symm))
          (fun h => hno a (h ▸ haw.1.symm)) hab.1 haw.1 hbw
      · have h1 : (Y.neighborFinset v).card = 1 := by omega
        obtain ⟨u₁, hu₁eq⟩ := Finset.card_eq_one.mp h1
        have hvu₁ : Y.Adj v u₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp (hu₁eq ▸ Finset.mem_singleton_self u₁)
        obtain ⟨k₁, hm₁⟩ := exists_missing_col Y hsub hvu₁ c
        refine ⟨∅, by simp, extend_one_edge hc' hm₁ fun w hw _ => ?_⟩
        have hwm : w ∈ ({u₁} : Finset W) := hu₁eq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hw
        exact Finset.mem_singleton.mp hwm
    · -- `deg_Y(v) = 2`: keep `u₁`, delete `s(v, u₂)` (`|F| = 1`)
      obtain ⟨u₁, u₂, hu₁₂, hNeq⟩ := Finset.card_eq_two.mp h2
      have hvu₁ : Y.Adj v u₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp (hNeq ▸ Finset.mem_insert_self u₁ {u₂})
      obtain ⟨k₁, hm₁⟩ := exists_missing_col Y hsub hvu₁ c
      refine ⟨{s(v, u₂)}, by simp, extend_one_edge hc' hm₁ fun w hw hnotF => ?_⟩
      have hwm : w ∈ ({u₁, u₂} : Finset W) := hNeq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwm
      rcases hwm with rfl | rfl
      · rfl
      · exact absurd (Finset.mem_singleton_self _) hnotF
  · -- `deg_Y(v) = 3`: three distinct neighbours `u₁, u₂, u₃`
    obtain ⟨u₁, u₂, u₃, hu₁₂, hu₁₃, hu₂₃, hNeq⟩ := Finset.card_eq_three.mp h3
    have hvu₁ : Y.Adj v u₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp (hNeq ▸ by simp)
    have hvu₂ : Y.Adj v u₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp (hNeq ▸ by simp)
    have hvu₃ : Y.Adj v u₃ := (SimpleGraph.mem_neighborFinset _ _ _).mp (hNeq ▸ by simp)
    have hu₁v : u₁ ≠ v := (Y.ne_of_adj hvu₁).symm
    have hu₂v : u₂ ≠ v := (Y.ne_of_adj hvu₂).symm
    have hu₃v : u₃ ≠ v := (Y.ne_of_adj hvu₃).symm
    obtain ⟨k₁, hm₁⟩ := exists_missing_col Y hsub hvu₁ c
    obtain ⟨k₂, hm₂⟩ := exists_missing_col Y hsub hvu₂ c
    obtain ⟨k₃, hm₃⟩ := exists_missing_col Y hsub hvu₃ c
    have hmemN : ∀ w, Y.Adj v w → w = u₁ ∨ w = u₂ ∨ w = u₃ := fun w hw => by
      have : w ∈ ({u₁, u₂, u₃} : Finset W) := hNeq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hw
      simpa only [Finset.mem_insert, Finset.mem_singleton] using this
    by_cases h12 : k₁ ≠ k₂
    · refine ⟨{s(v, u₃)}, by simp,
        extend_two_edges hc' hu₁v hu₂v hu₁₂ h12 hm₁ hm₂ fun w hw hnotF => ?_⟩
      rcases hmemN w hw with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (Finset.mem_singleton_self _) hnotF
    · push Not at h12
      subst h12
      by_cases h13 : k₁ ≠ k₃
      · refine ⟨{s(v, u₂)}, by simp,
          extend_two_edges hc' hu₁v hu₃v hu₁₃ h13 hm₁ hm₃ fun w hw hnotF => ?_⟩
        rcases hmemN w hw with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd (Finset.mem_singleton_self _) hnotF
        · exact Or.inr rfl
      · push Not at h13
        subst h13
        -- All three neighbours miss the same colour `k₁`; pick `k₀ ≠ k₁` and form the `(k₁, k₀)`-Kempe graph
        let k₀ : Fin 3 := k₁ + 1
        have hk01 : k₀ ≠ k₁ := by
          dsimp only [k₀]; fin_cases k₁ <;> decide
        let H : SimpleGraph W :=
          { Adj := fun a b => a ≠ v ∧ b ≠ v ∧ Y.Adj a b ∧ (c s(a, b) = k₁ ∨ c s(a, b) = k₀)
            symm := ⟨fun a b ⟨ha, hb, hab, hcol⟩ =>
              ⟨hb, ha, hab.symm, by rwa [Sym2.eq_swap]⟩⟩
            loopless := ⟨fun a ⟨_, _, haa, _⟩ => Y.loopless.irrefl a haa⟩ }
        have hHdeg : ∀ x, H.degree x ≤ 2 := by
          intro x
          by_cases hxv : x = v
          · have : H.neighborFinset x = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro w hw
              exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hw).1 hxv
            change (H.neighborFinset x).card ≤ 2
            rw [this]; simp
          · have hinj : Set.InjOn (fun w => c s(x, w)) (H.neighborFinset x : Set W) := by
              intro a ha b hb heq
              have ha' := (SimpleGraph.mem_neighborFinset _ _ _).mp ha
              have hb' := (SimpleGraph.mem_neighborFinset _ _ _).mp hb
              by_contra hne
              exact hc' x a b hxv ha'.2.1 hb'.2.1 ha'.2.2.1 hb'.2.2.1 hne heq
            have hsub2 : (H.neighborFinset x).image (fun w => c s(x, w)) ⊆ {k₁, k₀} := by
              intro k hk
              obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
              rcases ((SimpleGraph.mem_neighborFinset _ _ _).mp hw).2.2.2 with h | h <;> simp [h]
            calc H.degree x = (H.neighborFinset x).card := rfl
              _ = ((H.neighborFinset x).image (fun w => c s(x, w))).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ ({k₁, k₀} : Finset (Fin 3)).card := Finset.card_le_card hsub2
              _ ≤ 2 := Finset.card_le_two
        have hHdeg1 : ∀ u, u ≠ v → MissesAt Y v c u k₁ → H.degree u ≤ 1 := by
          intro u huv hmu
          have hinj : Set.InjOn (fun w => c s(u, w)) (H.neighborFinset u : Set W) := by
            intro a ha b hb heq
            have ha' := (SimpleGraph.mem_neighborFinset _ _ _).mp ha
            have hb' := (SimpleGraph.mem_neighborFinset _ _ _).mp hb
            by_contra hne
            exact hc' u a b huv ha'.2.1 hb'.2.1 ha'.2.2.1 hb'.2.2.1 hne heq
          have hsub1 : (H.neighborFinset u).image (fun w => c s(u, w)) ⊆ {k₀} := by
            intro k hk
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
            have hw' := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
            rcases hw'.2.2.2 with h | h
            · exact absurd h (hmu w hw'.2.1 hw'.2.2.1)
            · simp [h]
          calc H.degree u = (H.neighborFinset u).card := rfl
            _ = ((H.neighborFinset u).image (fun w => c s(u, w))).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ ({k₀} : Finset (Fin 3)).card := Finset.card_le_card hsub1
            _ = 1 := Finset.card_singleton _
        have hnotboth : ¬ (H.Reachable u₁ u₂ ∧ H.Reachable u₁ u₃) := fun ⟨h1, h2⟩ =>
          deg_le_two_at_most_one_other_deg_le_one H hHdeg hu₁₂ hu₁₃ hu₂₃
            (hHdeg1 u₁ hu₁v hm₁) (hHdeg1 u₂ hu₂v hm₂) (hHdeg1 u₃ hu₃v hm₃) h1 h2
        -- Swap `k₁ ↔ k₀` on the `H`-component of `u₁`
        let cS : Sym2 W → Fin 3 := fun e =>
          if ∃ x, H.Reachable u₁ x ∧ x ∈ e then swapFin3 k₁ k₀ (c e) else c e
        have hcS_in : ∀ a b, a ≠ v → b ≠ v → Y.Adj a b → H.Reachable u₁ a →
            cS s(a, b) = swapFin3 k₁ k₀ (c s(a, b)) := by
          intro a b _ _ _ ha
          have hex : ∃ x, H.Reachable u₁ x ∧ x ∈ s(a, b) := ⟨a, ha, Sym2.mem_mk_left a b⟩
          dsimp only [cS]
          rw [ite_eq_left hex]
        have hcS_out : ∀ a b, a ≠ v → b ≠ v → Y.Adj a b → ¬ H.Reachable u₁ a →
            cS s(a, b) = c s(a, b) := by
          intro a b ha hb hab hna
          by_cases hcol_ab : c s(a, b) = k₁ ∨ c s(a, b) = k₀
          · have hbaH : H.Adj b a := ⟨hb, ha, hab.symm, by rwa [Sym2.eq_swap]⟩
            have hnb : ¬ H.Reachable u₁ b := fun hrb => hna (hrb.trans hbaH.reachable)
            have hnex : ¬ ∃ x, H.Reachable u₁ x ∧ x ∈ s(a, b) := by
              rintro ⟨x, hrx, hx⟩
              rw [Sym2.mem_iff] at hx
              rcases hx with rfl | rfl
              · exact hna hrx
              · exact hnb hrx
            dsimp only [cS]
            rw [ite_eq_right hnex]
          · push Not at hcol_ab
            have hfix : swapFin3 k₁ k₀ (c s(a, b)) = c s(a, b) := by
              simp [swapFin3, hcol_ab.1, hcol_ab.2]
            dsimp only [cS]
            split_ifs
            · exact hfix
            · rfl
        have hcS_prop : ∀ a b w, a ≠ v → b ≠ v → w ≠ v →
            Y.Adj a b → Y.Adj a w → b ≠ w → cS s(a, b) ≠ cS s(a, w) := by
          intro a b w ha hb hw hab haw hbw
          by_cases hra : H.Reachable u₁ a
          · rw [hcS_in a b ha hb hab hra, hcS_in a w ha hw haw hra]
            exact fun h => hc' a b w ha hb hw hab haw hbw (swapFin3_inj k₁ k₀ h)
          · rw [hcS_out a b ha hb hab hra, hcS_out a w ha hw haw hra]
            exact hc' a b w ha hb hw hab haw hbw
        have hm₁S : MissesAt Y v cS u₁ k₀ := by
          intro w hw huw hEq
          rw [hcS_in u₁ w hu₁v hw huw (SimpleGraph.Reachable.refl u₁)] at hEq
          have : c s(u₁, w) = k₁ := swapFin3_inj k₁ k₀ (by rw [hEq, swapFin3_self_left])
          exact hm₁ w hw huw this
        have hnot23 : ¬ H.Reachable u₁ u₂ ∨ ¬ H.Reachable u₁ u₃ := by tauto
        rcases hnot23 with hnr2 | hnr3
        · have hm₂S : MissesAt Y v cS u₂ k₁ := fun w hw huw => by
            rw [hcS_out u₂ w hu₂v hw huw hnr2]; exact hm₂ w hw huw
          refine ⟨{s(v, u₃)}, by simp,
            extend_two_edges hcS_prop hu₁v hu₂v hu₁₂ hk01 hm₁S hm₂S fun w hw hnotF => ?_⟩
          rcases hmemN w hw with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd (Finset.mem_singleton_self _) hnotF
        · have hm₃S : MissesAt Y v cS u₃ k₁ := fun w hw huw => by
            rw [hcS_out u₃ w hu₃v hw huw hnr3]; exact hm₃ w hw huw
          refine ⟨{s(v, u₂)}, by simp,
            extend_two_edges hcS_prop hu₁v hu₃v hu₁₃ hk01 hm₁S hm₃S fun w hw hnotF => ?_⟩
          rcases hmemN w hw with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd (Finset.mem_singleton_self _) hnotF
          · exact Or.inr rfl

/-- Induction on `|S|`: if `X` is subcubic and `X - S` is `3`-edge-colourable, then deleting at most
`|S|` edges leaves `X` `3`-edge-colourable. -/
theorem exists_deleteEdges_le_card {W : Type} [Fintype W] [DecidableEq W] :
    ∀ S : Finset W, ∀ (X : SimpleGraph W) [DecidableRel X.Adj], (∀ v, X.degree v ≤ 3) →
      (X.induce {v : W | v ∉ S}).lineGraph.Colorable 3 →
      ∃ F : Finset (Sym2 W), F.card ≤ S.card ∧
        (X.deleteEdges (F : Set (Sym2 W))).lineGraph.Colorable 3 := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro X _ _ hcol
    rw [induce_colorable_iff] at hcol
    obtain ⟨c, hc⟩ := hcol
    refine ⟨∅, by simp, ?_⟩
    rw [lineGraph_colorable_iff_properEdgeCol]
    refine ⟨c, fun u v w huv huw hvw => ?_⟩
    rw [SimpleGraph.deleteEdges_adj] at huv huw
    exact hc u v w (Finset.notMem_empty _) (Finset.notMem_empty _) (Finset.notMem_empty _)
      huv.1 huw.1 hvw
  | @insert v S' hv ih =>
    intro X _ hsub hcol
    let Xv : SimpleGraph W :=
      { Adj := fun a b => a ≠ v ∧ b ≠ v ∧ X.Adj a b
        symm := ⟨fun a b ⟨ha, hb, h⟩ => ⟨hb, ha, h.symm⟩⟩
        loopless := ⟨fun a ⟨_, _, h⟩ => X.loopless.irrefl a h⟩ }
    have hXv_sub : ∀ x, Xv.degree x ≤ 3 := fun x =>
      le_trans (Finset.card_le_card fun w hw =>
        (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hw).2.2) (hsub x)
    have hXv_col : (Xv.induce {u : W | u ∉ S'}).lineGraph.Colorable 3 := by
      rw [induce_colorable_iff] at hcol ⊢
      obtain ⟨c, hc⟩ := hcol
      refine ⟨c, fun a b w ha hb hw hab haw hbw => ?_⟩
      exact hc a b w
        (fun h => by rcases Finset.mem_insert.mp h with rfl | h' <;> [exact hab.1 rfl; exact ha h'])
        (fun h => by rcases Finset.mem_insert.mp h with rfl | h' <;> [exact hab.2.1 rfl; exact hb h'])
        (fun h => by rcases Finset.mem_insert.mp h with rfl | h' <;> [exact haw.2.1 rfl; exact hw h'])
        hab.2.2 haw.2.2 hbw
    obtain ⟨F₁, hF₁card, hF₁col⟩ := ih Xv hXv_sub hXv_col
    let Y : SimpleGraph W := X.deleteEdges (F₁ : Set (Sym2 W))
    have hY_sub : ∀ x, Y.degree x ≤ 3 := fun x =>
      le_trans (Finset.card_le_card fun w hw =>
        (SimpleGraph.mem_neighborFinset _ _ _).mpr
          (SimpleGraph.deleteEdges_adj.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)).1) (hsub x)
    have hY_col : (Y.induce {u : W | u ≠ v}).lineGraph.Colorable 3 := by
      have hY_col' : (Y.induce {u : W | u ∉ ({v} : Finset W)}).lineGraph.Colorable 3 := by
        rw [induce_colorable_iff]
        rw [lineGraph_colorable_iff_properEdgeCol] at hF₁col
        obtain ⟨c, hc⟩ := hF₁col
        refine ⟨c, fun a b w ha hb hw hab haw hbw => ?_⟩
        rw [Finset.mem_singleton] at ha hb hw
        rw [SimpleGraph.deleteEdges_adj] at hab haw
        exact hc a b w
          (SimpleGraph.deleteEdges_adj.mpr ⟨⟨ha, hb, hab.1⟩, hab.2⟩)
          (SimpleGraph.deleteEdges_adj.mpr ⟨⟨ha, hw, haw.1⟩, haw.2⟩) hbw
      have hset : ({u : W | u ∉ ({v} : Finset W)} : Set W) = {u : W | u ≠ v} := by ext; simp
      exact hset ▸ hY_col'
    obtain ⟨F₂, hF₂card, hF₂col⟩ := one_vertex_edge_delete Y hY_sub v hY_col
    refine ⟨F₁ ∪ F₂, ?_, ?_⟩
    · calc (F₁ ∪ F₂).card ≤ F₁.card + F₂.card := Finset.card_union_le F₁ F₂
        _ ≤ S'.card + 1 := by omega
        _ = (insert v S').card := (Finset.card_insert_of_notMem hv).symm
    · rw [lineGraph_colorable_iff_properEdgeCol] at hF₂col ⊢
      obtain ⟨c, hc⟩ := hF₂col
      refine ⟨c, fun a b w hab haw hbw => ?_⟩
      rw [SimpleGraph.deleteEdges_adj] at hab haw
      have hnot1 : s(a, b) ∉ (F₁ : Set (Sym2 W)) ∧ s(a, b) ∉ (F₂ : Set (Sym2 W)) := by
        have h : s(a, b) ∉ F₁ ∪ F₂ := hab.2
        rw [Finset.mem_union, not_or] at h
        exact h
      have hnot2 : s(a, w) ∉ (F₁ : Set (Sym2 W)) ∧ s(a, w) ∉ (F₂ : Set (Sym2 W)) := by
        have h : s(a, w) ∉ F₁ ∪ F₂ := haw.2
        rw [Finset.mem_union, not_or] at h
        exact h
      exact hc a b w
        (SimpleGraph.deleteEdges_adj.mpr ⟨SimpleGraph.deleteEdges_adj.mpr ⟨hab.1, hnot1.1⟩, hnot1.2⟩)
        (SimpleGraph.deleteEdges_adj.mpr ⟨SimpleGraph.deleteEdges_adj.mpr ⟨haw.1, hnot2.1⟩, hnot2.2⟩)
        hbw

theorem edgeResistance_le_vertexResistance {W : Type} [Fintype W] [DecidableEq W]
    (X : SimpleGraph W) [DecidableRel X.Adj] (hsub : ∀ v, X.degree v ≤ 3) :
    edgeResistance X ≤ vertexResistance X := by
  have hne : {k : ℕ | ∃ S : Finset W, S.card = k ∧
      (X.induce {v : W | v ∉ S}).lineGraph.Colorable 3}.Nonempty := by
    obtain ⟨k, h⟩ := vertexSet_nonempty_min X
    exact ⟨k, h⟩
  obtain ⟨S, hScard, hScol⟩ := Nat.sInf_mem hne
  obtain ⟨F, hFcard, hFcol⟩ := exists_deleteEdges_le_card S X hsub hScol
  have hle : edgeResistance X ≤ F.card := Nat.sInf_le ⟨F, rfl, hFcol⟩
  change S.card = vertexResistance X at hScard
  omega

/-! ## Cubic star decomposition and `betaTri = vertexResistance` -/

/-- The star at `v` in `X` (edges incident to `v`, as vertices of `Λ(X)`). -/
def vstar {W : Type} [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
    (v : W) : Finset X.edgeSet :=
  (X.incidenceFinset v).subtype (· ∈ X.edgeSet)

/-- The set of stars of `X`. -/
def vstarDecomp {W : Type} [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj] :
    Finset (Finset X.edgeSet) :=
  Finset.univ.image (vstar X)

theorem mem_vstar {W : Type} [Fintype W] [DecidableEq W] {X : SimpleGraph W} [DecidableRel X.Adj]
    {v : W} {e : X.edgeSet} : e ∈ vstar X v ↔ v ∈ (e : Sym2 W) := by
  simp only [vstar, Finset.mem_subtype, SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet,
    Set.mem_ofPred_eq, e.2, true_and]

theorem card_vstar {W : Type} [Fintype W] [DecidableEq W] {X : SimpleGraph W} [DecidableRel X.Adj]
    {v : W} : (vstar X v).card = X.degree v := by
  rw [vstar, Finset.card_subtype, Finset.filter_true_of_mem
    (fun e he => X.incidenceSet_subset v (SimpleGraph.mem_incidenceFinset.1 he)),
    SimpleGraph.card_incidenceFinset_eq_degree]

theorem vstar_injective {W : Type} [Fintype W] [DecidableEq W] {X : SimpleGraph W}
    [DecidableRel X.Adj] (hX : X.IsRegularOfDegree 3) : Function.Injective (vstar X) := by
  intro v v' h
  by_contra hne
  have h1 : (vstar X v).card ≤ 1 := by
    refine Finset.card_le_one.2 fun e he f hf => Subtype.ext ?_
    have he' : e ∈ vstar X v' := h ▸ he
    have hf' : f ∈ vstar X v' := h ▸ hf
    exact Sym2.eq_of_ne_mem hne (mem_vstar.1 he) (mem_vstar.1 he') (mem_vstar.1 hf) (mem_vstar.1 hf')
  rw [card_vstar, hX.degree_eq] at h1
  omega

theorem card_vstarDecomp {W : Type} [Fintype W] [DecidableEq W] {X : SimpleGraph W}
    [DecidableRel X.Adj] (hX : X.IsRegularOfDegree 3) :
    (vstarDecomp X).card = Fintype.card W := by
  rw [vstarDecomp, Finset.card_image_of_injective _ (vstar_injective hX), Finset.card_univ]

theorem isTriangleDecomposition_vstar {W : Type} [Fintype W] [DecidableEq W] (X : SimpleGraph W)
    [DecidableRel X.Adj] [DecidableRel X.lineGraph.Adj] (hX : X.IsRegularOfDegree 3) :
    IsTriangleDecomposition X.lineGraph (vstarDecomp X) where
  card_eq_three Q hQ := by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hQ
    rw [card_vstar, hX.degree_eq]
  isClique Q hQ := by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hQ
    intro e he f hf hef
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    exact ⟨hef, v, mem_vstar.1 he, mem_vstar.1 hf⟩
  existsUnique e f hef := by
    rw [SimpleGraph.lineGraph_adj_iff_exists] at hef
    obtain ⟨hne, v, hve, hvf⟩ := hef
    refine ⟨vstar X v, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v), mem_vstar.2 hve,
      mem_vstar.2 hvf⟩, ?_⟩
    rintro Q ⟨hQ, heQ, hfQ⟩
    obtain ⟨v', -, rfl⟩ := Finset.mem_image.1 hQ
    by_contra hvv
    have hvv' : v ≠ v' := fun h => hvv (by rw [h])
    exact hne (Subtype.ext
      (Sym2.eq_of_ne_mem hvv' hve (mem_vstar.1 heQ) hvf (mem_vstar.1 hfQ)))

/-- For a cubic graph `X`, `betaTri (vstarDecomp X) = vertexResistance X`. -/
theorem betaTri_vstarDecomp_eq_vertexResistance {W : Type} [Fintype W] [DecidableEq W]
    (X : SimpleGraph W) [DecidableRel X.Adj] (hX : X.IsRegularOfDegree 3) :
    betaTri (vstarDecomp X) = vertexResistance X := by
  classical
  apply le_antisymm
  · -- `betaTri ≤ vertexResistance`: extend a proper 3-edge-colouring of `X - S` to `X`
    have hne : {k : ℕ | ∃ S : Finset W, S.card = k ∧
        (X.induce {v : W | v ∉ S}).lineGraph.Colorable 3}.Nonempty := by
      obtain ⟨k, h⟩ := vertexSet_nonempty_min X
      exact ⟨k, h⟩
    obtain ⟨S, hScard, hScol⟩ := Nat.sInf_mem hne
    rw [induce_colorable_iff] at hScol
    obtain ⟨c, hc⟩ := hScol
    -- For each `u ∉ S`, pick a bijection from edges at `u` going into `S` to the missing colours at `u`
    have hex_u : ∀ u : W, u ∉ S →
        ∃ f : {w : W // X.Adj u w ∧ w ∈ S} → Fin 3,
          Function.Injective f ∧ ∀ w (hw : X.Adj u w ∧ w ∈ S),
            ∀ y, y ∉ S → X.Adj u y → f ⟨w, hw⟩ ≠ c s(u, y) := by
      intro u hu
      let A : Finset W := (X.neighborFinset u).filter (· ∉ S)
      let B : Finset W := (X.neighborFinset u).filter (· ∈ S)
      have hAB : A.card + B.card = 3 := by
        have h1 := Finset.card_union_of_disjoint
          (Finset.disjoint_filter_filter_not (X.neighborFinset u) (X.neighborFinset u) (· ∈ S))
        rw [Finset.filter_union_filter_not_eq] at h1
        have h3 : (X.neighborFinset u).card = 3 := hX.degree_eq u
        have hcomm : B.card + A.card = 3 := by rw [← h1, h3]
        omega
      have hinjA : Set.InjOn (fun y => c s(u, y)) (A : Set W) := fun a ha b hb heq => by
        by_contra hne
        have ha' := Finset.mem_filter.mp ha
        have hb' := Finset.mem_filter.mp hb
        exact hc u a b hu ha'.2 hb'.2 ((SimpleGraph.mem_neighborFinset _ _ _).mp ha'.1)
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hb'.1) hne heq
      let used : Finset (Fin 3) := A.image (fun y => c s(u, y))
      have hused : used.card = A.card := Finset.card_image_of_injOn hinjA
      let free : Finset (Fin 3) := Finset.univ \ used
      have hfree : free.card = B.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hused]
        omega
      have hBcard : Fintype.card {w : W // X.Adj u w ∧ w ∈ S} = B.card := by
        have e : {w : W // X.Adj u w ∧ w ∈ S} ≃ ↥B :=
          { toFun := fun ⟨w, hw⟩ => ⟨w, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hw.1, hw.2⟩⟩
            invFun := fun ⟨w, hw⟩ => ⟨w, ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp hw).1,
              (Finset.mem_filter.mp hw).2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr e, Fintype.card_coe]
      let eqv : {w : W // X.Adj u w ∧ w ∈ S} ≃ ↥free :=
        Fintype.equivOfCardEq (by rw [hBcard, Fintype.card_coe, hfree])
      refine ⟨fun x => (eqv x).1, fun a b h => eqv.injective (Subtype.ext h), fun w hw y hy huy heq => ?_⟩
      have hmem_free : (eqv ⟨w, hw⟩).1 ∈ free := (eqv ⟨w, hw⟩).2
      have hmem_used : c s(u, y) ∈ used := Finset.mem_image.mpr
        ⟨y, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huy, hy⟩, rfl⟩
      rw [← heq] at hmem_used
      exact (Finset.mem_sdiff.mp hmem_free).2 hmem_used
    choose f hf_inj hf_disj using hex_u
    -- Define `π : X.edgeSet → Fin 3`
    let cExt : Sym2 W → Fin 3 :=
      Sym2.lift ⟨fun a b =>
        if ha : a ∉ S then
          if hb : b ∉ S then c s(a, b)
          else if hab : X.Adj a b then f a ha ⟨b, hab, by tauto⟩ else 0
        else if hb : b ∉ S then
          if hba : X.Adj b a then f b hb ⟨a, hba, by tauto⟩ else 0
        else 0,
        fun a b => by
          dsimp only
          by_cases ha : a ∉ S <;> by_cases hb : b ∉ S
          · rw [dite_eq_left ha, dite_eq_left hb, dite_eq_left hb, dite_eq_left ha, Sym2.eq_swap]
          · rw [dite_eq_left ha, dite_eq_right hb, dite_eq_right hb, dite_eq_left ha]
          · rw [dite_eq_right ha, dite_eq_left hb, dite_eq_left hb, dite_eq_right ha]
          · rw [dite_eq_right ha, dite_eq_right hb, dite_eq_right hb, dite_eq_right ha]⟩
    let π : X.edgeSet → Fin 3 := fun e => cExt e.1
    -- Every `u ∉ S` has rainbow `vstar X u`
    have hrb : ∀ u : W, u ∉ S → IsRainbow π (vstar X u) := by
      intro u hu e he f' hf' hef
      rcases e with ⟨e, heX⟩
      rcases f' with ⟨f', hfX⟩
      have hue : u ∈ e := mem_vstar.mp he
      have huf : u ∈ f' := mem_vstar.mp hf'
      obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hue
      obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp huf
      have hua : X.Adj u a := heX
      have hub : X.Adj u b := hfX
      have hab : a ≠ b := fun h => hef (Subtype.ext (show s(u, a) = s(u, b) by rw [h]))
      change cExt s(u, a) ≠ cExt s(u, b)
      by_cases ha : a ∉ S <;> by_cases hb : b ∉ S
      · simp only [cExt, Sym2.lift_mk, hu, ha, hb]
        exact hc u a b hu ha hb hua hub hab
      · simp only [cExt, Sym2.lift_mk, hu, ha, hb, hub, ↓reduceDIte]
        exact (hf_disj u hu b ⟨hub, by tauto⟩ a ha hua).symm
      · simp only [cExt, Sym2.lift_mk, hu, ha, hb, hua, ↓reduceDIte]
        exact hf_disj u hu a ⟨hua, by tauto⟩ b hb hub
      · simp only [cExt, Sym2.lift_mk, hu, ha, hb, hua, hub, ↓reduceDIte]
        intro hEq
        have := hf_inj u hu hEq
        exact hab (congrArg Subtype.val this)
    calc betaTri (vstarDecomp X) ≤ nonRainbowCount (vstarDecomp X) π :=
          Finset.inf'_le (f := fun π => nonRainbowCount (vstarDecomp X) π) (Finset.mem_univ π)
      _ ≤ (S.image (vstar X)).card := by
          apply Finset.card_le_card
          intro Q hQ
          rw [Finset.mem_filter] at hQ
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hQ.1
          refine Finset.mem_image.mpr ⟨u, ?_, rfl⟩
          by_contra hu
          exact hQ.2 (hrb u hu)
      _ ≤ S.card := Finset.card_image_le
      _ = vertexResistance X := hScard
  · -- `vertexResistance ≤ betaTri`: delete the vertices whose star is not rainbow
    obtain ⟨π, -, hπ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun π : X.edgeSet → Fin 3 => nonRainbowCount (vstarDecomp X) π)
    let S : Finset W := Finset.univ.filter (fun u => ¬ IsRainbow π (vstar X u))
    have hScard : S.card = betaTri (vstarDecomp X) := by
      unfold betaTri
      rw [hπ, nonRainbowCount]
      have hbij : S.image (vstar X) = (vstarDecomp X).filter (fun Q => ¬ IsRainbow π Q) := by
        ext Q
        simp only [S, vstarDecomp, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, rfl⟩, hu⟩
        · rintro ⟨⟨u, rfl⟩, hnr⟩; exact ⟨u, hnr, rfl⟩
      rw [← hbij, Finset.card_image_of_injective _ (vstar_injective hX)]
    have hScol : (X.induce {v : W | v ∉ S}).lineGraph.Colorable 3 := by
      rw [induce_colorable_iff]
      refine ⟨fun e => if h : e ∈ X.edgeSet then π ⟨e, h⟩ else 0,
        fun u v w hu _ _ huv huw hvw => ?_⟩
      have h1 : s(u, v) ∈ X.edgeSet := huv
      have h2 : s(u, w) ∈ X.edgeSet := huw
      simp only [h1, h2, ↓reduceDIte]
      have hrb : IsRainbow π (vstar X u) := by
        by_contra hnr
        exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnr⟩)
      have hne : (⟨s(u, v), h1⟩ : X.edgeSet) ≠ ⟨s(u, w), h2⟩ := by
        intro h
        have heq := congrArg Subtype.val h
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨-, h⟩ | ⟨h, _⟩
        · exact hvw h
        · exact X.ne_of_adj huw h
      exact hrb ⟨s(u, v), h1⟩ (mem_vstar.mpr (Sym2.mem_mk_left u v))
        ⟨s(u, w), h2⟩ (mem_vstar.mpr (Sym2.mem_mk_left u w)) hne
    have hle : vertexResistance X ≤ S.card := Nat.sInf_le ⟨S, rfl, hScol⟩
    omega

end CapsetPaper.PartII.Colour
