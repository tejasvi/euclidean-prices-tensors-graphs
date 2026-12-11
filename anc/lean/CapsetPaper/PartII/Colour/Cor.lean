module

public import CapsetPaper.PartII.Colour.Main
public import CapsetPaper.PartII.Prop82

/-!
# Corollary 8.24: line graphs of cubic graphs

"The stars at the vertices of `X` are triangles that partition the edges of `Λ(X)`, so `t = n`.
A proper `3`-colouring of `Λ(X)` is a proper `3`-edge-colouring of `X`.  Apply Theorem 8.23,
together with Proposition `gr:prop:upper` (`τ ≤ κ`) and the chain of the theorem (`κ ≤ κ_P`) for
class two, and item `gr:item:line` for class one."

* `star X v` — the edges of `X` at `v`, as vertices of `Λ(X)`; `starDecomp X` — the stars;
  `isTriangleDecomposition_star` and `card_starDecomp` (for cubic `X`: a decomposition of `Λ(X)`
  into `n` triangles).
* The empty graph (`n = 0`) is treated separately: `κ_P(Λ(X)) = 0 = τ(Λ(X))`.
* The class-one value `τ(Λ(X)) = 9n/4` (the paper's item `gr:item:line`, version 3 of the paper) is proved
  here from Proposition 8.2 (`τ ≥ L`, (H13)), Theorem 8.23 (`L = 9n/4`) and Proposition 8.4
  (`τ ≤ κ ≤ 9n/4`, (H1), (H5), (H6), (H14)).
* `corollary_8_24_kappaP`, `corollary_8_24_tau_lt`, `corollary_8_24_tau_iff`.
-/

@[expose] public section

namespace CapsetPaper.PartII.Colour

open Finset CapsetPaper.PartII

universe u

/-- `L ≥ 0`: the constant map has weights `(0,0,0)`. -/
theorem L_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ L G := by
  have h := le_L G (fun _ => 0)
  have hz : ∀ i j : Fin 3, i ≠ j → crossWeight G (fun _ => 0) i j = 0 := by
    intro i j hij
    unfold crossWeight
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _
    induction e using Sym2.ind with
    | h a b =>
      simp only [Sym2.map_mk, Sym2.eq_iff]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hij (h1.symm.trans h2)
      · exact hij (h2.symm.trans h1)
  rw [hz 0 1 (by decide), hz 0 2 (by decide), hz 1 2 (by decide)] at h
  have h0 : ω ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) = 0 := by norm_num [ω]
  linarith

variable {W : Type} [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]

/-- The **star** at `v`: the edges of `X` at `v`, as a set of vertices of `Λ(X)`. -/
def star (v : W) : Finset X.edgeSet := (X.incidenceFinset v).subtype (· ∈ X.edgeSet)

/-- The stars at the vertices of `X`. -/
def starDecomp : Finset (Finset X.edgeSet) := Finset.univ.image (star X)

variable {X}

omit [DecidableEq W] in
theorem mem_star {v : W} {e : X.edgeSet} : e ∈ star X v ↔ v ∈ (e : Sym2 W) := by
  simp only [star, Finset.mem_subtype, SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet,
    Set.mem_ofPred_eq, e.2, true_and]

omit [DecidableEq W] in
theorem card_star {v : W} : (star X v).card = X.degree v := by
  rw [star, Finset.card_subtype, Finset.filter_true_of_mem
    (fun e he => X.incidenceSet_subset v (SimpleGraph.mem_incidenceFinset.1 he)),
    SimpleGraph.card_incidenceFinset_eq_degree]

theorem star_injective (hX : X.IsRegularOfDegree 3) : Function.Injective (star X) := by
  intro v v' h
  by_contra hne
  have h1 : (star X v).card ≤ 1 := by
    refine Finset.card_le_one.2 fun e he f hf => Subtype.ext ?_
    have he' : e ∈ star X v' := h ▸ he
    have hf' : f ∈ star X v' := h ▸ hf
    exact Sym2.eq_of_ne_mem hne (mem_star.1 he) (mem_star.1 he') (mem_star.1 hf) (mem_star.1 hf')
  rw [card_star, hX.degree_eq] at h1
  omega

theorem card_starDecomp (hX : X.IsRegularOfDegree 3) :
    (starDecomp X).card = Fintype.card W := by
  rw [starDecomp, Finset.card_image_of_injective _ (star_injective hX), Finset.card_univ]

/-- The stars of a cubic graph decompose `Λ(X)` into triangles. -/
theorem isTriangleDecomposition_star [DecidableRel X.lineGraph.Adj] (hX : X.IsRegularOfDegree 3) :
    IsTriangleDecomposition X.lineGraph (starDecomp X) where
  card_eq_three Q hQ := by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hQ
    rw [card_star, hX.degree_eq]
  isClique Q hQ := by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hQ
    intro e he f hf hef
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    exact ⟨hef, v, mem_star.1 he, mem_star.1 hf⟩
  existsUnique e f hef := by
    rw [SimpleGraph.lineGraph_adj_iff_exists] at hef
    obtain ⟨hne, v, hve, hvf⟩ := hef
    refine ⟨star X v, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v), mem_star.2 hve,
      mem_star.2 hvf⟩, ?_⟩
    rintro Q ⟨hQ, heQ, hfQ⟩
    obtain ⟨v', -, rfl⟩ := Finset.mem_image.1 hQ
    by_contra hvv
    have hvv' : v ≠ v' := fun h => hvv (by rw [h])
    exact hne (Subtype.ext
      (Sym2.eq_of_ne_mem hvv' hve (mem_star.1 heQ) hvf (mem_star.1 hfQ)))

omit [Fintype W] [DecidableEq W] [DecidableRel X.Adj] in
/-- No vertices: no edges. -/
theorem isEmpty_edgeSet [IsEmpty W] : IsEmpty X.edgeSet :=
  ⟨fun ⟨e, _⟩ => by
    induction e using Sym2.ind with
    | h a _ => exact isEmptyElim a⟩

/-- For the empty graph, `κ_P(Λ(X)) = 0`, and `Λ(X)` is `3`-colourable. -/
theorem kappaP_lineGraph_of_isEmpty [DecidableRel X.lineGraph.Adj] [IsEmpty W] :
    kappaP X.lineGraph = 0 ∧ X.lineGraph.Colorable 3 := by
  have := isEmpty_edgeSet (X := X)
  refine ⟨le_antisymm ?_ (kappaOver_nonneg X.lineGraph
    (fun d => IsPseudometric d ∧ IsPtolemaic d) (fun _ hd => hd.1)),
    ⟨SimpleGraph.Coloring.ofIsEmpty⟩⟩
  refine kappaOver_le X.lineGraph (fun d => IsPseudometric d ∧ IsPtolemaic d) (fun _ hd => hd.1)
    le_rfl (fun d _ => ?_)
  have : X.lineGraph.edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
  rw [edgeSum, this, Finset.sum_empty, zero_mul]

end CapsetPaper.PartII.Colour

namespace CapsetPaper.PartII

open Colour

universe u

/-- **Corollary 8.24**, first sentence: `κ_P(Λ(X)) = 9n/4` if `X` is `3`-edge-colourable, and
`κ_P(Λ(X)) ≤ 9n/4 − 1/(200n²)` otherwise. -/
theorem corollary_8_24_kappaP : Corollary_8_24_kappaP := by
  intro W _ _ X _ _ hX
  rcases Nat.eq_zero_or_pos (Fintype.card W) with h0 | hpos
  · have : IsEmpty W := Fintype.card_eq_zero_iff.1 h0
    obtain ⟨hk, hc⟩ := kappaP_lineGraph_of_isEmpty (X := X)
    refine ⟨fun _ => by rw [hk, h0]; simp, fun hnc => absurd hc hnc⟩
  · have hT := isTriangleDecomposition_star (X := X) hX
    have hcard := card_starDecomp hX
    have hT1 : 1 ≤ (starDecomp X).card := by rw [hcard]; exact hpos
    refine ⟨fun hc => ?_, fun hnc => ?_⟩
    · have := (theorem_8_23_equiv _ _ _ hT hT1).2.2.1 hc
      rwa [hcard] at this
    · have := theorem_8_23_gap _ _ _ hT hT1 hnc
      rwa [hcard] at this

/-- **Corollary 8.24**, second sentence: under (H1), (H5), (H6), (H14), a cubic graph of class two
has `τ(Λ(X)) < 9n/4`. -/
theorem corollary_8_24_tau_lt : Corollary_8_24_tau_lt.{u} := by
  intro K _ hcalc hgeod hcat hzhou W _ _ X _ _ hX hnc
  rcases Nat.eq_zero_or_pos (Fintype.card W) with h0 | hpos
  · have : IsEmpty W := Fintype.card_eq_zero_iff.1 h0
    exact absurd (kappaP_lineGraph_of_isEmpty (X := X)).2 hnc
  · have hT := isTriangleDecomposition_star (X := X) hX
    have hcard := card_starDecomp hX
    have hT1 : 1 ≤ (starDecomp X).card := by rw [hcard]; exact hpos
    have h1 := prop_8_4.1 K hcalc hgeod hcat hzhou X.edgeSet X.lineGraph
    have h2 := kappa_le_kappaP X.lineGraph
    have h3 := kappaP_lt_of_not_colorable hT hT1 hnc
    rw [hcard] at h3
    linarith

/-- **Corollary 8.24**, third sentence: under all five inputs, `τ(Λ(X)) = 9n/4` if and only if `X`
is `3`-edge-colourable. -/
theorem corollary_8_24_tau_iff : Corollary_8_24_tau_iff.{u} := by
  intro K _ hcalc hgeod hcat hrect hzhou W _ _ X _ _ hX
  have hup := prop_8_4.1 K hcalc hgeod hcat hzhou X.edgeSet X.lineGraph
  have hlow := prop_8_2.1 K hrect X.edgeSet X.lineGraph
  have hkk := kappa_le_kappaP X.lineGraph
  rcases Nat.eq_zero_or_pos (Fintype.card W) with h0 | hpos
  · have : IsEmpty W := Fintype.card_eq_zero_iff.1 h0
    obtain ⟨hk, hc⟩ := kappaP_lineGraph_of_isEmpty (X := X)
    have hL := L_nonneg X.lineGraph
    refine ⟨fun _ => hc, fun _ => ?_⟩
    rw [h0, Nat.cast_zero, mul_zero]
    linarith
  · have hT := isTriangleDecomposition_star (X := X) hX
    have hcard := card_starDecomp hX
    have hT1 : 1 ≤ (starDecomp X).card := by rw [hcard]; exact hpos
    have hch := chain hT hT1
    rw [hcard] at hch
    refine ⟨fun hτ => ?_, fun hc => ?_⟩
    · by_contra hnc
      have h3 := kappaP_lt_of_not_colorable hT hT1 hnc
      rw [hcard] at h3
      linarith
    · have hL := (theorem_8_23_equiv _ _ _ hT hT1).1.1 hc
      rw [hcard] at hL
      linarith [hch.2.2.1, hch.2.2.2]

end CapsetPaper.PartII

end
