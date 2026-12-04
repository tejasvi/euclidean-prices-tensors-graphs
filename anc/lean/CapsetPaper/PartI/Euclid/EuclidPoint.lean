module

public import CapsetPaper.PartI.Euclid.Scaled

/-!
# Lemma 3.4: at Euclidean spectral points the star bound is sharp

Paper: by (H4) some extension `F'` of `F` to `J ∪ {p}` has `g_F(w) = ∑ wᵢ d_{F'}(p, i)`; by (H1),
(H5), (H6) it is realized by four points `x'₁, x'₂, x'₃, p'` of a Hadamard spectral space; by (H11)
the closed convex hull of `x'` is isometric to the planar triangle `x / W(x)`; projecting `p'` to
it gives `g_F(w) ≥ FW_w(x) / W(x)`.

Lean: the realization `Z` is rescaled by `W = W(x)` (`Scaled`, `scaledSpectral`), so that its
prices at `x'` agree with the Euclidean prices at `x` (both are `W log F` after grouping the legs,
`price_group`); (H11) applied to `Z_W → ℝ²` gives `g` isometric on the hull of `x'`; the projection
`q` of `p'` to the hull satisfies `d(q, x'ᵢ) ≤ d(p', x'ᵢ)` ( `proj_exists`, `proj_obtuse`),
and `FW_w(x) ≤ f_w(g q)`.
-/

@[expose] public section

namespace CapsetPaper.Tensor

universe u

variable {K : Type u} [CommSemiring K] {J : Type} [Fintype J] [DecidableEq J]

theorem group_some_le (R : Tensor K J) : R.group (some : J → Option J) ≤ R.extendTrivial :=
  le_of_maps (X := R.group (some : J → Option J)) (Y := R.extendTrivial)
    (fun o => match o with
      | none => fun _ => ()
      | some j => fun (g : (i : {i : J // some i = some j}) → R.idx i.1) => g ⟨j, rfl⟩)
    (fun _ => rfl)

theorem le_group_some (R : Tensor K J) : R.extendTrivial ≤ R.group (some : J → Option J) :=
  le_of_maps (X := R.extendTrivial) (Y := R.group (some : J → Option J))
    (fun o => match o with
      | none => fun _ (i : {i : J // some i = none}) => absurd i.2 (Option.some_ne_none _)
      | some j => fun (a : R.idx j) (i : {i : J // some i = some j}) =>
          cast (congrArg R.idx (Option.some.inj i.2).symm) a)
    (fun _ => rfl)

end CapsetPaper.Tensor

namespace CapsetPaper.PartI.Euclid

open Set CapsetPaper.Tensor CapsetPaper.Geom

universe u

theorem halfPerim_pos {Y : Type} [MetricSpace Y] {x : Fin 3 → Y}
    (hx : 0 < Metric.diam (Set.range x)) : 0 < halfPerim x := by
  by_contra h
  push Not at h
  have h01 := dist_nonneg (x := x 0) (y := x 1)
  have h12 := dist_nonneg (x := x 1) (y := x 2)
  have h02 := dist_nonneg (x := x 0) (y := x 2)
  unfold halfPerim at h
  have e01 : dist (x 0) (x 1) = 0 := by linarith
  have e12 : dist (x 1) (x 2) = 0 := by linarith
  have e02 : dist (x 0) (x 2) = 0 := by linarith
  have hall : ∀ i, x i = x 0 := by
    intro i; fin_cases i
    · rfl
    · exact (dist_eq_zero.1 e01).symm
    · exact (dist_eq_zero.1 e02).symm
  have : Metric.diam (Set.range x) = 0 := by
    refine Metric.diam_subsingleton ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hall i, hall j]
  linarith

/-- **Lemma 3.4.** -/
theorem lemma_3_4 : Lemma3_4 := by
  intro k _ hcalc hstar hgeod hcat _ hhull P _ x hx F hF w
  classical
  set W := halfPerim x with hWdef
  have hW : 0 < W := halfPerim_pos hx
  -- (H4): an extension `F'` realizing `g_F(w)`
  obtain ⟨⟨F', hF'ext, hgF⟩, -⟩ := hstar (Fin 3) F w
  -- (H1): the quotient space of `F'`
  obtain ⟨Q, _, PQ, π, -, hπd, hπp⟩ := hcalc.2.2.2 (Option (Fin 3)) F'
  -- (H5), (H6): a Hadamard spectral space containing it
  obtain ⟨Z, _, PZ, e, hZc, hZu, he, hep⟩ := hgeod.1 Q PQ
  have hZH : IsHadamard Z := ⟨hcat Z ⟨PZ⟩ hZc hZu.1, hZc⟩
  set x' : Fin 3 → Z := fun i => e (π (some i)) with hx'
  set p' : Z := e (π none) with hp'
  have hdp : ∀ i, dist p' (x' i) = F'.d none (some i) := fun i => by
    rw [he.dist_eq, hπd]
  -- prices at `x'` are `log F`
  have hpx : ∀ R : Tensor k (Fin 3), R.Nonzero → PZ.price R x' = Real.logb 2 (F R) := by
    intro R hR
    have h1 := hep (Fin 3) R hR (π ∘ some)
    have h2 := hπp (Fin 3) R hR some
    have h3 : F' (R.group (some : Fin 3 → Option (Fin 3))) = F R := by
      rw [← hF'ext R]
      exact le_antisymm (F'.mono' _ _ (group_some_le R)) (F'.mono' _ _ (le_group_some R))
    show PZ.price R (e ∘ (π ∘ some)) = _
    rw [h1, h2, SpectralPoint.priceAt, SpectralPoint.price, h3]
  -- Euclidean prices at `x` are `W log F`
  have hex : ∀ R : Tensor k (Fin 3), R.Nonzero → P.price R x = W * Real.logb 2 (F R) := by
    intro R hR
    rw [hF R hR]; field_simp
  -- the two triangles have proportional sides: `d(xᵢ, xⱼ) = W d(x'ᵢ, x'ⱼ)`
  have hside : ∀ i j, dist (x i) (x j) = W * dist (x' i) (x' j) := by
    intro i j
    have hnz := unit_two_nonzero (k := k) (Fin 2)
    have e1 : ![x i, x j] = x ∘ ![i, j] := by funext l; fin_cases l <;> rfl
    have e2 : ![x' i, x' j] = x' ∘ ![i, j] := by funext l; fin_cases l <;> rfl
    rw [← P.price_wire, ← PZ.price_wire, e1, e2, price_group P _ hnz, price_group PZ _ hnz,
      hex _ (group_nonzero hnz _), hpx _ (group_nonzero hnz _)]
  -- rescale `Z` by `W`
  haveI : Fact (0 < W) := ⟨hW⟩
  have hZWH : IsHadamard (Scaled Z W) := Scaled.isHadamard hZH
  set PW := scaledSpectral PZ W
  set A : Set (Scaled Z W) := Set.range fun i => Scaled.of (W := W) (x' i) with hA
  -- the map `x'ᵢ ↦ xᵢ`
  have hcons : ∀ i j, x' i = x' j → x i = x j := fun i j h => by
    have := hside i j; rw [h, dist_self, mul_zero] at this; exact dist_eq_zero.1 this
  set f : Scaled Z W → E2 := fun z =>
    if h : ∃ i, Scaled.of (W := W) (x' i) = z then x h.choose else x 0 with hfdef
  have hf : ∀ i, f (Scaled.of (W := W) (x' i)) = x i := by
    intro i
    have h : ∃ j, Scaled.of (W := W) (x' j) = Scaled.of (W := W) (x' i) := ⟨i, rfl⟩
    simp only [hfdef, h, dite_true]
    exact hcons _ _ h.choose_spec
  -- (H11): matching prices on `A`
  have hprices : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Tensor k ι), T.Nonzero →
      ∀ y : ι → Scaled Z W, (∀ i, y i ∈ A) → P.price T (f ∘ y) = PW.price T y := by
    intro ι _ _ T hT y hy
    choose ℓ hℓ using hy
    have hy' : y = fun i => Scaled.of (W := W) (x' (ℓ i)) := funext fun i => (hℓ i).symm
    have hfy : f ∘ y = x ∘ ℓ := by funext i; rw [Function.comp, hy', hf]; rfl
    rw [hfy, scaledSpectral_price, hy']
    show P.price T (x ∘ ℓ) = W * PZ.price T (x' ∘ ℓ)
    rw [price_group P T hT, price_group PZ T hT, hex _ (group_nonzero hT ℓ),
      hpx _ (group_nonzero hT ℓ)]
  obtain ⟨g, hgA, hgiso, -⟩ := hhull (Scaled Z W) E2 PW P hZWH isHadamard_E2 A f hprices
  -- project `p'` to the hull of `A`
  set C := geodClosedConvexHull A
  have hAC : A ⊆ C := subset_hull A
  have hCne : C.Nonempty := ⟨_, hAC ⟨0, rfl⟩⟩
  have hCc : IsComplete C := by
    haveI := hZWH.2
    exact (hull_isClosed A).isComplete
  have hCconv : IsGeodConvex C := hull_convex hZWH.1.1 A
  obtain ⟨q, hqC, hq⟩ := proj_exists hZWH.1 hCne hCc hCconv (Scaled.of (W := W) p')
  have hqx : ∀ i, dist q (Scaled.of (W := W) (x' i)) ≤ dist (Scaled.of (W := W) p') (Scaled.of (W := W) (x' i)) := by
    intro i
    have := proj_obtuse hZWH.1 hCconv hqC hq (hAC ⟨i, rfl⟩)
    have h0 := sq_nonneg (dist (Scaled.of (W := W) p') q)
    nlinarith [dist_nonneg (x := q) (y := Scaled.of (W := W) (x' i)),
      dist_nonneg (x := Scaled.of (W := W) p') (y := Scaled.of (W := W) (x' i))]
  -- `FW_w(x) ≤ f_w(g q)`
  have hgq : ∀ i, dist (g q) (x i) = dist q (Scaled.of (W := W) (x' i)) := by
    intro i
    rw [← hf i, ← hgA _ ⟨i, rfl⟩]
    exact hgiso q hqC _ (hAC ⟨i, rfl⟩)
  have hFW : FW (fun i => (w i : ℝ)) x ≤ fw (fun i => (w i : ℝ)) x (g q) :=
    ciInf_le ⟨0, by
      rintro _ ⟨z, rfl⟩
      exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) dist_nonneg⟩ _
  have hfw : fw (fun i => (w i : ℝ)) x (g q) ≤ W * gF k F w := by
    unfold fw
    rw [hgF, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hgq i, ← hdp i]
    have h1 : dist q (Scaled.of (W := W) (x' i)) ≤ W * dist p' (x' i) := by
      have := hqx i
      rwa [Scaled.dist_eq (Scaled.of (W := W) p'), Scaled.val_of, Scaled.val_of] at this
    have hw0 : (0 : ℝ) ≤ w i := Nat.cast_nonneg _
    show (w i : ℝ) * dist q (Scaled.of (W := W) (x' i)) ≤ W * ((w i : ℝ) * dist p' (x' i))
    nlinarith [mul_le_mul_of_nonneg_left h1 hw0]
  rw [div_le_iff₀ hW]
  linarith

end CapsetPaper.PartI.Euclid

end
