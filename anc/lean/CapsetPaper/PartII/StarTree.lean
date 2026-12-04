module

public import CapsetPaper.PartII.StarCAT0

/-!
# Metric stars are ℝ-trees

For a geodesic space that is `0`-hyperbolic at a base point (`tripod_of_hyp`):
* `mem_geodSeg_iff`: `p ∈ [a, b]` iff `d(a,p) + d(p,b) = d(a,b)` (geodesic spaces, via 
  `IsGeodesicPath.concat`);
* `eq_of_between`: a point between `a` and `b` is determined by its distance to `a`, so geodesics
  are unique;
* `isRTree_of_hyp`: the tree axiom of `Geom.IsRTree` (the branch point of `x, y, z` lies on
  `[y,x] ∩ [x,z]`).
Hence `metricStar_isRTree : Geom.IsRTree (metricStar k ℓ)` (used in Lemma 8.5).
-/

@[expose] public section

namespace CapsetPaper.PartII

open Set Geom

section General

variable {X : Type*} [MetricSpace X]

theorem geod_dist_start {c : ℝ → X} {a b : X} (hc : IsGeodesicPath c a b) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (dist a b)) : dist a (c u) = u := by
  have h := hc.2.2 0 ⟨le_rfl, dist_nonneg⟩ u hu
  rw [hc.1, zero_sub, abs_neg, abs_of_nonneg hu.1] at h
  exact h

theorem geod_dist_end {c : ℝ → X} {a b : X} (hc : IsGeodesicPath c a b) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (dist a b)) : dist (c u) b = dist a b - u := by
  have h := hc.2.2 u hu (dist a b) ⟨dist_nonneg, le_rfl⟩
  rw [hc.2.1, abs_of_nonpos (by linarith [hu.2]), neg_sub] at h
  exact h

/-- In a geodesic space, `[a, b]` is the set of points between `a` and `b`. -/
theorem mem_geodSeg_iff (hX : IsGeodesicSpace X) {a b p : X} :
    p ∈ geodSeg a b ↔ dist a p + dist p b = dist a b := by
  constructor
  · rintro ⟨c, hc, u, hu, rfl⟩
    rw [geod_dist_start hc hu, geod_dist_end hc hu]; ring
  · intro h
    obtain ⟨c₁, hc₁⟩ := hX a p
    obtain ⟨c₂, hc₂⟩ := hX p b
    refine ⟨_, hc₁.concat hc₂ h, dist a p,
      ⟨dist_nonneg, by linarith [dist_nonneg (x := p) (y := b)]⟩, ?_⟩
    show (if dist a p ≤ dist a p then c₁ (dist a p) else c₂ (dist a p - dist a p)) = p
    rw [ite_eq_left le_rfl]
    exact hc₁.2.1

/-- In a space `0`-hyperbolic at `o`, a point between `a` and `b` is determined by its distance
to `a`. -/
theorem eq_of_between (o : X)
    (hyp : ∀ a b c : X, gprod o a c ≤ gprod o a b ∨ gprod o c b ≤ gprod o a b)
    {a b p q : X} (hp : dist a p + dist p b = dist a b) (hq : dist a q + dist q b = dist a b)
    (h : dist a p = dist a q) : p = q := by
  have hpq : dist q p = 0 := by
    have h0 := dist_nonneg (x := q) (y := p)
    rcases tripod_of_hyp o hyp (x := q) hp with h1 | h1
    · linarith [dist_comm q a, dist_comm p a]
    · linarith
  exact (dist_eq_zero.1 hpq).symm

/-- A geodesic space that is `0`-hyperbolic at a point is an ℝ-tree. -/
theorem isRTree_of_hyp (hX : IsGeodesicSpace X) (o : X)
    (hyp : ∀ a b c : X, gprod o a c ≤ gprod o a b ∨ gprod o c b ≤ gprod o a b) : IsRTree X := by
  refine ⟨⟨hX, fun a b c c' hc hc' u hu => ?_⟩, fun x y z hI => ?_⟩
  · exact eq_of_between o hyp (a := a) (b := b) (by rw [geod_dist_start hc hu, geod_dist_end hc hu]; ring)
      (by rw [geod_dist_start hc' hu, geod_dist_end hc' hu]; ring)
      (by rw [geod_dist_start hc hu, geod_dist_start hc' hu])
  · -- `x` lies on `[y, z]`
    have key : dist y x + dist x z = dist y z := by
      set g := (dist x y + dist x z - dist y z) / 2 with hg
      have hg0 : 0 ≤ g := by rw [hg]; linarith [dist_triangle y x z, dist_comm y x]
      have hg1 : g ≤ dist x y := by
        rw [hg]; linarith [dist_triangle x y z, dist_comm y x, dist_triangle y x z]
      obtain ⟨c, hc⟩ := hX x y
      have hgI : g ∈ Icc (0 : ℝ) (dist x y) := ⟨hg0, hg1⟩
      have hxp : dist x (c g) = g := geod_dist_start hc hgI
      have hpy : dist (c g) y = dist x y - g := geod_dist_end hc hgI
      have hpz : dist x (c g) + dist (c g) z ≤ dist x z := by
        rcases tripod_of_hyp o hyp (x := z) (y := x) (z := y) (m := c g)
            (by rw [hxp, hpy]; ring) with h1 | h1
        · linarith [dist_comm z (c g), dist_comm (c g) x, dist_comm z x]
        · linarith [dist_comm z (c g), dist_comm z y, dist_comm y z]
      have hp1 : c g ∈ geodSeg y x := (mem_geodSeg_iff hX).2
        (by linarith [dist_comm y (c g), dist_comm y x, dist_comm (c g) x])
      have hp2 : c g ∈ geodSeg x z := (mem_geodSeg_iff hX).2
        (le_antisymm hpz (dist_triangle x (c g) z))
      have hmem : c g ∈ geodSeg y x ∩ geodSeg x z := ⟨hp1, hp2⟩
      rw [hI] at hmem
      have hpx : c g = x := hmem
      rw [hpx, dist_self] at hxp
      linarith [dist_comm x y]
    ext q
    simp only [Set.mem_union, mem_geodSeg_iff hX]
    constructor
    · rintro (h | h)
      · linarith [dist_triangle q x z, dist_triangle y q z]
      · linarith [dist_triangle y x q, dist_triangle y q z]
    · intro h
      rcases tripod_of_hyp o hyp (x := x) h with h1 | h1
      · left; linarith [dist_comm x q, dist_comm q y, dist_comm x y, dist_triangle y q x]
      · right; exact le_antisymm h1 (dist_triangle x q z)

end General

/-- **The metric star is an ℝ-tree.** -/
theorem metricStar_isRTree (k : ℕ) (ℓ : ℝ) : IsRTree (metricStar k ℓ) := by
  rcases isEmpty_or_nonempty (metricStar k ℓ) with hE | ⟨⟨a⟩⟩
  · exact ⟨⟨fun x => (hE.false x).elim, fun x => (hE.false x).elim⟩, fun x => (hE.false x).elim⟩
  · obtain ⟨i, t, ht, -⟩ := metricStar_eq_starPt a
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) ℓ := ⟨le_rfl, ht.1.trans ht.2⟩
    exact isRTree_of_hyp metricStar_geodesic _ (metricStar_hyp i h0)

end CapsetPaper.PartII

end
