module

public import CapsetPaper.Metric.Proof.DirCAT1
public import CapsetPaper.Metric.Proof.Ultralimit
public import CapsetPaper.Metric.Proof.ConeSector

/-!
# Tangent spaces of CAT(0) spaces

* `ultralimit_CAT0`: pointed ultralimits of CAT(0) spaces (nonprincipal ultrafilter) are CAT(0):
  rescaled true midpoints give CN-midpoints (`cat0_of_CNMidpoints`).
* `tangent_dist`: in the tangent space `(L, cls)` of `Y` at `y`,
  `d(cls(c(t/n)), cls(c'(t'/n))) = |t[c], t'[c']|` (cone distance with the angle `∠(c, c')`).
* `tangent_cone_embedding`: the cone over `Σ̄_y Y` embeds isometrically, with convex image, into
  the tangent space, by `t[c] ↦ cls(c(t/n))` on directions and by completion elsewhere; the image
  is convex because `C(Σ̄)` is CAT(0) (II.3.19 and Berestovskii) hence geodesic, and geodesics in
  the CAT(0) space `L` are unique.
-/

@[expose] public section

namespace CapsetPaper.Geom

open Set Filter Topology

universe u v w

theorem tendsto_ultra_of_atTop {ω : Ultrafilter ℕ} (hω : IsNonprincipal ω) {α : Type*}
    {f : ℕ → α} {l : Filter α} (h : Tendsto f atTop l) : Tendsto f (ω : Filter ℕ) l :=
  h.mono_left (hω.trans Nat.cofinite_eq_atTop.le)

theorem bddAbove_range_of_eventually {f : ℕ → ℝ} {M : ℝ} (h : ∀ᶠ n in atTop, f n ≤ M) :
    BddAbove (range f) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have h1 : BddAbove (f '' Iio N) := ((Set.finite_Iio N).image f).bddAbove
  obtain ⟨B, hB⟩ := h1
  refine ⟨max M B, ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases lt_or_ge n N with hn | hn
  · exact le_max_of_le_right (hB ⟨n, hn, rfl⟩)
  · exact le_max_of_le_left (hN n hn)

/-! ### Ultralimits of CAT(0) spaces -/

/-- **Pointed ultralimits of CAT(0) spaces along a nonprincipal ultrafilter are CAT(0).** -/
theorem ultralimit_CAT0 {Y : ℕ → Type u} [∀ n, MetricSpace (Y n)] (ω : Ultrafilter ℕ)
    (o : ∀ n, Y n) (s : ℕ → ℝ) {L : Type v} [MetricSpace L] (cls : (∀ n, Y n) → L)
    (hω : IsNonprincipal ω) (hs : ∀ n, 0 ≤ s n) (hL : IsPointedUltralimit ω o s cls)
    (hY : ∀ n, IsCAT0 (Y n)) : IsCAT0 L := by
  have hcomp : CompleteSpace L := (ultralimit_complete_geodesic_proof Y ω o s L cls hω hs hL).1
  apply cat0_of_CNMidpoints
  intro a b
  obtain ⟨x, hx, rfl⟩ := hL.2 a
  obtain ⟨x', hx', rfl⟩ := hL.2 b
  have hmid : ∀ n, ∃ m : Y n, IsMidpoint m (x n) (x' n) := fun n => by
    obtain ⟨γ, hγ⟩ := (hY n).1 (x n) (x' n)
    have hmem : dist (x n) (x' n) / 2 ∈ Icc (0 : ℝ) (dist (x n) (x' n)) :=
      ⟨by positivity, by linarith [dist_nonneg (x := x n) (y := x' n)]⟩
    refine ⟨γ (dist (x n) (x' n) / 2), hγ.dist_start hmem, ?_⟩
    rw [hγ.dist_end hmem]; ring
  choose μ hμ using hmid
  have hμadm : IsScaledBounded o s μ := by
    obtain ⟨C, hC⟩ := hx.exists_bound
    obtain ⟨C', hC'⟩ := hx'.exists_bound
    refine ⟨C + (C + C') / 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 := dist_triangle (μ n) (x n) (o n)
    have h2 := dist_triangle (x n) (o n) (x' n)
    rw [dist_comm (o n) (x' n)] at h2
    have e1 : dist (μ n) (x n) = dist (x n) (x' n) / 2 := by rw [dist_comm]; exact (hμ n).1
    have := hC n
    have := hC' n
    have hs1 := mul_le_mul_of_nonneg_left h1 (hs n)
    have hs2 := mul_le_mul_of_nonneg_left h2 (hs n)
    show s n * dist (μ n) (o n) ≤ C + (C + C') / 2
    rw [e1] at hs1
    nlinarith
  have hD := hL.1 x x' hx hx'
  refine ⟨cls μ, ⟨?_, ?_⟩, ?_⟩
  · have h1 := hL.1 x μ hx hμadm
    have h2 : Tendsto (fun n => s n * dist (x n) (μ n)) (ω : Filter ℕ)
        (𝓝 (dist (cls x) (cls x') / 2)) := by
      have : (fun n => s n * dist (x n) (μ n)) = fun n => s n * dist (x n) (x' n) / 2 :=
        funext fun n => by rw [(hμ n).1]; ring
      rw [this]; exact hD.div_const 2
    exact tendsto_nhds_unique h1 h2
  · have h1 := hL.1 μ x' hμadm hx'
    have h2 : Tendsto (fun n => s n * dist (μ n) (x' n)) (ω : Filter ℕ)
        (𝓝 (dist (cls x) (cls x') / 2)) := by
      have : (fun n => s n * dist (μ n) (x' n)) = fun n => s n * dist (x n) (x' n) / 2 :=
        funext fun n => by rw [(hμ n).2]; ring
      rw [this]; exact hD.div_const 2
    exact tendsto_nhds_unique h1 h2
  · intro z
    obtain ⟨ζ, hζ, rfl⟩ := hL.2 z
    have hl := (hL.1 ζ μ hζ hμadm).pow 2
    have hr := (((hL.1 ζ x hζ hx).pow 2).div_const 2).add (((hL.1 ζ x' hζ hx').pow 2).div_const 2)
      |>.sub ((hD.pow 2).div_const 4)
    refine le_of_tendsto_of_tendsto' hl hr fun n => ?_
    have hcn := (hY n).2 (ζ n) (x n) (x' n) (μ n) (hμ n)
    have := mul_le_mul_of_nonneg_left hcn (sq_nonneg (s n))
    nlinarith

/-! ### The tangent space and the cone over the directions -/

section TangentCone

variable {Y : Type u} [MetricSpace Y]

/-- Rescaled points of a geodesic issuing from `y` are admissible. -/
theorem scaled_geod_admissible {y : Y} {c : ℝ → Y} (hc : IsGeodesicFrom c y) {t : ℝ}
    (ht : 0 ≤ t) :
    IsScaledBounded (Y := fun _ => Y) (fun _ => y) tangentScale
      (fun n => c (t / tangentScale n)) := by
  obtain ⟨hc0, a, ha, hca⟩ := hc
  apply bddAbove_range_of_eventually (M := t)
  filter_upwards [(tendsto_scale_inv t) (Iic_mem_nhds ha)] with n hn
  simp only [mem_preimage, mem_Iic] at hn
  have hk : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  show ((n : ℝ) + 1) * dist (c (t / ((n : ℝ) + 1))) y ≤ t
  rw [dist_comm, (geodesicPath_of_from hc0 hca ⟨div_nonneg ht hk.le, hn⟩).1]
  field_simp
  exact le_rfl

/-- Distances in the tangent space between rescaled geodesics: the cone formula. -/
theorem tangent_dist (hY : IsCAT0 Y) {y : Y} {ω : Ultrafilter ℕ} {L : Type v} [MetricSpace L]
    {cls : (ℕ → Y) → L} (htan : IsTangentUltralimit ω y cls) {c c' : ℝ → Y}
    (hc : IsGeodesicFrom c y) (hc' : IsGeodesicFrom c' y) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    dist (cls fun n => c (t / tangentScale n)) (cls fun n => c' (t' / tangentScale n)) =
      Real.sqrt (t ^ 2 + t' ^ 2 - 2 * t * t' * Real.cos (alexAngle c c')) := by
  have h1 := htan.2.1 _ _ (scaled_geod_admissible hc ht) (scaled_geod_admissible hc' ht')
  have h2 := tendsto_ultra_of_atTop htan.1 (tendsto_scaled_dist hY hc hc' ht ht')
  exact tendsto_nhds_unique h1 h2

/-- `coneDist t u t u' ≤ t · d(u, u')`. -/
theorem coneDist_same_le {Z : Type*} [MetricSpace Z] {t : ℝ} (ht : 0 ≤ t) (u u' : Z) :
    coneDist t u t u' ≤ t * dist u u' := by
  unfold coneDist
  have h := one_sub_cos_le (dist u u')
  calc Real.sqrt (t ^ 2 + t ^ 2 - 2 * t * t * Real.cos (dist u u'))
      ≤ Real.sqrt ((t * dist u u') ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg t)])
    _ = t * dist u u' := Real.sqrt_sq (by positivity)

/-- Continuity of the cone distance in the two directions. -/
theorem coneDist_tendsto {Z : Type*} [MetricSpace Z] {t t' : ℝ} {u u' : Z} {us us' : ℕ → Z}
    (hu : Tendsto us atTop (𝓝 u)) (hu' : Tendsto us' atTop (𝓝 u')) :
    Tendsto (fun k => coneDist t (us k) t' (us' k)) atTop (𝓝 (coneDist t u t' u')) := by
  unfold coneDist
  exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul
    ((Real.continuous_cos.tendsto _).comp (hu.dist hu')))).sqrt)

/-- **The cone over `Σ̄_y Y` embeds isometrically, with convex image, into the tangent space.** -/
theorem tangent_cone_embedding (hY : IsCAT0 Y) {y : Y} {ω : Ultrafilter ℕ} {L : Type}
    [MetricSpace L] {cls : (ℕ → Y) → L} (htan : IsTangentUltralimit ω y cls) {Sig : Type}
    [MetricSpace Sig] {dir : (ℝ → Y) → Sig} (hdir : IsDirectionsCompletion y dir) :
    ∃ emb : ℝ → Sig → L, IsConvexConeEmbedding emb ∧
      ∀ c : ℝ → Y, IsGeodesicFrom c y → ∀ t : ℝ, 0 ≤ t →
        emb t (dir c) = cls (fun n => c (t / tangentScale n)) := by
  have hL : IsCAT0 L := ultralimit_CAT0 (Y := fun _ => Y) ω (fun _ => y) tangentScale cls htan.1
    (fun n => by show (0 : ℝ) ≤ (n : ℝ) + 1; positivity) htan.2 (fun _ => hY)
  have hLc : CompleteSpace L :=
    (ultralimit_complete_geodesic_proof (fun _ => Y) ω (fun _ => y) tangentScale L cls htan.1
      (fun n => by show (0 : ℝ) ≤ (n : ℝ) + 1; positivity) htan.2).1
  obtain ⟨hcomp, hangle, hdense⟩ := hdir
  have hSig := directions_CAT1_proof Y hY y Sig dir ⟨hcomp, hangle, hdense⟩
  -- the map on directions
  set G : ℝ → (ℝ → Y) → L := fun t c => cls (fun n => c (t / tangentScale n)) with hG
  have hGdist : ∀ c c' : ℝ → Y, IsGeodesicFrom c y → IsGeodesicFrom c' y → ∀ t t' : ℝ, 0 ≤ t →
      0 ≤ t' → dist (G t c) (G t' c') = coneDist t (dir c) t' (dir c') := by
    intro c c' hc hc' t t' ht ht'
    rw [coneDist, hangle c c' hc hc']
    exact tangent_dist hY htan hc hc' ht ht'
  -- approximating sequences of directions
  have hseq : ∀ ξ : Sig, ∀ k : ℕ, ∃ c : ℝ → Y, IsGeodesicFrom c y ∧
      dist (dir c) ξ < 1 / ((k : ℝ) + 1) := fun ξ k => hdense ξ _ (by positivity)
  choose cs hcs hcsd using hseq
  have hcslim : ∀ ξ, Tendsto (fun k => dir (cs ξ k)) atTop (𝓝 ξ) := fun ξ => by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hcsd ξ k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hcauchy : ∀ (ξ : Sig) (t : ℝ), 0 ≤ t → CauchySeq fun k => G t (cs ξ k) := by
    intro ξ t ht
    apply cauchySeq_of_le_tendsto_0 (fun N : ℕ => t * (2 / ((N : ℝ) + 1)))
    · intro n m N hn hm
      rw [hGdist _ _ (hcs ξ n) (hcs ξ m) t t ht ht]
      refine (coneDist_same_le ht _ _).trans (mul_le_mul_of_nonneg_left ?_ ht)
      have h1 := dist_triangle (dir (cs ξ n)) ξ (dir (cs ξ m))
      rw [dist_comm ξ] at h1
      have h2 := hcsd ξ n
      have h3 := hcsd ξ m
      have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      have hm' : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      have : 2 / ((N : ℝ) + 1) = 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := by ring
      linarith
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * t)
      rw [mul_zero] at this
      exact this.congr fun N => by ring
  have hlim : ∀ (t : ℝ) (ξ : Sig), ∃ z : L, 0 ≤ t → Tendsto (fun k => G t (cs ξ k)) atTop (𝓝 z) :=
    fun t ξ => by
      by_cases ht : 0 ≤ t
      · obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (hcauchy ξ t ht)
        exact ⟨z, fun _ => hz⟩
      · exact ⟨cls fun _ => y, fun h => absurd h ht⟩
  choose emb hemb using hlim
  have hembDist : ∀ (t t' : ℝ) (u u' : Sig), 0 ≤ t → 0 ≤ t' →
      dist (emb t u) (emb t' u') = coneDist t u t' u' := by
    intro t t' u u' ht ht'
    have h1 := (hemb t u ht).dist (hemb t' u' ht')
    have h2 : Tendsto (fun k => dist (G t (cs u k)) (G t' (cs u' k))) atTop
        (𝓝 (coneDist t u t' u')) := by
      have : (fun k => dist (G t (cs u k)) (G t' (cs u' k))) =
          fun k => coneDist t (dir (cs u k)) t' (dir (cs u' k)) :=
        funext fun k => hGdist _ _ (hcs u k) (hcs u' k) t t' ht ht'
      rw [this]
      exact coneDist_tendsto (hcslim u) (hcslim u')
    exact tendsto_nhds_unique h1 h2
  have hembDir : ∀ c : ℝ → Y, IsGeodesicFrom c y → ∀ t : ℝ, 0 ≤ t → emb t (dir c) = G t c := by
    intro c hc t ht
    have h1 := (hemb t (dir c) ht).dist (tendsto_const_nhds (x := G t c))
    have h2 : Tendsto (fun k => dist (G t (cs (dir c) k)) (G t c)) atTop (𝓝 0) := by
      have e : (fun k => dist (G t (cs (dir c) k)) (G t c)) =
          fun k => coneDist t (dir (cs (dir c) k)) t (dir c) :=
        funext fun k => hGdist _ _ (hcs (dir c) k) hc t t ht ht
      rw [e]
      have := coneDist_tendsto (t := t) (t' := t) (hcslim (dir c)) (tendsto_const_nhds (x := dir c))
      rw [show coneDist t (dir c) t (dir c) = 0 by
        rw [coneDist, dist_self, Real.cos_zero]
        rw [show t ^ 2 + t ^ 2 - 2 * t * t * 1 = 0 by ring, Real.sqrt_zero]] at this
      exact this
    exact dist_eq_zero.1 (tendsto_nhds_unique h1 h2)
  have hcone : IsConeEmbedding emb := hembDist
  refine ⟨emb, ⟨hcone, ?_⟩, fun c hc t ht => hembDir c hc t ht⟩
  -- convexity: the image is isometric to the CAT(0) cone `C(Σ̄)`
  obtain ⟨K, _, ι, hι⟩ := cone_exists_proof Sig hSig.2
  have hK : IsCAT0 K := cone_CAT0_of_CAT1 hSig.1 hSig.2 hι
  have hpol : ∀ p : K, ∃ r : ℝ, 0 ≤ r ∧ ∃ ξ : Sig, ι r ξ = p := fun p => by
    have : p ∈ coneImage ι := by rw [hι.2]; trivial
    exact this
  choose rr hrr ξξ hξξ using hpol
  set F : K → L := fun p => emb (rr p) (ξξ p) with hF
  have hFdist : ∀ p q : K, dist (F p) (F q) = dist p q := fun p q => by
    show dist (emb (rr p) (ξξ p)) (emb (rr q) (ξξ q)) = dist p q
    rw [hembDist _ _ _ _ (hrr p) (hrr q), ← hι.1 _ _ _ _ (hrr p) (hrr q), hξξ, hξξ]
  have hFι : ∀ (t : ℝ) (ξ : Sig), 0 ≤ t → F (ι t ξ) = emb t ξ := fun t ξ ht => by
    apply dist_eq_zero.1
    show dist (emb (rr (ι t ξ)) (ξξ (ι t ξ))) (emb t ξ) = 0
    rw [hembDist _ _ _ _ (hrr _) ht, ← hι.1 _ _ _ _ (hrr _) ht, hξξ, dist_self]
  have hUL := cat0_uniquelyGeodesic L hL
  apply isGeodConvex_of_geodesics hUL
  rintro _ ⟨t, ht, ξ, rfl⟩ _ ⟨t', ht', ξ', rfl⟩
  obtain ⟨γ, hγ⟩ := hK.1 (ι t ξ) (ι t' ξ')
  have hdd : dist (emb t ξ) (emb t' ξ') = dist (ι t ξ) (ι t' ξ') := by
    rw [hembDist _ _ _ _ ht ht', hι.1 _ _ _ _ ht ht']
  refine ⟨fun τ => F (γ τ), ⟨?_, ?_, ?_⟩, ?_⟩
  · show F (γ 0) = emb t ξ; rw [hγ.1, hFι t ξ ht]
  · show F (γ (dist (emb t ξ) (emb t' ξ'))) = emb t' ξ'
    rw [hdd, hγ.2.1, hFι t' ξ' ht']
  · intro a ha b hb
    rw [hdd] at ha hb
    show dist (F (γ a)) (F (γ b)) = |a - b|
    rw [hFdist, hγ.2.2 a ha b hb]
  · rintro _ ⟨τ, -, rfl⟩
    exact ⟨rr (γ τ), hrr _, ξξ (γ τ), rfl⟩

end TangentCone

end CapsetPaper.Geom

end
