import CapsetPaper.OAIBridge.Defs

/-!
# Bridge G: OpenAI's geodesic and CAT(0) notions versus Paper II's

* `oaiIsGeodesic_of_isGeodesicSpace`, `isGeodesicSpace_of_oaiIsGeodesic`: Paper II's
  `Geom.IsGeodesicSpace` (arc-length paths on `[0, d(x,y)]`) is equivalent to OpenAI's
  `IsGeodesic` (constant-speed segments on `[0, 1]`), by reparametrization.
* `eq_of_cn`: a point at the division distances of a CN segment is the segment point
  (the content of OpenAI's `CATZero.eq_segment_of_dist`, proved here from the definition).
* `isCAT0_of_oaiCATZero`: OpenAI's `CATZero` implies Paper II's `Geom.IsCAT0`.
* `isUniquelyGeodesic_of_oaiCATZero`: OpenAI's `CATZero` implies `Geom.IsUniquelyGeodesic`.
-/

namespace CapsetPaper.OAIBridge

open Set

variable {X : Type*} [MetricSpace X]

theorem oaiIsGeodesic_of_isGeodesicSpace (h : Geom.IsGeodesicSpace X) : OAIIsGeodesic X := by
  intro x y
  obtain ⟨c, hc0, hc1, hc⟩ := h x y
  have hD : 0 ≤ dist x y := dist_nonneg
  refine ⟨fun t => c (t * dist x y), ?_, ?_, ?_⟩
  · simpa using hc0
  · simpa using hc1
  · intro s hs t ht
    have hs' : s * dist x y ∈ Icc (0 : ℝ) (dist x y) :=
      ⟨mul_nonneg hs.1 hD, by nlinarith [hs.1, hs.2, hD]⟩
    have ht' : t * dist x y ∈ Icc (0 : ℝ) (dist x y) :=
      ⟨mul_nonneg ht.1 hD, by nlinarith [ht.1, ht.2, hD]⟩
    show dist (c (s * dist x y)) (c (t * dist x y)) = |s - t| * dist x y
    rw [hc _ hs' _ ht', ← sub_mul, abs_mul, abs_of_nonneg hD]

theorem isGeodesicSpace_of_oaiIsGeodesic (h : OAIIsGeodesic X) : Geom.IsGeodesicSpace X := by
  intro x y
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := h x y
  by_cases hD : dist x y = 0
  · have hxy : x = y := dist_eq_zero.mp hD
    refine ⟨fun _ => x, rfl, hxy, ?_⟩
    intro s hs t ht
    rw [hD] at hs ht
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    simp
  · have hDpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hD)
    refine ⟨fun s => γ (s / dist x y), by simpa using hγ0, by simpa [div_self hD] using hγ1, ?_⟩
    intro s hs t ht
    have hs' : s / dist x y ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hDpos.le, (div_le_one hDpos).mpr hs.2⟩
    have ht' : t / dist x y ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hDpos.le, (div_le_one hDpos).mpr ht.2⟩
    show dist (γ (s / dist x y)) (γ (t / dist x y)) = |s - t|
    rw [hγ _ hs' _ ht', ← sub_div, abs_div, abs_of_pos hDpos, div_mul_cancel₀ _ hD]

/-- A point `p` with `d(x,p) = t·d(x,y)` and `d(p,y) = (1-t)·d(x,y)` is the point `γ t` of any
curve `γ` satisfying the CN inequality at `p` and `t` (OpenAI's `CATZero.eq_segment_of_dist`). -/
theorem eq_of_cn {x y p : X} {γ : ℝ → X} {t : ℝ}
    (hcn : dist p (γ t) ^ 2 ≤ (1 - t) * dist p x ^ 2 + t * dist p y ^ 2 -
      t * (1 - t) * dist x y ^ 2)
    (hx : dist x p = t * dist x y) (hy : dist p y = (1 - t) * dist x y) : p = γ t := by
  rw [dist_comm p x, hx, hy] at hcn
  have e : (1 - t) * (t * dist x y) ^ 2 + t * ((1 - t) * dist x y) ^ 2 -
      t * (1 - t) * dist x y ^ 2 = 0 := by ring
  rw [e] at hcn
  have h0 : dist p (γ t) ≤ 0 := by nlinarith [dist_nonneg (x := p) (y := γ t)]
  exact dist_le_zero.mp h0

theorem isCAT0_of_oaiCATZero (h : OAICATZero X) : Geom.IsCAT0 X := by
  refine ⟨isGeodesicSpace_of_oaiIsGeodesic fun x y => (h x y).imp fun _ hγ => hγ.1, ?_⟩
  intro x y z m hm
  obtain ⟨γ, -, hcn⟩ := h y z
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmγ : m = γ (1 / 2) :=
    eq_of_cn (hcn m _ hhalf) (by rw [hm.1]; ring) (by rw [hm.2]; ring)
  have hx := hcn x _ hhalf
  rw [hmγ]
  linarith

theorem isUniquelyGeodesic_of_oaiCATZero (h : OAICATZero X) : Geom.IsUniquelyGeodesic X := by
  refine ⟨(isCAT0_of_oaiCATZero h).1, ?_⟩
  intro x y c c' hc hc' s hs
  obtain ⟨γ, -, hcn⟩ := h x y
  by_cases hD : dist x y = 0
  · have hs0 : s = 0 := by
      have h2 := hs.2
      rw [hD] at h2
      exact le_antisymm h2 hs.1
    rw [hs0, hc.1, hc'.1]
  · have hDpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hD)
    have ht : s / dist x y ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hDpos.le, (div_le_one hDpos).mpr hs.2⟩
    have key : ∀ c : ℝ → X, Geom.IsGeodesicPath c x y → c s = γ (s / dist x y) := by
      intro c hc
      have hx : dist x (c s) = s / dist x y * dist x y := by
        have h1 := hc.2.2 0 ⟨le_refl 0, dist_nonneg⟩ s hs
        rw [hc.1, zero_sub, abs_neg, abs_of_nonneg hs.1] at h1
        rw [h1, div_mul_cancel₀ _ hD]
      have hy : dist (c s) y = (1 - s / dist x y) * dist x y := by
        have h1 := hc.2.2 s hs (dist x y) ⟨dist_nonneg, le_refl _⟩
        rw [hc.2.1, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])] at h1
        rw [h1, sub_mul, one_mul, div_mul_cancel₀ _ hD]
      exact eq_of_cn (hcn (c s) _ ht) hx hy
    rw [key c hc, key c' hc']

end CapsetPaper.OAIBridge
