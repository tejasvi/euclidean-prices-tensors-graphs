module

public import CapsetPaper.Metric.Proof.CAT1Strict
public import CapsetPaper.Metric.Proof.ConeSector
public import CapsetPaper.Metric.Proof.RTree


/-!
# Lemma 2.3 (the join formula)

The paper statement `PartI.Lemma2_3` is proved from `join_formula` in `PartI/Proof`.

* **Sector charts** (`chart`): for a geodesic `σ` of `Σ` of length `ζ < π`, `P ↦ ‖P‖ · σ(arg P)`
  is an isometry from the planar sector `{arg P ∈ [0, ζ]}` into `C(Σ)` (`chart_dist`).
* The geodesic from `y = ρv` to `z = tw` (`d(v,w) < π`) is the planar segment
  `τ ↦ ρ + τ (cos a + i sin a)` in the chart of `[v, w]`, with `cos a = (t cos ζ - ρ)/h`,
  `sin a = t sin ζ / h` (`seg_geodPath`); for `d(v,w) = π` it starts radially inward
  (`antipodal_geodPath`).  Two geodesics from `y` in a common chart make the planar angle
  (`angle_common_chart`); this gives the formulas for `h, a` and all degenerate cases.
* **(6)**: for geodesics in two different sectors, at every scale `s`
  `cos ∠̄_y(c₀(s), c₁(s)) = cos a₀ cos a₁ + sin a₀ sin a₁ Q(φ₀(s), φ₁(s))` exactly, where `Q` is
  the spherical comparison cosine in `Σ` of the directions `φ_m(s) = arg(ρ + s e^{i a_m})`
  (`join_identity`).  As `s → 0`, the left side tends to `cos β` (angles are strict in the CAT(0)
  cone) and `Q → cos ψ` (`cat1_sphQ_tendsto`).
-/

@[expose] public section

namespace CapsetPaper.Geom

open Set Filter Topology

universe u v

section Chart

variable {Sig : Type*} [MetricSpace Sig] {K : Type*} [MetricSpace K] {emb : ℝ → Sig → K}

/-- The sector chart of a geodesic `σ`: `P ↦ ‖P‖ · σ(arg P)`. -/
noncomputable def chart (emb : ℝ → Sig → K) (σ : ℝ → Sig) (P : ℂ) : K :=
  emb ‖P‖ (σ (Complex.arg P))

theorem chart_dist (hι : IsConeEmbedding emb) {v w : Sig} {σ : ℝ → Sig} (hσ : IsGeodesicPath σ v w)
    {P Q : ℂ} (hP : Complex.arg P ∈ Icc (0 : ℝ) (dist v w))
    (hQ : Complex.arg Q ∈ Icc (0 : ℝ) (dist v w)) :
    dist (chart emb σ P) (chart emb σ Q) = ‖P - Q‖ := by
  unfold chart
  rw [hι _ _ _ _ (norm_nonneg _) (norm_nonneg _), coneDist, hσ.2.2 _ hP _ hQ, Real.cos_abs,
    Real.cos_sub]
  have h1 := Complex.norm_mul_cos_arg P
  have h2 := Complex.norm_mul_sin_arg P
  have h3 := Complex.norm_mul_cos_arg Q
  have h4 := Complex.norm_mul_sin_arg Q
  have hc : ‖P‖ * ‖Q‖ * (Real.cos (Complex.arg P) * Real.cos (Complex.arg Q) +
      Real.sin (Complex.arg P) * Real.sin (Complex.arg Q)) = P.re * Q.re + P.im * Q.im := by
    rw [← h1, ← h2, ← h3, ← h4]; ring
  have e : ‖P‖ ^ 2 + ‖Q‖ ^ 2 - 2 * ‖P‖ * ‖Q‖ * (Real.cos (Complex.arg P) * Real.cos (Complex.arg Q) +
      Real.sin (Complex.arg P) * Real.sin (Complex.arg Q)) = ‖P - Q‖ ^ 2 := by
    have e0 : ∀ X : ℝ, ‖P‖ ^ 2 + ‖Q‖ ^ 2 - 2 * ‖P‖ * ‖Q‖ * X =
        ‖P‖ ^ 2 + ‖Q‖ ^ 2 - 2 * (‖P‖ * ‖Q‖ * X) := fun X => by ring
    rw [e0, hc, Complex.sq_norm, Complex.sq_norm,
      Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  rw [e, Real.sqrt_sq (norm_nonneg _)]

theorem chart_real {v : Sig} {σ : ℝ → Sig} (hσ0 : σ 0 = v) {r : ℝ} (hr : 0 ≤ r) :
    chart emb σ (⟨r, 0⟩ : ℂ) = emb r v := by
  unfold chart
  have e : (⟨r, 0⟩ : ℂ) = (r : ℂ) := Complex.ext rfl rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, Complex.arg_ofReal_of_nonneg hr,
    hσ0]

theorem arg_real_mem {r ζ : ℝ} (hr : 0 ≤ r) (hζ : 0 ≤ ζ) :
    Complex.arg (⟨r, 0⟩ : ℂ) ∈ Icc (0 : ℝ) ζ := by
  have e : (⟨r, 0⟩ : ℂ) = (r : ℂ) := Complex.ext rfl rfl
  rw [e, Complex.arg_ofReal_of_nonneg hr]
  exact ⟨le_rfl, hζ⟩

/-- Distances along a ray. -/
theorem radial_dist (hι : IsConeEmbedding emb) (v : Sig) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (emb a v) (emb b v) = |a - b| := by
  rw [hι a b v v ha hb, coneDist, dist_self, Real.cos_zero,
    show a ^ 2 + b ^ 2 - 2 * a * b * 1 = (a - b) ^ 2 by ring, Real.sqrt_sq_eq_abs]

theorem apex_eq (hι : IsConeEmbedding emb) (v w : Sig) : emb 0 v = emb 0 w := by
  apply dist_eq_zero.1
  rw [hι 0 0 v w le_rfl le_rfl, coneDist_zero_left v 0 w le_rfl]

/-- An eventually constant comparison angle is the Alexandrov angle. -/
theorem alexAngle_of_const {g₁ g₂ : ℝ → K} {y : K} (h1 : g₁ 0 = y) {α ε : ℝ} (hε : 0 < ε)
    (h : ∀ s ∈ Ioo (0 : ℝ) ε, ∀ s' ∈ Ioo (0 : ℝ) ε, compAngle y (g₁ s) (g₂ s') = α) :
    alexAngle g₁ g₂ = α := by
  unfold alexAngle
  rw [h1]
  have hev : (fun st : ℝ × ℝ => compAngle y (g₁ st.1) (g₂ st.2)) =ᶠ[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)]
      fun _ => α := by
    filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hε) (Ioo_mem_nhdsGT hε)] with st hst
    exact h _ hst.1 _ hst.2
  rw [limsup_congr hev, limsup_const]

/-- The comparison angle of a planar configuration. -/
theorem planar_compAngle {y p q : K} {s s' c₁ s₁ c₂ s₂ : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (hu1 : c₁ ^ 2 + s₁ ^ 2 = 1) (hu2 : c₂ ^ 2 + s₂ ^ 2 = 1) (hyp : dist y p = s)
    (hyq : dist y q = s')
    (hpq : dist p q = Real.sqrt ((s * c₁ - s' * c₂) ^ 2 + (s * s₁ - s' * s₂) ^ 2)) :
    compAngle y p q = Real.arccos (c₁ * c₂ + s₁ * s₂) := by
  unfold compAngle
  rw [hyp, hyq, hpq, Real.sq_sqrt (by positivity)]
  congr 1
  rw [div_eq_iff (by positivity)]
  linear_combination (-s ^ 2) * hu1 + (-s' ^ 2) * hu2

/-- Two geodesics from `y = ρv` lying (near `y`) in a common sector chart, as planar rays in
directions `(c₁, s₁)`, `(c₂, s₂)`, make the planar angle. -/
theorem angle_common_chart (hι : IsConeEmbedding emb) {v w : Sig} {σ : ℝ → Sig}
    (hσ : IsGeodesicPath σ v w) {ρ : ℝ} (hρ : 0 < ρ) {g₁ g₂ : ℝ → K} {c₁ s₁ c₂ s₂ ε : ℝ}
    (hε : 0 < ε) (hu1 : c₁ ^ 2 + s₁ ^ 2 = 1) (hu2 : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hg10 : g₁ 0 = emb ρ v)
    (hg1 : ∀ τ ∈ Ioo (0 : ℝ) ε, Complex.arg ⟨ρ + τ * c₁, τ * s₁⟩ ∈ Icc (0 : ℝ) (dist v w) ∧
      g₁ τ = chart emb σ ⟨ρ + τ * c₁, τ * s₁⟩)
    (hg2 : ∀ τ ∈ Ioo (0 : ℝ) ε, Complex.arg ⟨ρ + τ * c₂, τ * s₂⟩ ∈ Icc (0 : ℝ) (dist v w) ∧
      g₂ τ = chart emb σ ⟨ρ + τ * c₂, τ * s₂⟩) :
    alexAngle g₁ g₂ = Real.arccos (c₁ * c₂ + s₁ * s₂) := by
  apply alexAngle_of_const hg10 hε
  intro s hs s' hs'
  obtain ⟨ha1, he1⟩ := hg1 s hs
  obtain ⟨ha2, he2⟩ := hg2 s' hs'
  have hy : emb ρ v = chart emb σ ⟨ρ, 0⟩ := (chart_real hσ.1 hρ.le).symm
  have hay : Complex.arg (⟨ρ, 0⟩ : ℂ) ∈ Icc (0 : ℝ) (dist v w) := arg_real_mem hρ.le dist_nonneg
  have hnorm : ∀ x y : ℝ, ‖(⟨x, y⟩ : ℂ)‖ = Real.sqrt (x ^ 2 + y ^ 2) := fun x y => cnorm_mk x y
  apply planar_compAngle hs.1 hs'.1 hu1 hu2
  · rw [hy, he1, chart_dist hι hσ hay ha1, cmk_sub, hnorm]
    rw [show (ρ - (ρ + s * c₁)) ^ 2 + (0 - s * s₁) ^ 2 = s ^ 2 * (c₁ ^ 2 + s₁ ^ 2) by ring, hu1,
      mul_one, Real.sqrt_sq hs.1.le]
  · rw [hy, he2, chart_dist hι hσ hay ha2, cmk_sub, hnorm]
    rw [show (ρ - (ρ + s' * c₂)) ^ 2 + (0 - s' * s₂) ^ 2 = s' ^ 2 * (c₂ ^ 2 + s₂ ^ 2) by ring, hu2,
      mul_one, Real.sqrt_sq hs'.1.le]
  · rw [he1, he2, chart_dist hι hσ ha1 ha2, cmk_sub, hnorm]
    congr 1; ring

end Chart

section Segments

variable {Sig : Type*} [MetricSpace Sig] {K : Type*} [MetricSpace K] {emb : ℝ → Sig → K}

/-- **The geodesic from `ρv` to `tw` (`d(v,w) < π`) is a planar segment in the chart of `[v,w]`.** -/
theorem seg_geodPath (hU : IsUniquelyGeodesic K) (hι : IsConeEmbedding emb) {v w : Sig}
    {σ : ℝ → Sig} (hσ : IsGeodesicPath σ v w) (hζ : dist v w < Real.pi) {ρ t : ℝ} (hρ : 0 < ρ)
    (ht : 0 ≤ t) (hne : emb t w ≠ emb ρ v) {D ca sa : ℝ} (hD : D = dist (emb ρ v) (emb t w))
    (hca : ca = (t * Real.cos (dist v w) - ρ) / D) (hsa : sa = t * Real.sin (dist v w) / D) :
    0 < D ∧ D ^ 2 = ρ ^ 2 + t ^ 2 - 2 * ρ * t * Real.cos (dist v w) ∧ ca ^ 2 + sa ^ 2 = 1 ∧
      0 ≤ sa ∧
      ∀ τ ∈ Icc (0 : ℝ) D, Complex.arg ⟨ρ + τ * ca, τ * sa⟩ ∈ Icc (0 : ℝ) (dist v w) ∧
        geodPath (emb ρ v) (emb t w) τ = chart emb σ ⟨ρ + τ * ca, τ * sa⟩ := by
  set ζ := dist v w with hζdef
  have hζ0 : 0 ≤ ζ := dist_nonneg
  have hDpos : 0 < D := by rw [hD, dist_comm]; exact dist_pos.2 hne
  have hD2 : D ^ 2 = ρ ^ 2 + t ^ 2 - 2 * ρ * t * Real.cos ζ := by
    rw [hD, hι ρ t v w hρ.le ht, coneDist_sq hρ.le ht]
  have hDne : D ≠ 0 := hDpos.ne'
  have hunit : ca ^ 2 + sa ^ 2 = 1 := by
    rw [hca, hsa, div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hDne), hD2]
    linear_combination t ^ 2 * Real.sin_sq_add_cos_sq ζ
  have hsin : 0 ≤ Real.sin ζ := Real.sin_nonneg_of_nonneg_of_le_pi hζ0 hζ.le
  have hsa0 : 0 ≤ sa := by rw [hsa]; positivity
  -- the planar points
  set P : ℝ → ℂ := fun τ => ⟨ρ + τ * ca, τ * sa⟩ with hP
  have hPseg : ∀ τ, P τ = segPt ρ t ζ (τ / D) := fun τ => by
    apply Complex.ext
    · simp only [hP, segPt, hca]; field_simp; ring
    · simp only [hP, segPt, hsa]; field_simp
  have harg : ∀ τ ∈ Icc (0 : ℝ) D, Complex.arg (P τ) ∈ Icc (0 : ℝ) ζ := by
    intro τ hτ
    have hfrac : τ / D ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hτ.1 hDpos.le, (div_le_one hDpos).2 hτ.2⟩
    rcases eq_or_lt_of_le ht with h0 | htpos
    · have hDρ : D = ρ := by
        have : D ^ 2 = ρ ^ 2 := by rw [hD2, ← h0]; ring
        exact (pow_left_inj₀ hDpos.le hρ.le two_ne_zero).1 this
      have e : P τ = ⟨ρ - τ, 0⟩ := by
        apply Complex.ext
        · simp only [hP, hca, ← h0, hDρ]; field_simp; ring
        · simp only [hP, hsa, ← h0]; ring
      rw [e]
      exact arg_real_mem (by linarith [hτ.2]) hζ0
    · rw [hPseg]
      exact segPt_arg_mem hρ htpos hζ0 hζ hfrac
  -- the chart path is a geodesic from `ρv` to `tw`
  set g : ℝ → K := fun τ => chart emb σ (P τ) with hg
  have hg0 : g 0 = emb ρ v := by
    show chart emb σ (P 0) = emb ρ v
    have e : P 0 = ⟨ρ, 0⟩ := Complex.ext (by simp [hP]) (by simp [hP])
    rw [e, chart_real hσ.1 hρ.le]
  have hgD : g D = emb t w := by
    show chart emb σ (P D) = emb t w
    have e : P D = ⟨t * Real.cos ζ, t * Real.sin ζ⟩ := by
      apply Complex.ext
      · simp only [hP, hca]; field_simp; ring
      · simp only [hP, hsa]; field_simp
    rw [e]
    rcases eq_or_lt_of_le ht with h0 | htpos
    · rw [← h0]
      have e0 : (⟨0 * Real.cos ζ, 0 * Real.sin ζ⟩ : ℂ) = ⟨0, 0⟩ := Complex.ext (by simp) (by simp)
      rw [e0, chart_real hσ.1 le_rfl, apex_eq hι v w]
    · unfold chart
      have e2 : (⟨t * Real.cos ζ, t * Real.sin ζ⟩ : ℂ) =
          (t : ℂ) * (Complex.cos (ζ : ℂ) + Complex.sin (ζ : ℂ) * Complex.I) := by
        apply Complex.ext
        · simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
        · simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      have hargz : Complex.arg ((t : ℂ) * (Complex.cos (ζ : ℂ) + Complex.sin (ζ : ℂ) * Complex.I)) = ζ := by
        rw [Complex.arg_real_mul _ htpos]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hζ.le⟩
      have hnormz : ‖(t : ℂ) * (Complex.cos (ζ : ℂ) + Complex.sin (ζ : ℂ) * Complex.I)‖ = t := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos, ← Complex.exp_mul_I,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [e2, hargz, hnormz, hσ.2.1]
  have hgd : ∀ τ ∈ Icc (0 : ℝ) D, ∀ τ' ∈ Icc (0 : ℝ) D, dist (g τ) (g τ') = |τ - τ'| := by
    intro τ hτ τ' hτ'
    show dist (chart emb σ (P τ)) (chart emb σ (P τ')) = |τ - τ'|
    rw [chart_dist hι hσ (harg τ hτ) (harg τ' hτ'), hP, cmk_sub, cnorm_mk]
    rw [show (ρ + τ * ca - (ρ + τ' * ca)) ^ 2 + (τ * sa - τ' * sa) ^ 2 =
      (τ - τ') ^ 2 * (ca ^ 2 + sa ^ 2) by ring, hunit, mul_one, Real.sqrt_sq_eq_abs]
  have hgeod : IsGeodesicPath g (emb ρ v) (emb t w) := by
    refine ⟨hg0, ?_, ?_⟩
    · rw [← hD]; exact hgD
    · rw [← hD]; exact hgd
  refine ⟨hDpos, hD2, hunit, hsa0, fun τ hτ => ⟨harg τ hτ, ?_⟩⟩
  have hspec := geodPath_spec (hU.1 (emb ρ v) (emb t w))
  exact hU.2 _ _ _ _ hspec hgeod (by rw [← hD]; exact hτ)

/-- For `d(v,w) = π` the geodesic from `ρv` to `tw` starts radially inward. -/
theorem antipodal_geodPath (hU : IsUniquelyGeodesic K) (hι : IsConeEmbedding emb) {v w : Sig}
    (hvw : dist v w = Real.pi) {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) :
    ∀ τ ∈ Icc (0 : ℝ) ρ, geodPath (emb ρ v) (emb t w) τ = emb (ρ - τ) v := by
  have hyo : dist (emb ρ v) (emb 0 v) = ρ := by rw [radial_dist hι v hρ.le le_rfl, sub_zero, abs_of_pos hρ]
  have hoz : dist (emb 0 v) (emb t w) = t := by
    rw [hι 0 t v w le_rfl ht, coneDist_zero_left v t w ht]
  have hyz : dist (emb ρ v) (emb t w) = ρ + t := cone_antipodal_proof Sig K emb hι v w ρ t hρ.le ht hvw
  have h1 : IsGeodesicPath (fun τ => emb (ρ - τ) v) (emb ρ v) (emb 0 v) := by
    refine ⟨by simp, by show emb (ρ - dist (emb ρ v) (emb 0 v)) v = emb 0 v; rw [hyo, sub_self], ?_⟩
    intro a ha b hb
    rw [hyo] at ha hb
    rw [radial_dist hι v (by linarith [ha.2]) (by linarith [hb.2])]
    rw [show ρ - a - (ρ - b) = -(a - b) by ring, abs_neg]
  have h2 : IsGeodesicPath (fun τ => emb τ w) (emb 0 v) (emb t w) := by
    refine ⟨apex_eq hι w v, by rw [hoz], ?_⟩
    intro a ha b hb
    rw [hoz] at ha hb
    exact radial_dist hι w ha.1 hb.1
  have hc := h1.concat h2 (by rw [hyo, hoz, hyz])
  intro τ hτ
  have hspec := geodPath_spec (hU.1 (emb ρ v) (emb t w))
  rw [hU.2 _ _ _ _ hspec hc ⟨hτ.1, by rw [hyz]; linarith [hτ.2]⟩]
  simp only [hyo]
  rw [ite_eq_left_iff.2 (fun h => absurd hτ.2 h)]

end Segments

/-! ### Rays from `y = ρv` -/

section Rays

variable {Sig : Type*} [MetricSpace Sig] {K : Type*} [MetricSpace K] {emb : ℝ → Sig → K}

/-- `g` is, near `0`, the planar ray from `ρ` in direction `(c, s)` in the chart of `σ : v → w`. -/
def IsChartRay (emb : ℝ → Sig → K) (σ : ℝ → Sig) (v w : Sig) (ρ : ℝ) (g : ℝ → K) (c s : ℝ) :
    Prop :=
  IsGeodesicPath σ v w ∧ c ^ 2 + s ^ 2 = 1 ∧ g 0 = emb ρ v ∧ ∃ ε > 0, ∀ τ ∈ Ioo (0 : ℝ) ε,
    Complex.arg ⟨ρ + τ * c, τ * s⟩ ∈ Icc (0 : ℝ) (dist v w) ∧ g τ = chart emb σ ⟨ρ + τ * c, τ * s⟩

/-- `g` is, near `0`, the radial ray `τ ↦ (ρ + τc) v`. -/
def IsRadialRay (emb : ℝ → Sig → K) (v : Sig) (ρ : ℝ) (g : ℝ → K) (c : ℝ) : Prop :=
  c ^ 2 = 1 ∧ g 0 = emb ρ v ∧ ∃ ε > 0, ∀ τ ∈ Ioo (0 : ℝ) ε, 0 ≤ ρ + τ * c ∧ g τ = emb (ρ + τ * c) v

theorem IsRadialRay.toChart {v w : Sig} {σ : ℝ → Sig} (hσ : IsGeodesicPath σ v w) {ρ : ℝ}
    {g : ℝ → K} {c : ℝ} (h : IsRadialRay emb v ρ g c) : IsChartRay emb σ v w ρ g c 0 := by
  obtain ⟨hc, hg0, ε, hε, hg⟩ := h
  refine ⟨hσ, by rw [hc]; ring, hg0, ε, hε, fun τ hτ => ?_⟩
  obtain ⟨hpos, heq⟩ := hg τ hτ
  have e : (⟨ρ + τ * c, τ * 0⟩ : ℂ) = ⟨ρ + τ * c, 0⟩ := by rw [mul_zero]
  rw [e]
  exact ⟨arg_real_mem hpos dist_nonneg, by rw [heq, chart_real hσ.1 hpos]⟩

theorem angle_chartRays (hι : IsConeEmbedding emb) {v w : Sig} {σ : ℝ → Sig} {ρ : ℝ} (hρ : 0 < ρ)
    {g₁ g₂ : ℝ → K} {c₁ s₁ c₂ s₂ : ℝ} (h1 : IsChartRay emb σ v w ρ g₁ c₁ s₁)
    (h2 : IsChartRay emb σ v w ρ g₂ c₂ s₂) :
    alexAngle g₁ g₂ = Real.arccos (c₁ * c₂ + s₁ * s₂) := by
  obtain ⟨hσ, hu1, hg10, ε₁, hε₁, hr1⟩ := h1
  obtain ⟨-, hu2, -, ε₂, hε₂, hr2⟩ := h2
  exact angle_common_chart hι hσ hρ (lt_min hε₁ hε₂) hu1 hu2 hg10
    (fun τ hτ => hr1 τ ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩)
    (fun τ hτ => hr2 τ ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩)

theorem trivial_geod (v : Sig) : IsGeodesicPath (fun _ : ℝ => v) v v := by
  refine ⟨rfl, rfl, fun a ha b hb => ?_⟩
  rw [dist_self] at ha hb
  rw [le_antisymm ha.2 ha.1, le_antisymm hb.2 hb.1, dist_self, sub_self, abs_zero]

theorem outward_radial (v : Sig) {ρ : ℝ} (hρ : 0 < ρ) :
    IsRadialRay emb v ρ (fun s => emb (ρ + s) v) 1 :=
  ⟨by ring, by simp, 1, one_pos, fun τ hτ => ⟨by linarith [hτ.1], by rw [mul_one]⟩⟩

/-- The geodesic from `y = ρv` to `z = tw` as a ray, with `h = d(y,z)`,
`c = (t cos ζ - ρ)/h`, `s = t sin ζ / h`. -/
theorem target_ray (hU : IsUniquelyGeodesic K) (hι : IsConeEmbedding emb) (hcat : IsCAT1 Sig)
    (hdiam : DiamLePi Sig) {v w : Sig} {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t)
    (hne : emb t w ≠ emb ρ v) {h c s : ℝ} (hh : h = dist (emb ρ v) (emb t w))
    (hc : c = (t * Real.cos (dist v w) - ρ) / h) (hs : s = t * Real.sin (dist v w) / h) :
    0 < h ∧ h ^ 2 = ρ ^ 2 + t ^ 2 - 2 * ρ * t * Real.cos (dist v w) ∧ c ^ 2 + s ^ 2 = 1 ∧
      0 ≤ s ∧
      (dist v w < Real.pi →
        IsChartRay emb (geodPath v w) v w ρ (geodPath (emb ρ v) (emb t w)) c s) ∧
      (s = 0 → IsRadialRay emb v ρ (geodPath (emb ρ v) (emb t w)) c) := by
  have hg0 : geodPath (emb ρ v) (emb t w) 0 = emb ρ v := (geodPath_spec (hU.1 _ _)).1
  rcases lt_or_eq_of_le (hdiam v w) with hζ | hζ
  · have hσ : IsGeodesicPath (geodPath v w) v w := geodPath_spec (hcat.1 v w hζ)
    obtain ⟨hpos, hh2, hunit, hs0, hrep⟩ := seg_geodPath hU hι hσ hζ hρ ht hne hh hc hs
    have hchart : IsChartRay emb (geodPath v w) v w ρ (geodPath (emb ρ v) (emb t w)) c s :=
      ⟨hσ, hunit, hg0, h, hpos, fun τ hτ => hrep τ ⟨hτ.1.le, hτ.2.le⟩⟩
    refine ⟨hpos, hh2, hunit, hs0, fun _ => hchart, fun hs0' => ?_⟩
    refine ⟨by rw [hs0'] at hunit; linarith, hg0, h, hpos, fun τ hτ => ?_⟩
    obtain ⟨harg, heq⟩ := hrep τ ⟨hτ.1.le, hτ.2.le⟩
    rw [hs0', mul_zero] at harg heq
    have hnn : 0 ≤ ρ + τ * c := by
      by_contra hneg
      push Not at hneg
      have : Complex.arg (⟨ρ + τ * c, 0⟩ : ℂ) = Real.pi := by
        have e : (⟨ρ + τ * c, 0⟩ : ℂ) = ((ρ + τ * c : ℝ) : ℂ) := Complex.ext rfl rfl
        rw [e, Complex.arg_ofReal_of_neg hneg]
      rw [this] at harg
      linarith [harg.2]
    exact ⟨hnn, by rw [heq, chart_real hσ.1 hnn]⟩
  · have hhval : h = ρ + t := by
      rw [hh]; exact cone_antipodal_proof Sig K emb hι v w ρ t hρ.le ht hζ
    have hpos : 0 < h := by rw [hhval]; linarith
    have hcval : c = -1 := by
      rw [hc, hζ, Real.cos_pi, hhval]; field_simp; ring
    have hsval : s = 0 := by rw [hs, hζ, Real.sin_pi, mul_zero, zero_div]
    refine ⟨hpos, ?_, by rw [hcval, hsval]; norm_num, by rw [hsval], fun h' => absurd hζ h'.ne,
      fun _ => ?_⟩
    · rw [hhval, hζ, Real.cos_pi]; ring
    · refine ⟨by rw [hcval]; norm_num, hg0, ρ, hρ, fun τ hτ => ?_⟩
      rw [hcval]
      refine ⟨by linarith [hτ.2], ?_⟩
      rw [antipodal_geodPath hU hι hζ hρ ht τ ⟨hτ.1.le, hτ.2.le⟩]
      congr 1; ring

/-- The angle `a` between `[y, z]` and the outward ray is `arccos c`. -/
theorem target_angle (hU : IsUniquelyGeodesic K) (hι : IsConeEmbedding emb) (hcat : IsCAT1 Sig)
    (hdiam : DiamLePi Sig) {v w : Sig} {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t)
    (hne : emb t w ≠ emb ρ v) {h c s : ℝ} (hh : h = dist (emb ρ v) (emb t w))
    (hc : c = (t * Real.cos (dist v w) - ρ) / h) (hs : s = t * Real.sin (dist v w) / h) :
    alexAngle (geodPath (emb ρ v) (emb t w)) (fun s => emb (ρ + s) v) = Real.arccos c := by
  obtain ⟨-, -, -, -, hchart, hrad⟩ := target_ray hU hι hcat hdiam hρ ht hne hh hc hs
  rcases lt_or_eq_of_le (hdiam v w) with hζ | hζ
  · have h1 := hchart hζ
    have h2 := (outward_radial (emb := emb) v hρ).toChart h1.1
    rw [angle_chartRays hι hρ h1 h2]
    congr 1; ring
  · have hs0 : s = 0 := by rw [hs, hζ, Real.sin_pi, mul_zero, zero_div]
    have h1 := (hrad hs0).toChart (trivial_geod v)
    have h2 := (outward_radial (emb := emb) v hρ).toChart (trivial_geod v)
    rw [angle_chartRays hι hρ h1 h2]
    congr 1; ring

/-- If one of the two geodesics is radial (`s₀ = 0`), `cos β = c₀ c₁`. -/
theorem pair_radial (hU : IsUniquelyGeodesic K) (hι : IsConeEmbedding emb) (hcat : IsCAT1 Sig)
    (hdiam : DiamLePi Sig) {v w₀ w₁ : Sig} {ρ t₀ t₁ : ℝ} (hρ : 0 < ρ) (ht₀ : 0 ≤ t₀)
    (ht₁ : 0 ≤ t₁) (hne₀ : emb t₀ w₀ ≠ emb ρ v) (hne₁ : emb t₁ w₁ ≠ emb ρ v)
    {h₀ c₀ s₀ h₁ c₁ s₁ : ℝ} (hh₀ : h₀ = dist (emb ρ v) (emb t₀ w₀))
    (hc₀ : c₀ = (t₀ * Real.cos (dist v w₀) - ρ) / h₀) (hs₀ : s₀ = t₀ * Real.sin (dist v w₀) / h₀)
    (hh₁ : h₁ = dist (emb ρ v) (emb t₁ w₁))
    (hc₁ : c₁ = (t₁ * Real.cos (dist v w₁) - ρ) / h₁) (hs₁ : s₁ = t₁ * Real.sin (dist v w₁) / h₁)
    (hrad : s₀ = 0 ∨ s₁ = 0) :
    Real.cos (angleAt (emb ρ v) (emb t₀ w₀) (emb t₁ w₁)) = c₀ * c₁ := by
  obtain ⟨-, -, hu₀, -, hch₀, hr₀⟩ := target_ray hU hι hcat hdiam hρ ht₀ hne₀ hh₀ hc₀ hs₀
  obtain ⟨-, -, hu₁, -, hch₁, hr₁⟩ := target_ray hU hι hcat hdiam hρ ht₁ hne₁ hh₁ hc₁ hs₁
  have hc0b : c₀ ^ 2 ≤ 1 := by nlinarith [sq_nonneg s₀]
  have hc1b : c₁ ^ 2 ≤ 1 := by nlinarith [sq_nonneg s₁]
  have hprod : |c₀ * c₁| ≤ 1 := by
    rw [abs_mul]
    have h0 := (sq_le_one_iff_abs_le_one c₀).1 hc0b
    have h1 := (sq_le_one_iff_abs_le_one c₁).1 hc1b
    nlinarith [abs_nonneg c₀, abs_nonneg c₁]
  have hfin : ∀ α, α = Real.arccos (c₀ * c₁) → Real.cos α = c₀ * c₁ := fun α hα => by
    rw [hα, Real.cos_arccos (abs_le.1 hprod).1 (abs_le.1 hprod).2]
  unfold angleAt
  rcases hrad with h0 | h0
  · have hg₀ := hr₀ h0
    rcases lt_or_eq_of_le (hdiam v w₁) with hζ | hζ
    · have hc1 := hch₁ hζ
      apply hfin
      rw [angle_chartRays hι hρ (hg₀.toChart hc1.1) hc1]; ring_nf
    · have hs1 : s₁ = 0 := by rw [hs₁, hζ, Real.sin_pi, mul_zero, zero_div]
      apply hfin
      rw [angle_chartRays hι hρ (hg₀.toChart (trivial_geod v)) ((hr₁ hs1).toChart (trivial_geod v))]
      ring_nf
  · have hg₁ := hr₁ h0
    rcases lt_or_eq_of_le (hdiam v w₀) with hζ | hζ
    · have hc0 := hch₀ hζ
      apply hfin
      rw [angle_chartRays hι hρ hc0 (hg₁.toChart hc0.1)]; ring_nf
    · have hs0 : s₀ = 0 := by rw [hs₀, hζ, Real.sin_pi, mul_zero, zero_div]
      apply hfin
      rw [angle_chartRays hι hρ ((hr₀ hs0).toChart (trivial_geod v)) (hg₁.toChart (trivial_geod v))]
      ring_nf

/-- Directions `arg(ρ + s(c' + i s'))` tend to `0⁺` as `s → 0⁺` (for `s' > 0`). -/
theorem arg_ray_tendsto {ρ c' s' : ℝ} (hρ : 0 < ρ) (hs' : 0 < s') :
    Tendsto (fun s : ℝ => Complex.arg (⟨ρ + s * c', s * s'⟩ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hcont : Continuous (fun s : ℝ => (⟨ρ + s * c', s * s'⟩ : ℂ)) := by
      have e : (fun s : ℝ => (⟨ρ + s * c', s * s'⟩ : ℂ)) =
          fun s : ℝ => ((ρ + s * c' : ℝ) : ℂ) + ((s * s' : ℝ) : ℂ) * Complex.I := by
        funext s; apply Complex.ext <;> simp
      rw [e]
      exact (Complex.continuous_ofReal.comp (by fun_prop)).add
        ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)
    have h0 : (⟨ρ + 0 * c', 0 * s'⟩ : ℂ) = (ρ : ℂ) := Complex.ext (by simp) (by simp)
    have h1 : Tendsto (fun s : ℝ => (⟨ρ + s * c', s * s'⟩ : ℂ)) (𝓝 0) (𝓝 (ρ : ℂ)) := by
      have := hcont.tendsto 0; rwa [h0] at this
    have hat : ContinuousAt Complex.arg (ρ : ℂ) :=
      Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.2 hρ)
    have h2 := hat.tendsto.comp h1
    rw [Complex.arg_ofReal_of_nonneg hρ.le] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have him : 0 < (⟨ρ + s * c', s * s'⟩ : ℂ).im := mul_pos hs hs'
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) fun h => ?_
    have := (Complex.arg_eq_zero_iff.1 h.symm).2
    rw [this] at him
    exact lt_irrefl _ him

/-- **The join formula (6)** for two geodesics in two genuine sectors (`s₀, s₁ > 0`). -/
theorem join_main (hK : IsCAT0 K) (hι : IsConeEmbedding emb) (hcat : IsCAT1 Sig)
    (hdiam : DiamLePi Sig) {v w₀ w₁ : Sig} {ρ t₀ t₁ : ℝ} (hρ : 0 < ρ) (ht₀ : 0 ≤ t₀)
    (ht₁ : 0 ≤ t₁) (hne₀ : emb t₀ w₀ ≠ emb ρ v) (hne₁ : emb t₁ w₁ ≠ emb ρ v)
    {h₀ c₀ s₀ h₁ c₁ s₁ : ℝ} (hh₀ : h₀ = dist (emb ρ v) (emb t₀ w₀))
    (hc₀ : c₀ = (t₀ * Real.cos (dist v w₀) - ρ) / h₀) (hs₀ : s₀ = t₀ * Real.sin (dist v w₀) / h₀)
    (hh₁ : h₁ = dist (emb ρ v) (emb t₁ w₁))
    (hc₁ : c₁ = (t₁ * Real.cos (dist v w₁) - ρ) / h₁) (hs₁ : s₁ = t₁ * Real.sin (dist v w₁) / h₁)
    (hs₀pos : 0 < s₀) (hs₁pos : 0 < s₁) :
    Real.cos (angleAt (emb ρ v) (emb t₀ w₀) (emb t₁ w₁)) =
      c₀ * c₁ + s₀ * s₁ * Real.cos (angleAt v w₀ w₁) := by
  have hU := cat0_uniquelyGeodesic K hK
  have hζlt : ∀ {w : Sig} {t h s : ℝ}, s = t * Real.sin (dist v w) / h → 0 < s →
      0 < dist v w ∧ dist v w < Real.pi := by
    intro w t h s hs hspos
    refine ⟨lt_of_le_of_ne dist_nonneg fun h0 => ?_, lt_of_le_of_ne (hdiam v w) fun hπ => ?_⟩
    · rw [hs, ← h0, Real.sin_zero, mul_zero, zero_div] at hspos; exact lt_irrefl _ hspos
    · rw [hs, hπ, Real.sin_pi, mul_zero, zero_div] at hspos; exact lt_irrefl _ hspos
  obtain ⟨hζ₀pos, hζ₀⟩ := hζlt hs₀ hs₀pos
  obtain ⟨hζ₁pos, hζ₁⟩ := hζlt hs₁ hs₁pos
  have hσ₀ : IsGeodesicPath (geodPath v w₀) v w₀ := geodPath_spec (hcat.1 v w₀ hζ₀)
  have hσ₁ : IsGeodesicPath (geodPath v w₁) v w₁ := geodPath_spec (hcat.1 v w₁ hζ₁)
  obtain ⟨hD₀, -, hu₀, -, hrep₀⟩ := seg_geodPath hU hι hσ₀ hζ₀ hρ ht₀ hne₀ hh₀ hc₀ hs₀
  obtain ⟨hD₁, -, hu₁, -, hrep₁⟩ := seg_geodPath hU hι hσ₁ hζ₁ hρ ht₁ hne₁ hh₁ hc₁ hs₁
  have hg₀ : IsGeodesicPath (geodPath (emb ρ v) (emb t₀ w₀)) (emb ρ v) (emb t₀ w₀) :=
    geodPath_spec (hU.1 _ _)
  have hg₁ : IsGeodesicPath (geodPath (emb ρ v) (emb t₁ w₁)) (emb ρ v) (emb t₁ w₁) :=
    geodPath_spec (hU.1 _ _)
  have hgf₀ : IsGeodesicFrom (geodPath (emb ρ v) (emb t₀ w₀)) (emb ρ v) :=
    ⟨hg₀.1, h₀, hD₀, by rw [hh₀]; exact hg₀.2.2⟩
  have hgf₁ : IsGeodesicFrom (geodPath (emb ρ v) (emb t₁ w₁)) (emb ρ v) :=
    ⟨hg₁.1, h₁, hD₁, by rw [hh₁]; exact hg₁.2.2⟩
  have hβ := cat0_angle_strict K hK (emb ρ v) _ _ hgf₀ hgf₁
  have hdiag : Tendsto (fun s : ℝ => (s, s)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
    Tendsto.prodMk tendsto_id tendsto_id
  have hβs := (Real.continuous_cos.tendsto _).comp (hβ.comp hdiag)
  have hφ : Tendsto (fun s : ℝ => (Complex.arg (⟨ρ + s * c₀, s * s₀⟩ : ℂ),
      Complex.arg (⟨ρ + s * c₁, s * s₁⟩ : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
    (arg_ray_tendsto hρ hs₀pos).prodMk (arg_ray_tendsto hρ hs₁pos)
  have hσf₀ : IsGeodesicFrom (geodPath v w₀) v := ⟨hσ₀.1, dist v w₀, hζ₀pos, hσ₀.2.2⟩
  have hσf₁ : IsGeodesicFrom (geodPath v w₁) v := ⟨hσ₁.1, dist v w₁, hζ₁pos, hσ₁.2.2⟩
  have hQ := (cat1_sphQ_tendsto hcat hσf₀ hσf₁).comp hφ
  have hRHS := (tendsto_const_nhds (x := c₀ * c₁)).add
    ((tendsto_const_nhds (x := s₀ * s₁)).mul hQ)
  have hid : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ((fun st : ℝ × ℝ => Real.cos (compAngle (emb ρ v) (geodPath (emb ρ v) (emb t₀ w₀) st.1)
        (geodPath (emb ρ v) (emb t₁ w₁) st.2))) ∘ fun s : ℝ => (s, s)) s =
      c₀ * c₁ + s₀ * s₁ * ((fun pq : ℝ × ℝ => sphQ (geodPath v w₀) (geodPath v w₁) pq.1 pq.2) ∘
        fun s : ℝ => (Complex.arg (⟨ρ + s * c₀, s * s₀⟩ : ℂ),
          Complex.arg (⟨ρ + s * c₁, s * s₁⟩ : ℂ))) s := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hD₀ hD₁)] with s hs
    simp only [Function.comp]
    have hs0 : 0 < s := hs.1
    have hsD₀ : s ∈ Icc (0 : ℝ) h₀ := ⟨hs.1.le, hs.2.le.trans (min_le_left _ _)⟩
    have hsD₁ : s ∈ Icc (0 : ℝ) h₁ := ⟨hs.1.le, hs.2.le.trans (min_le_right _ _)⟩
    obtain ⟨harg₀, heq₀⟩ := hrep₀ s hsD₀
    obtain ⟨harg₁, heq₁⟩ := hrep₁ s hsD₁
    have hd₀ : dist (emb ρ v) (geodPath (emb ρ v) (emb t₀ w₀) s) = s :=
      hg₀.dist_start (by rw [← hh₀]; exact hsD₀)
    have hd₁ : dist (emb ρ v) (geodPath (emb ρ v) (emb t₁ w₁) s) = s :=
      hg₁.dist_start (by rw [← hh₁]; exact hsD₁)
    set P₀ : ℂ := ⟨ρ + s * c₀, s * s₀⟩ with hP₀
    set P₁ : ℂ := ⟨ρ + s * c₁, s * s₁⟩ with hP₁
    set φ₀ := Complex.arg P₀ with hφ₀
    set φ₁ := Complex.arg P₁ with hφ₁
    have him₀ : 0 < P₀.im := mul_pos hs0 hs₀pos
    have him₁ : 0 < P₁.im := mul_pos hs0 hs₁pos
    have hφ₀pos : 0 < φ₀ := by
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him₀.le) fun h => ?_
      have := (Complex.arg_eq_zero_iff.1 h.symm).2; rw [this] at him₀; exact lt_irrefl _ him₀
    have hφ₁pos : 0 < φ₁ := by
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him₁.le) fun h => ?_
      have := (Complex.arg_eq_zero_iff.1 h.symm).2; rw [this] at him₁; exact lt_irrefl _ him₁
    have hsin₀ : 0 < Real.sin φ₀ :=
      Real.sin_pos_of_pos_of_lt_pi hφ₀pos (lt_of_le_of_lt harg₀.2 hζ₀)
    have hsin₁ : 0 < Real.sin φ₁ :=
      Real.sin_pos_of_pos_of_lt_pi hφ₁pos (lt_of_le_of_lt harg₁.2 hζ₁)
    have hR₀c : ‖P₀‖ * Real.cos φ₀ = ρ + s * c₀ := Complex.norm_mul_cos_arg P₀
    have hR₀s : ‖P₀‖ * Real.sin φ₀ = s * s₀ := Complex.norm_mul_sin_arg P₀
    have hR₁c : ‖P₁‖ * Real.cos φ₁ = ρ + s * c₁ := Complex.norm_mul_cos_arg P₁
    have hR₁s : ‖P₁‖ * Real.sin φ₁ = s * s₁ := Complex.norm_mul_sin_arg P₁
    have hR₀2 : ‖P₀‖ ^ 2 = (ρ + s * c₀) ^ 2 + (s * s₀) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hR₁2 : ‖P₁‖ ^ 2 = (ρ + s * c₁) ^ 2 + (s * s₁) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hdist : dist (geodPath (emb ρ v) (emb t₀ w₀) s) (geodPath (emb ρ v) (emb t₁ w₁) s) ^ 2 =
        ‖P₀‖ ^ 2 + ‖P₁‖ ^ 2 - 2 * ‖P₀‖ * ‖P₁‖ *
          Real.cos (dist (geodPath v w₀ φ₀) (geodPath v w₁ φ₁)) := by
      rw [heq₀, heq₁]
      unfold chart
      rw [hι _ _ _ _ (norm_nonneg _) (norm_nonneg _), coneDist_sq (norm_nonneg _) (norm_nonneg _)]
    set Q := sphQ (geodPath v w₀) (geodPath v w₁) φ₀ φ₁ with hQdef
    have hQmul : Q * (Real.sin φ₀ * Real.sin φ₁) =
        Real.cos (dist (geodPath v w₀ φ₀) (geodPath v w₁ φ₁)) - Real.cos φ₀ * Real.cos φ₁ := by
      rw [hQdef]; unfold sphQ; field_simp
    have key : dist (geodPath (emb ρ v) (emb t₀ w₀) s) (geodPath (emb ρ v) (emb t₁ w₁) s) ^ 2 =
        2 * s ^ 2 - 2 * s ^ 2 * (c₀ * c₁ + s₀ * s₁ * Q) := by
      rw [hdist]
      have hcosδ : Real.cos (dist (geodPath v w₀ φ₀) (geodPath v w₁ φ₁)) =
          Real.cos φ₀ * Real.cos φ₁ + Real.sin φ₀ * Real.sin φ₁ * Q := by linarith [hQmul]
      rw [hcosδ]
      linear_combination hR₀2 + hR₁2 - 2 * (‖P₁‖ * Real.cos φ₁) * hR₀c -
        2 * (ρ + s * c₀) * hR₁c - 2 * Q * (‖P₁‖ * Real.sin φ₁) * hR₀s -
        2 * Q * (s * s₀) * hR₁s + s ^ 2 * hu₀ + s ^ 2 * hu₁
    rw [cos_compAngle (by rw [hd₀]; exact hs0) (by rw [hd₁]; exact hs0), hd₀, hd₁, key]
    field_simp
    ring
  have hlimeq := tendsto_nhds_unique hβs (hRHS.congr' (hid.mono fun s hs => hs.symm))
  unfold angleAt
  exact hlimeq

end Rays

end CapsetPaper.Geom

end
