import CapsetPaper.PartI.QH.Const
import CapsetPaper.PartI.Proof.Prop4_3
import CapsetPaper.PartI.Euclid.TripodBound
import CapsetPaper.Metric.Proof.Projection
import CapsetPaper.Metric.Proof.RTree

/-!
# Lemma 7.3: Quadratic Height Principle (`lem:qh`) and `eq:qhinf`

Source: Paper II v7 (`FINAL_8`), §7.5 (Lemma 7.3 and equation `eq:qhinf`).

* `exists_nearest_on_geodSeg`: in a Hadamard space, every geodesic segment `[a, b]` is nonempty,
  complete and geodesically convex, so every point `z` has a nearest point `p ∈ [a, b]`.
* `nearest_angle_ge_half_pi`: at a nearest point `p` of a convex set `C` to `z ≠ p`, every
  `q ∈ C` (`q ≠ p`) satisfies `∠_p(q, z) ≥ π/2`.
* `quadratic_height` (**Lemma 7.3**): for any three sites `x₀, x₁, x₂` in a Hadamard spectral space
  over `k`, with `p` the nearest point of `[x₀, x₁]` to `x₂`, `h = d(p, x₂)`, `R₁ = d(p, x₀)`,
  `R₂ = d(p, x₁)` and `d = d(x₀, x₁) = R₁ + R₂`,
  `d + g₀ h² / (d + 2h) ≤ d + (g₀ / 4) h² (1/(R₁ + h) + 1/(R₂ + h))` and
  `d + (g₀ / 4) h² (1/(R₁ + h) + 1/(R₂ + h)) ≤ δ(x₀, x₁, x₂)`.
* `quadratic_height_asymp` (**equation `eq:qhinf`**): when `p` is an interior point (`R₁, R₂ > 0`),
  `d + h² / (5 + 2h / min(R₁, R₂)) · (1/(R₁ + h) + 1/(R₂ + h)) ≤ δ(x₀, x₁, x₂)`.
-/

namespace CapsetPaper.PartI.QH

open Set Filter Topology CapsetPaper.Geom CapsetPaper.PartI CapsetPaper.CompHyp.ConeCert

universe u

/-! ### Nearest-point projection onto a geodesic segment -/

theorem geodSeg_eq_dist_add {X : Type*} [MetricSpace X] (hU : IsUniquelyGeodesic X) (a b : X) :
    geodSeg a b = {w : X | dist a w + dist w b = dist a b} := by
  ext w
  exact ⟨dist_add_of_mem_geodSeg, mem_geodSeg_of_dist_add hU⟩

theorem geodSeg_isComplete {X : Type*} [MetricSpace X] (hHad : IsHadamard X) (a b : X) :
    IsComplete (geodSeg a b) := by
  have : CompleteSpace X := hHad.2
  rw [geodSeg_eq_dist_add (cat0_uniquelyGeodesic X hHad.1) a b]
  have hcl : IsClosed {w : X | dist a w + dist w b = dist a b} :=
    isClosed_eq ((continuous_const.dist continuous_id).add (continuous_id.dist continuous_const))
      continuous_const
  exact hcl.isComplete

theorem geodSeg_isGeodConvex {X : Type*} [MetricSpace X] (hX : IsCAT0 X) (a b : X) :
    IsGeodConvex (geodSeg a b) := by
  have hU := cat0_uniquelyGeodesic X hX
  apply isGeodConvex_of_geodesics hU
  intro x hx y hy
  set c := geodPath a b with hcdef
  have hc : IsGeodesicPath c a b := geodPath_spec (hX.1 a b)
  set s := dist a x with hsdef
  set t := dist a y with htdef
  have hxs : c s = x := eq_of_dist_add_eq hU hc (dist_add_of_mem_geodSeg hx)
  have hyt : c t = y := eq_of_dist_add_eq hU hc (dist_add_of_mem_geodSeg hy)
  have hsI : s ∈ Icc (0 : ℝ) (dist a b) :=
    ⟨dist_nonneg, by linarith [dist_add_of_mem_geodSeg hx, dist_nonneg (x := x) (y := b)]⟩
  have htI : t ∈ Icc (0 : ℝ) (dist a b) :=
    ⟨dist_nonneg, by linarith [dist_add_of_mem_geodSeg hy, dist_nonneg (x := y) (y := b)]⟩
  have hdxy : dist x y = |s - t| := by rw [← hxs, ← hyt]; exact hc.2.2 s hsI t htI
  rcases le_total s t with hst | hts
  · have hd : dist x y = t - s := by rw [hdxy, abs_of_nonpos (by linarith)]; ring
    refine ⟨fun τ => c (s + τ), ⟨?_, ?_, ?_⟩, ?_⟩
    · simp [hxs]
    · show c (s + dist x y) = y
      rw [hd, show s + (t - s) = t by ring, hyt]
    · intro u hu v hv
      rw [hd] at hu hv
      rw [hc.2.2 (s + u) ⟨by linarith [hsI.1, hu.1], by linarith [hu.2, htI.2]⟩
          (s + v) ⟨by linarith [hsI.1, hv.1], by linarith [hv.2, htI.2]⟩]
      ring_nf
    · rintro _ ⟨τ, hτ, rfl⟩
      rw [hd] at hτ
      exact ⟨c, hc, s + τ, ⟨by linarith [hsI.1, hτ.1], by linarith [hτ.2, htI.2]⟩, rfl⟩
  · have hd : dist x y = s - t := by rw [hdxy, abs_of_nonneg (by linarith)]
    refine ⟨fun τ => c (s - τ), ⟨?_, ?_, ?_⟩, ?_⟩
    · simp [hxs]
    · show c (s - dist x y) = y
      rw [hd, show s - (s - t) = t by ring, hyt]
    · intro u hu v hv
      rw [hd] at hu hv
      rw [hc.2.2 (s - u) ⟨by linarith [htI.1, hu.2], by linarith [hu.1, hsI.2]⟩
          (s - v) ⟨by linarith [htI.1, hv.2], by linarith [hv.1, hsI.2]⟩]
      rw [show s - u - (s - v) = -(u - v) by ring, abs_neg]
    · rintro _ ⟨τ, hτ, rfl⟩
      rw [hd] at hτ
      exact ⟨c, hc, s - τ, ⟨by linarith [htI.1, hτ.2], by linarith [hτ.1, hsI.2]⟩, rfl⟩

/-- Nearest point on a geodesic segment `[a, b]` in a Hadamard space. -/
theorem exists_nearest_on_geodSeg {X : Type*} [MetricSpace X] (hHad : IsHadamard X) (a b z : X) :
    ∃ p ∈ geodSeg a b, ∀ w ∈ geodSeg a b, dist z p ≤ dist z w := by
  have ha : a ∈ geodSeg a b :=
    mem_geodSeg_of_dist_add (cat0_uniquelyGeodesic X hHad.1) (by rw [dist_self, zero_add])
  exact proj_exists hHad.1 ⟨a, ha⟩ (geodSeg_isComplete hHad a b) (geodSeg_isGeodConvex hHad.1 a b) z

/-- At a nearest point `p` of a convex set `C` to `z ≠ p`, the Alexandrov angle `∠_p(q, z)` is at
least `π/2` for every `q ∈ C` (`q ≠ p`). -/
theorem nearest_angle_ge_half_pi {X : Type*} [MetricSpace X] (hX : IsCAT0 X) {C : Set X}
    (hconv : IsGeodConvex C) {z p q : X} (hpC : p ∈ C) (hp : ∀ w ∈ C, dist z p ≤ dist z w)
    (hqC : q ∈ C) (hqp : q ≠ p) (hzp : z ≠ p) :
    Real.pi / 2 ≤ alexAngle (geodPath p q) (geodPath p z) := by
  have hgp : IsGeodesicPath (geodPath p q) p q := geodPath_spec (hX.1 p q)
  have hgz : IsGeodesicPath (geodPath p z) p z := geodPath_spec (hX.1 p z)
  have hdpq : 0 < dist p q := dist_pos.2 hqp.symm
  have hdpz : 0 < dist p z := dist_pos.2 hzp.symm
  have hfp : IsGeodesicFrom (geodPath p q) p := ⟨hgp.1, dist p q, hdpq, hgp.2.2⟩
  have hfz : IsGeodesicFrom (geodPath p z) p := ⟨hgz.1, dist p z, hdpz, hgz.2.2⟩
  have hfv := cat0_first_variation X hX p z (geodPath p q) hfp hzp
  by_contra hlt
  push Not at hlt
  have hang0 : 0 ≤ alexAngle (geodPath p q) (geodPath p z) := (cat0_alexAngle_mem hX hfp hfz).1
  set κ := Real.cos (alexAngle (geodPath p q) (geodPath p z)) with hκdef
  have hκ : 0 < κ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
  have hev := hfv.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < κ / 2))
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) (dist p q) := Ioo_mem_nhdsGT hdpq
  obtain ⟨t, ht1, ht2⟩ := (Filter.Eventually.and hev hev2).exists
  have ht1' : (dist (geodPath p q t) z - dist p z + t * κ) / t < κ / 2 := ht1
  have hmem : geodPath p q t ∈ C :=
    (hconv p hpC q hqC).2 _ hgp ⟨t, ⟨ht2.1.le, ht2.2.le⟩, rfl⟩
  have hmin := hp _ hmem
  rw [dist_comm z (geodPath p q t), dist_comm z p] at hmin
  rw [div_lt_iff₀ ht2.1] at ht1'
  nlinarith [ht2.1, hκ]

/-- Alexandrov angle ≤ comparison angle implies `d(q, z) ≥ d(p, q) + d(p, z) (-cos ∠_p(q, z))`
when `∠_p(q, z) ≥ π/2`. -/
theorem dist_ge_of_alexAngle {X : Type*} [MetricSpace X] (hX : IsCAT0 X) {p q z : X}
    (hqp : q ≠ p) (hzp : z ≠ p)
    (hge : Real.pi / 2 ≤ alexAngle (geodPath p q) (geodPath p z)) :
    dist p q + dist p z * (-Real.cos (alexAngle (geodPath p q) (geodPath p z))) ≤ dist q z := by
  have hgp : IsGeodesicPath (geodPath p q) p q := geodPath_spec (hX.1 p q)
  have hgz : IsGeodesicPath (geodPath p z) p z := geodPath_spec (hX.1 p z)
  have hR : 0 < dist p q := dist_pos.2 hqp.symm
  have hh : 0 < dist p z := dist_pos.2 hzp.symm
  have hle : alexAngle (geodPath p q) (geodPath p z) ≤ compAngle p q z := by
    have h1 := cat0_alexAngle_le_compAngle hX hgp.1 hgp.2.2 hgz.1 hgz.2.2 hR le_rfl hh le_rfl
    rwa [hgp.2.1, hgz.2.1] at h1
  have hang0 : 0 ≤ alexAngle (geodPath p q) (geodPath p z) := by linarith [Real.pi_pos]
  have hcos_le : Real.cos (compAngle p q z) ≤ Real.cos (alexAngle (geodPath p q) (geodPath p z)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi hang0 (compAngle_le_pi p q z) hle
  rw [cos_compAngle hR hh] at hcos_le
  set c := -Real.cos (alexAngle (geodPath p q) (geodPath p z)) with hcdef
  have hc1 : c ≤ 1 := by linarith [Real.neg_one_le_cos (alexAngle (geodPath p q) (geodPath p z))]
  have hc0 : 0 ≤ c := by
    rw [hcdef]
    have hπ : alexAngle (geodPath p q) (geodPath p z) ≤ Real.pi := hle.trans (compAngle_le_pi p q z)
    linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])]
  have h2Rh : 0 < 2 * dist p q * dist p z := by positivity
  rw [div_le_iff₀ h2Rh] at hcos_le
  have hsq : (dist p q + dist p z * c) ^ 2 ≤ dist q z ^ 2 := by
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    have hh2 : dist p z ^ 2 * c ^ 2 ≤ dist p z ^ 2 := by nlinarith
    nlinarith
  exact le_of_sq_le_sq' dist_nonneg hsq

/-! ### Endpoint case of Lemma 7.3 -/

set_option maxHeartbeats 1000000 in
/-- Endpoint case: if `x j` (`j ≠ 2`, `i ≠ j`, `i ≠ 2`) is a nearest point of `[x i, x j]` to `x 2`,
then `d(x i, x j) + d(x j, x 2) / 2 ≤ δ(x)`. -/
theorem endpoint_bound {k : Type u} [Field k] (hcalc : H_calc k) (hlim : H_limits k)
    (hgeod : H_geod k) (hcat : H_cat k) (hpatch : H_patch k)
    {Y : Type} [MetricSpace Y] (P : SpectralSpace k Y) (hHad : IsHadamard Y) (x : Fin 3 → Y)
    {i j : Fin 3} (hij : i ≠ j) (hi2 : i ≠ 2) (hj2 : j ≠ 2)
    (hnear : ∀ w ∈ geodSeg (x i) (x j), dist (x 2) (x j) ≤ dist (x 2) w) :
    dist (x i) (x j) + dist (x j) (x 2) / 2 ≤ δ3 P x := by
  classical
  have hY : IsCAT0 Y := hHad.1
  by_cases h2j : x 2 = x j
  · rw [h2j, dist_self]; linarith [Euclid.dist_le_delta3 P x i j]
  by_cases hijx : x i = x j
  · rw [hijx, dist_self, zero_add]
    have h1 := Euclid.dist_le_delta3 P x j 2
    linarith [dist_nonneg (x := x j) (y := x 2)]
  set d := dist (x j) (x i) with hddef
  set h := dist (x j) (x 2) with hhdef
  have hd : 0 < d := dist_pos.2 (Ne.symm hijx)
  have hh : 0 < h := dist_pos.2 (Ne.symm h2j)
  have hd_eq : dist (x i) (x j) = d := dist_comm _ _
  rw [hd_eq]
  have hconv := geodSeg_isGeodConvex hY (x i) (x j)
  have hU := cat0_uniquelyGeodesic Y hY
  have hxiC : x i ∈ geodSeg (x i) (x j) :=
    mem_geodSeg_of_dist_add hU (by rw [dist_self, zero_add])
  have hxjC : x j ∈ geodSeg (x i) (x j) :=
    mem_geodSeg_of_dist_add hU (by rw [dist_self, add_zero])
  have hge := nearest_angle_ge_half_pi hY hconv hxjC hnear hxiC hijx h2j
  have hgi : IsGeodesicPath (geodPath (x j) (x i)) (x j) (x i) := geodPath_spec (hY.1 (x j) (x i))
  have hg2 : IsGeodesicPath (geodPath (x j) (x 2)) (x j) (x 2) := geodPath_spec (hY.1 (x j) (x 2))
  have hfi : IsGeodesicFrom (geodPath (x j) (x i)) (x j) := ⟨hgi.1, d, hd, hgi.2.2⟩
  have hf2 : IsGeodesicFrom (geodPath (x j) (x 2)) (x j) := ⟨hg2.1, h, hh, hg2.2.2⟩
  obtain ⟨L, _, PL, Sig, _, dir, emb, hL, hdir, hemb, hprice⟩ :=
    blowup_package hcalc hlim hgeod hcat P hHad (x j) ⟨_, hfi⟩
  have hSig := directions_CAT1_proof Y hY (x j) Sig dir hdir
  have hι := hemb.1
  have hUL := cat0_uniquelyGeodesic L hL.1
  set e : Fin 3 → Sig := fun m => directionOf dir (x j) (x m) with hedef
  set p' : Fin 3 → L := fun m => emb (dist (x j) (x m)) (e m) with hp'def
  have hδ : δ3 PL p' ≤ δ3 P x := hprice (Fin 3) (Tensor.unit 2) (unit2_nonzero k) x
  have hp'j : p' j = emb 0 (e j) := by show emb (dist (x j) (x j)) (e j) = _; rw [dist_self]
  have hp'i : p' i = emb d (e i) := rfl
  have hp'2 : p' 2 = emb h (e 2) := rfl
  set θ := dist (e i) (e 2) with hθdef
  have hθ_eq : θ = alexAngle (geodPath (x j) (x i)) (geodPath (x j) (x 2)) :=
    hdir.2.1 _ _ hfi hf2
  have hθge : Real.pi / 2 ≤ θ := by rw [hθ_eq]; exact hge
  have hθpos : 0 < θ := by linarith [Real.pi_pos]
  have hθπ : θ ≤ Real.pi := hSig.2 _ _
  rcases eq_or_lt_of_le hθπ with hθeq | hθlt
  · -- `θ = π`: `d(p' i, p' 2) = d + h`
    have hd' : dist (p' i) (p' 2) = d + h :=
      cone_antipodal_proof Sig L emb hι (e i) (e 2) d h hd.le hh.le hθeq
    have h1 := Euclid.dist_le_delta3 PL p' i 2
    linarith
  · -- `π/2 ≤ θ < π`: flat sector over `[e i, e 2]` and (H9)
    have hσ : IsGeodesicPath (geodPath (e i) (e 2)) (e i) (e 2) := geodPath_spec (hSig.1.1 _ _ hθlt)
    obtain ⟨eS, hflatS, heS⟩ := sector_flat hι hUL hσ hθpos hθπ
    have hji : j ≠ i := Ne.symm hij
    have hm3 := fin3_cases hji hj2 hi2
    set Pm : Fin 3 → ℂ := fun m => if m = j then 0 else if m = i then ⟨d, 0⟩
      else ⟨h * Real.cos θ, h * Real.sin θ⟩ with hPmdef
    have hPj : Pm j = 0 := by simp [hPmdef]
    have hPi : Pm i = ⟨d, 0⟩ := by simp [hPmdef, hij]
    have hP2 : Pm 2 = ⟨h * Real.cos θ, h * Real.sin θ⟩ := by
      simp [hPmdef, Ne.symm hj2, Ne.symm hi2]
    have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos hθlt
    have hPS : ∀ m, Pm m ∈ sectorSet θ := by
      intro m
      rcases hm3 m with hm | hm | hm <;> rw [hm]
      · rw [hPj]; exact ⟨le_rfl, by simp⟩
      · rw [hPi]; exact ⟨le_rfl, by show (0 : ℝ) * Real.cos θ ≤ d * Real.sin θ; rw [zero_mul]; positivity⟩
      · rw [hP2]
        refine ⟨mul_nonneg hh.le hsinθ.le, ?_⟩
        show h * Real.sin θ * Real.cos θ ≤ h * Real.cos θ * Real.sin θ
        linarith [mul_comm (Real.sin θ) (Real.cos θ)]
    have hchart : ∀ m, chart emb (geodPath (e i) (e 2)) (Pm m) = p' m := by
      intro m
      rcases hm3 m with hm | hm | hm <;> rw [hm]
      · rw [hPj, hp'j]
        unfold chart
        rw [norm_zero, Complex.arg_zero, hσ.1, apex_eq hι (e i) (e j)]
      · rw [hPi, chart_real hσ.1 hd.le, hp'i]
      · rw [hP2, hp'2]
        exact chart_eqPt hσ hθlt hh
    set V : Finset L := Finset.univ.image p' with hV
    have hVQ : (V : Set L) ⊆ chart emb (geodPath (e i) (e 2)) '' sectorSet θ := by
      intro q hq
      rw [hV, Finset.coe_image] at hq
      obtain ⟨m, -, rfl⟩ := hq
      exact ⟨Pm m, hPS m, hchart m⟩
    have hVne : V.Nonempty := ⟨p' 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    have hpat := hpatch L PL _ 2 eS hflatS V hVne hVQ
    have himg : eS '' {q : (chart emb (geodPath (e i) (e 2)) '' sectorSet θ) | (q : L) ∈ V} =
        ({toE2 (Pm 0), toE2 (Pm 1), toE2 (Pm 2)} : Set E2) := by
      ext y
      constructor
      · rintro ⟨q, hqV, rfl⟩
        have hq' : (q : L) ∈ V := hqV
        rw [hV, Finset.mem_image] at hq'
        obtain ⟨m, -, hm⟩ := hq'
        have hq : q = ⟨chart emb (geodPath (e i) (e 2)) (Pm m), Pm m, hPS m, rfl⟩ :=
          Subtype.ext (by rw [← hm, ← hchart m])
        rw [hq, heS (Pm m) (hPS m)]
        fin_cases m <;> simp
      · intro hy
        have hmem : ∀ m, (⟨chart emb (geodPath (e i) (e 2)) (Pm m), Pm m, hPS m, rfl⟩ :
            (chart emb (geodPath (e i) (e 2)) '' sectorSet θ)) ∈
            {q : (chart emb (geodPath (e i) (e 2)) '' sectorSet θ) | (q : L) ∈ V} := fun m => by
          show chart emb (geodPath (e i) (e 2)) (Pm m) ∈ V
          rw [hchart m]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        simp only [mem_insert_iff, mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨_, hmem 0, heS _ (hPS 0)⟩
        · exact ⟨_, hmem 1, heS _ (hPS 1)⟩
        · exact ⟨_, hmem 2, heS _ (hPS 2)⟩
    have hmw := meanWidthThreePoints_proof (fun m => toE2 (Pm m))
    have hPne : ∀ a b, a ≠ b → Pm a ≠ Pm b := by
      intro a b hab hPab
      rcases hm3 a with ha | ha | ha <;> rcases hm3 b with hb | hb | hb <;>
        rw [ha, hb] at hPab hab <;>
        first
        | exact hab rfl
        | (simp only [hPj, hPi, hP2, Complex.ext_iff, Complex.zero_re, Complex.zero_im] at hPab
           obtain ⟨h1, h2⟩ := hPab
           nlinarith [mul_pos hh hsinθ])
    have hargS : ∀ m, Complex.arg (Pm m) ∈ Icc (0 : ℝ) (dist (e i) (e 2)) := fun m =>
      arg_mem_of_sector hθpos hθπ (hPS m)
    have hinj : Function.Injective p' := by
      intro a b hab
      by_contra hne
      have h0 : dist (p' a) (p' b) = ‖Pm a - Pm b‖ := by
        rw [← hchart a, ← hchart b, chart_dist hι hσ (hargS a) (hargS b)]
      rw [hab, dist_self] at h0
      exact hPne a b hne (sub_eq_zero.1 (norm_eq_zero.1 h0.symm))
    have hbr := delta3_eq_delta_image PL p' hinj
    have hfinal : halfPerim (fun m => toE2 (Pm m)) = δ3 PL p' := by
      rw [hbr, hpat, himg, hmw]
    have hperm := three_dist_perm (fun m => toE2 (Pm m)) hji hj2 hi2
    unfold halfPerim at hfinal
    rw [hperm] at hfinal
    simp only [toE2_dist, hPj, hPi, hP2, zero_sub, norm_neg] at hfinal
    have hn1 : ‖(⟨d, 0⟩ : ℂ)‖ = d := by
      rw [cnorm_mk, show (0 : ℝ) ^ 2 = 0 by ring, add_zero, Real.sqrt_sq hd.le]
    have hn2 : ‖(⟨h * Real.cos θ, h * Real.sin θ⟩ : ℂ)‖ = h := by
      rw [cnorm_mk]
      have : (h * Real.cos θ) ^ 2 + (h * Real.sin θ) ^ 2 = h ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [this, Real.sqrt_sq hh.le]
    have hn3 : d ≤ ‖(⟨d, 0⟩ : ℂ) - ⟨h * Real.cos θ, h * Real.sin θ⟩‖ := by
      rw [cmk_sub, cnorm_mk]
      have hcos : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hθge (by linarith [Real.pi_pos])
      have hsq : d ^ 2 ≤ (d - h * Real.cos θ) ^ 2 + (0 - h * Real.sin θ) ^ 2 := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd.le hh.le) hcos]
      calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hd.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt hsq
    linarith

/-! ### Interior core: the three certificates together -/

/-- **Interior core** of Lemma 7.3 and `eq:qhinf`: when `p` is an interior point of `[x 0, x 1]`
(`0 < R₁`, `0 < R₂`) and `0 < h`, there exist `c₁, c₂ ∈ [0, 1]` satisfying the two flat-sector
bounds and the sharp tripod bound simultaneously. -/
theorem interior_core {k : Type u} [Field k] (hcalc : H_calc k) (hcalcK : H_calc (AlgebraicClosure k))
    (hlim : H_limits k) (hfield : H_field k (AlgebraicClosure k))
    (hgeod : H_geod k) (hcat : H_cat k) (hpatch : H_patch k) (htri : H_tripod (AlgebraicClosure k))
    {Y : Type} [MetricSpace Y] (P : SpectralSpace k Y) (hHad : IsHadamard Y) (x : Fin 3 → Y)
    {p : Y} (hp : p ∈ geodSeg (x 0) (x 1))
    (hnear : ∀ w ∈ geodSeg (x 0) (x 1), dist (x 2) p ≤ dist (x 2) w)
    (hR₁ : 0 < dist p (x 0)) (hR₂ : 0 < dist p (x 1)) (hh : 0 < dist p (x 2)) :
    let R₁ := dist p (x 0)
    let R₂ := dist p (x 1)
    let h := dist p (x 2)
    let S₀ := 1 / (R₁ + h) + 1 / (R₂ + h)
    ∃ c₁ c₂ : ℝ, c₁ ∈ Icc (0 : ℝ) 1 ∧ c₂ ∈ Icc (0 : ℝ) 1 ∧
      (h ^ 2 * (1 - c₁ ^ 2) / 4) * S₀ ≤ δ3 P x - dist (x 0) (x 1) ∧
      (h ^ 2 * (1 - c₂ ^ 2) / 4) * S₀ ≤ δ3 P x - dist (x 0) (x 1) ∧
      (h ^ 2 * S₀ / 4) * ((c₁ + c₂) ^ 2 / (1 + h * (c₁ + c₂) * S₀ / 2)) ≤
        δ3 P x - dist (x 0) (x 1) := by
  intro R₁ R₂ h S₀
  have hY : IsCAT0 Y := hHad.1
  have hU := cat0_uniquelyGeodesic Y hY
  have hconv := geodSeg_isGeodConvex hY (x 0) (x 1)
  have hd_eq : R₁ + R₂ = dist (x 0) (x 1) := by
    have := dist_add_of_mem_geodSeg hp
    rwa [dist_comm (x 0) p] at this
  have hx0p : x 0 ≠ p := (dist_pos.1 hR₁).symm
  have hx1p : x 1 ≠ p := (dist_pos.1 hR₂).symm
  have hx2p : x 2 ≠ p := (dist_pos.1 hh).symm
  have hx0C : x 0 ∈ geodSeg (x 0) (x 1) := mem_geodSeg_of_dist_add hU (by rw [dist_self, zero_add])
  have hx1C : x 1 ∈ geodSeg (x 0) (x 1) := mem_geodSeg_of_dist_add hU (by rw [dist_self, add_zero])
  -- geodesics from `p` and their angles
  have hg0 : IsGeodesicPath (geodPath p (x 0)) p (x 0) := geodPath_spec (hY.1 p (x 0))
  have hg1 : IsGeodesicPath (geodPath p (x 1)) p (x 1) := geodPath_spec (hY.1 p (x 1))
  have hg2 : IsGeodesicPath (geodPath p (x 2)) p (x 2) := geodPath_spec (hY.1 p (x 2))
  have hf0 : IsGeodesicFrom (geodPath p (x 0)) p := ⟨hg0.1, R₁, hR₁, hg0.2.2⟩
  have hf1 : IsGeodesicFrom (geodPath p (x 1)) p := ⟨hg1.1, R₂, hR₂, hg1.2.2⟩
  have hf2 : IsGeodesicFrom (geodPath p (x 2)) p := ⟨hg2.1, h, hh, hg2.2.2⟩
  -- `∠_p(x 0, x 1) = π`
  have hpi01 : alexAngle (geodPath p (x 0)) (geodPath p (x 1)) = Real.pi := by
    set c := geodPath (x 0) (x 1) with hcdef
    have hc : IsGeodesicPath c (x 0) (x 1) := geodPath_spec (hY.1 (x 0) (x 1))
    have hcp : c R₁ = p := by
      have := eq_of_dist_add_eq hU hc (dist_add_of_mem_geodSeg hp)
      rwa [dist_comm (x 0) p] at this
    have h := halves_angle_U hU hc hR₁ (by linarith : R₁ < dist (x 0) (x 1))
    rwa [hcp] at h
  set β₁ := alexAngle (geodPath p (x 0)) (geodPath p (x 2)) with hβ₁def
  set β₂ := alexAngle (geodPath p (x 1)) (geodPath p (x 2)) with hβ₂def
  have hβ₁ge : Real.pi / 2 ≤ β₁ := nearest_angle_ge_half_pi hY hconv hp hnear hx0C hx0p hx2p
  have hβ₂ge : Real.pi / 2 ≤ β₂ := nearest_angle_ge_half_pi hY hconv hp hnear hx1C hx1p hx2p
  have hβ₁π : β₁ ≤ Real.pi := (cat0_alexAngle_mem hY hf0 hf2).2
  have hβ₂π : β₂ ≤ Real.pi := (cat0_alexAngle_mem hY hf1 hf2).2
  set c₁ := -Real.cos β₁ with hc₁def
  set c₂ := -Real.cos β₂ with hc₂def
  have hc₁ : c₁ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hβ₁ge (by linarith [Real.pi_pos])],
     by linarith [Real.neg_one_le_cos β₁]⟩
  have hc₂ : c₂ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hβ₂ge (by linarith [Real.pi_pos])],
     by linarith [Real.neg_one_le_cos β₂]⟩
  -- blow-up at `p`
  obtain ⟨L, _, PL, Sig, _, dir, emb, hL, hdir, hemb, hprice⟩ :=
    blowup_package hcalc hlim hgeod hcat P hHad p ⟨_, hf0⟩
  have hSig := directions_CAT1_proof Y hY p Sig dir hdir
  set e : Fin 3 → Sig := fun m => directionOf dir p (x m) with hedef
  set p' : Fin 3 → L := fun m => emb (dist p (x m)) (e m) with hp'def
  have hδ : δ3 PL p' ≤ δ3 P x := hprice (Fin 3) (Tensor.unit 2) (unit2_nonzero k) x
  have de01 : dist (e 0) (e 1) = Real.pi := (hdir.2.1 _ _ hf0 hf1).trans hpi01
  have de10 : dist (e 1) (e 0) = Real.pi := by rw [dist_comm]; exact de01
  have de02 : dist (e 0) (e 2) = β₁ := hdir.2.1 _ _ hf0 hf2
  have de12 : dist (e 1) (e 2) = β₂ := hdir.2.1 _ _ hf1 hf2
  have hδd : dist (x 0) (x 1) ≤ δ3 P x := Euclid.dist_le_delta3 P x 0 1
  -- flat-sector bound for `c₂`
  have hb2 : (h ^ 2 * (1 - c₂ ^ 2) / 4) * S₀ ≤ δ3 P x - dist (x 0) (x 1) := by
    rcases eq_or_lt_of_le hβ₂π with hπ | hlt
    · have hc21 : c₂ = 1 := by rw [hc₂def, hπ, Real.cos_pi]; ring
      rw [hc21]; norm_num; linarith
    · have hW2 : calW R₁ R₂ h (Real.cos β₂) ≤ δ3 PL p' :=
        second_blowup hcalc hlim hgeod hcat hpatch PL hL hSig.1 hSig.2 hemb.1 p'
          (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
          hR₁ hR₂ hh de01 de12 (by linarith [Real.pi_pos]) hlt rfl rfl rfl
      have hcs : c₂ ^ 2 + Real.sin β₂ ^ 2 = 1 := by
        rw [hc₂def, neg_sq, add_comm]; exact Real.sin_sq_add_cos_sq β₂
      have hest := calW_sub_ge hR₁.le hR₂.le hh hc₂.1 hcs
      have hs2 : Real.sin β₂ ^ 2 = 1 - c₂ ^ 2 := by linarith
      rw [hs2, hd_eq] at hest
      have hcos : -c₂ = Real.cos β₂ := by rw [hc₂def, neg_neg]
      rw [hcos] at hest
      linarith
  -- flat-sector bound for `c₁`
  have hb1 : (h ^ 2 * (1 - c₁ ^ 2) / 4) * S₀ ≤ δ3 P x - dist (x 0) (x 1) := by
    rcases eq_or_lt_of_le hβ₁π with hπ | hlt
    · have hc11 : c₁ = 1 := by rw [hc₁def, hπ, Real.cos_pi]; ring
      rw [hc11]; norm_num; linarith
    · have hW1 : calW R₂ R₁ h (Real.cos β₁) ≤ δ3 PL p' :=
        second_blowup hcalc hlim hgeod hcat hpatch PL hL hSig.1 hSig.2 hemb.1 p'
          (i := 1) (j := 0) (l := 2) (by decide) (by decide) (by decide)
          hR₂ hR₁ hh de10 de02 (by linarith [Real.pi_pos]) hlt rfl rfl rfl
      have hcs : c₁ ^ 2 + Real.sin β₁ ^ 2 = 1 := by
        rw [hc₁def, neg_sq, add_comm]; exact Real.sin_sq_add_cos_sq β₁
      have hest := calW_sub_ge hR₂.le hR₁.le hh hc₁.1 hcs
      have hs1 : Real.sin β₁ ^ 2 = 1 - c₁ ^ 2 := by linarith
      have hS0' : 1 / (R₂ + h) + 1 / (R₁ + h) = S₀ := add_comm _ _
      have hd' : R₂ + R₁ = dist (x 0) (x 1) := by linarith
      rw [hs1, hS0', hd'] at hest
      have hcos : -c₁ = Real.cos β₁ := by rw [hc₁def, neg_neg]
      rw [hcos] at hest
      linarith
  -- tripod bound
  have hbt : (h ^ 2 * S₀ / 4) * ((c₁ + c₂) ^ 2 / (1 + h * (c₁ + c₂) * S₀ / 2)) ≤
      δ3 P x - dist (x 0) (x 1) := by
    have htri' := Euclid.dstar_le_delta3_tripod hcalcK hfield htri P x
    have hsum : Euclid.gromovArms x 0 + Euclid.gromovArms x 1 = R₁ + R₂ := by
      rw [← Euclid.gromovArms_add x 0 1 (by decide), hd_eq]
    have hd02_lo : R₁ + h * c₁ ≤ dist (x 0) (x 2) := dist_ge_of_alexAngle hY hx0p hx2p hβ₁ge
    have hd12_lo : R₂ + h * c₂ ≤ dist (x 1) (x 2) := dist_ge_of_alexAngle hY hx1p hx2p hβ₂ge
    have hd02_hi : dist (x 0) (x 2) ≤ R₁ + h := by
      have := dist_triangle (x 0) p (x 2); rw [dist_comm (x 0) p] at this; exact this
    have hd12_hi : dist (x 1) (x 2) ≤ R₂ + h := by
      have := dist_triangle (x 1) p (x 2); rw [dist_comm (x 1) p] at this; exact this
    have hobt0 : R₁ ≤ dist (x 0) (x 2) := by
      have h1 := proj_obtuse hY hconv hp hnear hx0C
      rw [dist_comm (x 2) (x 0)] at h1
      exact le_of_sq_le_sq' dist_nonneg (by nlinarith)
    have hobt1 : R₂ ≤ dist (x 1) (x 2) := by
      have h1 := proj_obtuse hY hconv hp hnear hx1C
      rw [dist_comm (x 2) (x 1)] at h1
      exact le_of_sq_le_sq' dist_nonneg (by nlinarith)
    have h0le : Euclid.gromovArms x 0 ≤ R₁ + h := by
      have h0 : Euclid.gromovArms x 0 =
          (dist (x 0) (x 1) + dist (x 0) (x 2) - dist (x 1) (x 2)) / 2 := by
        rw [Euclid.gromovArms, Metric.gromovProduct_eq]; rfl
      rw [h0]; linarith
    have h1le : Euclid.gromovArms x 1 ≤ R₂ + h := by
      have h1 : Euclid.gromovArms x 1 =
          (dist (x 1) (x 2) + dist (x 1) (x 0) - dist (x 2) (x 0)) / 2 := by
        rw [Euclid.gromovArms, Metric.gromovProduct_eq]; rfl
      rw [h1, dist_comm (x 1) (x 0), dist_comm (x 2) (x 0)]; linarith
    have h2ge : h * (c₁ + c₂) / 2 ≤ Euclid.gromovArms x 2 := by
      have h2 : Euclid.gromovArms x 2 =
          (dist (x 2) (x 0) + dist (x 2) (x 1) - dist (x 0) (x 1)) / 2 := by
        rw [Euclid.gromovArms, Metric.gromovProduct_eq]; rfl
      rw [h2, dist_comm (x 2) (x 0), dist_comm (x 2) (x 1)]; linarith
    have hds := dstar_sub_ge_tripod (Euclid.gromovArms_nonneg x) hR₁.le hR₂.le hh
      (by linarith [hc₁.1, hc₂.1]) hsum h0le h1le h2ge
    linarith
  exact ⟨c₁, c₂, hc₁, hc₂, hb1, hb2, hbt⟩

/-! ### Main theorems: Lemma 7.3 (`eq:qh`) and `eq:qhinf` -/

/-- **Lemma 7.3 (Quadratic height principle).**  For three sites `x₀, x₁, x₂` in a Hadamard
spectral space over `k`, with `p` a nearest point of `[x₀, x₁]` to `x₂`, `h = d(p, x₂)`,
`R₁ = d(p, x₀)`, `R₂ = d(p, x₁)` and `d = d(x₀, x₁) = R₁ + R₂`:
`d + g₀ h² / (d + 2h) ≤ d + (g₀/4) h² (1/(R₁+h) + 1/(R₂+h))` and
`d + (g₀/4) h² (1/(R₁+h) + 1/(R₂+h)) ≤ δ(x₀, x₁, x₂)`. -/
theorem quadratic_height {k : Type u} [Field k] (hcalc : H_calc k)
    (hcalcK : H_calc (AlgebraicClosure k)) (hlim : H_limits k)
    (hfield : H_field k (AlgebraicClosure k)) (hgeod : H_geod k) (hcat : H_cat k)
    (hpatch : H_patch k) (htri : H_tripod (AlgebraicClosure k))
    {Y : Type} [MetricSpace Y] (P : SpectralSpace k Y) (hHad : IsHadamard Y) (x : Fin 3 → Y)
    {p : Y} (hp : p ∈ geodSeg (x 0) (x 1))
    (hnear : ∀ w ∈ geodSeg (x 0) (x 1), dist (x 2) p ≤ dist (x 2) w) :
    let R₁ := dist p (x 0)
    let R₂ := dist p (x 1)
    let h := dist p (x 2)
    let d := dist (x 0) (x 1)
    d + g0 * h ^ 2 / (d + 2 * h) ≤ d + (g0 / 4) * h ^ 2 * (1 / (R₁ + h) + 1 / (R₂ + h)) ∧
      d + (g0 / 4) * h ^ 2 * (1 / (R₁ + h) + 1 / (R₂ + h)) ≤ δ3 P x := by
  intro R₁ R₂ h d
  have hd_eq : R₁ + R₂ = d := by
    have := dist_add_of_mem_geodSeg hp; rwa [dist_comm (x 0) p] at this
  -- handle `h = 0`
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := x 2)) with hh0 | hh
  · have hh0' : h = 0 := hh0.symm
    rw [hh0']
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, zero_mul, add_zero]
    exact ⟨le_rfl, Euclid.dist_le_delta3 P x 0 1⟩
  -- AM-HM part (`h > 0`)
  have ham : d + g0 * h ^ 2 / (d + 2 * h) ≤
      d + (g0 / 4) * h ^ 2 * (1 / (R₁ + h) + 1 / (R₂ + h)) := by
    have ha : 0 < R₁ + h := by linarith [dist_nonneg (x := p) (y := x 0)]
    have hb : 0 < R₂ + h := by linarith [dist_nonneg (x := p) (y := x 1)]
    have h1 := am_hm_two ha hb
    rw [show R₁ + h + (R₂ + h) = d + 2 * h by linarith] at h1
    have h2 : 0 ≤ (g0 / 4) * h ^ 2 := by have := g0_pos; positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    have h4 : (g0 / 4) * h ^ 2 * (4 / (d + 2 * h)) = g0 * h ^ 2 / (d + 2 * h) := by ring
    linarith
  refine ⟨ham, ?_⟩
  -- endpoint cases `R₁ = 0` or `R₂ = 0`
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := x 0)) with hR₁0 | hR₁
  · have hpx : p = x 0 := dist_eq_zero.1 hR₁0.symm
    have hnear' : ∀ w ∈ geodSeg (x 1) (x 0), dist (x 2) (x 0) ≤ dist (x 2) w := fun w hw => by
      rw [← hpx]; exact hnear w (geodSeg_symm hw)
    have hend := endpoint_bound hcalc hlim hgeod hcat hpatch P hHad x (i := 1) (j := 0)
      (by decide) (by decide) (by decide) hnear'
    rw [dist_comm (x 1) (x 0), ← hpx] at hend
    have hd_r : d = R₂ := by linarith [hR₁0]
    have hR₁' : R₁ = 0 := hR₁0.symm
    have hinv : 1 / (R₁ + h) + 1 / (R₂ + h) ≤ 2 / h := by
      rw [hR₁', zero_add]
      have h1 : 1 / (R₂ + h) ≤ 1 / h :=
        one_div_le_one_div_of_le hh (by linarith [dist_nonneg (x := p) (y := x 1)])
      have h2 : 1 / h + 1 / h = 2 / h := by ring
      linarith
    have hstep : (g0 / 4) * h ^ 2 * (1 / (R₁ + h) + 1 / (R₂ + h)) ≤ h / 2 := by
      have h1 : (g0 / 4) * h ^ 2 * (1 / (R₁ + h) + 1 / (R₂ + h)) ≤ (g0 / 4) * h ^ 2 * (2 / h) :=
        mul_le_mul_of_nonneg_left hinv (by have := g0_pos; positivity)
      have h2 : (g0 / 4) * h ^ 2 * (2 / h) = g0 * (h / 2) := by field_simp; ring
      have h3 : g0 * (h / 2) ≤ 1 * (h / 2) := mul_le_mul_of_nonneg_right g0_lt_one.le (by positivity)
      linarith
    linarith
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := x 1)) with hR₂0 | hR₂
  · have hpx : p = x 1 := dist_eq_zero.1 hR₂0.symm
    have hnear' : ∀ w ∈ geodSeg (x 0) (x 1), dist (x 2) (x 1) ≤ dist (x 2) w := fun w hw => by
      rw [← hpx]; exact hnear w hw
    have hend := endpoint_bound hcalc hlim hgeod hcat hpatch P hHad x (i := 0) (j := 1)
      (by decide) (by decide) (by decide) hnear'
    rw [← hpx, dist_comm (x 0) p] at hend
    have hd_r : d = R₁ := by linarith [hR₂0]
    have hR₂' : R₂ = 0 := hR₂0.symm
    have hinv : 1 / (R₁ + h) + 1 / (R₂ + h) ≤ 2 / h := by
      rw [hR₂', zero_add]
      have h1 : 1 / (R₁ + h) ≤ 1 / h := one_div_le_one_div_of_le hh (by linarith)
      have h2 : 1 / h + 1 / h = 2 / h := by ring
      linarith
    have hstep : (g0 / 4) * h ^ 2 * (1 / (R₁ + h) + 1 / (R₂ + h)) ≤ h / 2 := by
      have h1 : (g0 / 4) * h ^ 2 * (1 / (R₁ + h) + 1 / (R₂ + h)) ≤ (g0 / 4) * h ^ 2 * (2 / h) :=
        mul_le_mul_of_nonneg_left hinv (by have := g0_pos; positivity)
      have h2 : (g0 / 4) * h ^ 2 * (2 / h) = g0 * (h / 2) := by field_simp; ring
      have h3 : g0 * (h / 2) ≤ 1 * (h / 2) := mul_le_mul_of_nonneg_right g0_lt_one.le (by positivity)
      linarith
    linarith
  -- interior case `0 < R₁`, `0 < R₂`, `0 < h`
  obtain ⟨c₁, c₂, hc₁, hc₂, hb1, hb2, hbt⟩ :=
    interior_core hcalc hcalcK hlim hfield hgeod hcat hpatch htri P hHad x hp hnear hR₁ hR₂ hh
  set S₀ := 1 / (R₁ + h) + 1 / (R₂ + h) with hS₀def
  have hS₀pos : 0 < S₀ := by positivity
  have hhS₀ : h * S₀ ≤ 2 := by
    have h1 : h / (R₁ + h) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h2 : h / (R₂ + h) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have heq : h * S₀ = h / (R₁ + h) + h / (R₂ + h) := by rw [hS₀def]; ring
    linarith
  have hγ : 0 ≤ c₁ + c₂ := by linarith [hc₁.1, hc₂.1]
  have hden : 1 + h * (c₁ + c₂) * S₀ / 2 ≤ 1 + (c₁ + c₂) := by
    have : h * (c₁ + c₂) * S₀ / 2 = (c₁ + c₂) * (h * S₀ / 2) := by ring
    nlinarith
  have hbt' : (h ^ 2 * S₀ / 4) * ((c₁ + c₂) ^ 2 / (1 + (c₁ + c₂))) ≤ δ3 P x - d := by
    have hdiv : (c₁ + c₂) ^ 2 / (1 + (c₁ + c₂)) ≤
        (c₁ + c₂) ^ 2 / (1 + h * (c₁ + c₂) * S₀ / 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
    exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans hbt
  have hmax := max_cert_ge_g0 hc₁ hc₂
  have hfac : 0 ≤ h ^ 2 * S₀ / 4 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hmax hfac
  have hle : (h ^ 2 * S₀ / 4) * max (max (1 - c₁ ^ 2) (1 - c₂ ^ 2))
      ((c₁ + c₂) ^ 2 / (1 + (c₁ + c₂))) ≤ δ3 P x - d := by
    rw [mul_max_of_nonneg _ _ hfac, mul_max_of_nonneg _ _ hfac]
    refine max_le (max_le ?_ ?_) hbt'
    · convert hb1 using 1; ring
    · convert hb2 using 1; ring
  have hkey : (g0 / 4) * h ^ 2 * S₀ = (h ^ 2 * S₀ / 4) * g0 := by ring
  linarith

/-- **Asymptotic quadratic height (`eq:qhinf`).**  When `p` is an interior point of `[x 0, x 1]`
(`0 < R₁`, `0 < R₂`),
`d + h² / (5 + 2h / min(R₁, R₂)) · (1/(R₁+h) + 1/(R₂+h)) ≤ δ(x₀, x₁, x₂)`. -/
theorem quadratic_height_asymp {k : Type u} [Field k] (hcalc : H_calc k)
    (hcalcK : H_calc (AlgebraicClosure k)) (hlim : H_limits k)
    (hfield : H_field k (AlgebraicClosure k)) (hgeod : H_geod k) (hcat : H_cat k)
    (hpatch : H_patch k) (htri : H_tripod (AlgebraicClosure k))
    {Y : Type} [MetricSpace Y] (P : SpectralSpace k Y) (hHad : IsHadamard Y) (x : Fin 3 → Y)
    {p : Y} (hp : p ∈ geodSeg (x 0) (x 1))
    (hnear : ∀ w ∈ geodSeg (x 0) (x 1), dist (x 2) p ≤ dist (x 2) w)
    (hR₁ : 0 < dist p (x 0)) (hR₂ : 0 < dist p (x 1)) :
    let R₁ := dist p (x 0)
    let R₂ := dist p (x 1)
    let h := dist p (x 2)
    let d := dist (x 0) (x 1)
    d + h ^ 2 / (5 + 2 * h / min R₁ R₂) * (1 / (R₁ + h) + 1 / (R₂ + h)) ≤ δ3 P x := by
  intro R₁ R₂ h d
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := x 2)) with hh0 | hh
  · have hh0' : h = 0 := hh0.symm
    rw [hh0']
    simp only [zero_pow (by decide : 2 ≠ 0), zero_div, zero_mul, add_zero]
    exact Euclid.dist_le_delta3 P x 0 1
  obtain ⟨c₁, c₂, hc₁, hc₂, hb1, hb2, hbt⟩ :=
    interior_core hcalc hcalcK hlim hfield hgeod hcat hpatch htri P hHad x hp hnear hR₁ hR₂ hh
  set S₀ := 1 / (R₁ + h) + 1 / (R₂ + h) with hS₀def
  set Rmin := min R₁ R₂ with hRmdef
  have hRmin : 0 < Rmin := lt_min hR₁ hR₂
  set ϑ := 2 * h / Rmin with hϑdef
  have hϑ0 : 0 ≤ ϑ := by positivity
  have hS₀pos : 0 < S₀ := by positivity
  have hS₀le : S₀ ≤ 2 / Rmin := by
    have h1 : 1 / (R₁ + h) ≤ 1 / Rmin :=
      one_div_le_one_div_of_le hRmin (by linarith [min_le_left R₁ R₂])
    have h2 : 1 / (R₂ + h) ≤ 1 / Rmin :=
      one_div_le_one_div_of_le hRmin (by linarith [min_le_right R₁ R₂])
    have h3 : 1 / Rmin + 1 / Rmin = 2 / Rmin := by ring
    rw [hS₀def]; linarith
  have hγle : c₁ + c₂ ≤ 2 := by linarith [hc₁.2, hc₂.2]
  have hden : 1 + h * (c₁ + c₂) * S₀ / 2 ≤ 1 + ϑ := by
    have h1 : h * (c₁ + c₂) * S₀ / 2 ≤ h * 2 * (2 / Rmin) / 2 := by
      have ha : h * (c₁ + c₂) ≤ h * 2 := mul_le_mul_of_nonneg_left hγle hh.le
      have hb : h * (c₁ + c₂) * S₀ ≤ h * 2 * (2 / Rmin) :=
        mul_le_mul ha hS₀le hS₀pos.le (by positivity)
      linarith
    have h2 : h * 2 * (2 / Rmin) / 2 = ϑ := by rw [hϑdef]; ring
    linarith
  have hγ0 : 0 ≤ c₁ + c₂ := by linarith [hc₁.1, hc₂.1]
  have hbt' : (h ^ 2 * S₀ / 4) * ((c₁ + c₂) ^ 2 / (1 + ϑ)) ≤ δ3 P x - d := by
    have hdiv : (c₁ + c₂) ^ 2 / (1 + ϑ) ≤ (c₁ + c₂) ^ 2 / (1 + h * (c₁ + c₂) * S₀ / 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
    exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans hbt
  have hmax := max_cert_ge_asymp hc₁ hc₂ hϑ0
  have hfac : 0 ≤ h ^ 2 * S₀ / 4 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hmax hfac
  have hle : (h ^ 2 * S₀ / 4) * max (max (1 - c₁ ^ 2) (1 - c₂ ^ 2)) ((c₁ + c₂) ^ 2 / (1 + ϑ)) ≤
      δ3 P x - d := by
    rw [mul_max_of_nonneg _ _ hfac, mul_max_of_nonneg _ _ hfac]
    refine max_le (max_le ?_ ?_) hbt'
    · convert hb1 using 1; ring
    · convert hb2 using 1; ring
  have hkey : h ^ 2 / (5 + ϑ) * S₀ = (h ^ 2 * S₀ / 4) * (4 / (5 + ϑ)) := by ring
  linarith

end CapsetPaper.PartI.QH
