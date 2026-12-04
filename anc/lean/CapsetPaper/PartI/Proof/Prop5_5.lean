module

public import CapsetPaper.Metric.Proof.Join
public import CapsetPaper.Metric.Proof.CAT1Angle
public import CapsetPaper.PartI.Statements

/-!
# Proposition 5.5 (side certificate), modulo Lemma 5.4

`prop5_5_of_lemma5_4 : Lemma5_4 → Prop5_5`.
* (A1) triangle inequalities in `Σ`; (A2) is (8) at `v`; (A3) the two halves of `[uᵢ, uⱼ]` make the
  angle `π` at the interior point `v` (`halves_angle`), and angles satisfy the triangle inequality;
  (A4) is the CAT(1) angle comparison (II.1.7(4)).
* The bound: the actual data `(ζ, ψᵢ, ψⱼ)` are admissible (with `ψ = π` when `ζ ∈ {0, π}`); the
  side point `y = ρv` lies on the open segment `(pᵢ, pⱼ)` and the directions from `y` to `pᵢ, pⱼ`
  are `∓(cos aⱼ, sin aⱼ)` (`side_point`, planar algebra); the join formula (`Geom.join_main`,
  `Geom.pair_radial`) gives `cos βⱼ, cos βᵢ` by (16); then Lemma 5.4.
-/

@[expose] public section

namespace CapsetPaper.PartI

open Set Filter Topology CapsetPaper.Geom
open CapsetPaper.CompHyp.ConeCert (certTable calW AdvA1 AdvA2 AdvA3 AdvA4 Adversary gam)

universe u

theorem sum_fin3_distinct (f : Fin 3 → ℝ) {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) : ∑ m, f m = f i + f j + f l := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all <;> ring

theorem alexAngle_nonneg' {X : Type*} [MetricSpace X] (c c' : ℝ → X) : 0 ≤ alexAngle c c' :=
  le_limsup_of_frequently_le (Frequently.of_forall fun _ => compAngle_nonneg _ _ _)
    (isBoundedUnder_of ⟨Real.pi, fun _ => compAngle_le_pi _ _ _⟩)

theorem alexAngle_le_pi' {X : Type*} [MetricSpace X] (c c' : ℝ → X) : alexAngle c c' ≤ Real.pi :=
  limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun _ => compAngle_nonneg _ _ _))
    (Eventually.of_forall fun _ => compAngle_le_pi _ _ _)

/-- At an interior point of a geodesic of length `< π` in a CAT(1) space, the two halves make the
angle `π`. -/
theorem halves_angle {Z : Type*} [MetricSpace Z] (hZ : IsCAT1 Z) {a b : Z} {c : ℝ → Z}
    (hc : IsGeodesicPath c a b) (hθ : dist a b < Real.pi) {φ : ℝ} (hφ0 : 0 < φ)
    (hφθ : φ < dist a b) : alexAngle (geodPath (c φ) a) (geodPath (c φ) b) = Real.pi := by
  have hφI : φ ∈ Icc (0 : ℝ) (dist a b) := ⟨hφ0.le, hφθ.le⟩
  have hda : dist (c φ) a = φ := by rw [dist_comm]; exact hc.dist_start hφI
  have hdb : dist (c φ) b = dist a b - φ := hc.dist_end hφI
  -- the reversed and forward halves
  have hga : IsGeodesicPath (fun τ => c (φ - τ)) (c φ) a := by
    refine ⟨by simp, by show c (φ - dist (c φ) a) = a; rw [hda, sub_self]; exact hc.1, ?_⟩
    intro s hs t ht
    rw [hda] at hs ht
    rw [hc.2.2 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    rw [show φ - s - (φ - t) = -(s - t) by ring, abs_neg]
  have hgb : IsGeodesicPath (fun τ => c (φ + τ)) (c φ) b := by
    refine ⟨by simp, by
      show c (φ + dist (c φ) b) = b
      rw [hdb, show φ + (dist a b - φ) = dist a b by ring]; exact hc.2.1, ?_⟩
    intro s hs t ht
    rw [hdb] at hs ht
    rw [hc.2.2 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    rw [show φ + s - (φ + t) = s - t by ring]
  have hpa : IsGeodesicPath (geodPath (c φ) a) (c φ) a := geodPath_spec ⟨_, hga⟩
  have hpb : IsGeodesicPath (geodPath (c φ) b) (c φ) b := geodPath_spec ⟨_, hgb⟩
  have hea := CAT1_unique_geodesic_proof Z hZ (c φ) a (by rw [hda]; linarith) _ _ hpa hga
  have heb := CAT1_unique_geodesic_proof Z hZ (c φ) b (by rw [hdb]; linarith) _ _ hpb hgb
  have hε : 0 < min φ (dist a b - φ) := lt_min hφ0 (by linarith)
  apply alexAngle_of_const hpa.1 hε
  intro s hs s' hs'
  have hs1 : s ∈ Icc (0 : ℝ) (dist (c φ) a) := ⟨hs.1.le, by rw [hda]; linarith [hs.2, min_le_left φ (dist a b - φ)]⟩
  have hs2 : s' ∈ Icc (0 : ℝ) (dist (c φ) b) :=
    ⟨hs'.1.le, by rw [hdb]; linarith [hs'.2, min_le_right φ (dist a b - φ)]⟩
  rw [hea hs1, heb hs2]
  unfold compAngle
  have d1 : dist (c φ) (c (φ - s)) = s := by
    rw [hc.2.2 _ hφI _ ⟨by linarith [hs.2, min_le_left φ (dist a b - φ)], by linarith [hs.1]⟩]
    rw [show φ - (φ - s) = s by ring, abs_of_pos hs.1]
  have d2 : dist (c φ) (c (φ + s')) = s' := by
    rw [hc.2.2 _ hφI _ ⟨by linarith [hs'.1], by linarith [hs'.2, min_le_right φ (dist a b - φ)]⟩]
    rw [show φ - (φ + s') = -s' by ring, abs_neg, abs_of_pos hs'.1]
  have d3 : dist (c (φ - s)) (c (φ + s')) = s + s' := by
    rw [hc.2.2 _ ⟨by linarith [hs.2, min_le_left φ (dist a b - φ)], by linarith [hs.1]⟩ _
      ⟨by linarith [hs'.1], by linarith [hs'.2, min_le_right φ (dist a b - φ)]⟩]
    rw [show φ - s - (φ + s') = -(s + s') by ring, abs_neg, abs_of_pos (by linarith [hs.1, hs'.1])]
  simp only
  rw [d1, d2, d3]
  have hs0 : s ≠ 0 := hs.1.ne'
  have hs0' : s' ≠ 0 := hs'.1.ne'
  rw [show (s ^ 2 + s' ^ 2 - (s + s') ^ 2) / (2 * s * s') = -1 by field_simp; ring,
    Real.arccos_neg_one]

/-- **The side point** (planar algebra of (15)): with `Σ = rᵢ sin φ + rⱼ sin(θ - φ)`,
`λ = rᵢ sin φ / Σ` and `ρ = rᵢ rⱼ sin θ / Σ`, the cone distances satisfy `|pᵢ y| = λ dᵢⱼ`,
`|y pⱼ| = (1 - λ) dᵢⱼ`, and the direction data of `[y, pⱼ]`, `[y, pᵢ]` are `±cos aⱼ, sin aⱼ`. -/
theorem side_point_algebra {ri rj θ φ : ℝ} (hri : 0 < ri) (hrj : 0 < rj) (hφ0 : 0 < φ)
    (hφθ : φ < θ) (hθ : θ < Real.pi) :
    let S := ri * Real.sin φ + rj * Real.sin (θ - φ)
    let lam := ri * Real.sin φ / S
    let ρ := ri * rj * Real.sin θ / S
    let d := Real.sqrt (ri ^ 2 + rj ^ 2 - 2 * ri * rj * Real.cos θ)
    0 < S ∧ 0 < lam ∧ lam < 1 ∧ 0 < ρ ∧ 0 < d ∧
      Real.sqrt (ri ^ 2 + ρ ^ 2 - 2 * ri * ρ * Real.cos φ) = lam * d ∧
      Real.sqrt (ρ ^ 2 + rj ^ 2 - 2 * ρ * rj * Real.cos (θ - φ)) = (1 - lam) * d ∧
      (rj * Real.cos (θ - φ) - ρ) / ((1 - lam) * d) =
        (rj * Real.cos (θ - φ) - ri * Real.cos φ) / d ∧
      rj * Real.sin (θ - φ) / ((1 - lam) * d) = (rj * Real.sin (θ - φ) + ri * Real.sin φ) / d ∧
      (ri * Real.cos φ - ρ) / (lam * d) = -((rj * Real.cos (θ - φ) - ri * Real.cos φ) / d) ∧
      ri * Real.sin φ / (lam * d) = (rj * Real.sin (θ - φ) + ri * Real.sin φ) / d := by
  intro S lam ρ d
  have hsφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hsθφ : 0 < Real.sin (θ - φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) hθ
  have hS : 0 < S := by positivity
  have hlam : 0 < lam := by positivity
  have hlam1 : lam < 1 := by
    show ri * Real.sin φ / S < 1
    rw [div_lt_one hS]; show ri * Real.sin φ < ri * Real.sin φ + rj * Real.sin (θ - φ)
    nlinarith
  have hρ : 0 < ρ := by positivity
  have hcosθ : Real.cos θ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hθ.le (by linarith : (0 : ℝ) < θ)
    rwa [Real.cos_zero] at this
  have hd2pos : 0 < ri ^ 2 + rj ^ 2 - 2 * ri * rj * Real.cos θ := by
    nlinarith [sq_nonneg (ri - rj), mul_pos hri hrj]
  have hd : 0 < d := Real.sqrt_pos.2 hd2pos
  have hdsq : d ^ 2 = ri ^ 2 + rj ^ 2 - 2 * ri * rj * Real.cos θ := Real.sq_sqrt hd2pos.le
  -- the components of `ρ e^{iφ} = (1-λ) rᵢ + λ rⱼ e^{iθ}`
  have hsinθ : Real.sin θ = Real.sin φ * Real.cos (θ - φ) + Real.cos φ * Real.sin (θ - φ) := by
    have := Real.sin_add φ (θ - φ); rw [show φ + (θ - φ) = θ by ring] at this; exact this
  have hcosθ' : Real.cos θ = Real.cos φ * Real.cos (θ - φ) - Real.sin φ * Real.sin (θ - φ) := by
    have := Real.cos_add φ (θ - φ); rw [show φ + (θ - φ) = θ by ring] at this; exact this
  have hlamS : lam * S = ri * Real.sin φ := by show ri * Real.sin φ / S * S = _; field_simp
  have hlam1S : (1 - lam) * S = rj * Real.sin (θ - φ) := by
    have : (1 - lam) * S = S - lam * S := by ring
    rw [this, hlamS]; show ri * Real.sin φ + rj * Real.sin (θ - φ) - ri * Real.sin φ = _; ring
  have hρS : ρ * S = ri * rj * Real.sin θ := by show ri * rj * Real.sin θ / S * S = _; field_simp
  have hpyth := Real.sin_sq_add_cos_sq φ
  have hpythθ := Real.sin_sq_add_cos_sq θ
  -- `ρ cos φ = (1-λ) rᵢ + λ rⱼ cos θ` and `ρ sin φ = λ rⱼ sin θ`
  have hc1 : ρ * Real.cos φ = (1 - lam) * ri + lam * rj * Real.cos θ := by
    apply mul_right_cancel₀ hS.ne'
    have e1 : ρ * Real.cos φ * S = ri * rj * Real.sin θ * Real.cos φ := by rw [← hρS]; ring
    have e2 : ((1 - lam) * ri + lam * rj * Real.cos θ) * S =
        ri * ((1 - lam) * S) + rj * Real.cos θ * (lam * S) := by ring
    rw [e1, e2, hlamS, hlam1S, hsinθ, hcosθ']
    linear_combination (ri * rj * Real.sin (θ - φ)) * hpyth
  have hs1 : ρ * Real.sin φ = lam * rj * Real.sin θ := by
    apply mul_right_cancel₀ hS.ne'
    have e1 : ρ * Real.sin φ * S = ri * rj * Real.sin θ * Real.sin φ := by rw [← hρS]; ring
    have e2 : lam * rj * Real.sin θ * S = rj * Real.sin θ * (lam * S) := by ring
    rw [e1, e2, hlamS]; ring
  have hcθφ : Real.cos (θ - φ) = Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ := Real.cos_sub θ φ
  -- distances
  have hRi : Real.sqrt (ri ^ 2 + ρ ^ 2 - 2 * ri * ρ * Real.cos φ) = lam * d := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ lam * d), mul_pow, hdsq]
    congr 1
    have e : ri ^ 2 + ρ ^ 2 - 2 * ri * ρ * Real.cos φ =
        (ρ * Real.cos φ - ri) ^ 2 + (ρ * Real.sin φ) ^ 2 := by
      linear_combination (-ρ ^ 2) * hpyth
    rw [e, hc1, hs1]
    linear_combination (lam ^ 2 * rj ^ 2) * hpythθ
  have hRj : Real.sqrt (ρ ^ 2 + rj ^ 2 - 2 * ρ * rj * Real.cos (θ - φ)) = (1 - lam) * d := by
    rw [← Real.sqrt_sq (by nlinarith : (0 : ℝ) ≤ (1 - lam) * d), mul_pow, hdsq]
    congr 1
    have e : ρ ^ 2 + rj ^ 2 - 2 * ρ * rj * Real.cos (θ - φ) =
        (rj * Real.cos θ - ρ * Real.cos φ) ^ 2 + (rj * Real.sin θ - ρ * Real.sin φ) ^ 2 := by
      rw [hcθφ]; linear_combination (-ρ ^ 2) * hpyth + (-rj ^ 2) * hpythθ
    rw [e, hc1, hs1]
    linear_combination ((1 - lam) ^ 2 * rj ^ 2) * hpythθ
  have hρ' : ρ = lam * rj * Real.cos (θ - φ) + (1 - lam) * ri * Real.cos φ := by
    apply mul_right_cancel₀ hS.ne'
    have e2 : (lam * rj * Real.cos (θ - φ) + (1 - lam) * ri * Real.cos φ) * S =
        rj * Real.cos (θ - φ) * (lam * S) + ri * Real.cos φ * ((1 - lam) * S) := by ring
    rw [hρS, e2, hlamS, hlam1S, hsinθ]; ring
  have hsj : rj * Real.sin (θ - φ) = (1 - lam) * (rj * Real.sin (θ - φ) + ri * Real.sin φ) := by
    calc rj * Real.sin (θ - φ) = (1 - lam) * S := hlam1S.symm
      _ = (1 - lam) * (rj * Real.sin (θ - φ) + ri * Real.sin φ) := by
        show (1 - lam) * (ri * Real.sin φ + rj * Real.sin (θ - φ)) = _; ring
  have hsi : ri * Real.sin φ = lam * (rj * Real.sin (θ - φ) + ri * Real.sin φ) := by
    calc ri * Real.sin φ = lam * S := hlamS.symm
      _ = lam * (rj * Real.sin (θ - φ) + ri * Real.sin φ) := by
        show lam * (ri * Real.sin φ + rj * Real.sin (θ - φ)) = _; ring
  have h1d : (1 - lam) * d ≠ 0 := (mul_pos (by linarith) hd).ne'
  have hld : lam * d ≠ 0 := (mul_pos hlam hd).ne'
  refine ⟨hS, hlam, hlam1, hρ, hd, hRi, hRj, ?_, ?_, ?_, ?_⟩
  · rw [div_eq_div_iff h1d hd.ne', hρ']; ring
  · rw [div_eq_div_iff h1d hd.ne']; linear_combination d * hsj
  · rw [← neg_div, div_eq_div_iff hld hd.ne', hρ']; ring
  · rw [div_eq_div_iff hld hd.ne']; linear_combination d * hsi

theorem calW_h_zero {Ra Rb c : ℝ} (ha : 0 ≤ Ra) (hb : 0 ≤ Rb) : calW Ra Rb 0 c = Ra + Rb := by
  unfold calW
  rw [show Ra ^ 2 + (0 : ℝ) ^ 2 + 2 * Ra * 0 * c = Ra ^ 2 by ring,
    show Rb ^ 2 + (0 : ℝ) ^ 2 - 2 * Rb * 0 * c = Rb ^ 2 by ring, Real.sqrt_sq ha, Real.sqrt_sq hb]
  ring

/-- **Proposition 5.5** from Lemma 5.4. -/
theorem prop5_5_of_lemma5_4 (h54 : Lemma5_4.{u}) : Prop5_5.{u} := by
  intro k _ hcalc hlim hgeod hcat hpatch w T _ P Sig _ emb u r hconf i j l hij hil hjl
  intro p θ θik θjk hθ φ hφ0 hφθ c hc v ζ ψi ψj ρ y Ri Rj caj saj
  obtain ⟨hdata, hw, hFV⟩ := hconf
  obtain ⟨hHad, hcomp, hcat1, hdiam, hconv, hr⟩ := hdata
  have hT : IsCAT0 T := hHad.1
  have hUT := cat0_uniquelyGeodesic T hT
  have hι := hconv.1
  have eθ : θ = dist (u i) (u j) := rfl
  have eθik : θik = dist (u i) (u l) := rfl
  have eθjk : θjk = dist (u j) (u l) := rfl
  have eζ : ζ = dist v (u l) := rfl
  have hφI : φ ∈ Icc (0 : ℝ) (dist (u i) (u j)) := ⟨hφ0.le, hφθ.le⟩
  have hvi : dist (u i) v = φ := hc.dist_start hφI
  have hvj : dist v (u j) = θ - φ := hc.dist_end hφI
  have hvi' : dist v (u i) = φ := by rw [dist_comm]; exact hvi
  have hθpos : 0 < θ := lt_trans hφ0 hφθ
  have hπ := Real.pi_pos
  -- (A1)
  have hA1 : AdvA1 θ θik θjk φ ζ := by
    have t1 : θik ≤ φ + ζ := by rw [eθik, eζ, ← hvi]; exact dist_triangle _ _ _
    have t2 : φ ≤ θik + ζ := by
      rw [eθik, eζ, ← hvi, dist_comm v (u l)]; exact dist_triangle _ _ _
    have t3 : θjk ≤ (θ - φ) + ζ := by
      rw [eθjk, eζ, ← hvj, dist_comm v (u j)]; exact dist_triangle _ _ _
    have t4 : θ - φ ≤ θjk + ζ := by
      have h1 := dist_triangle v (u l) (u j)
      rw [dist_comm (u l) (u j), hvj] at h1
      linarith [eθjk, eζ]
    have t5 : ζ ≤ φ + θik := by rw [eθik, eζ, ← hvi']; exact dist_triangle _ _ _
    have t6 : ζ ≤ (θ - φ) + θjk := by rw [eθjk, eζ, ← hvj]; exact dist_triangle _ _ _
    exact ⟨max_le (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)
      (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩),
      le_min (le_min t5 t6) (hdiam _ _)⟩
  -- (A2)
  have hA2 : AdvA2 θ (w i) (w j) (w l) φ ζ := by
    have h := hFV v
    rw [sum_fin3_distinct (fun m => w m * Real.cos (dist v (u m))) hij hil hjl] at h
    rw [hvi', hvj] at h
    exact h
  -- (A3), (A4)
  have hA34 : 0 < ζ ∧ ζ < Real.pi → AdvA3 ψi ψj ∧ AdvA4 θ θik θjk φ ζ ψi ψj := by
    intro hζ
    have hgl : IsGeodesicFrom (geodPath v (u l)) v := by
      have hg := geodPath_spec (hcat1.1 v (u l) hζ.2)
      exact ⟨hg.1, _, hζ.1, hg.2.2⟩
    have hgi : IsGeodesicFrom (geodPath v (u i)) v := by
      have hg := geodPath_spec (hcat1.1 v (u i) (by rw [hvi']; linarith))
      exact ⟨hg.1, _, by rw [hvi']; exact hφ0, hg.2.2⟩
    have hgj : IsGeodesicFrom (geodPath v (u j)) v := by
      have hg := geodPath_spec (hcat1.1 v (u j) (by rw [hvj]; linarith))
      exact ⟨hg.1, _, by rw [hvj]; linarith, hg.2.2⟩
    refine ⟨?_, ?_, ?_⟩
    · have hhalf : alexAngle (geodPath v (u i)) (geodPath v (u j)) = Real.pi :=
        halves_angle hcat1 hc hθ hφ0 hφθ
      have htri := alexAngle_triangle_proof Sig v _ _ _ hgi hgl hgj
      rw [hhalf, alexAngle_comm (hgi.1.trans hgl.1.symm)] at htri
      exact htri
    · intro hcond
      by_cases hlj : u l = u j
      · show angleAt v (u l) (u j) ≤ gam (θ - φ) ζ θjk
        unfold angleAt
        rw [hlj, alexAngle_self (hlj ▸ hgl)]
        exact Real.arccos_nonneg _
      · have hvl : v ≠ u l := fun h => by rw [eζ, h, dist_self] at hζ; exact lt_irrefl _ hζ.1
        have hvj' : v ≠ u j := fun h => by
          have := hvj; rw [h, dist_self] at this; linarith
        have hcmp := CAT1_angle_comparison_proof Sig hcat1 v (u l) (u j) hvl hvj' hlj
          (by rw [dist_comm (u l) (u j), ← eθjk, ← eζ, hvj]; linarith [hcond.2.2.2])
        show angleAt v (u l) (u j) ≤ gam (θ - φ) ζ θjk
        refine hcmp.trans (le_of_eq ?_)
        unfold sphCompAngle gam
        rw [← eζ, hvj, dist_comm (u l) (u j), ← eθjk, mul_comm (Real.cos ζ), mul_comm (Real.sin ζ)]
    · intro hcond
      by_cases hli : u l = u i
      · show angleAt v (u l) (u i) ≤ gam φ ζ θik
        unfold angleAt
        rw [hli, alexAngle_self (hli ▸ hgl)]
        exact Real.arccos_nonneg _
      · have hvl : v ≠ u l := fun h => by rw [eζ, h, dist_self] at hζ; exact lt_irrefl _ hζ.1
        have hvi'' : v ≠ u i := fun h => by
          have := hvi'; rw [h, dist_self] at this; linarith
        have hcmp := CAT1_angle_comparison_proof Sig hcat1 v (u l) (u i) hvl hvi'' hli
          (by rw [dist_comm (u l) (u i), ← eθik, ← eζ, hvi']; linarith [hcond.2.2.2])
        show angleAt v (u l) (u i) ≤ gam φ ζ θik
        refine hcmp.trans (le_of_eq ?_)
        unfold sphCompAngle gam
        rw [← eζ, hvi', dist_comm (u l) (u i), ← eθik, mul_comm (Real.cos ζ), mul_comm (Real.sin ζ)]
  refine ⟨⟨hA1, hA2, hA34⟩, ?_⟩
  -- the bound
  intro M hM
  -- side point algebra
  obtain ⟨hS, hlam, hlam1, hρ, hd, hRi, hRj, hcaj, hsaj, hcai, hsai⟩ :=
    side_point_algebra (hr i) (hr j) hφ0 hφθ hθ
  have eρ : ρ = r i * r j * Real.sin θ / (r i * Real.sin φ + r j * Real.sin (θ - φ)) := rfl
  set lam := r i * Real.sin φ / (r i * Real.sin φ + r j * Real.sin (θ - φ)) with hlamdef
  set d := Real.sqrt (r i ^ 2 + r j ^ 2 - 2 * r i * r j * Real.cos θ) with hddef
  have hdij : dist (p i) (p j) = d := by
    show dist (emb (r i) (u i)) (emb (r j) (u j)) = d
    rw [hι _ _ _ _ (hr i).le (hr j).le, coneDist]
  have hRi' : Ri = lam * d := by
    show dist (emb ρ v) (emb (r i) (u i)) = lam * d
    rw [hι _ _ _ _ hρ.le (hr i).le, coneDist, hvi', ← hRi]
    congr 1; ring
  have hRj' : Rj = (1 - lam) * d := by
    show dist (emb ρ v) (emb (r j) (u j)) = (1 - lam) * d
    rw [hι _ _ _ _ hρ.le (hr j).le, coneDist, hvj, ← hRj]
  have hcaj' : caj = (r j * Real.cos (θ - φ) - r i * Real.cos φ) / d := by
    show (r j * Real.cos (θ - φ) - r i * Real.cos φ) / dist (p i) (p j) = _
    rw [hdij]
  have hsaj' : saj = (r j * Real.sin (θ - φ) + r i * Real.sin φ) / d := by
    show (r j * Real.sin (θ - φ) + r i * Real.sin φ) / dist (p i) (p j) = _
    rw [hdij]
  -- `y` is on the open segment
  have hpiy : dist (p i) y = lam * d := by rw [dist_comm]; exact hRi'
  have hypj : dist y (p j) = (1 - lam) * d := hRj'
  have hseg : y ∈ geodSeg (p i) (p j) :=
    mem_geodSeg_of_dist_add hUT (by rw [hpiy, hypj, hdij]; ring)
  have hyi : y ≠ p i := by
    intro h; rw [h, dist_self] at hpiy; nlinarith [mul_pos hlam hd]
  have hyj : y ≠ p j := by
    intro h; rw [h, dist_self] at hypj; nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - lam) hd]
  -- `h = |y p_l|`
  set hh := Real.sqrt (ρ ^ 2 + r l ^ 2 - 2 * ρ * r l * Real.cos ζ) with hhdef
  have hyl : dist y (p l) = hh := by
    show dist (emb ρ v) (emb (r l) (u l)) = hh
    rw [hι _ _ _ _ hρ.le (hr l).le, coneDist]
  obtain ⟨hpos54, hzero54⟩ := h54 k hcalc hlim hgeod hcat hpatch T P Sig emb u r
    ⟨hHad, hcomp, hcat1, hdiam, hconv, hr⟩ i j l hij hil hjl y hseg hyi hyj
  -- the adversary instance
  set ψi' := if 0 < ζ ∧ ζ < Real.pi then ψi else Real.pi with hψi'
  set ψj' := if 0 < ζ ∧ ζ < Real.pi then ψj else Real.pi with hψj'
  have hadv : Adversary θ θik θjk (w i) (w j) (w l) φ ζ ψi' ψj' := by
    by_cases hζ : 0 < ζ ∧ ζ < Real.pi
    · rw [hψi', hψj', if_pos hζ, if_pos hζ]
      exact ⟨hA1, hA2, (hA34 hζ).1, (hA34 hζ).2⟩
    · rw [hψi', hψj', if_neg hζ, if_neg hζ]
      refine ⟨hA1, hA2, by show Real.pi ≤ Real.pi + Real.pi; linarith, ?_, ?_⟩
      · intro hc'; exact absurd ⟨hc'.1, hc'.2.1⟩ hζ
      · intro hc'; exact absurd ⟨hc'.1, hc'.2.1⟩ hζ
  have hψi'mem : ψi' ∈ Icc (0 : ℝ) Real.pi := by
    rw [hψi']; split_ifs
    · exact ⟨alexAngle_nonneg' _ _, alexAngle_le_pi' _ _⟩
    · exact ⟨hπ.le, le_rfl⟩
  have hψj'mem : ψj' ∈ Icc (0 : ℝ) Real.pi := by
    rw [hψj']; split_ifs
    · exact ⟨alexAngle_nonneg' _ _, alexAngle_le_pi' _ _⟩
    · exact ⟨hπ.le, le_rfl⟩
  have hMb := hM ζ ψi' ψj' ⟨dist_nonneg, hdiam _ _⟩ hψi'mem hψj'mem hadv
  simp only at hMb
  refine hMb.trans ?_
  rw [← hhdef]
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ hh from Real.sqrt_nonneg _) with h0 | hpos
  · -- `h = 0`
    rw [← h0, calW_h_zero dist_nonneg dist_nonneg, calW_h_zero dist_nonneg dist_nonneg,
      add_comm (dist y (p j)), max_self]
    exact hzero54 (by rw [hyl]; exact h0.symm)
  · -- `h > 0`: identify `cos βⱼ`, `cos βᵢ` by the join formula
    have hpl : dist y (p l) > 0 := by rw [hyl]; exact hpos
    have hbnd := hpos54 hpl
    have hnel : emb (r l) (u l) ≠ emb ρ v := fun h => by
      have : dist y (p l) = 0 := by show dist (emb ρ v) (emb (r l) (u l)) = 0; rw [h, dist_self]
      linarith
    have hnej : emb (r j) (u j) ≠ emb ρ v := fun h => hyj h.symm
    have hnei : emb (r i) (u i) ≠ emb ρ v := fun h => hyi h.symm
    set cak := (r l * Real.cos ζ - ρ) / hh with hcak
    set sak := r l * Real.sin ζ / hh with hsak
    have hh0 : hh = dist (emb ρ v) (emb (r l) (u l)) := hyl.symm
    have hcaj1 : caj = (r j * Real.cos (dist v (u j)) - ρ) / dist (emb ρ v) (emb (r j) (u j)) := by
      rw [hvj]; show caj = (r j * Real.cos (θ - φ) - ρ) / Rj
      rw [hRj', hcaj, hcaj']
    have hsaj1 : saj = r j * Real.sin (dist v (u j)) / dist (emb ρ v) (emb (r j) (u j)) := by
      rw [hvj]; show saj = r j * Real.sin (θ - φ) / Rj
      rw [hRj', hsaj, hsaj']
    have hcai1 : -caj = (r i * Real.cos (dist v (u i)) - ρ) / dist (emb ρ v) (emb (r i) (u i)) := by
      rw [hvi']; show -caj = (r i * Real.cos φ - ρ) / Ri
      rw [hRi', hcai, hcaj']
    have hsai1 : saj = r i * Real.sin (dist v (u i)) / dist (emb ρ v) (emb (r i) (u i)) := by
      rw [hvi']; show saj = r i * Real.sin φ / Ri
      rw [hRi', hsai, hsaj']
    have hsaj0 : 0 < saj := by
      rw [hsaj']
      have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ - φ) (by linarith : θ - φ < Real.pi)
      have := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith : φ < Real.pi)
      have := hr i; have := hr j
      positivity
    have hβj : Real.cos (angleAt y (p l) (p j)) = caj * cak + saj * sak * Real.cos ψj' := by
      by_cases hζ : 0 < ζ ∧ ζ < Real.pi
      · have hsak0 : 0 < sak := by
          rw [hsak]
          have := Real.sin_pos_of_pos_of_lt_pi hζ.1 hζ.2
          have := hr l
          positivity
        rw [hψj', if_pos hζ]
        have := join_main hT hι hcat1 hdiam hρ (hr l).le (hr j).le hnel hnej hh0 hcak hsak rfl
          hcaj1 hsaj1 hsak0 hsaj0
        show Real.cos (angleAt (emb ρ v) (emb (r l) (u l)) (emb (r j) (u j))) = _
        rw [this]; ring
      · have hsak0 : sak = 0 := by
          rw [hsak]
          rcases not_and_or.1 hζ with h | h
          · have : ζ = 0 := le_antisymm (not_lt.1 h) dist_nonneg
            rw [this, Real.sin_zero, mul_zero, zero_div]
          · have : ζ = Real.pi := le_antisymm (hdiam _ _) (not_lt.1 h)
            rw [this, Real.sin_pi, mul_zero, zero_div]
        have := pair_radial hUT hι hcat1 hdiam hρ (hr l).le (hr j).le hnel hnej hh0 hcak hsak rfl
          hcaj1 hsaj1 (Or.inl hsak0)
        show Real.cos (angleAt (emb ρ v) (emb (r l) (u l)) (emb (r j) (u j))) = _
        rw [this, hsak0]; ring
    have hβi : Real.cos (angleAt y (p l) (p i)) = -(caj * cak) + saj * sak * Real.cos ψi' := by
      by_cases hζ : 0 < ζ ∧ ζ < Real.pi
      · have hsak0 : 0 < sak := by
          rw [hsak]
          have := Real.sin_pos_of_pos_of_lt_pi hζ.1 hζ.2
          have := hr l
          positivity
        rw [hψi', if_pos hζ]
        have := join_main hT hι hcat1 hdiam hρ (hr l).le (hr i).le hnel hnei hh0 hcak hsak rfl
          hcai1 hsai1 hsak0 hsaj0
        show Real.cos (angleAt (emb ρ v) (emb (r l) (u l)) (emb (r i) (u i))) = _
        rw [this]; ring
      · have hsak0 : sak = 0 := by
          rw [hsak]
          rcases not_and_or.1 hζ with h | h
          · have : ζ = 0 := le_antisymm (not_lt.1 h) dist_nonneg
            rw [this, Real.sin_zero, mul_zero, zero_div]
          · have : ζ = Real.pi := le_antisymm (hdiam _ _) (not_lt.1 h)
            rw [this, Real.sin_pi, mul_zero, zero_div]
        have := pair_radial hUT hι hcat1 hdiam hρ (hr l).le (hr i).le hnel hnei hh0 hcak hsak rfl
          hcai1 hsai1 (Or.inl hsak0)
        show Real.cos (angleAt (emb ρ v) (emb (r l) (u l)) (emb (r i) (u i))) = _
        rw [this, hsak0]; ring
    rw [← hβj, ← hβi, ← hyl]
    exact hbnd

end CapsetPaper.PartI

end
