module

public import CapsetPaper.Metric.Proof.AngleTriangle
public import CapsetPaper.Metric.Proof.FirstVariation
public import CapsetPaper.Metric.Proof.DirCAT1

/-!
# Projections onto complete convex sets in CAT(0) spaces

`cat0_projection_proof : CAT0_projection` [BH, II.2.4].
* Existence: minimizing sequences are Cauchy by CN at midpoints (`proj_exists`).
* Obtuse inequality `d(x,c)² ≥ d(x,πx)² + d(πx,c)²` for `c ∈ C` (`proj_obtuse`), from Stewart along
  `[πx, c] ⊆ C`.
* Nonexpansive: for `p = πx`, `q = πy`, `p ≠ q`: `∠_q(p, y) ≥ π/2` (first variation at `q`), the
  triangle inequality for angles at `q`, angles `≤` comparison angles, and the obtuse inequality at
  `p` give `d(x,y) ≥ d(p,q)` (`proj_real`).
-/

@[expose] public section

namespace CapsetPaper.Geom

open Set Filter Topology

universe u

variable {X : Type*} [MetricSpace X]

/-- Distance to a point is convex along geodesics in a CAT(0) space. -/
theorem cat0_dist_convex (hX : IsCAT0 X) {a b z : X} {c : ℝ → X} (hc : IsGeodesicPath c a b)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist z (c (t * dist a b)) ≤ (1 - t) * dist z a + t * dist z b := by
  have hst := cat0_stewart X hX a b z c hc t ht
  have hab : |dist z a - dist z b| ≤ dist a b := by
    rw [dist_comm z a, dist_comm z b]; exact abs_dist_sub_le a b z
  have hsq : (dist z a - dist z b) ^ 2 ≤ dist a b ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
  have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  have key : dist z (c (t * dist a b)) ^ 2 ≤ ((1 - t) * dist z a + t * dist z b) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq h1]
  exact le_of_sq_le_sq' (by have := ht.1; have := ht.2; positivity) key

/-- Nearest points on a nonempty complete convex set exist. -/
theorem proj_exists (hX : IsCAT0 X) {C : Set X} (hne : C.Nonempty) (hC : IsComplete C)
    (hconv : IsGeodConvex C) (x : X) : ∃ p ∈ C, ∀ z ∈ C, dist x p ≤ dist x z := by
  set r := ⨅ z : C, dist x (z : X) with hr
  haveI : Nonempty C := hne.to_subtype
  have hbdd : BddBelow (range fun z : C => dist x (z : X)) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact dist_nonneg⟩
  have hr_le : ∀ z ∈ C, r ≤ dist x z := fun z hz => ciInf_le hbdd ⟨z, hz⟩
  have hr0 : 0 ≤ r := le_ciInf fun z => dist_nonneg
  -- a minimizing sequence
  have hseq : ∀ n : ℕ, ∃ z ∈ C, dist x z ^ 2 < r ^ 2 + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have : r < Real.sqrt (r ^ 2 + 1 / ((n : ℝ) + 1)) := (Real.lt_sqrt hr0).2 (by linarith)
    obtain ⟨⟨z, hz⟩, hlt⟩ := exists_lt_of_ciInf_lt this
    refine ⟨z, hz, ?_⟩
    have h0 : 0 ≤ dist x z := dist_nonneg
    have := (Real.lt_sqrt h0).1 hlt
    exact this
  choose z hzC hz using hseq
  -- midpoints stay in `C`
  have hmidC : ∀ a ∈ C, ∀ b ∈ C, ∃ m ∈ C, IsMidpoint m a b := by
    intro a ha b hb
    obtain ⟨⟨c, hc⟩, hsub⟩ := hconv a ha b hb
    have hmem : dist a b / 2 ∈ Icc (0 : ℝ) (dist a b) :=
      ⟨by positivity, by linarith [dist_nonneg (x := a) (y := b)]⟩
    exact ⟨c (dist a b / 2), hsub c hc ⟨_, hmem, rfl⟩, hc.dist_start hmem,
      by rw [hc.dist_end hmem]; ring⟩
  have hclose : ∀ n m : ℕ, dist (z n) (z m) ^ 2 ≤ 2 / ((n : ℝ) + 1) + 2 / ((m : ℝ) + 1) := by
    intro n m
    obtain ⟨μ, hμC, hμ⟩ := hmidC _ (hzC n) _ (hzC m)
    have hcn := hX.2 x (z n) (z m) μ hμ
    have hμr := hr_le μ hμC
    have hμr2 : r ^ 2 ≤ dist x μ ^ 2 := pow_le_pow_left₀ hr0 hμr 2
    have := hz n
    have := hz m
    have e1 : 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
    have e2 : 2 / ((m : ℝ) + 1) = 2 * (1 / ((m : ℝ) + 1)) := by ring
    rw [e1, e2]
    linarith
  have hcauchy : CauchySeq z := by
    apply cauchySeq_of_le_tendsto_0 (fun N : ℕ => Real.sqrt (4 / ((N : ℝ) + 1)))
    · intro n m N hn hm
      apply Real.le_sqrt_of_sq_le
      have h1 : 2 / ((n : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)
      have h2 : 2 / ((m : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hm 1)
      have := hclose n m
      have e : 4 / ((N : ℝ) + 1) = 2 / ((N : ℝ) + 1) + 2 / ((N : ℝ) + 1) := by ring
      linarith
    · have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4)
      rw [mul_zero] at h
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h
      rw [Real.sqrt_zero] at h2
      exact h2.congr fun N => by simp only [Function.comp]; congr 1; ring
  obtain ⟨p, hpC, hp⟩ := cauchySeq_tendsto_of_isComplete hC (fun n => hzC n) hcauchy
  refine ⟨p, hpC, fun w hw => ?_⟩
  have hlim : Tendsto (fun n => dist x (z n) ^ 2) atTop (𝓝 (dist x p ^ 2)) :=
    (tendsto_const_nhds.dist hp).pow 2
  have hup : dist x p ^ 2 ≤ r ^ 2 := by
    have := le_of_tendsto_of_tendsto' hlim
      ((tendsto_const_nhds (x := r ^ 2)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n => (hz n).le)
    rwa [add_zero] at this
  have : dist x p ≤ r := le_of_sq_le_sq' hr0 hup
  exact this.trans (hr_le w hw)

/-- The obtuse inequality at the nearest point. -/
theorem proj_obtuse (hX : IsCAT0 X) {C : Set X} (hconv : IsGeodConvex C) {x p : X} (hpC : p ∈ C)
    (hp : ∀ z ∈ C, dist x p ≤ dist x z) {c : X} (hc : c ∈ C) :
    dist x p ^ 2 + dist p c ^ 2 ≤ dist x c ^ 2 := by
  obtain ⟨⟨γ, hγ⟩, hsub⟩ := hconv p hpC c hc
  set D := dist p c with hD
  have key : ∀ t ∈ Ioc (0 : ℝ) 1, dist x p ^ 2 ≤ dist x c ^ 2 - (1 - t) * D ^ 2 := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hst := cat0_stewart X hX p c x γ hγ t htI
    have hmem : γ (t * D) ∈ C := hsub γ hγ ⟨t * D, ⟨mul_nonneg ht.1.le dist_nonneg,
      by nlinarith [ht.2, dist_nonneg (x := p) (y := c)]⟩, rfl⟩
    have h1 := hp _ hmem
    have h2 : dist x p ^ 2 ≤ dist x (γ (t * D)) ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
    have h3 : t * dist x p ^ 2 ≤ t * (dist x c ^ 2 - (1 - t) * D ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left h3 ht.1
  apply le_of_forall_pos_le_add'
  intro ε hε
  by_cases hD0 : D = 0
  · have := key 1 ⟨one_pos, le_rfl⟩
    rw [hD0] at this ⊢; nlinarith
  · have hDpos : 0 < D ^ 2 := by positivity
    set t := min 1 (ε / D ^ 2) with htdef
    have ht0 : 0 < t := lt_min one_pos (by positivity)
    have ht1 : t ≤ 1 := min_le_left _ _
    have htε : t * D ^ 2 ≤ ε := by
      have := min_le_right 1 (ε / D ^ 2)
      rw [← htdef] at this
      calc t * D ^ 2 ≤ ε / D ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_right this hDpos.le
        _ = ε := by field_simp
    have := key t ⟨ht0, ht1⟩
    nlinarith

/-- The real-number step of the nonexpansiveness proof. -/
theorem proj_real {D e b a d : ℝ} (hD : 0 < D) (he : 0 < e) (hb : 0 < b) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (hI : a ^ 2 + D ^ 2 ≤ e ^ 2) (ht1 : |D - e| ≤ a) (ht3 : |e - b| ≤ d)
    (ht4 : d ≤ e + b)
    (hsum : Real.pi / 2 ≤ Real.arccos ((D ^ 2 + e ^ 2 - a ^ 2) / (2 * D * e)) +
      Real.arccos ((e ^ 2 + b ^ 2 - d ^ 2) / (2 * e * b))) : D ≤ d := by
  set u := (D ^ 2 + e ^ 2 - a ^ 2) / (2 * D * e) with hu
  set v := (e ^ 2 + b ^ 2 - d ^ 2) / (2 * e * b) with hv
  have hDe : 0 < 2 * D * e := by positivity
  have heb : 0 < 2 * e * b := by positivity
  have hu_ge : D / e ≤ u := by
    rw [hu, div_le_div_iff₀ he hDe]; nlinarith
  have hu_le : u ≤ 1 := by
    rw [hu, div_le_one hDe]
    have := (sq_le_sq₀ (abs_nonneg _) ha).2 ht1
    rw [sq_abs] at this; nlinarith
  have hu0 : 0 ≤ u := le_trans (by positivity) hu_ge
  have hv1 : -1 ≤ v := by
    rw [hv, le_div_iff₀ heb]; nlinarith
  have hv2 : v ≤ 1 := by
    rw [hv, div_le_one heb]
    have := (sq_le_sq₀ (abs_nonneg _) hd).2 ht3
    rw [sq_abs] at this; nlinarith
  set θ := Real.arccos u with hθ
  set φ := Real.arccos v with hφ
  have hθ2 : θ ≤ Real.pi / 2 := by
    rw [hθ]; exact Real.arccos_le_pi_div_two.2 hu0
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hφπ : φ ≤ Real.pi := Real.arccos_le_pi _
  have hcosφ : v ≤ Real.sin θ := by
    have h1 : Real.cos φ ≤ Real.cos (Real.pi / 2 - θ) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hφπ (by linarith)
    rw [Real.cos_arccos hv1 hv2, Real.cos_pi_div_two_sub] at h1
    exact h1
  have hsinθ : Real.sin θ = Real.sqrt (1 - u ^ 2) := Real.sin_arccos u
  have hu2 : D ^ 2 / e ^ 2 ≤ u ^ 2 := by
    rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hu_ge 2
  have hsq : Real.sqrt (1 - u ^ 2) ≤ Real.sqrt (e ^ 2 - D ^ 2) / e := by
    rw [le_div_iff₀ he]
    have h1 : Real.sqrt (1 - u ^ 2) * e = Real.sqrt ((1 - u ^ 2) * e ^ 2) := by
      rw [Real.sqrt_mul' _ (sq_nonneg e), Real.sqrt_sq he.le]
    rw [h1]
    apply Real.sqrt_le_sqrt
    have : D ^ 2 ≤ u ^ 2 * e ^ 2 := by
      have := mul_le_mul_of_nonneg_right hu2 (sq_nonneg e)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    nlinarith
  have hE : 0 ≤ e ^ 2 - D ^ 2 := by nlinarith
  have hamgm : 2 * b * Real.sqrt (e ^ 2 - D ^ 2) ≤ b ^ 2 + (e ^ 2 - D ^ 2) := by
    nlinarith [sq_nonneg (b - Real.sqrt (e ^ 2 - D ^ 2)), Real.sq_sqrt hE]
  have hv_le : v ≤ Real.sqrt (e ^ 2 - D ^ 2) / e := hcosφ.trans (hsinθ ▸ hsq)
  have hmain : e ^ 2 + b ^ 2 - d ^ 2 ≤ 2 * b * Real.sqrt (e ^ 2 - D ^ 2) := by
    have := mul_le_mul_of_nonneg_left hv_le heb.le
    rw [hv, mul_div_cancel₀ _ heb.ne'] at this
    calc e ^ 2 + b ^ 2 - d ^ 2 ≤ 2 * e * b * (Real.sqrt (e ^ 2 - D ^ 2) / e) := this
      _ = 2 * b * Real.sqrt (e ^ 2 - D ^ 2) := by field_simp
  have : D ^ 2 ≤ d ^ 2 := by linarith
  exact le_of_sq_le_sq' hd this

/-- **Nearest-point projection onto a complete convex set is a `1`-Lipschitz retraction**
[BH, II.2.4]. -/
theorem cat0_projection_proof : CAT0_projection.{u} := by
  intro X _ hX C hne hC hconv
  have hex := fun x => proj_exists hX hne hC hconv x
  choose π hπC hπ using hex
  refine ⟨π, hπC, hπ, fun x y => ?_⟩
  set p := π x with hp
  set q := π y with hq
  by_cases hpq : p = q
  · rw [hpq, dist_self]; exact dist_nonneg
  have hDpos : 0 < dist p q := dist_pos.2 hpq
  -- `x ≠ q`
  have hxq : x ≠ q := by
    intro h
    have : dist x p ≤ dist x q := hπ x q (hπC y)
    rw [h, dist_self] at this
    exact hpq (dist_le_zero.1 this).symm
  -- the obtuse inequality at `p` for `x`
  have hI := proj_obtuse hX hconv (hπC x) (hπ x) (hπC y)
  by_cases hyq : y = q
  · rw [hyq]
    have : dist p q ^ 2 ≤ dist x q ^ 2 := by nlinarith [sq_nonneg (dist x p)]
    exact le_of_sq_le_sq' dist_nonneg this
  -- geodesics from `q`
  have hgp : IsGeodesicPath (geodPath q p) q p := geodPath_spec (hX.1 q p)
  have hgx : IsGeodesicPath (geodPath q x) q x := geodPath_spec (hX.1 q x)
  have hgy : IsGeodesicPath (geodPath q y) q y := geodPath_spec (hX.1 q y)
  have hqp : 0 < dist q p := by rw [dist_comm]; exact hDpos
  have hqx : 0 < dist q x := dist_pos.2 (Ne.symm hxq)
  have hqy : 0 < dist q y := dist_pos.2 (Ne.symm hyq)
  have hfp : IsGeodesicFrom (geodPath q p) q := ⟨hgp.1, dist q p, hqp, hgp.2.2⟩
  have hfx : IsGeodesicFrom (geodPath q x) q := ⟨hgx.1, dist q x, hqx, hgx.2.2⟩
  have hfy : IsGeodesicFrom (geodPath q y) q := ⟨hgy.1, dist q y, hqy, hgy.2.2⟩
  -- first-order condition at `q`: `∠_q(p, y) ≥ π/2`
  have hright : Real.pi / 2 ≤ alexAngle (geodPath q p) (geodPath q y) := by
    have hfv := cat0_first_variation X hX q y (geodPath q p) hfp hyq
    by_contra hlt
    push Not at hlt
    have hang0 : 0 ≤ alexAngle (geodPath q p) (geodPath q y) :=
      (cat0_alexAngle_mem hX hfp hfy).1
    have hκ : 0 < Real.cos (alexAngle (geodPath q p) (geodPath q y)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    set κ := Real.cos (alexAngle (geodPath q p) (geodPath q y)) with hκdef
    have hev := hfv.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < κ / 2))
    have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) (dist q p) := Ioo_mem_nhdsGT hqp
    obtain ⟨t, ht1, ht2⟩ := (Filter.Eventually.and hev hev2).exists
    have ht1' : (dist (geodPath q p t) y - dist q y + t * κ) / t < κ / 2 := ht1
    have hmem : geodPath q p t ∈ C := by
      have := (hconv q (hπC y) p (hπC x)).2 _ hgp ⟨t, ⟨ht2.1.le, ht2.2.le⟩, rfl⟩
      exact this
    have hmin := hπ y _ hmem
    rw [dist_comm y (geodPath q p t), dist_comm y q] at hmin
    have ht0 : 0 < t := ht2.1
    rw [div_lt_iff₀ ht0] at ht1'
    nlinarith
  -- angle comparison at `q`
  have htri := alexAngle_triangle_proof X q (geodPath q p) (geodPath q x) (geodPath q y) hfp hfx hfy
  have h1 : alexAngle (geodPath q p) (geodPath q x) ≤ compAngle q p x := by
    have := cat0_alexAngle_le_compAngle hX hgp.1 hgp.2.2 hgx.1 hgx.2.2 hqp le_rfl hqx le_rfl
    rwa [hgp.2.1, hgx.2.1] at this
  have h2 : alexAngle (geodPath q x) (geodPath q y) ≤ compAngle q x y := by
    have := cat0_alexAngle_le_compAngle hX hgx.1 hgx.2.2 hgy.1 hgy.2.2 hqx le_rfl hqy le_rfl
    rwa [hgx.2.1, hgy.2.1] at this
  have hsum : Real.pi / 2 ≤ compAngle q p x + compAngle q x y := by linarith
  unfold compAngle at hsum
  rw [dist_comm p q]
  apply proj_real (a := dist x p) hqp hqx hqy dist_nonneg dist_nonneg
  · have hI' : dist x p ^ 2 + dist p q ^ 2 ≤ dist x q ^ 2 := by rw [hp, hq]; exact hI
    rw [dist_comm q p, dist_comm q x]; exact hI'
  · calc |dist q p - dist q x| = |dist p q - dist x q| := by rw [dist_comm q p, dist_comm q x]
      _ ≤ dist p x := abs_dist_sub_le p x q
      _ = dist x p := dist_comm _ _
  · have := abs_dist_sub_le x y q
    rw [dist_comm x q, dist_comm y q] at this; exact this
  · have := dist_triangle x q y; rw [dist_comm x q] at this; exact this
  · rw [dist_comm p x] at hsum; exact hsum

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.cat0_projection_proof
