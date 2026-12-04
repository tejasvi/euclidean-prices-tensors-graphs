module

public import CapsetPaper.Metric.Proof.CAT1Angle
public import CapsetPaper.Metric.Proof.SphComp
public import CapsetPaper.Metric.Proof.Angle
public import CapsetPaper.Metric.Proof.DirCAT1

/-!
# Angles in CAT(1) spaces as limits of spherical comparison cosines

For geodesics `σ₀, σ₁` issuing from `v` in a CAT(1) space, the **spherical comparison cosine**
`Q(p, q) = (cos d(σ₀ p, σ₁ q) - cos p cos q) / (sin p sin q)` tends to `cos ∠(σ₀, σ₁)` as
`(p, q) → (0⁺, 0⁺)` (`cat1_sphQ_tendsto`).  Proof:
* `Q` is antitone in `p` and in `q` (spherical Stewart, `sphQ_mono_left/right`) and lies in
  `[-1, 1]`, so it converges to its supremum `Q*`;
* the Euclidean comparison cosine `E` satisfies `Q ≤ E` (`sphQ_le_eucl`, convexity of `cos √w`),
  and on the diagonal `|Q(p,p) - E(p,p)| ≤ 4p²` (`sphQ_diag_close`, Taylor bounds);
* hence `limsup arccos E = arccos Q*`, i.e. `∠(σ₀, σ₁) = arccos Q*`.
-/

@[expose] public section

namespace CapsetPaper.Geom

open Set Filter Topology

universe u

/-- The spherical comparison cosine of `σ₀ p`, `σ₁ q` at `σ₀ 0 = σ₁ 0`. -/
noncomputable def sphQ {Z : Type*} [MetricSpace Z] (σ₀ σ₁ : ℝ → Z) (p q : ℝ) : ℝ :=
  (Real.cos (dist (σ₀ p) (σ₁ q)) - Real.cos p * Real.cos q) / (Real.sin p * Real.sin q)

theorem sphQ_swap {Z : Type*} [MetricSpace Z] (σ₀ σ₁ : ℝ → Z) (p q : ℝ) :
    sphQ σ₀ σ₁ p q = sphQ σ₁ σ₀ q p := by
  unfold sphQ; rw [dist_comm, mul_comm (Real.cos p), mul_comm (Real.sin p)]

section

variable {Z : Type u} [MetricSpace Z]

/-- `Q` is antitone in the first variable (spherical Stewart). -/
theorem sphQ_mono_left (hZ : IsCAT1 Z) {v : Z} {σ₀ σ₁ : ℝ → Z} {a₀ a₁ : ℝ} (h0 : σ₀ 0 = v)
    (hσ₀ : ∀ s ∈ Icc (0 : ℝ) a₀, ∀ t ∈ Icc (0 : ℝ) a₀, dist (σ₀ s) (σ₀ t) = |s - t|)
    (h1 : σ₁ 0 = v)
    (hσ₁ : ∀ s ∈ Icc (0 : ℝ) a₁, ∀ t ∈ Icc (0 : ℝ) a₁, dist (σ₁ s) (σ₁ t) = |s - t|)
    {p p' q : ℝ} (hp : 0 < p) (hpp' : p ≤ p') (hp'a : p' ≤ a₀) (hq : 0 < q) (hqa : q ≤ a₁)
    (hsmall : p' + q ≤ Real.pi / 2) :
    sphQ σ₀ σ₁ p' q ≤ sphQ σ₀ σ₁ p q := by
  have hπ := Real.pi_pos
  have hp' : 0 < p' := lt_of_lt_of_le hp hpp'
  obtain ⟨hdp', hgeod⟩ := geodesicPath_of_from h0 hσ₀ ⟨hp'.le, hp'a⟩
  have hdq : dist v (σ₁ q) = q := (geodesicPath_of_from h1 hσ₁ ⟨hq.le, hqa⟩).1
  set u := σ₁ q with hu
  have duv : dist u v = q := by rw [dist_comm]; exact hdq
  have htri : dist u (σ₀ p') ≤ q + p' := by
    have := dist_triangle u v (σ₀ p'); rw [duv, hdp'] at this; exact this
  have hSS := cat1_sph_stewart hZ (u := u) hgeod (by rw [hdp']; exact hp')
    (by rw [hdp']; linarith) (by rw [duv, hdp']; linarith) (a := p) ⟨hp.le, by rw [hdp']; exact hpp'⟩
  rw [hdp', duv, dist_comm u (σ₀ p), dist_comm u (σ₀ p')] at hSS
  have hsp : 0 < Real.sin p := Real.sin_pos_of_pos_of_lt_pi hp (by linarith)
  have hsp' : 0 < Real.sin p' := Real.sin_pos_of_pos_of_lt_pi hp' (by linarith)
  have hsq : 0 < Real.sin q := Real.sin_pos_of_pos_of_lt_pi hq (by linarith)
  set Q' := sphQ σ₀ σ₁ p' q with hQ'
  have hQ'def : Q' * (Real.sin p' * Real.sin q) =
      Real.cos (dist (σ₀ p') (σ₁ q)) - Real.cos p' * Real.cos q := by
    rw [hQ']; unfold sphQ; field_simp
  unfold sphQ
  rw [le_div_iff₀ (mul_pos hsp hsq)]
  have hsub : Real.sin (p' - p) = Real.sin p' * Real.cos p - Real.cos p' * Real.sin p :=
    Real.sin_sub p' p
  have key : Real.sin p' * (Real.cos (dist (σ₀ p) (σ₁ q)) - Real.cos p * Real.cos q -
      Q' * (Real.sin p * Real.sin q)) ≥ 0 := by
    rw [hsub] at hSS
    nlinarith [hQ'def]
  have := (mul_nonneg_iff_of_pos_left hsp').1 key
  linarith

theorem sphQ_mono_right (hZ : IsCAT1 Z) {v : Z} {σ₀ σ₁ : ℝ → Z} {a₀ a₁ : ℝ} (h0 : σ₀ 0 = v)
    (hσ₀ : ∀ s ∈ Icc (0 : ℝ) a₀, ∀ t ∈ Icc (0 : ℝ) a₀, dist (σ₀ s) (σ₀ t) = |s - t|)
    (h1 : σ₁ 0 = v)
    (hσ₁ : ∀ s ∈ Icc (0 : ℝ) a₁, ∀ t ∈ Icc (0 : ℝ) a₁, dist (σ₁ s) (σ₁ t) = |s - t|)
    {p q q' : ℝ} (hp : 0 < p) (hpa : p ≤ a₀) (hq : 0 < q) (hqq' : q ≤ q') (hq'a : q' ≤ a₁)
    (hsmall : p + q' ≤ Real.pi / 2) :
    sphQ σ₀ σ₁ p q' ≤ sphQ σ₀ σ₁ p q := by
  rw [sphQ_swap, sphQ_swap σ₀ σ₁ p q]
  exact sphQ_mono_left hZ h1 hσ₁ h0 hσ₀ hq hqq' hq'a hp hpa (by linarith)

/-- Triangle inequalities at `v`. -/
theorem sphQ_dist_bounds {v : Z} {σ₀ σ₁ : ℝ → Z} {a₀ a₁ : ℝ} (h0 : σ₀ 0 = v)
    (hσ₀ : ∀ s ∈ Icc (0 : ℝ) a₀, ∀ t ∈ Icc (0 : ℝ) a₀, dist (σ₀ s) (σ₀ t) = |s - t|)
    (h1 : σ₁ 0 = v)
    (hσ₁ : ∀ s ∈ Icc (0 : ℝ) a₁, ∀ t ∈ Icc (0 : ℝ) a₁, dist (σ₁ s) (σ₁ t) = |s - t|)
    {p q : ℝ} (hp : 0 ≤ p) (hpa : p ≤ a₀) (hq : 0 ≤ q) (hqa : q ≤ a₁) :
    |p - q| ≤ dist (σ₀ p) (σ₁ q) ∧ dist (σ₀ p) (σ₁ q) ≤ p + q := by
  have hdp : dist v (σ₀ p) = p := (geodesicPath_of_from h0 hσ₀ ⟨hp, hpa⟩).1
  have hdq : dist v (σ₁ q) = q := (geodesicPath_of_from h1 hσ₁ ⟨hq, hqa⟩).1
  have t1 := dist_triangle (σ₀ p) v (σ₁ q)
  have t2 := dist_triangle v (σ₀ p) (σ₁ q)
  have t3 := dist_triangle v (σ₁ q) (σ₀ p)
  rw [dist_comm (σ₀ p) v, hdp, hdq] at t1
  rw [hdp, hdq] at t2
  rw [hdq, hdp, dist_comm (σ₁ q) (σ₀ p)] at t3
  exact ⟨abs_sub_le_iff.2 ⟨by linarith, by linarith⟩, t1⟩

theorem sphQ_mem {v : Z} {σ₀ σ₁ : ℝ → Z} {a₀ a₁ : ℝ} (h0 : σ₀ 0 = v)
    (hσ₀ : ∀ s ∈ Icc (0 : ℝ) a₀, ∀ t ∈ Icc (0 : ℝ) a₀, dist (σ₀ s) (σ₀ t) = |s - t|)
    (h1 : σ₁ 0 = v)
    (hσ₁ : ∀ s ∈ Icc (0 : ℝ) a₁, ∀ t ∈ Icc (0 : ℝ) a₁, dist (σ₁ s) (σ₁ t) = |s - t|)
    {p q : ℝ} (hp : 0 < p) (hpa : p ≤ a₀) (hq : 0 < q) (hqa : q ≤ a₁)
    (hpq : p + q ≤ Real.pi) : sphQ σ₀ σ₁ p q ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := sphQ_dist_bounds h0 hσ₀ h1 hσ₁ hp.le hpa hq.le hqa
  set δ := dist (σ₀ p) (σ₁ q)
  have hsp : 0 < Real.sin p := Real.sin_pos_of_pos_of_lt_pi hp (by linarith)
  have hsq : 0 < Real.sin q := Real.sin_pos_of_pos_of_lt_pi hq (by linarith)
  have hss : 0 < Real.sin p * Real.sin q := mul_pos hsp hsq
  have c1 : Real.cos δ ≤ Real.cos (p - q) := by
    rw [← Real.cos_abs (p - q)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hlo
  have c2 : Real.cos (p + q) ≤ Real.cos δ :=
    Real.cos_le_cos_of_nonneg_of_le_pi (le_trans (abs_nonneg _) hlo) hpq hhi
  rw [Real.cos_sub] at c1
  rw [Real.cos_add] at c2
  unfold sphQ
  constructor
  · rw [le_div_iff₀ hss]; linarith
  · rw [div_le_one hss]; linarith

/-- `Q ≤ E`: the spherical comparison cosine is at most the Euclidean one. -/
theorem sphQ_le_eucl {v : Z} {σ₀ σ₁ : ℝ → Z} {a₀ a₁ : ℝ} (h0 : σ₀ 0 = v)
    (hσ₀ : ∀ s ∈ Icc (0 : ℝ) a₀, ∀ t ∈ Icc (0 : ℝ) a₀, dist (σ₀ s) (σ₀ t) = |s - t|)
    (h1 : σ₁ 0 = v)
    (hσ₁ : ∀ s ∈ Icc (0 : ℝ) a₁, ∀ t ∈ Icc (0 : ℝ) a₁, dist (σ₁ s) (σ₁ t) = |s - t|)
    {p q : ℝ} (hp : 0 < p) (hpa : p ≤ a₀) (hq : 0 < q) (hqa : q ≤ a₁)
    (hpq : p + q ≤ Real.pi) :
    sphQ σ₀ σ₁ p q ≤ (p ^ 2 + q ^ 2 - dist (σ₀ p) (σ₁ q) ^ 2) / (2 * p * q) := by
  obtain ⟨hlo, hhi⟩ := sphQ_dist_bounds h0 hσ₀ h1 hσ₁ hp.le hpa hq.le hqa
  set δ := dist (σ₀ p) (σ₁ q) with hδ
  have hδ0 : 0 ≤ δ := dist_nonneg
  set E := (p ^ 2 + q ^ 2 - δ ^ 2) / (2 * p * q) with hE
  have hpq0 : 0 < 2 * p * q := by positivity
  have hEdef : E * (2 * p * q) = p ^ 2 + q ^ 2 - δ ^ 2 := by rw [hE]; field_simp
  have habs := abs_le.1 hlo
  have hE1 : -1 ≤ E := by rw [hE, le_div_iff₀ hpq0]; nlinarith
  have hE2 : E ≤ 1 := by rw [hE, div_le_one hpq0]; nlinarith
  have hch := cos_chord hp.le hq.le hpq hE1 hE2
  have e : p ^ 2 + q ^ 2 - 2 * p * q * E = δ ^ 2 := by linarith
  rw [e, Real.sqrt_sq hδ0] at hch
  have hsp : 0 < Real.sin p := Real.sin_pos_of_pos_of_lt_pi hp (by linarith)
  have hsq : 0 < Real.sin q := Real.sin_pos_of_pos_of_lt_pi hq (by linarith)
  unfold sphQ
  rw [div_le_iff₀ (mul_pos hsp hsq)]
  linarith

/-- On the diagonal, `|Q(p,p) - E(p,p)| ≤ 4p²` for `0 < p ≤ 1/2`. -/
theorem sphQ_diag_close {v : Z} {σ₀ σ₁ : ℝ → Z} {a₀ a₁ : ℝ} (h0 : σ₀ 0 = v)
    (hσ₀ : ∀ s ∈ Icc (0 : ℝ) a₀, ∀ t ∈ Icc (0 : ℝ) a₀, dist (σ₀ s) (σ₀ t) = |s - t|)
    (h1 : σ₁ 0 = v)
    (hσ₁ : ∀ s ∈ Icc (0 : ℝ) a₁, ∀ t ∈ Icc (0 : ℝ) a₁, dist (σ₁ s) (σ₁ t) = |s - t|)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1 / 2) (hpa : p ≤ a₀) (hpa' : p ≤ a₁) :
    |sphQ σ₀ σ₁ p p - (p ^ 2 + p ^ 2 - dist (σ₀ p) (σ₁ p) ^ 2) / (2 * p * p)| ≤ 4 * p ^ 2 := by
  obtain ⟨-, hhi⟩ := sphQ_dist_bounds h0 hσ₀ h1 hσ₁ hp.le hpa hp.le hpa'
  set δ := dist (σ₀ p) (σ₁ p) with hδ
  have hδ0 : 0 ≤ δ := dist_nonneg
  have hδ1 : |δ| ≤ 1 := by rw [abs_of_nonneg hδ0]; linarith
  have hcb := Real.cos_bound hδ1
  rw [abs_of_nonneg hδ0] at hcb
  set r₁ := Real.cos δ - (1 - δ ^ 2 / 2) with hr₁
  have hr₁b : |r₁| ≤ δ ^ 4 * (5 / 96) := hcb
  -- sine bounds
  have hs_le : Real.sin p ≤ p := Real.sin_le hp.le
  have hs_ge : p - p ^ 3 / 6 ≤ Real.sin p := Real.sin_ge_sub_cube hp.le
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hp3 : 0 ≤ p - p ^ 3 / 6 := by nlinarith [mul_nonneg hp.le (sub_nonneg.2 hp2)]
  set S := Real.sin p ^ 2 with hS
  have hS_le : S ≤ p ^ 2 := by
    have := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.two_le_pi])
    rw [hS]; nlinarith
  have hS_ge : p ^ 2 - p ^ 4 / 3 ≤ S := by
    have := pow_le_pow_left₀ hp3 hs_ge 2
    rw [hS]; nlinarith
  have hS_half : p ^ 2 / 2 ≤ S := by nlinarith
  have hSpos : 0 < S := by nlinarith
  have hcos2 : Real.cos p ^ 2 = 1 - S := by rw [hS]; linarith [Real.sin_sq_add_cos_sq p]
  -- the identity `Q - E = r₁ / S + (δ²/2) (S - p²) / (p² S)`
  have hQ : sphQ σ₀ σ₁ p p = (Real.cos δ - (1 - S)) / S := by
    unfold sphQ; rw [← hcos2, ← hδ]; congr 1 <;> ring
  have hp0 : p ≠ 0 := hp.ne'
  have hSne : S ≠ 0 := hSpos.ne'
  have hid : sphQ σ₀ σ₁ p p - (p ^ 2 + p ^ 2 - δ ^ 2) / (2 * p * p) =
      r₁ / S + (δ ^ 2 / 2) * ((S - p ^ 2) / (p ^ 2 * S)) := by
    rw [hQ, hr₁]; field_simp; ring
  rw [hid]
  have hδ2 : δ ^ 2 ≤ 4 * p ^ 2 := by nlinarith
  have hb1 : |r₁ / S| ≤ 5 / 3 * p ^ 2 := by
    rw [abs_div, abs_of_pos hSpos, div_le_iff₀ hSpos]
    have h4 : δ ^ 4 ≤ 16 * p ^ 4 := by nlinarith
    nlinarith
  have hb2 : |(δ ^ 2 / 2) * ((S - p ^ 2) / (p ^ 2 * S))| ≤ 4 / 3 * p ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ δ ^ 2 / 2), abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < p ^ 2 * S), abs_of_nonpos (by linarith)]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have hdiff : -(S - p ^ 2) ≤ p ^ 4 / 3 := by linarith
    have : δ ^ 2 / 2 * -(S - p ^ 2) ≤ 2 * p ^ 2 * (p ^ 4 / 3) :=
      mul_le_mul (by linarith) hdiff (by linarith) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hS_half (by positivity : (0 : ℝ) ≤ 4 / 3 * p ^ 2 * p ^ 2)]
  calc |r₁ / S + δ ^ 2 / 2 * ((S - p ^ 2) / (p ^ 2 * S))|
      ≤ |r₁ / S| + |δ ^ 2 / 2 * ((S - p ^ 2) / (p ^ 2 * S))| := abs_add_le _ _
    _ ≤ 5 / 3 * p ^ 2 + 4 / 3 * p ^ 2 := add_le_add hb1 hb2
    _ ≤ 4 * p ^ 2 := by nlinarith

/-- **Angles in CAT(1) spaces exist in the strict sense** (spherical form): the spherical
comparison cosine tends to `cos ∠(σ₀, σ₁)`. -/
theorem cat1_sphQ_tendsto (hZ : IsCAT1 Z) {v : Z} {σ₀ σ₁ : ℝ → Z} (h₀ : IsGeodesicFrom σ₀ v)
    (h₁ : IsGeodesicFrom σ₁ v) :
    Tendsto (fun pq : ℝ × ℝ => sphQ σ₀ σ₁ pq.1 pq.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (Real.cos (alexAngle σ₀ σ₁))) := by
  obtain ⟨h0, a₀, ha₀, hσ₀⟩ := h₀
  obtain ⟨h1, a₁, ha₁, hσ₁⟩ := h₁
  have hπ := Real.pi_pos
  set ε := min (min a₀ a₁) (min (Real.pi / 4) (1 / 2)) with hε
  have hε0 : 0 < ε := lt_min (lt_min ha₀ ha₁) (lt_min (by linarith) (by norm_num))
  have hεa₀ : ε ≤ a₀ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hεa₁ : ε ≤ a₁ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hεπ : ε ≤ Real.pi / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε2 : ε ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  set f : ℝ × ℝ → ℝ := fun pq => sphQ σ₀ σ₁ pq.1 pq.2 with hf
  set A := f '' (Ioc 0 ε ×ˢ Ioc 0 ε) with hA
  have hmem : ∀ p ∈ Ioc (0 : ℝ) ε, ∀ q ∈ Ioc (0 : ℝ) ε, f (p, q) ∈ Icc (-1 : ℝ) 1 :=
    fun p hp q hq => sphQ_mem h0 hσ₀ h1 hσ₁ hp.1 (hp.2.trans hεa₀) hq.1 (hq.2.trans hεa₁)
      (by linarith [hp.2, hq.2])
  have hbdd : BddAbove A := ⟨1, by rintro _ ⟨pq, hpq, rfl⟩; exact (hmem _ hpq.1 _ hpq.2).2⟩
  have hne : A.Nonempty := ⟨f (ε, ε), ⟨(ε, ε), ⟨⟨hε0, le_rfl⟩, ⟨hε0, le_rfl⟩⟩, rfl⟩⟩
  set Qs := sSup A with hQs
  have hup : ∀ p ∈ Ioc (0 : ℝ) ε, ∀ q ∈ Ioc (0 : ℝ) ε, f (p, q) ≤ Qs :=
    fun p hp q hq => le_csSup hbdd ⟨(p, q), ⟨hp, hq⟩, rfl⟩
  have hQs1 : Qs ≤ 1 := csSup_le hne (by rintro _ ⟨pq, hpq, rfl⟩; exact (hmem _ hpq.1 _ hpq.2).2)
  have hQs0 : -1 ≤ Qs := le_trans (hmem ε ⟨hε0, le_rfl⟩ ε ⟨hε0, le_rfl⟩).1
    (hup ε ⟨hε0, le_rfl⟩ ε ⟨hε0, le_rfl⟩)
  have hlim : Tendsto f (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 Qs) := by
    rw [tendsto_order]
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · obtain ⟨_, ⟨⟨p₁, q₁⟩, ⟨hp₁, hq₁⟩, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne hb
      filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hp₁.1) (Ioo_mem_nhdsGT hq₁.1)] with pq hpq
      have m1 : f (p₁, pq.2) ≤ f (pq.1, pq.2) :=
        sphQ_mono_left hZ h0 hσ₀ h1 hσ₁ hpq.1.1 hpq.1.2.le (hp₁.2.trans hεa₀) hpq.2.1
          ((hpq.2.2.le.trans hq₁.2).trans hεa₁) (by linarith [hp₁.2, hpq.2.2, hq₁.2])
      have m2 : f (p₁, q₁) ≤ f (p₁, pq.2) :=
        sphQ_mono_right hZ h0 hσ₀ h1 hσ₁ hp₁.1 (hp₁.2.trans hεa₀) hpq.2.1 hpq.2.2.le
          (hq₁.2.trans hεa₁) (by linarith [hp₁.2, hq₁.2])
      exact lt_of_lt_of_le hlt (m2.trans m1)
    · filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hε0) (Ioo_mem_nhdsGT hε0)] with pq hpq
      exact lt_of_le_of_lt (hup pq.1 ⟨hpq.1.1, hpq.1.2.le⟩ pq.2 ⟨hpq.2.1, hpq.2.2.le⟩) hb
  -- the Alexandrov angle is `arccos Qs`
  set F := 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) with hF
  set g : ℝ × ℝ → ℝ := fun st => compAngle v (σ₀ st.1) (σ₁ st.2) with hg
  have hgE : ∀ p ∈ Ioc (0 : ℝ) ε, ∀ q ∈ Ioc (0 : ℝ) ε, g (p, q) =
      Real.arccos ((p ^ 2 + q ^ 2 - dist (σ₀ p) (σ₁ q) ^ 2) / (2 * p * q)) := by
    intro p hp q hq
    show compAngle v (σ₀ p) (σ₁ q) = _
    unfold compAngle
    rw [(geodesicPath_of_from h0 hσ₀ ⟨hp.1.le, hp.2.trans hεa₀⟩).1,
      (geodesicPath_of_from h1 hσ₁ ⟨hq.1.le, hq.2.trans hεa₁⟩).1]
  have hangle : alexAngle σ₀ σ₁ = limsup g F := by
    unfold alexAngle; rw [h0]
  have bnd : F.IsBoundedUnder (· ≤ ·) g := isBoundedUnder_of ⟨Real.pi, fun _ => compAngle_le_pi _ _ _⟩
  have cobnd : F.IsCoboundedUnder (· ≤ ·) g := isCoboundedUnder_le_of_le F (fun _ => compAngle_nonneg _ _ _)
  have harc : Tendsto (fun pq => Real.arccos (f pq)) F (𝓝 (Real.arccos Qs)) :=
    (Real.continuous_arccos.tendsto _).comp hlim
  have hupper : limsup g F ≤ Real.arccos Qs := by
    apply le_of_forall_pos_le_add'
    intro η hη
    apply limsup_le_of_le cobnd
    filter_upwards [harc (Iio_mem_nhds (lt_add_of_pos_right _ hη)),
      prod_mem_prod (Ioo_mem_nhdsGT hε0) (Ioo_mem_nhdsGT hε0)] with pq h1' hpq
    simp only [mem_preimage, mem_Iio] at h1'
    have hp : pq.1 ∈ Ioc (0 : ℝ) ε := ⟨hpq.1.1, hpq.1.2.le⟩
    have hq : pq.2 ∈ Ioc (0 : ℝ) ε := ⟨hpq.2.1, hpq.2.2.le⟩
    have hle := sphQ_le_eucl h0 hσ₀ h1 hσ₁ hp.1 (hp.2.trans hεa₀) hq.1 (hq.2.trans hεa₁)
      (by linarith [hp.2, hq.2])
    have : g pq ≤ Real.arccos (f pq) := by
      rw [show g pq = g (pq.1, pq.2) from rfl, hgE _ hp _ hq]
      exact Real.arccos_le_arccos hle
    linarith
  have hlower : Real.arccos Qs ≤ limsup g F := by
    apply le_of_forall_pos_le_add'
    intro η hη
    have hdiag : Tendsto (fun p : ℝ => (p, p)) (𝓝[>] (0 : ℝ)) F :=
      Tendsto.prodMk tendsto_id tendsto_id
    have hQd : Tendsto (fun p : ℝ => f (p, p)) (𝓝[>] (0 : ℝ)) (𝓝 Qs) := hlim.comp hdiag
    have hsmall : Tendsto (fun p : ℝ => 4 * p ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have : Tendsto (fun p : ℝ => 4 * p ^ 2) (𝓝 (0 : ℝ)) (𝓝 (4 * 0 ^ 2)) :=
        ((continuous_pow 2).const_mul 4).tendsto 0 |>.congr fun _ => rfl
      rw [show (4 : ℝ) * 0 ^ 2 = 0 by norm_num] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hEd : Tendsto (fun p : ℝ => (p ^ 2 + p ^ 2 - dist (σ₀ p) (σ₁ p) ^ 2) / (2 * p * p))
        (𝓝[>] (0 : ℝ)) (𝓝 Qs) := by
      have hclose : ∀ᶠ p in 𝓝[>] (0 : ℝ), |f (p, p) - (p ^ 2 + p ^ 2 - dist (σ₀ p) (σ₁ p) ^ 2) /
          (2 * p * p)| ≤ 4 * p ^ 2 := by
        filter_upwards [Ioo_mem_nhdsGT hε0] with p hp
        exact sphQ_diag_close h0 hσ₀ h1 hσ₁ hp.1 (hp.2.le.trans hε2) (hp.2.le.trans hεa₀)
          (hp.2.le.trans hεa₁)
      have hdiff : Tendsto (fun p : ℝ => f (p, p) - (p ^ 2 + p ^ 2 - dist (σ₀ p) (σ₁ p) ^ 2) /
          (2 * p * p)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        rw [tendsto_zero_iff_abs_tendsto_zero]
        exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hclose hsmall
      have := hQd.sub hdiff
      rw [sub_zero] at this
      exact this.congr fun p => by ring
    have harcE := (Real.continuous_arccos.tendsto _).comp hEd
    have hev : ∀ᶠ p in 𝓝[>] (0 : ℝ), Real.arccos Qs - η ≤ g (p, p) := by
      filter_upwards [harcE (Ioi_mem_nhds (sub_lt_self _ hη)), Ioo_mem_nhdsGT hε0] with p h1' hp
      simp only [mem_preimage, mem_Ioi, Function.comp] at h1'
      rw [hgE p ⟨hp.1, hp.2.le⟩ p ⟨hp.1, hp.2.le⟩]
      exact h1'.le
    have hfreq : ∃ᶠ st in F, Real.arccos Qs - η ≤ g st :=
      hdiag.frequently hev.frequently
    have := le_limsup_of_frequently_le hfreq bnd
    linarith
  have heq : alexAngle σ₀ σ₁ = Real.arccos Qs := by rw [hangle]; exact le_antisymm hupper hlower
  rw [heq, Real.cos_arccos hQs0 hQs1]
  exact hlim

end

end CapsetPaper.Geom

end
