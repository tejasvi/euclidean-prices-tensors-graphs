module

public import CapsetPaper.Metric.Proof.ConeCAT1
public import CapsetPaper.Metric.Proof.Midpoints
public import CapsetPaper.Metric.Proof.Directions
public import CapsetPaper.Metric.Proof.Cone
public import CapsetPaper.Metric.Proof.FirstVariation

/-!
# The completed space of directions of a CAT(0) space is CAT(1)

`directions_CAT1_proof : CAT0_directions_CAT1` [BH, II.3.19].

Plan: `Σ̄ = Sig` has diameter `≤ π` (angles are `≤ π`); let `K` be the Euclidean cone over `Sig`
(`cone_exists_proof`).  `K` is complete (`cone_complete`), and CAT(0) by an abstract criterion
(`cat0_of_approx`): the points `t·[c]` (`c` a geodesic from `y`) are dense, and for two of them
`a = t[c]`, `b = t'[c']` the points `m_n = ((n+1) d(y, μ_n)) · [y, μ_n]`, `μ_n` the midpoint of
`c(t/(n+1))` and `c'(t'/(n+1))`, are approximate midpoints satisfying an approximate CN inequality:
* `d_K(R·[y,μ], t[c]) ≤ k d(μ, c(t/k))` for `R = k d(y, μ)`, because `∠(c, [y,μ])` is at most the
  comparison angle (`cone_dist_le_scaled`);
* `k d(c(t/k), c'(t'/k)) → d_K(t[c], t'[c'])` as `k = n + 1 → ∞`, because angles are limits of
  comparison angles in CAT(0) spaces (`tendsto_scaled_dist`);
* CN in `Y` at the true midpoints `μ_n`, rescaled.
Approximate midpoints with approximate CN converge (CN forces Cauchy), so dense pairs have
midpoints satisfying CN; by density and completeness every pair does; such midpoints are unique,
and complete spaces with midpoints are geodesic (`isGeodesicSpace_of_midpoints`).  So `K` is
CAT(0), and by Berestovskii (`cat1_of_cone_CAT0`) `Sig` is CAT(1).
-/

@[expose] public section

namespace CapsetPaper.Geom

open Set Filter Topology

universe u v

theorem le_of_forall_pos_le_add' {a b : ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ε) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have := h ((a - b) / 2) (by linarith)
  linarith

/-! ### An abstract CAT(0) criterion -/

section Abstract

variable {K : Type*} [MetricSpace K]

/-- A midpoint of `a, b` at which the CN inequality holds for every point. -/
def IsCNMidpoint (m a b : K) : Prop :=
  IsMidpoint m a b ∧
    ∀ z : K, dist z m ^ 2 ≤ dist z a ^ 2 / 2 + dist z b ^ 2 / 2 - dist a b ^ 2 / 4

/-- A complete space in which every pair has a CN-midpoint is CAT(0). -/
theorem cat0_of_CNMidpoints [CompleteSpace K] (h : ∀ a b : K, ∃ m, IsCNMidpoint m a b) :
    IsCAT0 K := by
  refine ⟨isGeodesicSpace_of_midpoints fun a b => (h a b).imp fun m hm => hm.1, ?_⟩
  intro x a b m' hm'
  obtain ⟨m, -, hcn⟩ := h a b
  have hmm : m' = m := by
    have h1 := hcn m'
    rw [dist_comm m' a, hm'.1, hm'.2] at h1
    have h2 : dist m' m ^ 2 ≤ 0 := by linarith
    have h0 : dist m' m ^ 2 = 0 := le_antisymm h2 (sq_nonneg _)
    exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)
  rw [hmm]
  exact hcn x

/-- Stability of CN-midpoints. -/
theorem CNMidpoint_close {a b a' b' m m' : K} (hm : IsMidpoint m a b) (hm' : IsCNMidpoint m' a' b')
    {δ : ℝ} (ha : dist a a' ≤ δ) (hb : dist b b' ≤ δ) :
    dist m m' ^ 2 ≤ 2 * dist a b * δ + 4 * δ ^ 2 := by
  have hδ : 0 ≤ δ := le_trans dist_nonneg ha
  have h1 := hm'.2 m
  set D := dist a b with hD
  have e1 : dist m a' ≤ D / 2 + δ := by
    have := dist_triangle m a a'
    rw [dist_comm m a, hm.1] at this; linarith
  have e2 : dist m b' ≤ D / 2 + δ := by
    have := dist_triangle m b b'
    rw [hm.2] at this; linarith
  have e3 : D - 2 * δ ≤ dist a' b' := by
    have h := dist_triangle a a' b
    have h' := dist_triangle a' b' b
    rw [dist_comm b' b] at h'
    linarith
  have s1 : dist m a' ^ 2 ≤ (D / 2 + δ) ^ 2 := pow_le_pow_left₀ dist_nonneg e1 2
  have s2 : dist m b' ^ 2 ≤ (D / 2 + δ) ^ 2 := pow_le_pow_left₀ dist_nonneg e2 2
  rcases le_or_gt D (2 * δ) with hc | hc
  · have : (D / 2 + δ) ^ 2 ≤ (2 * δ) ^ 2 :=
      pow_le_pow_left₀ (by linarith [dist_nonneg (x := a) (y := b)]) (by linarith) 2
    nlinarith [sq_nonneg (dist a' b'), dist_nonneg (x := a) (y := b)]
  · have : (D - 2 * δ) ^ 2 ≤ dist a' b' ^ 2 := pow_le_pow_left₀ (by linarith) e3 2
    nlinarith [dist_nonneg (x := a) (y := b)]

/-- If a dense set has CN-midpoints, so does a complete space. -/
theorem CNMidpoints_of_dense [CompleteSpace K] {S : Set K} (hS : Dense S)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∃ m, IsCNMidpoint m a b) : ∀ a b : K, ∃ m, IsCNMidpoint m a b := by
  intro a b
  have hseq : ∀ x : K, ∃ s : ℕ → K, (∀ k, s k ∈ S) ∧ ∀ k : ℕ, dist (s k) x < 1 / ((k : ℝ) + 1) := by
    intro x
    have : ∀ k : ℕ, ∃ p ∈ S, dist p x < 1 / ((k : ℝ) + 1) := fun k => by
      obtain ⟨p, hp, hpS⟩ := Metric.dense_iff.1 hS x (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨p, hpS, Metric.mem_ball.1 hp⟩
    choose s hsS hs using this
    exact ⟨s, hsS, hs⟩
  obtain ⟨as, hasS, has⟩ := hseq a
  obtain ⟨bs, hbsS, hbs⟩ := hseq b
  have hex : ∀ k, ∃ m, IsCNMidpoint m (as k) (bs k) := fun k => h _ (hasS k) _ (hbsS k)
  choose ms hms using hex
  set D := dist a b with hD
  set r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hr
  have hr0 : ∀ k, 0 < r k := fun k => by positivity
  have hrmono : ∀ k N : ℕ, N ≤ k → r k ≤ r N := fun k N hk => by
    show 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1)
    apply one_div_le_one_div_of_le (by positivity)
    have : (N : ℝ) ≤ k := Nat.cast_le.2 hk
    linarith
  have hr1 : ∀ k, r k ≤ 1 := fun k => by
    show 1 / ((k : ℝ) + 1) ≤ 1
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hrlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hDk : ∀ k, dist (as k) (bs k) ≤ D + 2 := fun k => by
    have h1 := dist_triangle (as k) a (bs k)
    have h2 := dist_triangle a b (bs k)
    have := has k; have := hbs k; have := hr1 k
    rw [dist_comm b (bs k)] at h2
    show dist (as k) (bs k) ≤ dist a b + 2
    linarith
  have hclose : ∀ n m N : ℕ, N ≤ n → N ≤ m → dist (ms n) (ms m) ≤
      Real.sqrt (2 * (D + 2) * (2 * r N) + 4 * (2 * r N) ^ 2) := by
    intro n m N hn hm
    have ha' : dist (as n) (as m) ≤ 2 * r N := by
      have := dist_triangle (as n) a (as m)
      rw [dist_comm a (as m)] at this
      have := has n; have := has m
      have := hrmono n N hn; have := hrmono m N hm
      show dist (as n) (as m) ≤ 2 * r N
      simp only [hr] at *
      linarith
    have hb' : dist (bs n) (bs m) ≤ 2 * r N := by
      have := dist_triangle (bs n) b (bs m)
      rw [dist_comm b (bs m)] at this
      have := hbs n; have := hbs m
      have := hrmono n N hn; have := hrmono m N hm
      simp only [hr] at *
      linarith
    have key := CNMidpoint_close (hms n).1 (hms m) ha' hb'
    apply Real.le_sqrt_of_sq_le
    have := hDk n
    have := hr0 N
    nlinarith
  have hcauchy : CauchySeq ms := by
    refine cauchySeq_of_le_tendsto_0 _ hclose ?_
    have : Tendsto (fun N => 2 * (D + 2) * (2 * r N) + 4 * (2 * r N) ^ 2) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := 2 * (D + 2))).mul (hrlim.const_mul 2)).add
        (((hrlim.const_mul 2).pow 2).const_mul 4)
      simpa using this
    have h2 := (Real.continuous_sqrt.tendsto 0).comp this
    rw [Real.sqrt_zero] at h2
    exact h2
  obtain ⟨m, hm⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hasl : Tendsto as atTop (𝓝 a) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun k => dist_nonneg) (fun k => (has k).le) hrlim
  have hbsl : Tendsto bs atTop (𝓝 b) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun k => dist_nonneg) (fun k => (hbs k).le) hrlim
  have hDl : Tendsto (fun k => dist (as k) (bs k)) atTop (𝓝 D) := hasl.dist hbsl
  refine ⟨m, ⟨?_, ?_⟩, ?_⟩
  · have h1 : Tendsto (fun k => dist (as k) (ms k)) atTop (𝓝 (dist a m)) := hasl.dist hm
    have h2 : Tendsto (fun k => dist (as k) (ms k)) atTop (𝓝 (D / 2)) := by
      have : (fun k => dist (as k) (ms k)) = fun k => dist (as k) (bs k) / 2 :=
        funext fun k => (hms k).1.1
      rw [this]; exact hDl.div_const 2
    exact tendsto_nhds_unique h1 h2
  · have h1 : Tendsto (fun k => dist (ms k) (bs k)) atTop (𝓝 (dist m b)) := hm.dist hbsl
    have h2 : Tendsto (fun k => dist (ms k) (bs k)) atTop (𝓝 (D / 2)) := by
      have : (fun k => dist (ms k) (bs k)) = fun k => dist (as k) (bs k) / 2 :=
        funext fun k => (hms k).1.2
      rw [this]; exact hDl.div_const 2
    exact tendsto_nhds_unique h1 h2
  · intro z
    have hl : Tendsto (fun k => dist z (ms k) ^ 2) atTop (𝓝 (dist z m ^ 2)) :=
      (tendsto_const_nhds.dist hm).pow 2
    have hr' : Tendsto (fun k => dist z (as k) ^ 2 / 2 + dist z (bs k) ^ 2 / 2 -
        dist (as k) (bs k) ^ 2 / 4) atTop
        (𝓝 (dist z a ^ 2 / 2 + dist z b ^ 2 / 2 - dist a b ^ 2 / 4)) :=
      ((((tendsto_const_nhds.dist hasl).pow 2).div_const 2).add
        (((tendsto_const_nhds.dist hbsl).pow 2).div_const 2)).sub ((hDl.pow 2).div_const 4)
    exact le_of_tendsto_of_tendsto' hl hr' fun k => (hms k).2 z

/-- Approximate midpoints in a dense set, with approximate CN against the dense set, converge to
a CN-midpoint. -/
theorem CNMidpoint_of_approx [CompleteSpace K] {S : Set K} (hS : Dense S) {a b : K}
    (m : ℕ → K) (hmS : ∀ n, m n ∈ S)
    (h1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      dist (m n) a ≤ dist a b / 2 + ε ∧ dist (m n) b ≤ dist a b / 2 + ε)
    (h2 : ∀ z ∈ S, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      dist z (m n) ^ 2 ≤ dist z a ^ 2 / 2 + dist z b ^ 2 / 2 - dist a b ^ 2 / 4 + ε) :
    ∃ mm, IsCNMidpoint mm a b := by
  set D := dist a b with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have hcauchy : CauchySeq m := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set η := min 1 (ε ^ 2 / (16 * (D + 2))) with hη
    have hη0 : 0 < η := lt_min one_pos (by positivity)
    have hη1 : η ≤ 1 := min_le_left _ _
    have hη2 : η ≤ ε ^ 2 / (16 * (D + 2)) := min_le_right _ _
    have hηD : η * (D + 2) ≤ ε ^ 2 / 16 := by
      rw [le_div_iff₀ (by positivity)] at hη2; linarith
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (h1 η hη0)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (h2 (m N₁) (hmS N₁) η hη0)
    have hbd : ∀ n ≥ N₂, dist (m N₁) (m n) < ε / 2 := by
      intro n hn
      have hq := hN₂ n hn
      obtain ⟨ha1, hb1⟩ := hN₁ N₁ le_rfl
      have sa : dist (m N₁) a ^ 2 ≤ (D / 2 + η) ^ 2 := pow_le_pow_left₀ dist_nonneg ha1 2
      have sb : dist (m N₁) b ^ 2 ≤ (D / 2 + η) ^ 2 := pow_le_pow_left₀ dist_nonneg hb1 2
      have hsq : dist (m N₁) (m n) ^ 2 < (ε / 2) ^ 2 := by nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    refine ⟨N₂, fun n hn n' hn' => ?_⟩
    have := dist_triangle (m n) (m N₁) (m n')
    rw [dist_comm (m n) (m N₁)] at this
    linarith [hbd n hn, hbd n' hn']
  obtain ⟨mm, hmm⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim_le : ∀ (f : ℕ → ℝ) (L B : ℝ), Tendsto f atTop (𝓝 L) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, f n ≤ B + ε) → L ≤ B := fun f L B hf hb =>
    le_of_forall_pos_le_add' fun ε hε => le_of_tendsto hf (hb ε hε)
  have hda : dist mm a ≤ D / 2 :=
    hlim_le _ _ _ (hmm.dist tendsto_const_nhds) fun ε hε => (h1 ε hε).mono fun n hn => hn.1
  have hdb : dist mm b ≤ D / 2 :=
    hlim_le _ _ _ (hmm.dist tendsto_const_nhds) fun ε hε => (h1 ε hε).mono fun n hn => hn.2
  have htri := dist_triangle a mm b
  rw [dist_comm a mm] at htri
  have hmid : IsMidpoint mm a b := ⟨by rw [dist_comm]; linarith, by linarith⟩
  refine ⟨mm, hmid, ?_⟩
  have hcnS : ∀ z ∈ S, dist z mm ^ 2 ≤ dist z a ^ 2 / 2 + dist z b ^ 2 / 2 - D ^ 2 / 4 :=
    fun z hz => hlim_le _ _ _ ((tendsto_const_nhds.dist hmm).pow 2) (h2 z hz)
  have hclosed : IsClosed {z : K | dist z mm ^ 2 ≤ dist z a ^ 2 / 2 + dist z b ^ 2 / 2 - D ^ 2 / 4} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hsub : closure S ⊆ {z : K | dist z mm ^ 2 ≤ dist z a ^ 2 / 2 + dist z b ^ 2 / 2 - D ^ 2 / 4} :=
    hclosed.closure_subset_iff.2 hcnS
  intro z
  exact hsub (hS.closure_eq ▸ mem_univ z)

/-- **Abstract CAT(0) criterion.** -/
theorem cat0_of_approx [CompleteSpace K] {S : Set K} (hS : Dense S)
    (happ : ∀ a ∈ S, ∀ b ∈ S, ∃ m : ℕ → K, (∀ n, m n ∈ S) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        dist (m n) a ≤ dist a b / 2 + ε ∧ dist (m n) b ≤ dist a b / 2 + ε) ∧
      (∀ z ∈ S, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        dist z (m n) ^ 2 ≤ dist z a ^ 2 / 2 + dist z b ^ 2 / 2 - dist a b ^ 2 / 4 + ε)) :
    IsCAT0 K :=
  cat0_of_CNMidpoints (CNMidpoints_of_dense hS fun a ha b hb => by
    obtain ⟨m, hmS, h1, h2⟩ := happ a ha b hb
    exact CNMidpoint_of_approx hS m hmS h1 h2)

end Abstract

/-! ### Cone facts -/

theorem one_sub_cos_ge {d : ℝ} (hd0 : 0 ≤ d) (hdπ : d ≤ Real.pi) :
    2 * (d ^ 2 / Real.pi ^ 2) ≤ 1 - Real.cos d := by
  have hs2 := Real.mul_le_sin (x := d / 2) (by linarith) (by linarith)
  have hcos2 : Real.cos d = 1 - 2 * Real.sin (d / 2) ^ 2 := by
    have h1 := Real.cos_sq (d / 2)
    rw [show 2 * (d / 2) = d by ring] at h1
    have h2 := Real.sin_sq_add_cos_sq (d / 2)
    linarith
  rw [hcos2]
  have hpos : 0 ≤ 2 / Real.pi * (d / 2) := by have := Real.pi_pos; positivity
  have h3 : (2 / Real.pi * (d / 2)) ^ 2 ≤ Real.sin (d / 2) ^ 2 := pow_le_pow_left₀ hpos hs2 2
  have e : (2 / Real.pi * (d / 2)) ^ 2 = d ^ 2 / Real.pi ^ 2 := by
    have := Real.pi_pos; field_simp
  rw [e] at h3
  linarith

theorem one_sub_cos_le (d : ℝ) : 1 - Real.cos d ≤ d ^ 2 / 2 := by
  have := Real.one_sub_sq_div_two_le_cos (x := d); linarith

section ConeFacts

variable {Sig : Type*} [MetricSpace Sig] {K : Type*} [MetricSpace K] {ι : ℝ → Sig → K}

theorem cone_dist_same_radius (hι : IsConeEmbedding ι) {t : ℝ} (ht : 0 ≤ t) (w w' : Sig) :
    dist (ι t w) (ι t w') ≤ t * dist w w' := by
  rw [hι t t w w' ht ht]
  unfold coneDist
  have h := one_sub_cos_le (dist w w')
  calc Real.sqrt (t ^ 2 + t ^ 2 - 2 * t * t * Real.cos (dist w w'))
      ≤ Real.sqrt ((t * dist w w') ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg t)])
    _ = t * dist w w' := Real.sqrt_sq (by positivity)

/-- The cone over a complete space of diameter `≤ π` is complete. -/
theorem cone_complete [CompleteSpace Sig] (hZ : DiamLePi Sig) (hι : IsEuclideanCone ι) :
    CompleteSpace K := by
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro u hu
  have hpol : ∀ n, ∃ t : ℝ, 0 ≤ t ∧ ∃ w : Sig, ι t w = u n := fun n => by
    have : u n ∈ coneImage ι := by rw [hι.2]; trivial
    exact this
  choose t ht0 ξ hξ using hpol
  set o := ι 0 (ξ 0) with ho
  have hapex : ∀ (s : ℝ) (w : Sig), 0 ≤ s → dist o (ι s w) = s := fun s w hs => by
    rw [ho, hι.1 0 s (ξ 0) w le_rfl hs, coneDist_zero_left _ s w hs]
  have htd : ∀ n, t n = dist o (u n) := fun n => by rw [← hξ n, hapex _ _ (ht0 n)]
  have htc : CauchySeq t := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq, htd, htd]
    calc |dist o (u m) - dist o (u n)| ≤ dist (u m) (u n) := by
          rw [dist_comm o (u m), dist_comm o (u n)]; exact abs_dist_sub_le _ _ _
      _ < ε := hN m hm n hn
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete htc
  have hT0 : 0 ≤ T := ge_of_tendsto' hT ht0
  rcases eq_or_lt_of_le hT0 with hT0' | hTpos
  · refine ⟨o, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    have : (fun n => dist (u n) o) = t := funext fun n => by rw [dist_comm, ← htd]
    rw [this, hT0']; exact hT
  · obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hT.eventually (lt_mem_nhds (by linarith : T / 2 < T)))
    have hdir : ∀ m ≥ N₀, ∀ n ≥ N₀, dist (ξ m) (ξ n) ≤ Real.pi / T * dist (u m) (u n) := by
      intro m hm n hn
      set d := dist (ξ m) (ξ n) with hd
      have hj := one_sub_cos_ge (dist_nonneg (x := ξ m) (y := ξ n)) (hZ _ _)
      have hsq : dist (u m) (u n) ^ 2 = t m ^ 2 + t n ^ 2 - 2 * t m * t n * Real.cos d := by
        rw [← hξ m, ← hξ n, hι.1 _ _ _ _ (ht0 m) (ht0 n), coneDist_sq (ht0 m) (ht0 n)]
      have htm := hN₀ m hm
      have htn := hN₀ n hn
      have hc1 : 0 ≤ 1 - Real.cos d := by linarith [Real.cos_le_one d]
      have hprod : T ^ 2 / 4 ≤ t m * t n := by nlinarith
      have h1 : T ^ 2 * (d ^ 2 / Real.pi ^ 2) ≤ dist (u m) (u n) ^ 2 := by
        rw [hsq]
        nlinarith [sq_nonneg (t m - t n), mul_le_mul hprod hj (by positivity) (by nlinarith)]
      have h2 : (d * T) ^ 2 ≤ (Real.pi * dist (u m) (u n)) ^ 2 := by
        have e3 : Real.pi ^ 2 * (T ^ 2 * (d ^ 2 / Real.pi ^ 2)) = (d * T) ^ 2 := by
          have := Real.pi_pos; field_simp
        rw [mul_pow Real.pi]
        nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg Real.pi)]
      have h3 := le_of_sq_le_sq' (by have := Real.pi_pos; positivity) h2
      rw [div_mul_eq_mul_div, le_div_iff₀ hTpos]
      exact h3
    have hξc : CauchySeq ξ := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      have hπ := Real.pi_pos
      obtain ⟨N, hN⟩ := hu (ε * T / Real.pi) (by positivity)
      refine ⟨max N N₀, fun m hm n hn => ?_⟩
      have h1 := hdir m (le_of_max_le_right hm) n (le_of_max_le_right hn)
      have h2 := hN m (le_of_max_le_left hm) n (le_of_max_le_left hn)
      calc dist (ξ m) (ξ n) ≤ Real.pi / T * dist (u m) (u n) := h1
        _ < Real.pi / T * (ε * T / Real.pi) := by gcongr
        _ = ε := by field_simp
    obtain ⟨Ξ, hΞ⟩ := cauchySeq_tendsto_of_complete hξc
    refine ⟨ι T Ξ, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    have hform : ∀ n, dist (u n) (ι T Ξ) =
        Real.sqrt (t n ^ 2 + T ^ 2 - 2 * t n * T * Real.cos (dist (ξ n) Ξ)) := fun n => by
      rw [← hξ n, hι.1 _ _ _ _ (ht0 n) hT0]; rfl
    simp_rw [hform]
    have hd : Tendsto (fun n => dist (ξ n) Ξ) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hΞ
    have hcos : Tendsto (fun n => Real.cos (dist (ξ n) Ξ)) atTop (𝓝 (Real.cos 0)) :=
      (Real.continuous_cos.tendsto 0).comp hd
    have hcont : Tendsto (fun n => t n ^ 2 + T ^ 2 - 2 * t n * T * Real.cos (dist (ξ n) Ξ)) atTop
        (𝓝 (T ^ 2 + T ^ 2 - 2 * T * T * Real.cos 0)) :=
      ((hT.pow 2).add tendsto_const_nhds).sub (((hT.const_mul 2).mul_const T).mul hcos)
    have h0 : T ^ 2 + T ^ 2 - 2 * T * T * Real.cos 0 = 0 := by rw [Real.cos_zero]; ring
    rw [h0] at hcont
    have := (Real.continuous_sqrt.tendsto 0).comp hcont
    rw [Real.sqrt_zero] at this
    exact this

end ConeFacts

/-! ### Scaling limits and the comparison bound -/

section Scaling

variable {Y : Type u} [MetricSpace Y]

theorem tendsto_scale_inv (t : ℝ) : Tendsto (fun n : ℕ => t / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t
  rw [mul_zero] at h
  exact h.congr fun n => by ring

theorem cat0_alexAngle_mem (hY : IsCAT0 Y) {y : Y} {c c' : ℝ → Y} (hc : IsGeodesicFrom c y)
    (hc' : IsGeodesicFrom c' y) : 0 ≤ alexAngle c c' ∧ alexAngle c c' ≤ Real.pi := by
  have h := cat0_angle_strict Y hY y c c' hc hc'
  exact ⟨ge_of_tendsto' h fun _ => compAngle_nonneg _ _ _,
    le_of_tendsto' h fun _ => compAngle_le_pi _ _ _⟩

/-- **Rescaled distances converge to cone distances** (angles are strict in CAT(0) spaces). -/
theorem tendsto_scaled_dist (hY : IsCAT0 Y) {y : Y} {c c' : ℝ → Y} (hc : IsGeodesicFrom c y)
    (hc' : IsGeodesicFrom c' y) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * dist (c (t / ((n : ℝ) + 1))) (c' (t' / ((n : ℝ) + 1))))
      atTop (𝓝 (Real.sqrt (t ^ 2 + t' ^ 2 - 2 * t * t' * Real.cos (alexAngle c c')))) := by
  have hang := cat0_angle_strict Y hY y c c' hc hc'
  obtain ⟨hc0, a, ha, hca⟩ := hc
  obtain ⟨hc0', a', ha', hca'⟩ := hc'
  have hr : ∀ᶠ n : ℕ in atTop, t / ((n : ℝ) + 1) ≤ a := (tendsto_scale_inv t) (Iic_mem_nhds ha)
  have hr' : ∀ᶠ n : ℕ in atTop, t' / ((n : ℝ) + 1) ≤ a' :=
    (tendsto_scale_inv t') (Iic_mem_nhds ha')
  rcases eq_or_lt_of_le ht with h0 | htpos
  · rw [← h0]
    rw [show (0 : ℝ) ^ 2 + t' ^ 2 - 2 * 0 * t' * Real.cos (alexAngle c c') = t' ^ 2 by ring,
      Real.sqrt_sq ht']
    apply tendsto_const_nhds.congr'
    filter_upwards [hr'] with n hn
    have hk : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [zero_div, hc0, (geodesicPath_of_from hc0' hca' ⟨div_nonneg ht' hk.le, hn⟩).1]
    field_simp
  rcases eq_or_lt_of_le ht' with h0' | htpos'
  · rw [← h0']
    rw [show t ^ 2 + (0 : ℝ) ^ 2 - 2 * t * 0 * Real.cos (alexAngle c c') = t ^ 2 by ring,
      Real.sqrt_sq ht]
    apply tendsto_const_nhds.congr'
    filter_upwards [hr] with n hn
    have hk : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [zero_div, hc0', dist_comm, (geodesicPath_of_from hc0 hca ⟨div_nonneg ht hk.le, hn⟩).1]
    field_simp
  have hpair : Tendsto (fun n : ℕ => (t / ((n : ℝ) + 1), t' / ((n : ℝ) + 1))) atTop
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) := by
    refine Tendsto.prodMk (tendsto_nhdsWithin_iff.2 ⟨tendsto_scale_inv t, ?_⟩)
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_scale_inv t', ?_⟩)
    · exact Eventually.of_forall fun n => div_pos htpos (by positivity)
    · exact Eventually.of_forall fun n => div_pos htpos' (by positivity)
  have hθ := hang.comp hpair
  have hlim : Tendsto (fun n : ℕ => Real.sqrt (t ^ 2 + t' ^ 2 - 2 * t * t' *
      Real.cos (compAngle y (c (t / ((n : ℝ) + 1))) (c' (t' / ((n : ℝ) + 1)))))) atTop
      (𝓝 (Real.sqrt (t ^ 2 + t' ^ 2 - 2 * t * t' * Real.cos (alexAngle c c')))) := by
    have hcos := (Real.continuous_cos.tendsto _).comp hθ
    exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul hcos)).sqrt
  refine hlim.congr' ?_
  filter_upwards [hr, hr'] with n hn hn'
  have hk : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set s := t / ((n : ℝ) + 1) with hs
  set s' := t' / ((n : ℝ) + 1) with hs'
  have hs0 : 0 < s := div_pos htpos hk
  have hs0' : 0 < s' := div_pos htpos' hk
  have hd1 := (geodesicPath_of_from hc0 hca ⟨hs0.le, hn⟩).1
  have hd2 := (geodesicPath_of_from hc0' hca' ⟨hs0'.le, hn'⟩).1
  have hcos := cos_compAngle (p := y) (x := c s) (y := c' s') (by rw [hd1]; exact hs0)
    (by rw [hd2]; exact hs0')
  rw [hd1, hd2] at hcos
  have ht_eq : t = ((n : ℝ) + 1) * s := by rw [hs]; field_simp
  have ht_eq' : t' = ((n : ℝ) + 1) * s' := by rw [hs']; field_simp
  show Real.sqrt (t ^ 2 + t' ^ 2 - 2 * t * t' * Real.cos (compAngle y (c s) (c' s'))) =
    ((n : ℝ) + 1) * dist (c s) (c' s')
  rw [hcos]
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * dist (c s) (c' s'))]
  congr 1
  rw [ht_eq, ht_eq']
  field_simp
  ring

/-- **Comparison bound**: `d_K(k d(y,μ)·[y,μ], t[c]) ≤ k d(μ, c(t/k))`. -/
theorem cone_dist_le_scaled (hY : IsCAT0 Y) {y : Y} {Sig : Type*} [MetricSpace Sig]
    {dir : (ℝ → Y) → Sig}
    (hangle : ∀ c c' : ℝ → Y, IsGeodesicFrom c y → IsGeodesicFrom c' y →
      dist (dir c) (dir c') = alexAngle c c')
    {K : Type*} [MetricSpace K] {ι : ℝ → Sig → K} (hι : IsConeEmbedding ι)
    {c : ℝ → Y} {a : ℝ} (hc0 : c 0 = y)
    (hca : ∀ s ∈ Icc (0 : ℝ) a, ∀ s' ∈ Icc (0 : ℝ) a, dist (c s) (c s') = |s - s'|) (ha : 0 < a)
    (μ : Y) {k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) (hta : t / k ≤ a) :
    dist (ι (k * dist y μ) (dir (geodPath y μ))) (ι t (dir c)) ≤ k * dist μ (c (t / k)) := by
  have htk0 : 0 ≤ t / k := div_nonneg ht hk.le
  have hdc : dist y (c (t / k)) = t / k := (geodesicPath_of_from hc0 hca ⟨htk0, hta⟩).1
  have hR0 : 0 ≤ k * dist y μ := by positivity
  rw [hι _ _ _ _ hR0 ht]
  by_cases hμ : μ = y
  · rw [hμ, dist_self, mul_zero, coneDist_zero_left _ _ _ ht, hdc]
    field_simp
    exact le_rfl
  by_cases ht0 : t = 0
  · rw [ht0, zero_div, hc0, coneDist_comm, coneDist_zero_left _ _ _ hR0, dist_comm μ y]
  have hμpos : 0 < dist y μ := dist_pos.2 (Ne.symm hμ)
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have htk : 0 < t / k := div_pos htpos hk
  have hg : IsGeodesicPath (geodPath y μ) y μ := geodPath_spec (hY.1 y μ)
  have hgf : IsGeodesicFrom (geodPath y μ) y := ⟨hg.1, dist y μ, hμpos, hg.2.2⟩
  have hcf : IsGeodesicFrom c y := ⟨hc0, a, ha, hca⟩
  have hle : alexAngle (geodPath y μ) c ≤ compAngle y μ (c (t / k)) := by
    have := cat0_alexAngle_le_compAngle hY hg.1 hg.2.2 hc0 hca hμpos le_rfl htk hta
    rwa [hg.2.1] at this
  have hcos : Real.cos (compAngle y μ (c (t / k))) ≤ Real.cos (alexAngle (geodPath y μ) c) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (cat0_alexAngle_mem hY hgf hcf).1
      (compAngle_le_pi _ _ _) hle
  have hcosdef := cos_compAngle (p := y) (x := μ) (y := c (t / k)) hμpos (by rw [hdc]; exact htk)
  rw [hdc] at hcosdef
  unfold coneDist
  rw [hangle _ _ hgf hcf]
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ k * dist μ (c (t / k)))]
  apply Real.sqrt_le_sqrt
  have hne1 : dist y μ ≠ 0 := hμpos.ne'
  have hne2 : t ≠ 0 := ht0
  have hne3 : k ≠ 0 := hk.ne'
  have key : (k * dist y μ) ^ 2 + t ^ 2 - 2 * (k * dist y μ) * t *
      Real.cos (compAngle y μ (c (t / k))) = (k * dist μ (c (t / k))) ^ 2 := by
    rw [hcosdef]; field_simp; ring
  have hprod : 0 ≤ 2 * (k * dist y μ) * t := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hcos hprod]

theorem cone_dist_le_scaled_ev (hY : IsCAT0 Y) {y : Y} {Sig : Type*} [MetricSpace Sig]
    {dir : (ℝ → Y) → Sig}
    (hangle : ∀ c c' : ℝ → Y, IsGeodesicFrom c y → IsGeodesicFrom c' y →
      dist (dir c) (dir c') = alexAngle c c')
    {K : Type*} [MetricSpace K] {ι : ℝ → Sig → K} (hι : IsConeEmbedding ι)
    {c : ℝ → Y} (hc : IsGeodesicFrom c y) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in atTop, ∀ μ : Y,
      dist (ι (((n : ℝ) + 1) * dist y μ) (dir (geodPath y μ))) (ι t (dir c)) ≤
        ((n : ℝ) + 1) * dist μ (c (t / ((n : ℝ) + 1))) := by
  obtain ⟨hc0, a, ha, hca⟩ := hc
  filter_upwards [(tendsto_scale_inv t) (Iic_mem_nhds ha)] with n hn μ
  exact cone_dist_le_scaled hY hangle hι hc0 hca ha μ (by positivity) ht hn

end Scaling

/-! ### The main theorem -/

/-- Points `t·[c]` of the cone over `Σ̄` (with `c` a geodesic from `y`) are dense. -/
theorem dense_dirPoints {Y : Type u} [MetricSpace Y] {y : Y} {Sig : Type*} [MetricSpace Sig]
    {dir : (ℝ → Y) → Sig}
    (hdense : ∀ z : Sig, ∀ ε : ℝ, 0 < ε → ∃ c : ℝ → Y, IsGeodesicFrom c y ∧ dist (dir c) z < ε)
    {K : Type*} [MetricSpace K] {ι : ℝ → Sig → K} (hι : IsEuclideanCone ι) :
    Dense {p : K | ∃ t : ℝ, 0 ≤ t ∧ ∃ c : ℝ → Y, IsGeodesicFrom c y ∧ ι t (dir c) = p} := by
  rw [Metric.dense_iff]
  intro p r hr
  have : p ∈ coneImage ι := by rw [hι.2]; trivial
  obtain ⟨t, ht, ξ, rfl⟩ := this
  obtain ⟨c, hc, hcξ⟩ := hdense ξ (r / (t + 1)) (by positivity)
  refine ⟨ι t (dir c), ?_, ⟨t, ht, c, hc, rfl⟩⟩
  rw [Metric.mem_ball]
  calc dist (ι t (dir c)) (ι t ξ) ≤ t * dist (dir c) ξ := cone_dist_same_radius hι.1 ht _ _
    _ ≤ t * (r / (t + 1)) := mul_le_mul_of_nonneg_left hcξ.le ht
    _ < r := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

/-- **The completed space of directions of a CAT(0) space is CAT(1), with diameter `≤ π`**
[BH, II.3.19]. -/
theorem directions_CAT1_proof : CAT0_directions_CAT1.{u, v} := by
  intro Y _ hY y Sig _ dir hdir
  obtain ⟨hcomp, hangle, hdense⟩ := hdir
  have hdiam : DiamLePi Sig := by
    intro z z'
    apply le_of_forall_pos_le_add'
    intro ε hε
    obtain ⟨c, hc, hcz⟩ := hdense z (ε / 2) (by positivity)
    obtain ⟨c', hc', hcz'⟩ := hdense z' (ε / 2) (by positivity)
    have h1 := dist_triangle z (dir c) z'
    have h2 := dist_triangle (dir c) (dir c') z'
    rw [hangle c c' hc hc'] at h2
    have := (cat0_alexAngle_mem hY hc hc').2
    rw [dist_comm] at hcz
    linarith
  refine ⟨?_, hdiam⟩
  obtain ⟨K, _, ι, hι⟩ := cone_exists_proof Sig hdiam
  have : CompleteSpace K := cone_complete hdiam hι
  have hS := dense_dirPoints hdense hι
  have hmid : ∀ p q : Y, ∃ m, IsMidpoint m p q := fun p q => by
    obtain ⟨γ, hγ⟩ := hY.1 p q
    have hmem : dist p q / 2 ∈ Icc (0 : ℝ) (dist p q) :=
      ⟨by positivity, by linarith [dist_nonneg (x := p) (y := q)]⟩
    refine ⟨γ (dist p q / 2), hγ.dist_start hmem, ?_⟩
    rw [hγ.dist_end hmem]; ring
  choose mid hmidp using hmid
  have hlim : ∀ (c c' : ℝ → Y) (t t' : ℝ), IsGeodesicFrom c y → IsGeodesicFrom c' y → 0 ≤ t →
      0 ≤ t' → Tendsto (fun n : ℕ => ((n : ℝ) + 1) *
        dist (c (t / ((n : ℝ) + 1))) (c' (t' / ((n : ℝ) + 1)))) atTop
        (𝓝 (dist (ι t (dir c)) (ι t' (dir c')))) := fun c c' t t' hc hc' ht ht' => by
    rw [hι.1 _ _ _ _ ht ht', coneDist, hangle c c' hc hc']
    exact tendsto_scaled_dist hY hc hc' ht ht'
  have hK : IsCAT0 K := by
    apply cat0_of_approx hS
    rintro _ ⟨t, ht, c, hc, rfl⟩ _ ⟨t', ht', c', hc', rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → Y, ∀ n : ℕ,
        IsMidpoint (μ n) (c (t / ((n : ℝ) + 1))) (c' (t' / ((n : ℝ) + 1))) :=
      ⟨fun n => mid _ _, fun n => hmidp _ _⟩
    refine ⟨fun n => ι (((n : ℝ) + 1) * dist y (μ n)) (dir (geodPath y (μ n))), ?_, ?_, ?_⟩
    · intro n
      have hR0 : (0 : ℝ) ≤ ((n : ℝ) + 1) * dist y (μ n) := by positivity
      by_cases hμy : μ n = y
      · refine ⟨0, le_rfl, c, hc, ?_⟩
        apply dist_eq_zero.1
        rw [hι.1 _ _ _ _ le_rfl hR0, coneDist_zero_left _ _ _ hR0, hμy, dist_self, mul_zero]
      · refine ⟨_, hR0, geodPath y (μ n), ?_, rfl⟩
        have hg := geodPath_spec (hY.1 y (μ n))
        exact ⟨hg.1, dist y (μ n), dist_pos.2 (Ne.symm hμy), hg.2.2⟩
    · intro ε hε
      have hab := hlim c c' t t' hc hc' ht ht'
      filter_upwards [hab (Iic_mem_nhds (lt_add_of_pos_right
          (dist (ι t (dir c)) (ι t' (dir c'))) (by linarith : (0 : ℝ) < 2 * ε))),
        cone_dist_le_scaled_ev hY hangle hι.1 hc ht,
        cone_dist_le_scaled_ev hY hangle hι.1 hc' ht'] with n hn h1 h2
      simp only [mem_preimage, mem_Iic] at hn
      have hm1 := (hμ n).1
      have hm2 := (hμ n).2
      have hk : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      constructor
      · have h := h1 (μ n)
        rw [dist_comm (μ n), hm1] at h
        have e : ((n : ℝ) + 1) * (dist (c (t / ((n : ℝ) + 1))) (c' (t' / ((n : ℝ) + 1))) / 2) =
            ((n : ℝ) + 1) * dist (c (t / ((n : ℝ) + 1))) (c' (t' / ((n : ℝ) + 1))) / 2 := by ring
        rw [e] at h
        linarith
      · have h := h2 (μ n)
        rw [hm2] at h
        have e : ((n : ℝ) + 1) * (dist (c (t / ((n : ℝ) + 1))) (c' (t' / ((n : ℝ) + 1))) / 2) =
            ((n : ℝ) + 1) * dist (c (t / ((n : ℝ) + 1))) (c' (t' / ((n : ℝ) + 1))) / 2 := by ring
        rw [e] at h
        linarith
    · rintro _ ⟨s, hs, e, he, rfl⟩ ε hε
      have hza := hlim e c s t he hc hs ht
      have hzb := hlim e c' s t' he hc' hs ht'
      have hab := hlim c c' t t' hc hc' ht ht'
      have hQ := (((hza.pow 2).div_const 2).add ((hzb.pow 2).div_const 2)).sub
        ((hab.pow 2).div_const 4)
      filter_upwards [hQ (Iic_mem_nhds (lt_add_of_pos_right _ hε)),
        cone_dist_le_scaled_ev hY hangle hι.1 he hs] with n hn hbound
      simp only [mem_preimage, mem_Iic] at hn
      have h1 := hbound (μ n)
      have hcn := hY.2 (e (s / ((n : ℝ) + 1))) (c (t / ((n : ℝ) + 1))) (c' (t' / ((n : ℝ) + 1)))
        (μ n) (hμ n)
      rw [dist_comm (ι s (dir e))]
      have h2 := pow_le_pow_left₀ dist_nonneg h1 2
      rw [dist_comm (μ n)] at h2
      set k : ℝ := (n : ℝ) + 1 with hkdef
      have h3 : (k * dist (e (s / k)) (μ n)) ^ 2 ≤
          (k * dist (e (s / k)) (c (t / k))) ^ 2 / 2 + (k * dist (e (s / k)) (c' (t' / k))) ^ 2 / 2 -
            (k * dist (c (t / k)) (c' (t' / k))) ^ 2 / 4 := by
        have := mul_le_mul_of_nonneg_left hcn (sq_nonneg k)
        nlinarith
      linarith
  exact cat1_of_cone_CAT0 hK hι hdiam

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.directions_CAT1_proof
