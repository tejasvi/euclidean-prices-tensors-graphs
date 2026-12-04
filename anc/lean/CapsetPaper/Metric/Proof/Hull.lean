module

public import CapsetPaper.Metric.Proof.Projection
public import CapsetPaper.Metric.FermatWeber

/-!
# Closed convex hulls and Fermat–Weber minimizers in Hadamard spaces

* `hull_isClosed`, `hull_convex`, `subset_hull`: the closed convex hull is closed, convex and
  contains `V`.
* `fw_convex`: `f_w` is convex along geodesics (`w ≥ 0`, CAT(0)).
* `fw_min_on_closed_convex`: `f_w` attains its infimum on a nonempty closed convex subset of a
  Hadamard space (nested sublevel sets; the projections of a fixed point onto them form a Cauchy
  sequence by CN).
* `hadamard_fw_min_in_hull` (Lemma 3.1): a weighted Fermat point in the closed convex hull of the
  sites; projecting onto the hull does not increase `f_w`.
-/

@[expose] public section

namespace CapsetPaper.Geom

open Set Filter Topology

universe u

variable {X : Type*} [MetricSpace X]

theorem subset_hull (V : Set X) : V ⊆ geodClosedConvexHull V :=
  fun _ hv => mem_sInter.2 fun _ hC => hC.2.2 hv

theorem hull_isClosed (V : Set X) : IsClosed (geodClosedConvexHull V) :=
  isClosed_sInter fun _ hC => hC.1

theorem hull_convex (hg : IsGeodesicSpace X) (V : Set X) : IsGeodConvex (geodClosedConvexHull V) := by
  intro p hp q hq
  refine ⟨hg p q, fun c hc => ?_⟩
  intro z hz
  exact mem_sInter.2 fun C hC => (hC.2.1 p (mem_sInter.1 hp C hC) q (mem_sInter.1 hq C hC)).2 c hc hz

theorem fw_continuous (w : Fin 3 → ℝ) (x : Fin 3 → X) : Continuous (fw w x) := by
  unfold fw; fun_prop

/-- `f_w` is convex along geodesics in a CAT(0) space (`w ≥ 0`). -/
theorem fw_convex (hX : IsCAT0 X) {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i) (x : Fin 3 → X)
    {a b : X} {c : ℝ → X} (hc : IsGeodesicPath c a b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    fw w x (c (t * dist a b)) ≤ (1 - t) * fw w x a + t * fw w x b := by
  unfold fw
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := cat0_dist_convex hX (z := x i) hc ht
  rw [dist_comm (c _) (x i), dist_comm a (x i), dist_comm b (x i)]
  nlinarith [mul_le_mul_of_nonneg_left h (hw i)]

/-- Sublevel sets of `f_w` within a convex set are convex. -/
theorem fw_sublevel_convex (hX : IsCAT0 X) {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i) (x : Fin 3 → X)
    {S : Set X} (hS : IsGeodConvex S) (M : ℝ) :
    IsGeodConvex {p | p ∈ S ∧ fw w x p ≤ M} := by
  intro p hp q hq
  obtain ⟨hex, hsub⟩ := hS p hp.1 q hq.1
  refine ⟨hex, fun c hc => ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  refine ⟨hsub c hc ⟨τ, hτ, rfl⟩, ?_⟩
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := q)) with h0 | hpos
  · have : τ = 0 := le_antisymm (h0 ▸ hτ.2) hτ.1
    rw [this, hc.1]; exact hp.2
  · have ht : τ / dist p q ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hτ.1 hpos.le, (div_le_one hpos).2 hτ.2⟩
    have := fw_convex hX hw x hc ht
    rw [div_mul_cancel₀ _ hpos.ne'] at this
    have h1 := hp.2
    have h2 := hq.2
    nlinarith [ht.1, ht.2]

/-- `f_w` attains its infimum on a nonempty closed convex subset of a Hadamard space. -/
theorem fw_min_on_closed_convex (hX : IsCAT0 X) [CompleteSpace X] {w : Fin 3 → ℝ}
    (hw : ∀ i, 0 ≤ w i) (x : Fin 3 → X) {S : Set X} (hSc : IsClosed S) (hSconv : IsGeodConvex S)
    (hne : S.Nonempty) : ∃ p ∈ S, ∀ q ∈ S, fw w x p ≤ fw w x q := by
  by_cases hall : ∀ i, w i = 0
  · obtain ⟨p, hp⟩ := hne
    refine ⟨p, hp, fun q _ => ?_⟩
    unfold fw; simp [hall]
  push Not at hall
  obtain ⟨j, hj⟩ := hall
  have hwj : 0 < w j := lt_of_le_of_ne (hw j) (Ne.symm hj)
  haveI : Nonempty S := hne.to_subtype
  set m := ⨅ p : S, fw w x (p : X) with hm
  have hbdd : BddBelow (range fun p : S => fw w x (p : X)) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; unfold fw; exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (hw i) dist_nonneg⟩
  have hm_le : ∀ q ∈ S, m ≤ fw w x q := fun q hq => ciInf_le hbdd ⟨q, hq⟩
  -- the nested sublevel sets
  set T : ℕ → Set X := fun n => {p | p ∈ S ∧ fw w x p ≤ m + 1 / ((n : ℝ) + 1)} with hT
  have hTne : ∀ n, (T n).Nonempty := fun n => by
    have : m < m + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨⟨p, hp⟩, hlt⟩ := exists_lt_of_ciInf_lt this
    exact ⟨p, hp, hlt.le⟩
  have hTclosed : ∀ n, IsClosed (T n) := fun n =>
    hSc.inter (isClosed_le (fw_continuous w x) continuous_const)
  have hTconv : ∀ n, IsGeodConvex (T n) := fun n => fw_sublevel_convex hX hw x hSconv _
  have hTmono : ∀ n k, n ≤ k → T k ⊆ T n := by
    intro n k hnk p hp
    refine ⟨hp.1, hp.2.trans ?_⟩
    have : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnk 1)
    linarith
  -- projections of `x 0`
  set z₀ := x 0
  have hproj : ∀ n, ∃ p ∈ T n, ∀ q ∈ T n, dist z₀ p ≤ dist z₀ q := fun n =>
    proj_exists hX (hTne n) (hTclosed n).isComplete (hTconv n) z₀
  choose P hPT hP using hproj
  set r : ℕ → ℝ := fun n => dist z₀ (P n) with hr
  have hrmono : Monotone r := fun n k hnk => hP n (P k) (hTmono n k hnk (hPT k))
  have hrbdd : ∀ n, r n ≤ dist z₀ (x j) + (m + 1) / w j := by
    intro n
    have h1 : P n ∈ T 0 := hTmono 0 n (Nat.zero_le n) (hPT n)
    have h2 : fw w x (P n) ≤ m + 1 := by
      have := h1.2; simp only [Nat.cast_zero, zero_add, div_one] at this; exact this
    have h3 : w j * dist (P n) (x j) ≤ fw w x (P n) := by
      unfold fw
      exact Finset.single_le_sum (f := fun i => w i * dist (P n) (x i))
        (fun i _ => mul_nonneg (hw i) dist_nonneg) (Finset.mem_univ j)
    have h4 : dist (P n) (x j) ≤ (m + 1) / w j := by
      rw [le_div_iff₀ hwj]; linarith
    have := dist_triangle z₀ (x j) (P n)
    rw [dist_comm (x j)] at this
    show dist z₀ (P n) ≤ _
    linarith
  have hBdd : BddAbove (range r) := ⟨_, by rintro _ ⟨n, rfl⟩; exact hrbdd n⟩
  set R := ⨆ n, r n with hR
  have hrR : ∀ n, r n ≤ R := fun n => le_ciSup hBdd n
  have hrlim : Tendsto r atTop (𝓝 R) := tendsto_atTop_ciSup hrmono hBdd
  have hr0 : ∀ n, 0 ≤ r n := fun n => dist_nonneg
  -- midpoint estimate
  have hclose : ∀ n k, n ≤ k → dist (P n) (P k) ^ 2 ≤ 2 * (r k ^ 2 - r n ^ 2) := by
    intro n k hnk
    obtain ⟨⟨c, hc⟩, hsub⟩ := hTconv n (P n) (hPT n) (P k) (hTmono n k hnk (hPT k))
    have hmem : dist (P n) (P k) / 2 ∈ Icc (0 : ℝ) (dist (P n) (P k)) :=
      ⟨by positivity, by linarith [dist_nonneg (x := P n) (y := P k)]⟩
    have hμT : c (dist (P n) (P k) / 2) ∈ T n := hsub c hc ⟨_, hmem, rfl⟩
    have hμ : IsMidpoint (c (dist (P n) (P k) / 2)) (P n) (P k) :=
      ⟨hc.dist_start hmem, by rw [hc.dist_end hmem]; ring⟩
    have hcn := hX.2 z₀ (P n) (P k) _ hμ
    have hmin := hP n _ hμT
    have hmin2 : r n ^ 2 ≤ dist z₀ (c (dist (P n) (P k) / 2)) ^ 2 := pow_le_pow_left₀ (hr0 n) hmin 2
    show dist (P n) (P k) ^ 2 ≤ 2 * (dist z₀ (P k) ^ 2 - dist z₀ (P n) ^ 2)
    simp only [hr] at hmin2
    linarith
  have hcauchy : CauchySeq P := by
    apply cauchySeq_of_le_tendsto_0 (fun N => 2 * Real.sqrt (2 * (R ^ 2 - r N ^ 2)))
    · intro n k N hn hk
      have h1 : dist (P N) (P n) ≤ Real.sqrt (2 * (R ^ 2 - r N ^ 2)) := by
        apply Real.le_sqrt_of_sq_le
        have := hclose N n hn
        have : r n ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (hr0 n) (hrR n) 2
        linarith
      have h2 : dist (P N) (P k) ≤ Real.sqrt (2 * (R ^ 2 - r N ^ 2)) := by
        apply Real.le_sqrt_of_sq_le
        have := hclose N k hk
        have : r k ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (hr0 k) (hrR k) 2
        linarith
      have := dist_triangle (P n) (P N) (P k)
      rw [dist_comm (P n) (P N)] at this
      linarith
    · have h1 : Tendsto (fun N => 2 * (R ^ 2 - r N ^ 2)) atTop (𝓝 (2 * (R ^ 2 - R ^ 2))) :=
        (tendsto_const_nhds.sub (hrlim.pow 2)).const_mul 2
      rw [sub_self, mul_zero] at h1
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h2
      have h3 := h2.const_mul 2
      rw [mul_zero] at h3
      exact h3
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hpT : ∀ n, p ∈ T n := fun n =>
    (hTclosed n).mem_of_tendsto hp (eventually_atTop.2 ⟨n, fun k hk => hTmono n k hk (hPT k)⟩)
  have hpS : p ∈ S := (hpT 0).1
  refine ⟨p, hpS, fun q hq => ?_⟩
  have hpm : fw w x p ≤ m := by
    apply le_of_forall_pos_le_add'
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have := (hpT n).2
    have e : 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := rfl
    linarith
  exact hpm.trans (hm_le q hq)

/-- **Lemma 3.1** (geometric form): in a Hadamard space, `f_w` (`w ≥ 0`) attains its infimum over
the whole space at a point of the closed convex hull of the sites. -/
theorem hadamard_fw_min_in_hull (hX : IsCAT0 X) [CompleteSpace X] (x : Fin 3 → X)
    {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∃ p ∈ geodClosedConvexHull (range x), IsWeightedFermatPoint w x p := by
  set H := geodClosedConvexHull (range x) with hH
  have hHc : IsClosed H := hull_isClosed _
  have hHconv : IsGeodConvex H := hull_convex hX.1 _
  have hsites : ∀ i, x i ∈ H := fun i => subset_hull _ ⟨i, rfl⟩
  have hHne : H.Nonempty := ⟨x 0, hsites 0⟩
  obtain ⟨p, hpH, hpmin⟩ := fw_min_on_closed_convex hX hw x hHc hHconv hHne
  refine ⟨p, hpH, fun q => ?_⟩
  obtain ⟨πq, hπH, hπ⟩ := proj_exists hX hHne hHc.isComplete hHconv q
  have hle : fw w x πq ≤ fw w x q := by
    unfold fw
    apply Finset.sum_le_sum
    intro i _
    have hob := proj_obtuse hX hHconv hπH hπ (hsites i)
    have : dist πq (x i) ≤ dist q (x i) := by
      apply le_of_sq_le_sq' dist_nonneg
      nlinarith [sq_nonneg (dist q πq)]
    exact mul_le_mul_of_nonneg_left this (hw i)
  exact (hpmin πq hπH).trans hle

/-- **First-order condition at a weighted Fermat point** (first variation): for every geodesic `c`
issuing from a weighted Fermat point `q` that is not a site, `∑ᵢ wᵢ cos ∠_q(c, [q, xᵢ]) ≤ 0`. -/
theorem fermat_first_order (hX : IsCAT0 X) {w : Fin 3 → ℝ} {x : Fin 3 → X} {q : X}
    (hq : IsWeightedFermatPoint w x q) (hqx : ∀ i, q ≠ x i) {c : ℝ → X}
    (hc : IsGeodesicFrom c q) :
    ∑ i, w i * Real.cos (alexAngle c (geodPath q (x i))) ≤ 0 := by
  have hfv : ∀ i, Tendsto (fun t : ℝ => (dist (c t) (x i) - dist q (x i) +
      t * Real.cos (alexAngle c (geodPath q (x i)))) / t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    fun i => cat0_first_variation X hX q (x i) c hc (Ne.symm (hqx i))
  have hsum : Tendsto (fun t : ℝ => ∑ i, w i * ((dist (c t) (x i) - dist q (x i) +
      t * Real.cos (alexAngle c (geodPath q (x i)))) / t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := tendsto_finset_sum (Finset.univ : Finset (Fin 3))
      (fun i _ => (hfv i).const_mul (w i))
    simpa using this
  apply ge_of_tendsto hsum
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  have hmin : fw w x q ≤ fw w x (c t) := hq (c t)
  unfold fw at hmin
  have e : ∑ i, w i * ((dist (c t) (x i) - dist q (x i) +
      t * Real.cos (alexAngle c (geodPath q (x i)))) / t) =
      (∑ i, w i * dist (c t) (x i) - ∑ i, w i * dist q (x i)) / t +
        ∑ i, w i * Real.cos (alexAngle c (geodPath q (x i))) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    field_simp
    ring
  rw [e]
  have : 0 ≤ (∑ i, w i * dist (c t) (x i) - ∑ i, w i * dist q (x i)) / t :=
    div_nonneg (by linarith) ht0.le
  linarith

end CapsetPaper.Geom

end
