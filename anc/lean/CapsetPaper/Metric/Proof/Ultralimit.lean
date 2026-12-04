module

public import CapsetPaper.Metric.Proof.CAT0Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Pointed ultralimits exist

* `tendsto_limsup_of_bounded`: a bounded real sequence converges along an ultrafilter to its
  `limsup`.
* `AdmSeq ω o s hs`: the admissible sequences, with the pseudometric
  `D(x, x') = lim_ω s n · d(x n, x' n)`.
* `ultralimit_exists_proof : ultralimit_exists` [BH, I.5.50]: the separation quotient (Mathlib's
  `SeparationQuotient`) with `cls x = [x]` (and `[o]` for non-admissible `x`).
* `ultralimit_isGeodesic`: the ultralimit of geodesic spaces is geodesic (rescaled geodesics).
-/

@[expose] public section

namespace CapsetPaper.Geom

open Set Filter Topology

universe u v

/-- A bounded real sequence converges along an ultrafilter to its `limsup`. -/
theorem tendsto_limsup_of_bounded (ω : Ultrafilter ℕ) {a : ℕ → ℝ} {M : ℝ}
    (hM : ∀ n, |a n| ≤ M) : Tendsto a (ω : Filter ℕ) (𝓝 (limsup a (ω : Filter ℕ))) := by
  obtain ⟨x, -, hle⟩ := isCompact_Icc.ultrafilter_le_nhds' (ω.map a) (s := Icc (-M) M) (by
    rw [Ultrafilter.mem_map]
    exact Filter.Eventually.of_forall fun n => abs_le.1 (hM n))
  have ht : Tendsto a (ω : Filter ℕ) (𝓝 x) := hle
  rwa [ht.limsup_eq]

section Construction

variable {Y : ℕ → Type*} [∀ n, MetricSpace (Y n)]

/-- Bounds for admissible sequences. -/
theorem IsScaledBounded.exists_bound {o : ∀ n, Y n} {s : ℕ → ℝ} {x : ∀ n, Y n}
    (hx : IsScaledBounded o s x) : ∃ C, ∀ n, s n * dist (x n) (o n) ≤ C := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, fun n => hC ⟨n, rfl⟩⟩

theorem scaled_dist_bound {o : ∀ n, Y n} {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) {x x' : ∀ n, Y n}
    (hx : IsScaledBounded o s x) (hx' : IsScaledBounded o s x') :
    ∃ M, ∀ n, |s n * dist (x n) (x' n)| ≤ M := by
  obtain ⟨C, hC⟩ := hx.exists_bound
  obtain ⟨C', hC'⟩ := hx'.exists_bound
  refine ⟨C + C', fun n => ?_⟩
  rw [abs_of_nonneg (mul_nonneg (hs n) dist_nonneg)]
  have h1 := dist_triangle (x n) (o n) (x' n)
  rw [dist_comm (o n) (x' n)] at h1
  have := mul_le_mul_of_nonneg_left h1 (hs n)
  have := hC n
  have := hC' n
  nlinarith

/-- Admissible sequences (for the scale `s ≥ 0`). -/
def AdmSeq (_ω : Ultrafilter ℕ) (o : ∀ n, Y n) (s : ℕ → ℝ) (_hs : ∀ n, 0 ≤ s n) : Type _ :=
  {x : ∀ n, Y n // IsScaledBounded o s x}

variable (ω : Ultrafilter ℕ) (o : ∀ n, Y n) (s : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n)

/-- Constructor for `AdmSeq`. -/
def AdmSeq.mk (x : ∀ n, Y n) (hx : IsScaledBounded o s x) : AdmSeq ω o s hs := ⟨x, hx⟩

/-- The ultralimit pseudometric. -/
noncomputable def admDist (x x' : AdmSeq ω o s hs) : ℝ :=
  limsup (fun n => s n * dist (x.1 n) (x'.1 n)) (ω : Filter ℕ)

theorem admDist_tendsto (x x' : AdmSeq ω o s hs) :
    Tendsto (fun n => s n * dist (x.1 n) (x'.1 n)) (ω : Filter ℕ) (𝓝 (admDist ω o s hs x x')) := by
  obtain ⟨M, hM⟩ := scaled_dist_bound hs x.2 x'.2
  exact tendsto_limsup_of_bounded ω hM

noncomputable instance AdmSeq.instPseudoMetricSpace : PseudoMetricSpace (AdmSeq ω o s hs) where
  dist := admDist ω o s hs
  dist_self x := by
    unfold admDist
    simp only [dist_self, mul_zero]
    exact limsup_const 0
  dist_comm x x' := by
    unfold admDist
    simp only [dist_comm]
  dist_triangle x x' x'' := by
    have h1 := admDist_tendsto ω o s hs x x''
    have h2 := admDist_tendsto ω o s hs x x'
    have h3 := admDist_tendsto ω o s hs x' x''
    refine le_of_tendsto_of_tendsto' h1 (h2.add h3) fun n => ?_
    have := dist_triangle (x.1 n) (x'.1 n) (x''.1 n)
    have := mul_le_mul_of_nonneg_left this (hs n)
    linarith

end Construction

/-- **Pointed ultralimits exist** [BH, I.5.50]. -/
theorem ultralimit_exists_proof : ultralimit_exists.{u} := by
  classical
  intro Y _ ω o s hs
  have ho : IsScaledBounded o s o := ⟨0, by rintro _ ⟨n, rfl⟩; simp⟩
  let cls : (∀ n, Y n) → SeparationQuotient (AdmSeq ω o s hs) := fun x =>
    if h : IsScaledBounded o s x then SeparationQuotient.mk (AdmSeq.mk ω o s hs x h)
    else SeparationQuotient.mk (AdmSeq.mk ω o s hs o ho)
  refine ⟨SeparationQuotient (AdmSeq ω o s hs), inferInstance, cls, ?_, ?_⟩
  · intro x x' hx hx'
    have e1 : cls x = SeparationQuotient.mk (AdmSeq.mk ω o s hs x hx) := dite_eq_left hx
    have e2 : cls x' = SeparationQuotient.mk (AdmSeq.mk ω o s hs x' hx') := dite_eq_left hx'
    rw [e1, e2, SeparationQuotient.dist_mk]
    exact admDist_tendsto ω o s hs (AdmSeq.mk ω o s hs x hx) (AdmSeq.mk ω o s hs x' hx')
  · intro z
    obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk z
    refine ⟨a.1, a.2, ?_⟩
    exact dite_eq_left a.2

/-- Ultralimits of geodesic spaces are geodesic (with nonnegative scales). -/
theorem ultralimit_isGeodesic {Y : ℕ → Type u} [∀ n, MetricSpace (Y n)] (ω : Ultrafilter ℕ)
    (o : ∀ n, Y n) (s : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n) {L : Type v} [MetricSpace L]
    (cls : (∀ n, Y n) → L) (hL : IsPointedUltralimit ω o s cls)
    (hgeod : ∀ n, IsGeodesicSpace (Y n)) : IsGeodesicSpace L := by
  classical
  intro p q
  obtain ⟨x, hx, rfl⟩ := hL.2 p
  obtain ⟨x', hx', rfl⟩ := hL.2 q
  set D := dist (cls x) (cls x') with hD
  rcases eq_or_lt_of_le (dist_nonneg (x := cls x) (y := cls x')) with hD0 | hDpos
  · have hxx : cls x = cls x' := dist_eq_zero.1 hD0.symm
    refine ⟨fun _ => cls x, rfl, ?_, ?_⟩
    · exact hxx
    · intro t ht t' ht'
      have h1 : t = 0 := le_antisymm (by linarith [ht.2]) ht.1
      have h2 : t' = 0 := le_antisymm (by linarith [ht'.2]) ht'.1
      show dist (cls x) (cls x) = |t - t'|
      rw [h1, h2, dist_self, sub_zero, abs_zero]
  · -- rescaled geodesics
    let c : ∀ n, ℝ → Y n := fun n => Classical.choose (hgeod n (x n) (x' n))
    have hc : ∀ n, IsGeodesicPath (c n) (x n) (x' n) :=
      fun n => Classical.choose_spec (hgeod n (x n) (x' n))
    let ℓ : ℕ → ℝ := fun n => dist (x n) (x' n)
    let pt : ℝ → ∀ n, Y n := fun t n => c n (t / D * ℓ n)
    have hfrac : ∀ t ∈ Icc (0 : ℝ) D, t / D ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨div_nonneg ht.1 hDpos.le, (div_le_one hDpos).2 ht.2⟩
    have hdpt : ∀ t ∈ Icc (0 : ℝ) D, ∀ t' ∈ Icc (0 : ℝ) D, ∀ n,
        dist (pt t n) (pt t' n) = |t / D - t' / D| * ℓ n := fun t ht t' ht' n =>
      (hc n).dist_frac (hfrac t ht) (hfrac t' ht')
    have hadm : ∀ t ∈ Icc (0 : ℝ) D, IsScaledBounded o s (pt t) := by
      intro t ht
      obtain ⟨C, hC⟩ := hx.exists_bound
      obtain ⟨M, hM⟩ := scaled_dist_bound hs hx hx'
      refine ⟨M + C, ?_⟩
      rintro _ ⟨n, rfl⟩
      have e0 : pt 0 n = x n := by
        show c n (0 / D * ℓ n) = x n
        rw [zero_div, zero_mul]; exact (hc n).1
      have h1 : dist (pt t n) (x n) ≤ ℓ n := by
        rw [← e0, hdpt t ht 0 ⟨le_refl _, hDpos.le⟩, zero_div, sub_zero,
          abs_of_nonneg (hfrac t ht).1]
        have := (hfrac t ht).2
        nlinarith [dist_nonneg (x := x n) (y := x' n)]
      have h2 := dist_triangle (pt t n) (x n) (o n)
      have hMn := hM n
      rw [abs_of_nonneg (mul_nonneg (hs n) dist_nonneg)] at hMn
      have hCn := hC n
      nlinarith [mul_le_mul_of_nonneg_left h1 (hs n), mul_le_mul_of_nonneg_left h2 (hs n)]
    refine ⟨fun t => cls (pt t), ?_, ?_, ?_⟩
    · show cls (pt 0) = cls x
      congr 1; funext n
      show c n (0 / D * ℓ n) = x n
      rw [zero_div, zero_mul]; exact (hc n).1
    · show cls (pt D) = cls x'
      congr 1; funext n
      show c n (D / D * ℓ n) = x' n
      rw [div_self hDpos.ne', one_mul]; exact (hc n).2.1
    · intro t ht t' ht'
      have hlim := hL.1 (pt t) (pt t') (hadm t ht) (hadm t' ht')
      have hxx := hL.1 x x' hx hx'
      have hlim' : Tendsto (fun n => s n * dist (pt t n) (pt t' n)) (ω : Filter ℕ)
          (𝓝 (|t / D - t' / D| * D)) := by
        have : (fun n => s n * dist (pt t n) (pt t' n)) =
            fun n => |t / D - t' / D| * (s n * dist (x n) (x' n)) := by
          funext n; rw [hdpt t ht t' ht' n]; ring
        rw [this]
        exact hxx.const_mul _
      have := tendsto_nhds_unique hlim hlim'
      rw [this, ← sub_div, abs_div, abs_of_pos hDpos, div_mul_cancel₀ _ hDpos.ne']

/-- Ultralimits along a nonprincipal ultrafilter are complete (diagonal argument). -/
theorem ultralimit_completeSpace {Y : ℕ → Type u} [∀ n, MetricSpace (Y n)] (ω : Ultrafilter ℕ)
    (hω : IsNonprincipal ω) (o : ∀ n, Y n) (s : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n) {L : Type v}
    [MetricSpace L] (cls : (∀ n, Y n) → L) (hL : IsPointedUltralimit ω o s cls) :
    CompleteSpace L := by
  classical
  set B : ℕ → ℝ := fun N => (1 / 2 : ℝ) ^ N with hB
  have hBpos : ∀ N, 0 < B N := fun N => by positivity
  have hBsucc : ∀ N, B (N + 1) = B N / 2 := fun N => by simp only [hB, pow_succ]; ring
  refine Metric.complete_of_convergent_controlled_sequences B hBpos fun u hu => ?_
  -- representatives
  have hrep : ∀ k, ∃ x : ∀ n, Y n, IsScaledBounded o s x ∧ cls x = u k := fun k => hL.2 (u k)
  choose x hxadm hxu using hrep
  -- `S j`: the scaled steps are small
  have hS : ∀ j, {n | s n * dist (x j n) (x (j + 1) n) < B j} ∈ (ω : Filter ℕ) := by
    intro j
    have ht := hL.1 (x j) (x (j + 1)) (hxadm j) (hxadm (j + 1))
    rw [hxu, hxu] at ht
    exact (tendsto_order.1 ht).2 _ (hu j j (j + 1) (le_refl _) (Nat.le_succ _))
  -- `T k`
  let T : ℕ → Set ℕ := fun k => {n | k ≤ n ∧ ∀ j < k, s n * dist (x j n) (x (j + 1) n) < B j}
  have hT : ∀ k, T k ∈ (ω : Filter ℕ) := by
    intro k
    have h1 : {n : ℕ | k ≤ n} ∈ (ω : Filter ℕ) := by
      apply hω
      rw [Filter.mem_cofinite]
      have : {n : ℕ | k ≤ n}ᶜ = Set.Iio k := by ext n; simp
      rw [this]; exact Set.finite_Iio k
    have h2 : {n : ℕ | ∀ j < k, s n * dist (x j n) (x (j + 1) n) < B j} ∈ (ω : Filter ℕ) := by
      have : {n : ℕ | ∀ j < k, s n * dist (x j n) (x (j + 1) n) < B j} =
          ⋂ j ∈ Finset.range k, {n | s n * dist (x j n) (x (j + 1) n) < B j} := by
        ext n; simp
      rw [this]
      exact (Filter.biInter_finset_mem _).2 fun j _ => hS j
    exact Filter.inter_mem h1 h2
  -- the diagonal index
  let kk : ℕ → ℕ := fun n => Nat.findGreatest (fun k => n ∈ T k) n
  have hT0 : ∀ n, n ∈ T 0 := fun n => ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  have hkkT : ∀ n, n ∈ T (kk n) := fun n =>
    Nat.findGreatest_spec (P := fun k => n ∈ T k) (Nat.zero_le n) (hT0 n)
  have hkkge : ∀ K n, n ∈ T K → K ≤ kk n := fun K n hn => Nat.le_findGreatest hn.1 hn
  -- telescoping bound
  have tele : ∀ n K m, K ≤ m → (∀ j < m, s n * dist (x j n) (x (j + 1) n) < B j) →
      s n * dist (x K n) (x m n) ≤ 2 * B K - 2 * B m := by
    intro n K m hKm
    induction m, hKm using Nat.le_induction with
    | base => intro _; simp
    | succ m hKm ih =>
      intro hj
      have h1 := ih (fun j hjm => hj j (Nat.lt_succ_of_lt hjm))
      have h2 := hj m (Nat.lt_succ_self m)
      have h3 := dist_triangle (x K n) (x m n) (x (m + 1) n)
      have h4 := mul_le_mul_of_nonneg_left h3 (hs n)
      rw [hBsucc m]
      linarith
  -- the limit sequence
  let xi : ∀ n, Y n := fun n => x (kk n) n
  have hxi : IsScaledBounded o s xi := by
    obtain ⟨C, hC⟩ := (hxadm 0).exists_bound
    refine ⟨2 * B 0 + C, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 := tele n 0 (kk n) (Nat.zero_le _) (hkkT n).2
    have h2 := dist_triangle (x (kk n) n) (x 0 n) (o n)
    have h3 := mul_le_mul_of_nonneg_left h2 (hs n)
    rw [dist_comm (x (kk n) n) (x 0 n)] at h3
    have h4 := hC n
    have h5 : 0 ≤ s n * dist (x 0 n) (x (kk n) n) := mul_nonneg (hs n) dist_nonneg
    show s n * dist (x (kk n) n) (o n) ≤ 2 * B 0 + C
    nlinarith [hBpos (kk n)]
  have hclose : ∀ K, dist (u K) (cls xi) ≤ 2 * B K := by
    intro K
    have ht := hL.1 (x K) xi (hxadm K) hxi
    rw [hxu] at ht
    refine le_of_tendsto ht ?_
    filter_upwards [hT K] with n hn
    have hKk := hkkge K n hn
    have := tele n K (kk n) hKk (hkkT n).2
    have := hBpos (kk n)
    show s n * dist (x K n) (x (kk n) n) ≤ 2 * B K
    linarith
  refine ⟨cls xi, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun K => dist_nonneg) hclose ?_
  have : Tendsto (fun K : ℕ => (1 / 2 : ℝ) ^ K) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa [hB] using this.const_mul 2

/-- **Ultralimits are complete, and of geodesic spaces geodesic** [BH, I.5.53]. -/
theorem ultralimit_complete_geodesic_proof : ultralimit_complete_geodesic.{u, v} := by
  intro Y _ ω o s L _ cls hω hs hL
  exact ⟨ultralimit_completeSpace ω hω o s hs cls hL,
    fun hg => ultralimit_isGeodesic ω o s hs cls hL hg⟩

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.ultralimit_exists_proof
#print axioms CapsetPaper.Geom.ultralimit_isGeodesic
#print axioms CapsetPaper.Geom.ultralimit_complete_geodesic_proof
