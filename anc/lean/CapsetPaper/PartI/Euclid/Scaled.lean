module

public import CapsetPaper.PartI.Euclid.PriceGroup
public import CapsetPaper.Metric.Proof.Hull

/-!
# Rescaled spaces, and Euclidean spaces are Hadamard

* `Scaled Z W` — the metric space `Z` with all distances multiplied by `W > 0`
  (`Fact (0 < W)`), `scaledSpectral P W` — the spectral space with all distances and prices
  multiplied by `W` (§2.2: "Multiplying all distances and prices by a constant `t > 0` gives a
  spectral space").  Completeness and CAT(0) are preserved (`isHadamard_scaled`).
* `isHadamard_inner` — a complete real inner product space is Hadamard (straight segments; the CN
  inequality holds with equality at the midpoint, which is unique by the parallelogram law).
-/

@[expose] public section

namespace CapsetPaper.PartI.Euclid

open Set Filter Topology CapsetPaper.Geom

universe u

/-- `Z` with all distances multiplied by `W`. -/
def Scaled (Z : Type) (_W : ℝ) : Type := Z

namespace Scaled

variable {Z : Type} {W : ℝ}

/-- The underlying point. -/
def val (x : Scaled Z W) : Z := x

/-- A point of `Z` as a point of `Scaled Z W`. -/
def of (z : Z) : Scaled Z W := z

@[simp] theorem val_of (z : Z) : (of z : Scaled Z W).val = z := rfl

@[simp] theorem of_val (x : Scaled Z W) : of x.val = x := rfl

theorem val_injective : Function.Injective (val : Scaled Z W → Z) := fun _ _ h => h

variable [MetricSpace Z] [Fact (0 < W)]

noncomputable instance : MetricSpace (Scaled Z W) where
  dist x y := W * dist x.val y.val
  dist_self x := by simp only [dist_self, mul_zero]
  dist_comm x y := by simp only [dist_comm]
  dist_triangle x y z := by
    have h := dist_triangle x.val y.val z.val
    have hW := (Fact.out : 0 < W)
    nlinarith
  eq_of_dist_eq_zero {x y} h := by
    have hW := (Fact.out : 0 < W)
    have h' := dist_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hW.ne')
    exact h'

theorem dist_eq (x y : Scaled Z W) : dist x y = W * dist x.val y.val := rfl

theorem hW : 0 < W := Fact.out

theorem completeSpace [CompleteSpace Z] : CompleteSpace (Scaled Z W) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hu' : CauchySeq (fun n => (u n).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (W * ε) (mul_pos hW hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have := hN m hm n hn
    rw [dist_eq] at this
    exact lt_of_mul_lt_mul_left this hW.le
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hu'
  refine ⟨of z, ?_⟩
  rw [Metric.tendsto_atTop] at hz ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hz (ε / W) (div_pos hε hW)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq, val_of]
  have := hN n hn
  rw [lt_div_iff₀ hW] at this
  linarith

theorem isCAT0 (hZ : IsCAT0 Z) : IsCAT0 (Scaled Z W) := by
  have hW : 0 < W := Fact.out
  refine ⟨fun x y => ?_, fun x y z m hm => ?_⟩
  · obtain ⟨c, hc0, hc1, hc⟩ := hZ.1 x.val y.val
    refine ⟨fun t => of (c (t / W)), ?_, ?_, ?_⟩
    · simp [hc0]
    · show of (c (W * dist x.val y.val / W)) = y
      rw [mul_div_cancel_left₀ _ hW.ne', hc1]; rfl
    · intro s hs t ht
      rw [dist_eq] at hs ht
      rw [dist_eq, val_of, val_of]
      have hs' : s / W ∈ Icc (0 : ℝ) (dist x.val y.val) :=
        ⟨div_nonneg hs.1 hW.le, by rw [div_le_iff₀ hW]; linarith [hs.2]⟩
      have ht' : t / W ∈ Icc (0 : ℝ) (dist x.val y.val) :=
        ⟨div_nonneg ht.1 hW.le, by rw [div_le_iff₀ hW]; linarith [ht.2]⟩
      rw [hc (s / W) hs' (t / W) ht', ← sub_div, abs_div, abs_of_pos hW,
        mul_div_cancel₀ _ hW.ne']
  · have hm' : IsMidpoint m.val y.val z.val := by
      obtain ⟨h1, h2⟩ := hm
      rw [dist_eq, dist_eq] at h1 h2
      refine ⟨?_, ?_⟩ <;> nlinarith [hW]
    have := hZ.2 x.val y.val z.val m.val hm'
    rw [dist_eq, dist_eq, dist_eq, dist_eq]
    have hW2 : 0 < W ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hW2.le]

theorem isHadamard (hZ : IsHadamard Z) : IsHadamard (Scaled Z W) :=
  ⟨isCAT0 hZ.1, haveI := hZ.2; completeSpace⟩

end Scaled

/-- A spectral space with all distances and prices multiplied by `W > 0`. -/
noncomputable def scaledSpectral {k : Type u} [Field k] {Z : Type} [MetricSpace Z]
    (P : SpectralSpace k Z) (W : ℝ) [Fact (0 < W)] : SpectralSpace k (Scaled Z W) where
  price T y := W * P.price T (fun i => (y i).val)
  price_wire a b := by
    rw [Scaled.dist_eq, ← P.price_wire]
    rfl
  local_form S hS := by
    classical
    have hS' : 0 < Metric.diam ((show Finset Z from S : Finset Z) : Set Z) := by
      by_contra h0
      have h0' : Metric.diam ((show Finset Z from S : Finset Z) : Set Z) = 0 :=
        le_antisymm (not_lt.1 h0) Metric.diam_nonneg
      have hbdd : Bornology.IsBounded ((show Finset Z from S : Finset Z) : Set Z) :=
        (show Finset Z from S).finite_toSet.isBounded
      have heq : ∀ a ∈ (show Finset Z from S), ∀ b ∈ (show Finset Z from S), a = b :=
        fun a ha b hb => dist_le_zero.1 (by
          have := Metric.dist_le_diam_of_mem hbdd ha hb; rwa [h0'] at this)
      have : Metric.diam (S : Set (Scaled Z W)) = 0 :=
        Metric.diam_subsingleton fun a ha b hb => heq a ha b hb
      exact absurd hS (by rw [this]; exact lt_irrefl 0)
    obtain ⟨F, hF⟩ := P.local_form (show Finset Z from S) hS'
    exact ⟨F, fun ι _ _ T x hT => by
      have := hF ι T x hT
      exact (congrArg (W * ·) this).trans (mul_assoc _ _ _).symm⟩
  price_site ι _ _ T y hT hy := by
    show W * P.price T (fun i => (y i).val) = 0
    rw [P.price_site ι T _ hT (fun i j => congrArg Scaled.val (hy i j)), mul_zero]

theorem scaledSpectral_price {k : Type u} [Field k] {Z : Type} [MetricSpace Z]
    (P : SpectralSpace k Z) (W : ℝ) [Fact (0 < W)] {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tensor k ι) (y : ι → Scaled Z W) :
    (scaledSpectral P W).price T y = W * P.price T (fun i => (y i).val) := rfl

/-! ### Euclidean spaces are Hadamard -/

theorem isHadamard_inner (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] : IsHadamard V := by
  refine ⟨⟨fun x y => ?_, fun x y z m hm => ?_⟩, inferInstance⟩
  · by_cases hxy : x = y
    · subst hxy
      refine ⟨fun _ => x, rfl, rfl, fun s hs t ht => ?_⟩
      simp only [dist_self, Icc_self, mem_singleton_iff] at hs ht
      simp [hs, ht]
    · have hd : 0 < dist x y := dist_pos.2 hxy
      refine ⟨fun t => x + (t / dist x y) • (y - x), by simp, ?_, fun s _ t _ => ?_⟩
      · simp [div_self hd.ne']
      · rw [dist_eq_norm, show x + (s / dist x y) • (y - x) - (x + (t / dist x y) • (y - x)) =
          ((s - t) / dist x y) • (y - x) by rw [sub_div, sub_smul]; abel, norm_smul,
          ← dist_eq_norm', Real.norm_eq_abs, abs_div, abs_of_pos hd, div_mul_cancel₀ _ hd.ne']
  · -- the midpoint is `(y + z)/2`
    obtain ⟨h1, h2⟩ := hm
    rw [dist_eq_norm, dist_eq_norm] at h1 h2
    have hpar := parallelogram_law_with_norm ℝ (y - m) (m - z)
    rw [show y - m + (m - z) = y - z by abel] at hpar
    have hzero : ‖y - m - (m - z)‖ = 0 := by
      have : ‖y - m - (m - z)‖ ^ 2 = 0 := by rw [h1, h2] at hpar; nlinarith [hpar]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hm' : m = (1 / 2 : ℝ) • (y + z) := by
      have h := norm_eq_zero.1 hzero
      have h' : y + z = m + m := by
        rw [show y - m - (m - z) = (y + z) - (m + m) by abel] at h
        exact sub_eq_zero.1 h
      rw [h', ← two_smul ℝ m, smul_smul]; norm_num
    rw [hm', dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have hpar2 := parallelogram_law_with_norm ℝ (x - y) (x - z)
    rw [show x - y - (x - z) = z - y by abel] at hpar2
    have e : x - (1 / 2 : ℝ) • (y + z) = (1 / 2 : ℝ) • ((x - y) + (x - z)) := by
      rw [smul_add, smul_add]; module
    rw [e, norm_smul, mul_pow, ← norm_neg (y - z), neg_sub]
    norm_num
    nlinarith [hpar2]

theorem isHadamard_E2 : IsHadamard E2 := isHadamard_inner E2

end CapsetPaper.PartI.Euclid

end
