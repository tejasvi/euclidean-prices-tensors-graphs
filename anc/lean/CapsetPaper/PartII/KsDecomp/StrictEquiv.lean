module

public import CapsetPaper.PartII.KsDecomp.Defs
public import CapsetPaper.PartII.KsDecomp.StrictNegType
public import CapsetPaper.PartII.KsDecomp.HypStrictNegType
public import CapsetPaper.PartII.KsDecomp.TriangleFreeConverse
public import CapsetPaper.PartII.Clique.CoverRainbow
public import CapsetPaper.PartII.LineHard.EulerPetersen
public import CapsetPaper.Metric.Proof.Ptolemy
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Theorem 1.2 (Strict-negative-type `K_s`-converse & six-way equivalence), Corollary 1.4, and Theorem 3.4

Proves:
* `lemma_ks_strictNegType`: Lemma 1.1 (Hilbert, real trees, and hyperbolic spaces `ℍ^N`, `N ≥ 1`).
* `theorem_ks_strictNegType_equiv`: Theorem 1.2 Parts (1) and (2), including greedy `3`-bin
  coarsening and compactness subsequence limits across real trees, Hilbert spaces, and hyperbolic
  spaces (`c ∈ (0, ∞)`, `c → 0⁺`, `c → ∞`).
* `corollary_ks_lineOdd`: Corollary 1.4 (odd-regular line-graph three-factor equivalence and forced
  odd `k`-factor).
* `theorem_ks_converseFailure`: Theorem 3.4 (sharp failure of CAT(0) and Ptolemaic converses for
  every odd `s ≥ 5` on `X_s` from Construction 3.3).
-/

@[expose] public section

namespace CapsetPaper.PartII.KsDecomp

open Finset BigOperators Set Filter Topology CapsetPaper CapsetPaper.PartII CapsetPaper.Geom
open CapsetPaper.PartII.Colour CapsetPaper.PartII.Clique CapsetPaper.PartII.LineHard
open scoped Pointwise

/-! ## Lemma 1.1 combined -/

/-- **Lemma 1.1 (`Lemma_Ks_StrictNegType`)**. -/
theorem _root_.CapsetPaper.PartII.lemma_ks_strictNegType : Lemma_Ks_StrictNegType :=
  ⟨hilbert_strictNegType, rTree_strictNegType, hypSpace_strictNegType⟩

/-! ## Metric quotient of a `0`-hyperbolic pseudometric is of strict negative type -/

theorem exists_strictNegType_of_fourPoint {V : Type} [Fintype V] [DecidableEq V]
    {d : V → V → ℝ} (hd : IsPseudometric d)
    (h4 : ∀ a b c e : V, d a b + d c e ≤ max (d a c + d b e) (d a e + d b c)) :
    ∃ (Y : Type) (_ : MetricSpace Y), IsStrictNegType Y ∧ ∃ f : V → Y, ∀ u v, d u v = dist (f u) (f v) := by
  classical
  let rel : V → V → Prop := fun u v => d u v = 0
  have hrel_eq : Equivalence rel :=
    { refl := fun u => hd.self_eq_zero u
      symm := fun {u v} h => by dsimp only [rel] at h ⊢; rw [hd.symm]; exact h
      trans := fun {u v w} huv hvw => by
        dsimp only [rel] at huv hvw ⊢
        exact le_antisymm (by linarith [hd.triangle u v w]) (hd.nonneg u w) }
  let S : Setoid V := ⟨rel, hrel_eq⟩
  let Q : Type := Quotient S
  have hd_wd : ∀ a b a' b' : V, rel a a' → rel b b' → d a b = d a' b' := fun a b a' b' ha hb => by
    dsimp only [rel] at ha hb
    have h1 := hd.triangle a a' b
    have h2 := hd.triangle a' b' b
    have h3 := hd.triangle a' a b'
    have h4' := hd.triangle a b b'
    rw [hd.symm b' b] at h2
    rw [hd.symm a' a] at h3
    linarith
  let dq : Q → Q → ℝ := Quotient.lift₂ d hd_wd
  let mQ : MetricSpace Q :=
    { dist := dq
      dist_self := fun x => Quotient.inductionOn x fun u => hd.self_eq_zero u
      dist_comm := fun x y => Quotient.inductionOn₂ x y fun u v => hd.symm u v
      dist_triangle := fun x y z => Quotient.inductionOn₃ x y z fun u v w => hd.triangle u v w
      eq_of_dist_eq_zero := fun {x y} h => Quotient.inductionOn₂ x y (fun u v huv => Quotient.sound huv) h }
  refine ⟨Q, mQ, ?_, Quotient.mk S, fun _ _ => rfl⟩
  intro T w hw
  have hfm : FiniteMetricOn T (fun x y => @dist Q mQ.toDist x y) :=
    { self_zero := fun x _ => @dist_self Q mQ.toPseudoMetricSpace x
      symm := fun x _ y _ => @dist_comm Q mQ.toPseudoMetricSpace x y
      pos_of_ne := fun x _ y _ h => (@dist_pos Q mQ).mpr h
      tri := fun x _ y _ z _ => @dist_triangle Q mQ.toPseudoMetricSpace x y z
      four_pt := fun a _ b _ c _ e _ =>
        Quotient.inductionOn a fun u₁ => Quotient.inductionOn b fun u₂ =>
          Quotient.inductionOn c fun u₃ => Quotient.inductionOn e fun u₄ => h4 u₁ u₂ u₃ u₄ }
  exact strictNegType_of_fourPoint T.card T rfl (fun x y => @dist Q mQ.toDist x y) hfm w hw

/-- Positive scaling of `Cq`. -/
theorem Cq_smul_nonneg {V : Type} [Fintype V] {c : ℝ} (hc : 0 ≤ c) (d : V → V → ℝ) :
    Cq (fun u v => c * d u v) = c * Cq d := by
  unfold Cq
  have himg : ((fun w : V → ℝ => ∑ u, ∑ v, w u * w v * (c * d u v)) '' probVec V) =
      c • ((fun w : V → ℝ => ∑ u, ∑ v, w u * w v * d u v) '' probVec V) := by
    ext r
    simp only [Set.mem_smul_set, Set.mem_image, smul_eq_mul]
    constructor
    · rintro ⟨w, hw, rfl⟩; refine ⟨_, ⟨w, hw, rfl⟩, ?_⟩
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; refine ⟨w, hw, ?_⟩
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
  rw [himg, Real.sSup_smul_of_nonneg hc, smul_eq_mul]; ring

/-- `edgeSum G 0 = 0`. -/
theorem edgeSum_zero {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeSum G (0 : V → V → ℝ) = 0 := by
  unfold edgeSum
  exact Finset.sum_eq_zero fun e _ => e.inductionOn fun _ _ => by simp

/-! ## Lower bounds `L G ≤ kappaTree G`, `kappaHilb G`, `kappaHyp G` -/

/-- `metricStar k ℓ` (`ℓ > 0`) is a real tree (`Geom.IsRTree`). -/
theorem metricStar_isRTree (k : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) : Geom.IsRTree (metricStar k ℓ) := by
  have hcat : IsCAT0 (metricStar k ℓ) := metricStar_CAT0 k ℓ
  have huniq : IsUniquelyGeodesic (metricStar k ℓ) := cat0_uniquelyGeodesic _ hcat
  refine ⟨huniq, fun x y z hinter => ?_⟩
  have hmem_iff : ∀ a b w : metricStar k ℓ, w ∈ geodSeg a b ↔ dist a w + dist w b = dist a b := by
    intro a b w
    constructor
    · rintro ⟨c, hc, t, ht, rfl⟩
      have h1 := hc.2.2 0 ⟨le_refl _, dist_nonneg⟩ t ht
      have h2 := hc.2.2 t ht (dist a b) ⟨dist_nonneg, le_refl _⟩
      rw [hc.1, zero_sub, abs_neg, abs_of_nonneg ht.1] at h1
      rw [hc.2.1, show t - dist a b = -(dist a b - t) by ring, abs_neg,
        abs_of_nonneg (by linarith [ht.2])] at h2
      linarith
    · intro hsum
      obtain ⟨c, hc⟩ := huniq.1 a b
      exact ⟨c, hc, dist a w, ⟨dist_nonneg, by linarith [dist_nonneg (x := w) (y := b)]⟩,
        (eq_geodPath_of_dist_add hcat hc hsum).symm⟩
  have hcol : dist y x + dist x z = dist y z := by
    rcases k with _ | k'
    · exfalso; obtain ⟨i, _, _, _⟩ := metricStar_eq_starPt x; exact Fin.elim0 i
    · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) ℓ := ⟨le_refl _, le_of_lt hℓ⟩
      obtain ⟨ix, tx, htx, rfl⟩ := metricStar_eq_starPt x
      obtain ⟨iy, ty, hty, rfl⟩ := metricStar_eq_starPt y
      obtain ⟨iz, tz, htz, rfl⟩ := metricStar_eq_starPt z
      have hpt_dist : ∀ (i j : Fin (k' + 1)) (t s : ℝ) (ht : t ∈ Icc (0 : ℝ) ℓ) (hs : s ∈ Icc (0 : ℝ) ℓ),
          dist (starPt i t ht) (starPt j s hs) = if i = j then |t - s| else t + s :=
        fun i j t s ht hs => dist_starPt' i j t s ht hs
      by_cases htx0 : tx = 0
      · subst htx0
        by_cases hiyz : iy = iz
        · subst hiyz
          by_cases hty0 : ty = 0
          · subst hty0
            rw [dist_starPt_center, dist_comm (starPt ix 0 htx), dist_starPt_center,
              dist_comm (starPt iy 0 hty), dist_starPt_center]; ring
          by_cases htz0 : tz = 0
          · subst htz0
            rw [dist_starPt_center, dist_comm (starPt ix 0 htx), dist_starPt_center,
              dist_starPt_center]; ring
          exfalso
          let m := min ty tz
          have hm_pos : 0 < m := lt_min (lt_of_le_of_ne hty.1 (Ne.symm hty0)) (lt_of_le_of_ne htz.1 (Ne.symm htz0))
          have hm_mem : m ∈ Icc (0 : ℝ) ℓ := ⟨le_of_lt hm_pos, (min_le_left _ _).trans hty.2⟩
          let q := starPt iy m hm_mem
          have hqy : q ∈ geodSeg (starPt iy ty hty) (starPt ix 0 htx) := by
            rw [hmem_iff, hpt_dist, ite_eq_left rfl,
              dist_starPt_center iy ix m hm_mem, dist_starPt_center iy ix ty hty,
              abs_of_nonneg (by linarith [min_le_left ty tz])]; ring
          have hqz : q ∈ geodSeg (starPt ix 0 htx) (starPt iy tz htz) := by
            rw [hmem_iff, dist_comm (starPt ix 0 htx) q, dist_starPt_center iy ix m hm_mem,
              hpt_dist, ite_eq_left rfl, dist_comm (starPt ix 0 htx), dist_starPt_center iy ix tz htz,
              abs_of_nonpos (by linarith [min_le_right ty tz])]; ring
          have hqx : q = starPt ix 0 htx := Set.mem_singleton_iff.mp (hinter ▸ ⟨hqy, hqz⟩)
          have hm0 : m = 0 := by
            have h := congrArg (dist (starPt ix 0 htx)) hqx
            rw [dist_self, dist_comm, dist_starPt_center] at h; exact h
          linarith
        · rw [dist_starPt_center, dist_comm (starPt ix 0 htx), dist_starPt_center, hpt_dist, ite_eq_right hiyz]
      · by_cases hixy : ix = iy
        · subst hixy
          by_cases hixz : ix = iz
          · subst hixz
            rcases le_total ty tx with h1 | h1 <;> rcases le_total tx tz with h2 | h2
            · rw [hpt_dist, hpt_dist, hpt_dist, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl,
                abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
            · by_cases htyx : ty = tx
              · subst htyx; rw [dist_self, zero_add]
              by_cases htzx : tz = tx
              · subst htzx; rw [dist_self, add_zero]
              exfalso
              let m := max ty tz
              have hm_lt : m < tx := max_lt (lt_of_le_of_ne h1 htyx) (lt_of_le_of_ne h2 htzx)
              have hm_mem : m ∈ Icc (0 : ℝ) ℓ := ⟨le_trans hty.1 (le_max_left _ _), (le_of_lt hm_lt).trans htx.2⟩
              let q := starPt ix m hm_mem
              have hqy : q ∈ geodSeg (starPt ix ty hty) (starPt ix tx htx) := by
                rw [hmem_iff, hpt_dist, hpt_dist, hpt_dist, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl,
                  abs_of_nonpos (by linarith [le_max_left ty tz]), abs_of_nonpos (by linarith),
                  abs_of_nonpos (by linarith)]; ring
              have hqz : q ∈ geodSeg (starPt ix tx htx) (starPt ix tz htz) := by
                rw [hmem_iff, hpt_dist, hpt_dist, hpt_dist, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl,
                  abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [le_max_right ty tz]),
                  abs_of_nonneg (by linarith)]; ring
              have hqx : q = starPt ix tx htx := Set.mem_singleton_iff.mp (hinter ▸ ⟨hqy, hqz⟩)
              have hd0 : dist q (starPt ix tx htx) = 0 := by rw [hqx, dist_self]
              rw [hpt_dist, ite_eq_left rfl, abs_of_nonpos (by linarith)] at hd0; linarith
            · by_cases htyx : tx = ty
              · subst htyx; rw [dist_self, zero_add]
              by_cases htzx : tx = tz
              · subst htzx; rw [dist_self, add_zero]
              exfalso
              let m := min ty tz
              have hm_gt : tx < m := lt_min (lt_of_le_of_ne h1 htyx) (lt_of_le_of_ne h2 htzx)
              have hm_mem : m ∈ Icc (0 : ℝ) ℓ := ⟨htx.1.trans (le_of_lt hm_gt), (min_le_left _ _).trans hty.2⟩
              let q := starPt ix m hm_mem
              have hqy : q ∈ geodSeg (starPt ix ty hty) (starPt ix tx htx) := by
                rw [hmem_iff, hpt_dist, hpt_dist, hpt_dist, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl,
                  abs_of_nonneg (by linarith [min_le_left ty tz]), abs_of_nonneg (by linarith),
                  abs_of_nonneg (by linarith)]; ring
              have hqz : q ∈ geodSeg (starPt ix tx htx) (starPt ix tz htz) := by
                rw [hmem_iff, hpt_dist, hpt_dist, hpt_dist, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl,
                  abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [min_le_right ty tz]),
                  abs_of_nonpos (by linarith)]; ring
              have hqx : q = starPt ix tx htx := Set.mem_singleton_iff.mp (hinter ▸ ⟨hqy, hqz⟩)
              have hd0 : dist q (starPt ix tx htx) = 0 := by rw [hqx, dist_self]
              rw [hpt_dist, ite_eq_left rfl, abs_of_nonneg (by linarith)] at hd0; linarith
            · rw [hpt_dist, hpt_dist, hpt_dist, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl,
                abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
          · rcases le_total tx ty with hle | hlt
            · rw [hpt_dist, hpt_dist, hpt_dist, ite_eq_left rfl, ite_eq_right hixz, ite_eq_right hixz,
                abs_of_nonneg (by linarith)]; ring
            · by_cases htyx : ty = tx
              · subst htyx; rw [dist_self, zero_add]
              exfalso
              let q := starPt ix ty hty
              have hqy : q ∈ geodSeg (starPt ix ty hty) (starPt ix tx htx) := by
                rw [hmem_iff, dist_self, zero_add]
              have hqz : q ∈ geodSeg (starPt ix tx htx) (starPt iz tz htz) := by
                rw [hmem_iff, hpt_dist, hpt_dist, hpt_dist, ite_eq_left rfl, ite_eq_right hixz, ite_eq_right hixz,
                  abs_of_nonneg (by linarith)]; ring
              have hqx : q = starPt ix tx htx := Set.mem_singleton_iff.mp (hinter ▸ ⟨hqy, hqz⟩)
              have hd0 : dist q (starPt ix tx htx) = 0 := by rw [hqx, dist_self]
              rw [hpt_dist, ite_eq_left rfl, abs_of_nonpos (by linarith)] at hd0
              exact htyx (by linarith)
        · by_cases hixz : ix = iz
          · subst hixz
            rcases le_total tx tz with hle | hlt
            · rw [hpt_dist, hpt_dist, hpt_dist, ite_eq_right (Ne.symm hixy), ite_eq_left rfl,
                ite_eq_right (Ne.symm hixy), abs_of_nonpos (by linarith)]; ring
            · by_cases htzx : tz = tx
              · subst htzx; rw [dist_self, add_zero]
              exfalso
              let q := starPt ix tz htz
              have hqy : q ∈ geodSeg (starPt iy ty hty) (starPt ix tx htx) := by
                rw [hmem_iff, hpt_dist, hpt_dist, hpt_dist, ite_eq_right (Ne.symm hixy), ite_eq_left rfl,
                  ite_eq_right (Ne.symm hixy), abs_of_nonpos (by linarith)]; ring
              have hqz : q ∈ geodSeg (starPt ix tx htx) (starPt ix tz htz) := by
                rw [hmem_iff, dist_self, add_zero]
              have hqx : q = starPt ix tx htx := Set.mem_singleton_iff.mp (hinter ▸ ⟨hqy, hqz⟩)
              have hd0 : dist q (starPt ix tx htx) = 0 := by rw [hqx, dist_self]
              rw [hpt_dist, ite_eq_left rfl, abs_of_nonpos (by linarith)] at hd0
              exact htzx (by linarith)
          · exfalso
            let q := starPt ix 0 h0
            have hqy : q ∈ geodSeg (starPt iy ty hty) (starPt ix tx htx) := by
              rw [hmem_iff, dist_starPt_center, dist_comm q, dist_starPt_center, hpt_dist, ite_eq_right (Ne.symm hixy)]
            have hqz : q ∈ geodSeg (starPt ix tx htx) (starPt iz tz htz) := by
              rw [hmem_iff, dist_starPt_center, dist_comm q, dist_starPt_center, hpt_dist, ite_eq_right hixz]
            have hqx : q = starPt ix tx htx := Set.mem_singleton_iff.mp (hinter ▸ ⟨hqy, hqz⟩)
            have hd0 : dist q (starPt ix tx htx) = 0 := by rw [hqx, dist_self]
            rw [dist_comm, dist_starPt_center] at hd0
            exact htx0 hd0
  ext w
  simp only [Set.mem_union, hmem_iff]
  constructor
  · rintro (h | h) <;> linarith [dist_triangle y w z, dist_triangle w x z, dist_triangle y x w]
  · intro hwyz
    obtain ⟨c1, hc1⟩ := huniq.1 y x
    obtain ⟨c2, hc2⟩ := huniq.1 x z
    have hc12 := geodPath_concat hc1 hc2 hcol
    have hweq := eq_geodPath_of_dist_add hcat hc12 hwyz
    by_cases hle : dist y w ≤ dist y x
    · left
      simp only [hle, ↓reduceIte] at hweq
      rw [← hmem_iff]
      exact ⟨c1, hc1, dist y w, ⟨dist_nonneg, hle⟩, hweq.symm⟩
    · right
      simp only [hle, ↓reduceIte] at hweq
      rw [← hmem_iff]
      exact ⟨c2, hc2, dist y w - dist y x, ⟨by linarith, by linarith [dist_nonneg (x := w) (y := z)]⟩, hweq.symm⟩

/-- Generic tripod bound: if `K ≥ 0` bounds `edgeSum G (tripodD α ∘ π) ≤ K * M` whenever `Cq ≤ M`,
then `L G ≤ K`. -/
theorem L_le_of_tripod_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℝ} (_hK0 : 0 ≤ K)
    (htrip : ∀ (π : V → Fin 3) (α : Fin 3 → ℝ), (∀ k, 0 ≤ α k) → ∀ M : ℝ,
      Cq (fun u v => tripodD α (π u) (π v)) ≤ M →
      edgeSum G (fun u v => tripodD α (π u) (π v)) ≤ K * M) :
    L G ≤ K := by
  unfold L
  refine Finset.sup'_le _ _ fun π _ => ?_
  set x : ℝ := (crossWeight G π 0 1 : ℝ)
  set y : ℝ := (crossWeight G π 0 2 : ℝ)
  set z : ℝ := (crossWeight G π 1 2 : ℝ)
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := Nat.cast_nonneg _
  have hz0 : 0 ≤ z := Nat.cast_nonneg _
  unfold ω
  dsimp only
  set a := max x (max y z)
  set c := min x (min y z)
  set b := x + y + z - a - c
  split_ifs with hcond
  · have htri : 0 < x ∧ 0 < y ∧ 0 < z ∧
        0 < x * z + y * z - x * y ∧ 0 < x * y + y * z - x * z ∧ 0 < x * y + x * z - y * z := by
      rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
        rcases le_total x z with h3 | h3
      all_goals
        have ha : a = max x (max y z) := rfl
        have hc : c = min x (min y z) := rfl
        have hb : b = x + y + z - a - c := rfl
        simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h1, h2, h3] at ha hc
        rw [ha, hc] at hb hcond
        rw [hb] at hcond
        refine ⟨by nlinarith, by nlinarith, by nlinarith,
          by nlinarith, by nlinarith, by nlinarith⟩
    obtain ⟨hxpos, hypos, hzpos, hd0p, hd1p, hd2p⟩ := htri
    set s : ℝ := x * y + y * z + z * x
    set d0 : ℝ := x * z + y * z - x * y
    set d1 : ℝ := x * y + y * z - x * z
    set d2 : ℝ := x * y + x * z - y * z
    have hspos : 0 < s := by positivity
    let α : Fin 3 → ℝ := ![1 / d0, 1 / d1, 1 / d2]
    have hα : ∀ k, 0 ≤ α k := fun k => by fin_cases k <;> simp [α] <;> positivity
    let M : ℝ := 1 / d0 + 1 / d1 + 1 / d2 - 1 / s
    set E : ℝ := x * (1 / d0 + 1 / d1) + y * (1 / d0 + 1 / d2) + z * (1 / d1 + 1 / d2)
    have hM_eq : M = 4 * x * y * z * E / s ^ 2 := by
      dsimp only [M, E]; field_simp [hd0p.ne', hd1p.ne', hd2p.ne', hspos.ne']
      dsimp only [s, d0, d1, d2]; ring
    have hMpos : 0 < M := by rw [hM_eq]; positivity
    have hCq : Cq (fun u v => tripodD α (π u) (π v)) ≤ M := by
      refine Cq_le_of_quad_le hMpos.le fun w hw => ?_
      rw [quad_pullback_tripod π α hw]
      set W0 := ∑ u with π u = 0, w u
      set W1 := ∑ u with π u = 1, w u
      set W2 := ∑ u with π u = 2, w u
      have hWsum : W0 + W1 + W2 = 1 := by
        have h1 : ∑ k : Fin 3, ∑ u with π u = k, w u = ∑ u : V, w u :=
          Finset.sum_fiberwise_of_maps_to (fun u _ => Finset.mem_univ (π u)) w
        rw [Fin.sum_univ_three] at h1; rw [h1, hw.2]
      have hdiff : M - 4 * (α 0 * W0 * (1 - W0) + α 1 * W1 * (1 - W1) + α 2 * W2 * (1 - W2)) =
          1 / d0 * ((1 - 2 * W0) - d0 / s) ^ 2 +
          1 / d1 * ((1 - 2 * W1) - d1 / s) ^ 2 +
          1 / d2 * ((1 - 2 * W2) - d2 / s) ^ 2 := by
        have hW2 : W2 = 1 - W0 - W1 := by linarith
        have hdsum : d0 + d1 + d2 = s := by dsimp only [s, d0, d1, d2]; ring
        rw [hW2]
        simp only [M, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        field_simp [hd0p.ne', hd1p.ne', hd2p.ne', hspos.ne']; rw [← hdsum]; ring
      have hnn : 0 ≤ 1 / d0 * ((1 - 2 * W0) - d0 / s) ^ 2 +
          1 / d1 * ((1 - 2 * W1) - d1 / s) ^ 2 +
          1 / d2 * ((1 - 2 * W2) - d2 / s) ^ 2 := by positivity
      linarith
    have hprod_le := htrip π α hα M hCq
    have hes : edgeSum G (fun u v => tripodD α (π u) (π v)) = E := by
      rw [edgeSum_pullback_fin3 G π (tripodD_isPseudometric hα)]
      simp [tripodD, α, E]; rfl
    rw [hes, hM_eq] at hprod_le
    have hes_pos : 0 < E := by positivity
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * x * y * z)]
    have h1 : E * s ^ 2 ≤ K * (4 * x * y * z) * E := by
      have hm := mul_le_mul_of_nonneg_right hprod_le (by positivity : (0 : ℝ) ≤ s ^ 2)
      have hmul : K * (4 * x * y * z * E / s ^ 2) * s ^ 2 =
          K * (4 * x * y * z) * E := by field_simp [hspos.ne']
      linarith
    rw [mul_comm E (s ^ 2)] at h1
    exact le_of_mul_le_mul_right h1 hes_pos
  · have hcut : ∀ i : Fin 3,
        (if i = 0 then x + y else if i = 1 then x + z else y + z) ≤ K := by
      intro i
      let α : Fin 3 → ℝ := fun k => if k = i then 1 else 0
      have hα : ∀ k, 0 ≤ α k := fun k => by dsimp only [α]; split_ifs <;> norm_num
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have hCq : Cq (fun u v => tripodD α (π u) (π v)) ≤ 1 := by
        refine Cq_le_of_quad_le (by norm_num) fun w hw => ?_
        rw [quad_pullback_tripod π α hw]
        rcases hcases with rfl | rfl | rfl <;>
          simp only [α, ↓reduceIte,
            show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
            show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
            show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
            zero_mul, one_mul, add_zero, zero_add] <;>
          nlinarith [sq_nonneg (1 - 2 * ∑ u with π u = 0, w u),
            sq_nonneg (1 - 2 * ∑ u with π u = 1, w u),
            sq_nonneg (1 - 2 * ∑ u with π u = 2, w u)]
      have hle := htrip π α hα 1 hCq
      have hes : edgeSum G (fun u v => tripodD α (π u) (π v)) =
          (if i = 0 then x + y else if i = 1 then x + z else y + z) := by
        rw [edgeSum_pullback_fin3 G π (tripodD_isPseudometric hα)]
        rcases hcases with rfl | rfl | rfl <;> simp [tripodD, α] <;> rfl
      rw [hes, mul_one] at hle
      exact hle
    have h0 := hcut 0; have h1 := hcut 1; have h2 := hcut 2
    simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide] at h0 h1 h2
    have hab : a + b = x + y ∨ a + b = x + z ∨ a + b = y + z := by
      rcases min_choice x (min y z) with h | h
      · exact Or.inr (Or.inr (by linarith))
      · rcases min_choice y z with hyz | hyz
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inl (by linarith)
    rcases hab with h | h | h <;> linarith

/-- `L G ≤ kappaTree G`, `L G ≤ kappaHilb G`, and `L G ≤ kappaHyp G` for every finite graph `G`. -/
theorem L_le_kappa_classes {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    L G ≤ kappaTree G ∧ L G ≤ kappaHilb G ∧ L G ≤ kappaHyp G := by
  classical
  have htree_pm : ∀ d : V → V → ℝ, IsTreeConfig d → IsPseudometric d := fun _ ⟨_, _, _, x, hx⟩ =>
    ⟨fun u => by rw [hx, dist_self], fun u v => by rw [hx, hx, dist_comm],
     fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _⟩
  have hhilb_pm : ∀ d : V → V → ℝ, IsHilbConfig d → IsPseudometric d := fun _ ⟨_, _, _, _, x, hx⟩ =>
    ⟨fun u => by rw [hx, dist_self], fun u v => by rw [hx, hx, dist_comm],
     fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _⟩
  have hhyp_pm : ∀ d : V → V → ℝ, IsHypConfig d → IsPseudometric d := fun _ ⟨_, _, x, hx⟩ =>
    ⟨fun u => by rw [hx, dist_self], fun u v => by rw [hx, hx, dist_comm],
     fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _⟩
  have htree_nn : 0 ≤ kappaTree G := kappaOver_nonneg_of G IsTreeConfig htree_pm
  have hhilb_nn : 0 ≤ kappaHilb G := kappaOver_nonneg_of G IsHilbConfig hhilb_pm
  have hhyp_nn : 0 ≤ kappaHyp G := kappaOver_nonneg_of G IsHypConfig hhyp_pm
  have htripod_R2 : ∀ (α : Fin 3 → ℝ), (∀ i, 0 ≤ α i) →
      ∃ f : Fin 3 → EuclideanSpace ℝ (Fin 2), ∀ i j : Fin 3, dist (f i) (f j) = tripodD α i j := by
    intro α hα
    by_cases h01 : α 0 + α 1 = 0
    · have h0 : α 0 = 0 := by linarith [hα 0, hα 1]
      have h1 : α 1 = 0 := by linarith [hα 0, hα 1]
      let f : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i =>
        if i = 2 then WithLp.toLp 2 ![α 2, 0] else 0
      refine ⟨f, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;>
        simp [f, tripodD, h0, h1, EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, sq_abs, Real.sqrt_sq (hα 2)]
    · have hL : 0 < α 0 + α 1 := lt_of_le_of_ne (add_nonneg (hα 0) (hα 1)) (Ne.symm h01)
      obtain ⟨xc, yc, _, hsq1, hsq2⟩ := exists_tri_coords hL
        (by linarith [hα 0, hα 1, hα 2] : α 0 + α 2 ≤ (α 1 + α 2) + (α 0 + α 1))
        (by linarith [hα 0, hα 1, hα 2] : α 1 + α 2 ≤ (α 0 + α 2) + (α 0 + α 1))
        (by linarith [hα 0, hα 1, hα 2] : α 0 + α 1 ≤ (α 0 + α 2) + (α 1 + α 2))
      let f : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i =>
        match i with
        | ⟨0, _⟩ => WithLp.toLp 2 ![0, 0]
        | ⟨1, _⟩ => WithLp.toLp 2 ![α 0 + α 1, 0]
        | ⟨2, _⟩ => WithLp.toLp 2 ![xc, yc]
      refine ⟨f, fun i j => ?_⟩
      have h01' : dist (f 0) (f 1) = α 0 + α 1 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
        simp [f, abs_of_pos hL, Real.sqrt_sq (le_of_lt hL)]
      have h02' : dist (f 0) (f 2) = α 0 + α 2 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
        simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, zero_sub, abs_neg, sq_abs]
        rw [hsq1, Real.sqrt_sq (add_nonneg (hα 0) (hα 2))]
      have h12' : dist (f 1) (f 2) = α 1 + α 2 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
        simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
        have hsub : (α 0 + α 1 - xc) ^ 2 + (0 - yc) ^ 2 = (xc - (α 0 + α 1)) ^ 2 + yc ^ 2 := by ring
        rw [hsub, hsq2, Real.sqrt_sq (add_nonneg (hα 1) (hα 2))]
      fin_cases i <;> fin_cases j <;> simp [tripodD]
      · exact h01'
      · exact h02'
      · rw [dist_comm, h01']; ring
      · exact h12'
      · rw [dist_comm, h02']; ring
      · rw [dist_comm, h12']; ring
  refine ⟨?_, ?_, ?_⟩
  · refine L_le_of_tripod_bound G htree_nn fun π α hα M hCq => ?_
    let R : ℝ := α 0 + α 1 + α 2 + 1
    have hR_pos : 0 < R := by linarith [hα 0, hα 1, hα 2]
    have hα_le : ∀ i : Fin 3, α i ∈ Icc (0 : ℝ) R := fun i =>
      ⟨hα i, by fin_cases i <;> dsimp [R] <;> linarith [hα 0, hα 1, hα 2]⟩
    have hcfg : IsTreeConfig (fun u v => tripodD α (π u) (π v)) := by
      refine ⟨metricStar 3 R, inferInstance, metricStar_isRTree 3 hR_pos,
        fun v => starPt (π v) (α (π v)) (hα_le (π v)), fun u v => ?_⟩
      rw [dist_starPt' _ _ _ _ (hα_le _) (hα_le _)]
      dsimp only [tripodD]; by_cases h : π u = π v <;> simp [h]
    exact (edgeSum_le_kappaOver_of G IsTreeConfig htree_pm hcfg).trans
      (mul_le_mul_of_nonneg_left hCq htree_nn)
  · refine L_le_of_tripod_bound G hhilb_nn fun π α hα M hCq => ?_
    obtain ⟨f, hf⟩ := htripod_R2 α hα
    have hcfg : IsHilbConfig (fun u v => tripodD α (π u) (π v)) :=
      ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance,
       fun v => f (π v), fun u v => (hf (π u) (π v)).symm⟩
    exact (edgeSum_le_kappaOver_of G IsHilbConfig hhilb_pm hcfg).trans
      (mul_le_mul_of_nonneg_left hCq hhilb_nn)
  · refine L_le_of_tripod_bound G hhyp_nn fun π α hα M hCq => ?_
    let d : V → V → ℝ := fun u v => tripodD α (π u) (π v)
    obtain ⟨f, hf⟩ := htripod_R2 α hα
    let Bnorm : ℝ := ‖f 0‖ + ‖f 1‖ + ‖f 2‖ + 1
    have hB_pos : 0 < Bnorm := by positivity
    let g : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i => Bnorm⁻¹ • f i
    have hg_le1 : ∀ i : Fin 3, ‖g i‖ ≤ 1 := fun i => by
      dsimp only [g]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB_pos),
        inv_mul_le_iff₀ hB_pos, mul_one]
      fin_cases i <;> dsimp [Bnorm] <;> linarith [norm_nonneg (f 0), norm_nonneg (f 1), norm_nonneg (f 2)]
    have hg_dist : ∀ u v : V, ‖g (π u) - g (π v)‖ = d u v / Bnorm := fun u v => by
      dsimp only [g, d]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB_pos),
        ← dist_eq_norm, hf (π u) (π v), inv_mul_eq_div]
    refine le_of_forall_pos_le_add fun η hη => ?_
    set Ecard : ℝ := (G.edgeFinset.card : ℝ) + 1
    let c : ℝ := min 1 (η / (10 * Bnorm * Ecard + 20 * Bnorm * kappaHyp G + 1))
    have hc0 : 0 < c := lt_min (by norm_num) (div_pos hη (by positivity))
    have hc1 : c ≤ 1 := min_le_left _ _
    let x_c : V → HypSpace 2 := fun v => hypExp (c • g (π v))
    let dc : V → V → ℝ := fun u v => dist (x_c u) (x_c v)
    have hdc_approx : ∀ u v : V, |Bnorm * (dc u v / c) - d u v| ≤ 10 * Bnorm * c := fun u v => by
      have h1 := hypDist_exp_scale_bound hc0 hc1 (g (π u)) (g (π v)) (hg_le1 _) (hg_le1 _)
      rw [hg_dist u v] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hB_pos)
      have hL : Bnorm * |dc u v / c - d u v / Bnorm| = |Bnorm * (dc u v / c) - d u v| := by
        calc Bnorm * |dc u v / c - d u v / Bnorm|
            = |Bnorm| * |dc u v / c - d u v / Bnorm| := by rw [abs_of_pos hB_pos]
          _ = |Bnorm * (dc u v / c - d u v / Bnorm)| := (abs_mul _ _).symm
          _ = |Bnorm * (dc u v / c) - d u v| := by rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hB_pos)]
      rw [hL] at hmul; linarith
    have hES_lb : edgeSum G d - 10 * Bnorm * c * Ecard ≤ Bnorm / c * edgeSum G dc := by
      have hscale : Bnorm / c * edgeSum G dc = edgeSum G (fun u v => Bnorm * (dc u v / c)) := by
        unfold edgeSum; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        induction e using Sym2.ind with | h u v => simp only [Sym2.lift_mk]; ring
      rw [hscale]
      have hdiff : edgeSum G d - edgeSum G (fun u v => Bnorm * (dc u v / c)) ≤ 10 * Bnorm * c * Ecard := by
        unfold edgeSum; rw [← Finset.sum_sub_distrib]
        calc ∑ e ∈ G.edgeFinset, _
            ≤ ∑ _e ∈ G.edgeFinset, (10 * Bnorm * c) := by
              refine Finset.sum_le_sum fun e _ => ?_
              induction e using Sym2.ind with
              | h u v =>
                simp only [Sym2.lift_mk]
                have h1 := (abs_le.mp (hdc_approx u v)).1
                have h2 := (abs_le.mp (hdc_approx v u)).1
                linarith
          _ = (G.edgeFinset.card : ℝ) * (10 * Bnorm * c) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 10 * Bnorm * c * Ecard := by dsimp [Ecard]; nlinarith [mul_pos hB_pos hc0]
      linarith
    have hCq_ub : Bnorm / c * Cq dc ≤ M + 20 * Bnorm * c := by
      have hCq_d_nn : 0 ≤ Cq d := Cq_nonneg fun u v => (tripodD_isPseudometric hα).nonneg (π u) (π v)
      have hM_nn : 0 ≤ M := hCq_d_nn.trans hCq
      have h1 : Cq (fun u v => (Bnorm / c) * dc u v) ≤ M + 20 * Bnorm * c := by
        refine Cq_le_of_quad_le (by positivity) fun w hw => ?_
        have hq_le : 2 * ∑ u, ∑ v, w u * w v * d u v ≤ M := (le_Cq d hw).trans hCq
        have hdiff_q : ∑ u, ∑ v, w u * w v * ((Bnorm / c) * dc u v - d u v) ≤ 10 * Bnorm * c := by
          calc ∑ u, ∑ v, w u * w v * ((Bnorm / c) * dc u v - d u v)
              ≤ ∑ u, ∑ v, w u * w v * (10 * Bnorm * c) :=
                Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
                  mul_le_mul_of_nonneg_left
                    ((le_abs_self _).trans (by
                      have h1 : Bnorm / c * dc u v = Bnorm * (dc u v / c) := by ring
                      rw [h1]; exact hdc_approx u v))
                    (mul_nonneg (hw.1 u) (hw.1 v))
            _ = (∑ u, w u) * (∑ v, w v) * (10 * Bnorm * c) := by
                rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum, Finset.sum_mul]
            _ = 10 * Bnorm * c := by rw [hw.2]; ring
        have hrew : ∑ u, ∑ v, w u * w v * ((Bnorm / c) * dc u v) - ∑ u, ∑ v, w u * w v * d u v =
            ∑ u, ∑ v, w u * w v * ((Bnorm / c) * dc u v - d u v) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun u _ => by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ => by ring
        linarith
      rw [Cq_smul_nonneg (by positivity : 0 ≤ Bnorm / c)] at h1
      exact h1
    have hhyp_bd : Bnorm / c * edgeSum G dc ≤ kappaHyp G * (Bnorm / c * Cq dc) := by
      have h1 : edgeSum G dc ≤ kappaHyp G * Cq dc :=
        edgeSum_le_kappaOver_of G IsHypConfig hhyp_pm ⟨2, le_refl 2, x_c, fun _ _ => rfl⟩
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (le_of_lt hB_pos) (le_of_lt hc0))
      linarith
    have hc_err : (10 * Bnorm * Ecard + 20 * Bnorm * kappaHyp G) * c ≤ η := by
      have h1 : c ≤ η / (10 * Bnorm * Ecard + 20 * Bnorm * kappaHyp G + 1) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity : 0 < 10 * Bnorm * Ecard + 20 * Bnorm * kappaHyp G + 1)).mp h1
      nlinarith
    have hcomb := hES_lb.trans (hhyp_bd.trans (mul_le_mul_of_nonneg_left hCq_ub hhyp_nn))
    change edgeSum G d ≤ kappaHyp G * M + η
    linarith

/-! ## Greedy 3-bin coarsening: `(v) ⇒ (vi)` -/

theorem greedy_three_bin_coarsening {r s : ℕ} (hs : Odd s) (k : Fin r → ℕ)
    (hsum : ∑ i : Fin r, k i = s) (hub : ∀ i, 2 * k i < s) :
    ∃ assign : Fin r → Fin 3, ∀ c : Fin 3,
      let m := ∑ i ∈ Finset.univ.filter (fun i => assign i = c), k i
      1 ≤ m ∧ 2 * m < s := by
  classical
  let rel : Fin r → Fin r → Prop := fun i j => k j < k i ∨ (k j = k i ∧ i.1 ≤ j.1)
  have _ : Std.Total rel := ⟨fun i j => by
    dsimp [rel]; rcases lt_trichotomy (k j) (k i) with h | h | h
    · left; exact Or.inl h
    · rcases le_total i.1 j.1 with h' | h'; left; exact Or.inr ⟨h, h'⟩; right; exact Or.inr ⟨h.symm, h'⟩
    · right; exact Or.inl h⟩
  have _ : IsTrans (Fin r) rel := ⟨fun a b c hab hbc => by
    dsimp [rel] at hab hbc ⊢
    rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h2.trans h1, le_trans h1' h2'⟩⟩
  have _ : Std.Antisymm rel := ⟨fun i j hij hji => by
    dsimp [rel] at hij hji
    rcases hij with h1 | ⟨_, h1'⟩ <;> rcases hji with h2 | ⟨_, h2'⟩ <;>
      exact Fin.ext (by omega)⟩
  let L : List (Fin r) := (Finset.univ : Finset (Fin r)).sort rel
  have hL_nodup : L.Nodup := Finset.sort_nodup Finset.univ rel
  have hL_mem : ∀ i : Fin r, i ∈ L := fun i => (Finset.mem_sort rel).mpr (Finset.mem_univ i)
  have hL_sorted : L.Pairwise (fun i j => k j ≤ k i) :=
    (Finset.pairwise_sort Finset.univ rel).imp fun {i j} h => by
      dsimp [rel] at h; rcases h with h | ⟨h, _⟩ <;> omega
  have hgreedy : ∀ (l : List (Fin r)),
      l.Nodup → l.Pairwise (fun i j => k j ≤ k i) →
      (l.map k).sum ≤ s → (∀ i ∈ l, 2 * k i < s) →
      ∃ bin : Fin r → Fin 3, ∀ c : Fin 3,
        2 * ((l.filter (fun i => bin i == c)).map k).sum < s := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ _ _ _
      refine ⟨fun _ => 0, fun c => by simp; obtain ⟨m, rfl⟩ := hs; omega⟩
    | append_singleton l j ih =>
      intro hnd hpw hle hub_l
      have hnd_l : l.Nodup := (List.nodup_append.mp hnd).1
      have hj_not : j ∉ l := fun h => (List.nodup_append.mp hnd).2.2 j h j (List.mem_singleton.mpr rfl) rfl
      have hpw_l : l.Pairwise (fun a b => k b ≤ k a) := (List.pairwise_append.mp hpw).1
      have hge_j : ∀ i ∈ l, k j ≤ k i := fun i hi =>
        (List.pairwise_append.mp hpw).2.2 i hi j (List.mem_singleton.mpr rfl)
      have hsum_eq : ((l ++ [j]).map k).sum = (l.map k).sum + k j := by simp
      obtain ⟨bin, hbin⟩ := ih hnd_l hpw_l (by omega) (fun i hi => hub_l i (List.mem_append_left _ hi))
      let B : Fin 3 → ℕ := fun c => ((l.filter (fun i => bin i == c)).map k).sum
      obtain ⟨c0, -, hc0_min⟩ := Finset.univ.exists_min_image B Finset.univ_nonempty
      have hB_sum : B 0 + B 1 + B 2 = (l.map k).sum := by
        have hpart : ∀ (m : List (Fin r)),
            ((m.filter (fun i => bin i == 0)).map k).sum +
            ((m.filter (fun i => bin i == 1)).map k).sum +
            ((m.filter (fun i => bin i == 2)).map k).sum = (m.map k).sum := by
          intro m; induction m with
          | nil => simp
          | cons a t iht =>
            have hcases : bin a = 0 ∨ bin a = 1 ∨ bin a = 2 := by
              obtain ⟨v, hv⟩ := bin a; interval_cases v <;> simp
            rcases hcases with h | h | h <;> simp [h] <;> omega
        exact hpart l
      have hnew_lt : 2 * (B c0 + k j) < s := by
        by_cases hB0 : B c0 = 0
        · rw [hB0, zero_add]; exact hub_l j (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        · have hkj_le : k j ≤ B c0 := by
            have hne : ∃ i, i ∈ l.filter (fun i => bin i == c0) := by
              cases h : l.filter (fun i => bin i == c0) with
              | nil => exact absurd (by dsimp [B]; rw [h]; simp) hB0
              | cons i t => exact ⟨i, by simp⟩
            obtain ⟨i, hi⟩ := hne
            have hi_l : i ∈ l := (List.mem_filter.mp hi).1
            have hki_le : k i ≤ B c0 := List.le_sum_of_mem (List.mem_map_of_mem hi)
            exact (hge_j i hi_l).trans hki_le
          have h3B : 3 * B c0 ≤ (l.map k).sum := by
            have h0 := hc0_min 0 (Finset.mem_univ 0)
            have h1 := hc0_min 1 (Finset.mem_univ 1)
            have h2 := hc0_min 2 (Finset.mem_univ 2)
            omega
          obtain ⟨m, hm⟩ := hs
          omega
      let bin' : Fin r → Fin 3 := fun i => if i = j then c0 else bin i
      refine ⟨bin', fun c => ?_⟩
      have hfl : (l ++ [j]).filter (fun i => bin' i == c) =
          l.filter (fun i => bin i == c) ++ (if c0 = c then [j] else []) := by
        rw [List.filter_append]
        congr 1
        · refine List.filter_congr fun i hi => ?_
          have hij : i ≠ j := fun h => hj_not (h ▸ hi)
          simp [bin', hij]
        · by_cases hcc : c0 = c <;> simp [bin', hcc]
      rw [hfl, List.map_append, List.sum_append]
      by_cases hcc : c0 = c
      · subst hcc; simp only [↓reduceIte, List.map_singleton, List.sum_singleton]; exact hnew_lt
      · simp only [hcc, ↓reduceIte, List.map_nil, List.sum_nil, add_zero]; exact hbin c
  have hL_sum : (L.map k).sum = s := by
    have h1 : (L.map k).sum = ∑ i ∈ L.toFinset, k i := (List.sum_toFinset k hL_nodup).symm
    have h2 : L.toFinset = Finset.univ := by ext i; simp [hL_mem i]
    rw [h1, h2, hsum]
  obtain ⟨bin, hbin⟩ := hgreedy L hL_nodup hL_sorted (le_of_eq hL_sum) (fun i _ => hub i)
  refine ⟨bin, fun c => ?_⟩
  have hsum_c : ∀ c' : Fin 3,
      ((L.filter (fun i => bin i == c')).map k).sum =
      ∑ i ∈ Finset.univ.filter (fun i => bin i = c'), k i := fun c' => by
    have hnd_c : (L.filter (fun i => bin i == c')).Nodup := hL_nodup.filter _
    rw [← List.sum_toFinset k hnd_c]
    congr 1; ext i; simp [hL_mem i]
  have hlt_c : ∀ c' : Fin 3, 2 * (∑ i ∈ Finset.univ.filter (fun i => bin i = c'), k i) < s := fun c' => by
    rw [← hsum_c c']; exact hbin c'
  have htot : ∑ c' : Fin 3, (∑ i ∈ Finset.univ.filter (fun i => bin i = c'), k i) = s := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _), hsum]
  rw [Fin.sum_univ_three] at htot
  refine ⟨?_, hlt_c c⟩
  have h0 := hlt_c 0; have h1 := hlt_c 1; have h2 := hlt_c 2
  have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 := by obtain ⟨v, hv⟩ := c; interval_cases v <;> simp
  rcases hc_cases with rfl | rfl | rfl <;> omega

/-! ## Theorem 1.2 Part (1): Strict-negative-type `K_s`-converse -/

theorem theorem_ks_strictNegType_part1 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset (Finset V)) (s : ℕ)
    (hnoiso : HasNoIsolated G) (hT : IsCliquePartition G T s) (hTne : T.Nonempty)
    (hs3 : 3 ≤ s) (hsodd : Odd s)
    (Y : Type) [MetricSpace Y] [DecidableEq Y] (hY : IsStrictNegType Y) (f : V → Y) :
    let d : V → V → ℝ := fun u v => dist (f u) (f v)
    d ≠ 0 → edgeSum G d = (s : ℝ) ^ 2 / 4 * (T.card : ℝ) * Cq d →
    let S : Finset Y := Finset.univ.image f
    3 ≤ S.card ∧ S.card ≤ s ∧
    (∀ Q₁ ∈ T, ∀ Q₂ ∈ T, ∀ p ∈ S,
      (Q₁.filter (fun v => f v = p)).card = (Q₂.filter (fun v => f v = p)).card) ∧
    (∀ Q ∈ T, ∀ p ∈ S,
      1 ≤ (Q.filter (fun v => f v = p)).card ∧ 2 * (Q.filter (fun v => f v = p)).card < s) := by
  classical
  intro d hd_ne hES S
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hd_pseudo : IsPseudometric d :=
    ⟨fun u => dist_self (f u), fun u v => dist_comm (f u) (f v), fun u v w => dist_triangle (f u) (f v) (f w)⟩
  have hCq_pos : 0 < Cq d := by
    have hex : ∃ u v : V, 0 < d u v := by
      by_contra hall; push Not at hall
      apply hd_ne; funext u v
      exact le_antisymm (hall u v) dist_nonneg
    obtain ⟨u, v, huv⟩ := hex
    exact lt_of_lt_of_le huv (dist_le_Cq hd_pseudo u v)
  let μ : Finset V → V → ℝ := fun Q v => if v ∈ Q then 1 / (s : ℝ) else 0
  have hμ_prob : ∀ Q ∈ T, μ Q ∈ probVec V := fun Q hQ => by
    refine ⟨fun v => by dsimp [μ]; split_ifs; positivity; rfl, ?_⟩
    dsimp only [μ]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, hT.card_eq Q hQ]
    field_simp [ne_of_gt hs_pos]
  have hQ_quad : ∀ Q ∈ T,
      2 * ∑ u : V, ∑ v : V, μ Q u * μ Q v * d u v =
      (4 / (s : ℝ) ^ 2) * ∑ e ∈ triEdges Q,
        Sym2.lift ⟨fun u v => (d u v + d v u) / 2, fun _ _ => by ring⟩ e := by
    intro Q _
    have h1 : ∑ u : V, ∑ v : V, μ Q u * μ Q v * d u v =
        (1 / (s : ℝ) ^ 2) * ∑ u ∈ Q, ∑ v ∈ Q, d u v := by
      rw [← Finset.sum_subset (Finset.subset_univ Q)]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [← Finset.sum_subset (Finset.subset_univ Q), Finset.mul_sum]
        · refine Finset.sum_congr rfl fun v hv => by simp only [μ, hu, hv, ↓reduceIte]; ring
        · intro v _ hnv; simp [μ, hnv]
      · intro u _ hnu; exact Finset.sum_eq_zero fun v _ => by simp [μ, hnu]
    have h2 : ∑ u ∈ Q, ∑ v ∈ Q, d u v =
        2 * ∑ e ∈ triEdges Q,
          Sym2.lift ⟨fun u v => (d u v + d v u) / 2, fun _ _ => by ring⟩ e := by
      have hdiag : ∑ u ∈ Q, ∑ v ∈ Q, d u v = ∑ p ∈ (Q ×ˢ Q).filter (fun p => p.1 ≠ p.2), d p.1 p.2 := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        by_cases h : u = v
        · subst h; simp [hd_pseudo.self_eq_zero]
        · simp [h]
      rw [hdiag]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := (Q ×ˢ Q).filter (fun p => p.1 ≠ p.2))
        (t := triEdges Q) (g := fun p : V × V => s(p.1, p.2))
        (f := fun p : V × V => d p.1 p.2) (fun p hp => by
          have ⟨hp1, hne⟩ := Finset.mem_filter.mp hp
          have ⟨h1', h2'⟩ := Finset.mem_product.mp hp1
          exact mem_triEdges.mpr ⟨h1', h2', hne⟩)
      rw [← hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      induction e using Sym2.ind with
      | h a b =>
        obtain ⟨haQ, hbQ, hab⟩ := mem_triEdges.mp he
        have hfiber : ((Q ×ˢ Q).filter (fun p => p.1 ≠ p.2)).filter (fun p => s(p.1, p.2) = s(a, b)) =
            {(a, b), (b, a)} := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
          constructor
          · rintro ⟨⟨⟨_, _⟩, _⟩, h⟩; exact h
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨⟨haQ, hbQ⟩, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨⟨hbQ, haQ⟩, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [hfiber, Finset.sum_pair (fun h => hab (Prod.mk.inj h).1), Sym2.lift_mk]; ring
    rw [h1, h2]; ring
  have hQ_le : ∀ Q ∈ T, 2 * ∑ u : V, ∑ v : V, μ Q u * μ Q v * d u v ≤ Cq d := fun Q hQ =>
    le_Cq d (hμ_prob Q hQ)
  have hQ_sum : ∑ Q ∈ T, (2 * ∑ u : V, ∑ v : V, μ Q u * μ Q v * d u v) = (T.card : ℝ) * Cq d := by
    rw [Finset.sum_congr rfl hQ_quad, ← Finset.mul_sum, ← sum_edgeFinset_clique hT]
    change (4 / (s : ℝ) ^ 2) * edgeSum G d = _
    rw [hES]; field_simp [ne_of_gt hs_pos]
  have hQ_eq : ∀ Q ∈ T, 2 * ∑ u : V, ∑ v : V, μ Q u * μ Q v * d u v = Cq d := by
    intro Q hQ
    have hsum0 : ∑ Q' ∈ T, (Cq d - 2 * ∑ u : V, ∑ v : V, μ Q' u * μ Q' v * d u v) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hQ_sum, sub_self]
    have hle0 : Cq d - 2 * ∑ u : V, ∑ v : V, μ Q u * μ Q v * d u v ≤ 0 :=
      hsum0 ▸ Finset.single_le_sum (fun Q' hQ' => sub_nonneg.mpr (hQ_le Q' hQ')) hQ
    linarith [hQ_le Q hQ]
  have hfirst_order : ∀ Q ∈ T, ∀ ν ∈ probVec V,
      2 * ∑ u : V, ∑ v : V, μ Q u * ν v * d u v ≤ Cq d := by
    intro Q hQ ν hν
    let B := ∑ u : V, ∑ v : V, (ν u - μ Q u) * (ν v - μ Q v) * d u v
    have hB_abs : 0 ≤ 2 * |B| := by positivity
    have hkey : 0 ≤ 2 * (Cq d - 2 * ∑ u : V, ∑ v : V, μ Q u * ν v * d u v) := by
      refine nonneg_of_forall_pos_add_mul (C := 2 * |B|) hB_abs fun ε hε0 hε1 => ?_
      let lam : V → ℝ := fun u => (1 - ε) * μ Q u + ε * ν u
      have hlam : lam ∈ probVec V := by
        refine ⟨fun u => add_nonneg (mul_nonneg (by linarith) ((hμ_prob Q hQ).1 u))
          (mul_nonneg (le_of_lt hε0) (hν.1 u)), ?_⟩
        dsimp only [lam]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (hμ_prob Q hQ).2, hν.2]; ring
      have hle := le_Cq d hlam
      have hexp : 2 * ∑ u : V, ∑ v : V, lam u * lam v * d u v =
          Cq d + 2 * ε * (2 * ∑ u, ∑ v, μ Q u * ν v * d u v - Cq d) + 2 * ε ^ 2 * B := by
        have h1 : ∀ u v : V, lam u * lam v * d u v =
            μ Q u * μ Q v * d u v +
            ε * (μ Q u * (ν v - μ Q v) * d u v) +
            ε * ((ν u - μ Q u) * μ Q v * d u v) +
            ε ^ 2 * ((ν u - μ Q u) * (ν v - μ Q v) * d u v) := fun u v => by dsimp [lam]; ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hsym_cross : ∑ u : V, ∑ v : V, (ν u - μ Q u) * μ Q v * d u v =
            ∑ u : V, ∑ v : V, μ Q u * (ν v - μ Q v) * d u v := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
            rw [hd_pseudo.symm v u]; ring
        have hsub_cross : ∑ u : V, ∑ v : V, μ Q u * (ν v - μ Q v) * d u v =
            (∑ u, ∑ v, μ Q u * ν v * d u v) - (∑ u, ∑ v, μ Q u * μ Q v * d u v) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ => by ring
        have hQ2 := hQ_eq Q hQ
        dsimp only [B]
        rw [hsym_cross, hsub_cross]; nlinarith
      have hε_ineq : 0 ≤ ε * (2 * (Cq d - 2 * ∑ u, ∑ v, μ Q u * ν v * d u v) + ε * (2 * |B|)) := by
        have hB_le : -|B| ≤ B := neg_abs_le B
        have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
        nlinarith
      exact nonneg_of_mul_nonneg_right hε_ineq hε0
    linarith
  have hmult_eq : ∀ Q₁ ∈ T, ∀ Q₂ ∈ T, ∀ p ∈ S,
      (Q₁.filter (fun v => f v = p)).card = (Q₂.filter (fun v => f v = p)).card := by
    intro Q₁ hQ₁ Q₂ hQ₂
    let w : Y → ℝ := fun p =>
      ((Q₁.filter (fun v => f v = p)).card : ℝ) / (s : ℝ) -
      ((Q₂.filter (fun v => f v = p)).card : ℝ) / (s : ℝ)
    have hpush : ∀ Q ∈ T, ∀ g : Y → ℝ,
        ∑ u : V, μ Q u * g (f u) = ∑ p ∈ S, (((Q.filter (fun v => f v = p)).card : ℝ) / (s : ℝ)) * g p := by
      intro Q _ g
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Q) (t := S) (g := f)
        (f := fun u => (1 / (s : ℝ)) * g (f u)) (fun u _ => Finset.mem_image_of_mem f (Finset.mem_univ u))
      have hL : ∑ u : V, μ Q u * g (f u) = ∑ u ∈ Q, (1 / (s : ℝ)) * g (f u) := by
        rw [← Finset.sum_subset (Finset.subset_univ Q)]
        · refine Finset.sum_congr rfl fun u hu => by simp [μ, hu]
        · intro u _ hnu; simp [μ, hnu]
      rw [hL, ← hfib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2],
        Finset.sum_const, nsmul_eq_mul]; ring
    have hw_sum : ∑ p ∈ S, w p = 0 := by
      have h1 := hpush Q₁ hQ₁ (fun _ => 1)
      have h2 := hpush Q₂ hQ₂ (fun _ => 1)
      simp only [mul_one] at h1 h2
      rw [(hμ_prob Q₁ hQ₁).2] at h1
      rw [(hμ_prob Q₂ hQ₂).2] at h2
      dsimp only [w]; rw [Finset.sum_sub_distrib]; linarith
    have hquad_w : ∑ p ∈ S, ∑ q ∈ S, w p * w q * dist p q =
        (∑ u, ∑ v, μ Q₁ u * μ Q₁ v * d u v) + (∑ u, ∑ v, μ Q₂ u * μ Q₂ v * d u v) -
        2 * ∑ u, ∑ v, μ Q₁ u * μ Q₂ v * d u v := by
      have hbi : ∀ A ∈ T, ∀ B ∈ T,
          ∑ p ∈ S, ∑ q ∈ S, (((A.filter (fun v => f v = p)).card : ℝ) / (s : ℝ)) *
            (((B.filter (fun v => f v = q)).card : ℝ) / (s : ℝ)) * dist p q =
          ∑ u : V, ∑ v : V, μ A u * μ B v * d u v := by
        intro A hA B hB
        have h1 : ∀ u : V, ∑ v : V, μ A u * μ B v * d u v =
            μ A u * ∑ q ∈ S, (((B.filter (fun v => f v = q)).card : ℝ) / (s : ℝ)) * dist (f u) q := by
          intro u
          rw [← hpush B hB (fun q => dist (f u) q), Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by dsimp [d]; ring
        simp_rw [h1]
        rw [hpush A hA (fun p => ∑ q ∈ S, (((B.filter (fun v => f v = q)).card : ℝ) / (s : ℝ)) * dist p q)]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      have hexp : ∑ p ∈ S, ∑ q ∈ S, w p * w q * dist p q =
          (∑ p ∈ S, ∑ q ∈ S, (((Q₁.filter (fun v => f v = p)).card : ℝ) / (s : ℝ)) *
            (((Q₁.filter (fun v => f v = q)).card : ℝ) / (s : ℝ)) * dist p q) +
          (∑ p ∈ S, ∑ q ∈ S, (((Q₂.filter (fun v => f v = p)).card : ℝ) / (s : ℝ)) *
            (((Q₂.filter (fun v => f v = q)).card : ℝ) / (s : ℝ)) * dist p q) -
          2 * ∑ p ∈ S, ∑ q ∈ S, (((Q₁.filter (fun v => f v = p)).card : ℝ) / (s : ℝ)) *
            (((Q₂.filter (fun v => f v = q)).card : ℝ) / (s : ℝ)) * dist p q := by
        have hsym : ∑ p ∈ S, ∑ q ∈ S, (((Q₂.filter (fun v => f v = p)).card : ℝ) / (s : ℝ)) *
            (((Q₁.filter (fun v => f v = q)).card : ℝ) / (s : ℝ)) * dist p q =
            ∑ p ∈ S, ∑ q ∈ S, (((Q₁.filter (fun v => f v = p)).card : ℝ) / (s : ℝ)) *
            (((Q₂.filter (fun v => f v = q)).card : ℝ) / (s : ℝ)) * dist p q := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [dist_comm]; ring
        have hsplit : ∀ p q : Y, w p * w q * dist p q =
            (((Q₁.filter (fun v => f v = p)).card : ℝ) / (s : ℝ)) * (((Q₁.filter (fun v => f v = q)).card : ℝ) / (s : ℝ)) * dist p q +
            (((Q₂.filter (fun v => f v = p)).card : ℝ) / (s : ℝ)) * (((Q₂.filter (fun v => f v = q)).card : ℝ) / (s : ℝ)) * dist p q -
            (((Q₁.filter (fun v => f v = p)).card : ℝ) / (s : ℝ)) * (((Q₂.filter (fun v => f v = q)).card : ℝ) / (s : ℝ)) * dist p q -
            (((Q₂.filter (fun v => f v = p)).card : ℝ) / (s : ℝ)) * (((Q₁.filter (fun v => f v = q)).card : ℝ) / (s : ℝ)) * dist p q :=
          fun p q => by dsimp only [w]; ring
        simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        linarith
      rw [hexp, hbi Q₁ hQ₁ Q₁ hQ₁, hbi Q₂ hQ₂ Q₂ hQ₂, hbi Q₁ hQ₁ Q₂ hQ₂]
    have hge0 : 0 ≤ ∑ p ∈ S, ∑ q ∈ S, w p * w q * dist p q := by
      rw [hquad_w]
      have h1 := hQ_eq Q₁ hQ₁
      have h2 := hQ_eq Q₂ hQ₂
      have h12 := hfirst_order Q₁ hQ₁ (μ Q₂) (hμ_prob Q₂ hQ₂)
      linarith
    obtain ⟨hle0, heq0⟩ := hY S w hw_sum
    have hw0 := heq0 (le_antisymm hle0 hge0)
    intro p hp
    have hwp := hw0 p hp
    dsimp only [w] at hwp
    have hcast : ((Q₁.filter (fun v => f v = p)).card : ℝ) = ((Q₂.filter (fun v => f v = p)).card : ℝ) := by
      rw [← sub_div] at hwp
      have hsub0 := (div_eq_zero_iff.mp hwp).resolve_right (ne_of_gt hs_pos)
      linarith
    exact_mod_cast hcast
  have hmult_bds : ∀ Q ∈ T, ∀ p ∈ S,
      1 ≤ (Q.filter (fun v => f v = p)).card ∧ 2 * (Q.filter (fun v => f v = p)).card < s := by
    intro Q hQ p hp
    obtain ⟨v0, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨w0, hadj⟩ := hnoiso v0
    obtain ⟨Q0, ⟨hQ0T, hv0Q0, _⟩, -⟩ := hT.existsUnique v0 w0 hadj
    have hge1 : 1 ≤ (Q.filter (fun v => f v = f v0)).card := by
      rw [hmult_eq Q hQ Q0 hQ0T (f v0) (Finset.mem_image_of_mem f (Finset.mem_univ v0))]
      exact Finset.card_pos.mpr ⟨v0, Finset.mem_filter.mpr ⟨hv0Q0, rfl⟩⟩
    have hrow_le : ∀ v : V, 2 * ∑ u : V, μ Q u * d u v ≤ Cq d := fun v => by
      let δv : V → ℝ := fun z => if z = v then 1 else 0
      have hδv : δv ∈ probVec V := ⟨fun z => by dsimp [δv]; split_ifs <;> norm_num, by simp [δv]⟩
      have h1 := hfirst_order Q hQ δv hδv
      have h2 : ∑ u : V, ∑ z : V, μ Q u * δv z * d u z = ∑ u : V, μ Q u * d u v := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single v]
        · simp [δv]
        · intro z _ hzv; simp [δv, hzv]
        · intro h; exact absurd (Finset.mem_univ v) h
      rwa [h2] at h1
    obtain ⟨vQ, hvQ⟩ := Finset.card_pos.mp (by omega : 0 < (Q.filter (fun v => f v = f v0)).card)
    have ⟨hvQ_mem, hvQ_eq⟩ := Finset.mem_filter.mp hvQ
    have hrow_eq : 2 * ∑ u : V, μ Q u * d u vQ = Cq d := by
      have hsum0 : ∑ v ∈ Q, (Cq d - 2 * ∑ u : V, μ Q u * d u v) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hT.card_eq Q hQ]
        have h1 : ∑ v ∈ Q, (2 * ∑ u : V, μ Q u * d u v) =
            (s : ℝ) * (2 * ∑ u : V, ∑ v : V, μ Q u * μ Q v * d u v) := by
          have hsw : ∑ u : V, ∑ v : V, μ Q u * μ Q v * d u v =
              (1 / (s : ℝ)) * ∑ v ∈ Q, ∑ u : V, μ Q u * d u v := by
            rw [Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ Q)]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v hv => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by simp only [μ, hv, ↓reduceIte]; ring
            · intro v _ hnv; exact Finset.sum_eq_zero fun u _ => by simp [μ, hnv]
          rw [← Finset.mul_sum, hsw]; field_simp [ne_of_gt hs_pos]
        rw [h1, hQ_eq Q hQ]; ring
      have hle0 : Cq d - 2 * ∑ u : V, μ Q u * d u vQ ≤ 0 :=
        hsum0 ▸ Finset.single_le_sum (fun v _ => sub_nonneg.mpr (hrow_le v)) hvQ_mem
      linarith [hrow_le vQ]
    have hrow_ub : 2 * ∑ u : V, μ Q u * d u vQ ≤
        2 * (((s : ℝ) - ((Q.filter (fun v => f v = f v0)).card : ℝ)) / (s : ℝ)) * Cq d := by
      have h1 : ∑ u : V, μ Q u * d u vQ =
          (1 / (s : ℝ)) * ∑ u ∈ Q.filter (fun v => f v ≠ f v0), d u vQ := by
        rw [← Finset.sum_subset (Finset.subset_univ Q)]
        · rw [Finset.mul_sum, ← Finset.sum_subset (Finset.filter_subset (fun v => f v ≠ f v0) Q)]
          · refine Finset.sum_congr rfl fun u hu => by simp [μ, (Finset.mem_filter.mp hu).1]
          · intro u hu hnot
            have hfeq : f u = f v0 := by
              by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hu, hne⟩)
            simp only [μ, hu, ↓reduceIte, d, hfeq, hvQ_eq, dist_self, mul_zero]
        · intro u _ hnu; simp [μ, hnu]
      have hcard_ne : (Q.filter (fun v => f v ≠ f v0)).card = s - (Q.filter (fun v => f v = f v0)).card := by
        have hsum_c := Finset.card_filter_add_card_filter_not (s := Q) (fun v => f v = f v0)
        rw [hT.card_eq Q hQ] at hsum_c
        exact Nat.eq_sub_of_add_eq' hsum_c
      have hle_k : (Q.filter (fun v => f v = f v0)).card ≤ s := by
        rw [← hT.card_eq Q hQ]; exact Finset.card_filter_le _ _
      have hsum_le : ∑ u ∈ Q.filter (fun v => f v ≠ f v0), d u vQ ≤
          ((s : ℝ) - ((Q.filter (fun v => f v = f v0)).card : ℝ)) * Cq d := by
        calc ∑ u ∈ Q.filter (fun v => f v ≠ f v0), d u vQ
            ≤ ∑ _u ∈ Q.filter (fun v => f v ≠ f v0), Cq d :=
              Finset.sum_le_sum fun u _ => dist_le_Cq hd_pseudo u vQ
          _ = ((Q.filter (fun v => f v ≠ f v0)).card : ℝ) * Cq d := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((s : ℝ) - ((Q.filter (fun v => f v = f v0)).card : ℝ)) * Cq d := by
              rw [hcard_ne, Nat.cast_sub hle_k]
      rw [h1]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 2 * (1 / (s : ℝ)) by positivity)
      set kcnt : ℝ := ((Q.filter (fun v => f v = f v0)).card : ℝ)
      linarith [show 2 * (1 / (s : ℝ)) * (((s : ℝ) - kcnt) * Cq d) =
        2 * (((s : ℝ) - kcnt) / (s : ℝ)) * Cq d by ring]
    have h2k_le : 2 * (Q.filter (fun v => f v = f v0)).card ≤ s := by
      have h1 : 1 ≤ 2 * (((s : ℝ) - ((Q.filter (fun v => f v = f v0)).card : ℝ)) / (s : ℝ)) := by
        nlinarith [hrow_eq, hrow_ub]
      have h2 : (s : ℝ) ≤ 2 * ((s : ℝ) - ((Q.filter (fun v => f v = f v0)).card : ℝ)) := by
        have hhalf : 1 / 2 ≤ ((s : ℝ) - ((Q.filter (fun v => f v = f v0)).card : ℝ)) / (s : ℝ) := by linarith
        have := (le_div_iff₀ hs_pos).mp hhalf
        linarith
      have h3 : (2 * (Q.filter (fun v => f v = f v0)).card : ℝ) ≤ (s : ℝ) := by linarith
      exact_mod_cast h3
    obtain ⟨m, hm⟩ := hsodd
    exact ⟨hge1, by omega⟩
  obtain ⟨Q₀, hQ₀⟩ := hTne
  have hsum_k : ∑ p ∈ S, (Q₀.filter (fun v => f v = p)).card = s := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := Q₀) (t := S) (f := f)
      (fun v _ => Finset.mem_image_of_mem f (Finset.mem_univ v))
    rw [hT.card_eq Q₀ hQ₀] at h1; exact h1.symm
  have hS_ge3 : 3 ≤ S.card := by
    have hle : s ≤ S.card * ((s - 1) / 2) := by
      calc s = ∑ p ∈ S, (Q₀.filter (fun v => f v = p)).card := hsum_k.symm
        _ ≤ ∑ _p ∈ S, ((s - 1) / 2) := Finset.sum_le_sum fun p hp => by
            have := (hmult_bds Q₀ hQ₀ p hp).2; omega
        _ = S.card * ((s - 1) / 2) := by rw [Finset.sum_const, smul_eq_mul]
    obtain ⟨m, hm⟩ := hsodd
    have h1 : (s - 1) / 2 = m := by omega
    rw [h1] at hle
    have hm1 : 1 ≤ m := by omega
    nlinarith
  have hS_le_s : S.card ≤ s := by
    calc S.card = ∑ _p ∈ S, 1 := by simp
      _ ≤ ∑ p ∈ S, (Q₀.filter (fun v => f v = p)).card := Finset.sum_le_sum fun p hp => (hmult_bds Q₀ hQ₀ p hp).1
      _ = s := hsum_k
  exact ⟨hS_ge3, hS_le_s, hmult_eq, hmult_bds⟩

/-! ## Compactness limits + Theorem 1.2 Part (2) -/

theorem tendsto_Cq_of_tendsto {V : Type} [Fintype V] [DecidableEq V]
    {ds : ℕ → V → V → ℝ} {d : V → V → ℝ}
    (htend : ∀ u v, Tendsto (fun n => ds n u v) atTop (nhds (d u v))) :
    Tendsto (fun n => Cq (ds n)) atTop (nhds (Cq d)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hclose : ∀ᶠ n in atTop, ∀ u v : V, |ds n u v - d u v| < ε / 4 := by
    rw [eventually_all]; intro u; rw [eventually_all]; intro v
    exact (eventually_atTop.mpr (Metric.tendsto_atTop.mp (htend u v) (ε / 4) (by linarith))).mono fun n hn => by
      simpa [Real.dist_eq] using hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp hclose
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hdiff : ∀ (d1 d2 : V → V → ℝ),
      (∀ u v, |d1 u v - d2 u v| ≤ ε / 4) → Cq d1 ≤ Cq d2 + ε / 2 := by
    intro d1 d2 hbd
    unfold Cq
    by_cases hV : Nonempty V
    · obtain ⟨v0⟩ := hV
      have hle : sSup ((fun w : V → ℝ => ∑ u, ∑ v, w u * w v * d1 u v) '' probVec V) ≤
          sSup ((fun w : V → ℝ => ∑ u, ∑ v, w u * w v * d2 u v) '' probVec V) + ε / 4 := by
        refine csSup_le ⟨_, fun v => if v = v0 then 1 else 0,
          ⟨fun v => by show 0 ≤ if v = v0 then (1 : ℝ) else 0; split_ifs <;> norm_num, by simp⟩, rfl⟩ ?_
        rintro _ ⟨w, hw, rfl⟩
        have hq2 := le_Cq d2 hw; unfold Cq at hq2
        have hdiff_q : ∑ u, ∑ v, w u * w v * d1 u v - ∑ u, ∑ v, w u * w v * d2 u v ≤ ε / 4 := by
          have hrew : ∑ u, ∑ v, w u * w v * d1 u v - ∑ u, ∑ v, w u * w v * d2 u v =
              ∑ u, ∑ v, w u * w v * (d1 u v - d2 u v) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun u _ => by
              rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ => by ring
          rw [hrew]
          calc ∑ u, ∑ v, w u * w v * (d1 u v - d2 u v)
              ≤ ∑ u, ∑ v, w u * w v * (ε / 4) :=
                Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
                  mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbd u v)) (mul_nonneg (hw.1 u) (hw.1 v))
            _ = (∑ u, w u) * (∑ v, w v) * (ε / 4) := by
                rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum, Finset.sum_mul]
            _ = ε / 4 := by rw [hw.2]; ring
        linarith
      linarith
    · have hemp : probVec V = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw => by
        have h0' : ∑ v : V, w v = 0 := Finset.sum_eq_zero fun v => (hV ⟨v⟩).elim
        linarith [hw.2]
      simp only [hemp, Set.image_empty, Real.sSup_empty, mul_zero]; linarith
  have h1 := hdiff (ds n) d fun u v => le_of_lt (hN n hn u v)
  have h2 := hdiff d (ds n) fun u v => by rw [abs_sub_comm]; exact le_of_lt (hN n hn u v)
  exact ⟨by linarith, by linarith⟩

theorem tendsto_edgeSum_of_tendsto {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {ds : ℕ → V → V → ℝ} {d : V → V → ℝ}
    (htend : ∀ u v, Tendsto (fun n => ds n u v) atTop (nhds (d u v))) :
    Tendsto (fun n => edgeSum G (ds n)) atTop (nhds (edgeSum G d)) := by
  unfold edgeSum
  refine tendsto_finsetSum _ fun e _ => ?_
  induction e using Sym2.ind with
  | h u v =>
    simp only [Sym2.lift_mk]
    exact ((htend u v).add (htend v u)).div_const 2

theorem exists_max_seq_of_kappaOver_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (cls : (V → V → ℝ) → Prop)
    (hcls_pseudo : ∀ d, cls d → IsPseudometric d)
    (hcls_scale : ∀ d c, cls d → 0 < c → cls (fun u v => c * d u v))
    {M : ℝ} (hM_pos : 0 < M) (heq : kappaOver G cls = M) :
    ∃ ds : ℕ → V → V → ℝ, (∀ n, cls (ds n)) ∧ (∀ n, Cq (ds n) = 1) ∧
      Tendsto (fun n => edgeSum G (ds n)) atTop (nhds M) := by
  have hne : {r : ℝ | ∃ d : V → V → ℝ, cls d ∧ d ≠ 0 ∧ r = edgeSum G d / Cq d}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    unfold kappaOver at heq; rw [hemp, Real.sSup_empty] at heq; linarith
  have hex : ∀ n : ℕ, ∃ d : V → V → ℝ, cls d ∧ Cq d = 1 ∧ M - 1 / ((n : ℝ) + 1) < edgeSum G d := by
    intro n
    have hlt : M - 1 / ((n : ℝ) + 1) < kappaOver G cls := by
      rw [heq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨r, ⟨d0, hd0_cls, hd0_ne, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hlt
    have hps := hcls_pseudo d0 hd0_cls
    have hCq_pos : 0 < Cq d0 := by
      have hex_p : ∃ u v : V, 0 < d0 u v := by
        by_contra hall; push Not at hall
        apply hd0_ne; funext u v; exact le_antisymm (hall u v) (hps.nonneg u v)
      obtain ⟨u, v, huv⟩ := hex_p
      exact lt_of_lt_of_le huv (dist_le_Cq hps u v)
    let c := (Cq d0)⁻¹
    have hc : 0 < c := inv_pos.mpr hCq_pos
    let d := fun u v => c * d0 u v
    refine ⟨d, hcls_scale d0 c hd0_cls hc, ?_, ?_⟩
    · rw [Cq_smul_nonneg (le_of_lt hc)]; exact inv_mul_cancel₀ (ne_of_gt hCq_pos)
    · have hES_sc : edgeSum G d = c * edgeSum G d0 := by
        unfold edgeSum; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        induction e using Sym2.ind with | h u v => simp only [Sym2.lift_mk, d]; ring
      rw [hES_sc, inv_mul_eq_div]; exact hr
  choose ds hds_cls hds_Cq hds_gt using hex
  refine ⟨ds, hds_cls, hds_Cq, ?_⟩
  have hds_le : ∀ n, edgeSum G (ds n) ≤ M := fun n => by
    have hle := edgeSum_le_kappaOver_of G cls hcls_pseudo (hds_cls n)
    rw [heq, hds_Cq n, mul_one] at hle; exact hle
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hds_le n)), neg_sub]
  have h1 : 1 / ((n : ℝ) + 1) < ε := by
    have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hpos]
    have h2 : 1 < ε * (N : ℝ) := by have := (div_lt_iff₀ hε).mp hN; linarith
    nlinarith
  linarith [hds_gt n]

/-- **Theorem 1.2 (`Theorem_Ks_StrictNegType_Equiv`)**. -/
theorem _root_.CapsetPaper.PartII.theorem_ks_strictNegType_equiv : Theorem_Ks_StrictNegType_Equiv := by
  classical
  intro V _ _ G _ T s hnoiso hT hTne hs3 hsodd
  refine ⟨fun Y _ hY f hd_ne hES =>
    theorem_ks_strictNegType_part1 G T s hnoiso hT hTne hs3 hsodd Y hY f hd_ne hES, ?_⟩
  set val : ℝ := (s : ℝ) ^ 2 / 4 * (T.card : ℝ)
  have hval_pos : 0 < val := by
    have : 0 < T.card := Finset.card_pos.mpr hTne
    dsimp only [val]; positivity
  obtain ⟨hL_tree, hL_hilb, hL_hyp⟩ := L_le_kappa_classes G
  have hKM_le : kappaM G ≤ val := by
    have := kappaM_le_cliquePartition hT; dsimp only [val]; linarith
  have htree_pm : ∀ d : V → V → ℝ, IsTreeConfig d → IsPseudometric d := fun _ ⟨_, _, _, x, hx⟩ =>
    ⟨fun u => by rw [hx, dist_self], fun u v => by rw [hx, hx, dist_comm],
     fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _⟩
  have hhilb_pm : ∀ d : V → V → ℝ, IsHilbConfig d → IsPseudometric d := fun _ ⟨_, _, _, _, x, hx⟩ =>
    ⟨fun u => by rw [hx, dist_self], fun u v => by rw [hx, hx, dist_comm],
     fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _⟩
  have hhyp_pm : ∀ d : V → V → ℝ, IsHypConfig d → IsPseudometric d := fun _ ⟨_, _, x, hx⟩ =>
    ⟨fun u => by rw [hx, dist_self], fun u v => by rw [hx, hx, dist_comm],
     fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _⟩
  have htree_le : kappaTree G ≤ val :=
    (kappaOver_le_of G IsTreeConfig htree_pm (kappaOver_nonneg_of G IsPseudometric fun _ h => h)
      fun _ hd => edgeSum_le_kappaOver_of G IsPseudometric (fun _ h => h) (htree_pm _ hd)).trans hKM_le
  have hhilb_le : kappaHilb G ≤ val :=
    (kappaOver_le_of G IsHilbConfig hhilb_pm (kappaOver_nonneg_of G IsPseudometric fun _ h => h)
      fun _ hd => edgeSum_le_kappaOver_of G IsPseudometric (fun _ h => h) (hhilb_pm _ hd)).trans hKM_le
  have hhyp_le : kappaHyp G ≤ val :=
    (kappaOver_le_of G IsHypConfig hhyp_pm (kappaOver_nonneg_of G IsPseudometric fun _ h => h)
      fun _ hd => edgeSum_le_kappaOver_of G IsPseudometric (fun _ h => h) (hhyp_pm _ hd)).trans hKM_le
  have hprofile_of_att : ∀ (Y : Type) [MetricSpace Y], IsStrictNegType Y →
      ∀ f : V → Y, (fun u v => dist (f u) (f v)) ≠ 0 →
      edgeSum G (fun u v => dist (f u) (f v)) = val * Cq (fun u v => dist (f u) (f v)) →
      HasConstOrderedProfile T s := by
    intro Y _ hY f hd_ne hES
    obtain ⟨hS3, hSs, hmeq, hmbds⟩ :=
      theorem_ks_strictNegType_part1 G T s hnoiso hT hTne hs3 hsodd Y hY f hd_ne hES
    let S : Finset Y := Finset.univ.image f
    let eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    obtain ⟨Q₀, hQ₀⟩ := hTne
    let φ : V → Fin S.card := fun v => eS ⟨f v, Finset.mem_image_of_mem f (Finset.mem_univ v)⟩
    let k : Fin S.card → ℕ := fun i => (Q₀.filter (fun v => f v = (eS.symm i).1)).card
    refine ⟨S.card, φ, k, hS3, hSs, fun i => hmbds Q₀ hQ₀ (eS.symm i).1 (eS.symm i).2, fun Q hQ i => ?_⟩
    have hfilt_eq : Q.filter (fun v => φ v = i) = Q.filter (fun v => f v = (eS.symm i).1) := by
      ext v; simp only [Finset.mem_filter, φ]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h; exact congrArg Subtype.val ((eS.eq_symm_apply).mpr h)
      · intro h; exact (eS.eq_symm_apply).mp (Subtype.ext h)
    rw [hfilt_eq]
    exact hmeq Q hQ Q₀ hQ₀ (eS.symm i).1 (eS.symm i).2
  have hvi_to_i : HasConstBalanced3Profile T s → L G = val := by
    rintro ⟨π, m, hmbds, hprof⟩
    obtain ⟨Q₀, hQ₀⟩ := hTne
    have hsum_m : m 0 + m 1 + m 2 = s := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := Q₀) (t := (Finset.univ : Finset (Fin 3)))
        (f := π) (fun _ _ => Finset.mem_univ _)
      rw [hT.card_eq Q₀ hQ₀, Fin.sum_univ_three] at h1
      have h0 : (Q₀.filter fun v => π v = 0).card = m 0 := hprof Q₀ hQ₀ 0
      have h1' : (Q₀.filter fun v => π v = 1).card = m 1 := hprof Q₀ hQ₀ 1
      have h2' : (Q₀.filter fun v => π v = 2).card = m 2 := hprof Q₀ hQ₀ 2
      omega
    have hbal : IsBalancedProfile s m :=
      ⟨hsum_m, by rw [ite_eq_left hsodd]; exact fun i => (hmbds i).2⟩
    have hcor := corollary_8_21.2 V G T s (by omega) hT π m hbal hprof
    dsimp only [val]; linarith [hcor.1]
  have hv_to_vi : HasConstOrderedProfile T s → HasConstBalanced3Profile T s := by
    rintro ⟨r, φ, k, _, _, hkbds, hprof⟩
    obtain ⟨Q₀, hQ₀⟩ := hTne
    have hsum_k : ∑ i : Fin r, k i = s := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := Q₀) (t := (Finset.univ : Finset (Fin r)))
        (f := φ) (fun _ _ => Finset.mem_univ _)
      rw [hT.card_eq Q₀ hQ₀] at h1
      rw [← Finset.sum_congr rfl fun i _ => hprof Q₀ hQ₀ i]
      exact h1.symm
    obtain ⟨assign, hassign⟩ := greedy_three_bin_coarsening hsodd k hsum_k (fun i => (hkbds i).2)
    refine ⟨fun v => assign (φ v),
      fun c => ∑ i ∈ Finset.univ.filter (fun i => assign i = c), k i, hassign, fun Q hQ c => ?_⟩
    unfold profileOf
    have hfib := Finset.card_eq_sum_card_fiberwise (s := Q.filter (fun v => assign (φ v) = c))
      (t := Finset.univ.filter (fun i : Fin r => assign i = c)) (f := φ)
      (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
    rw [hfib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hsub : (Q.filter fun v => assign (φ v) = c).filter (fun v => φ v = i) = Q.filter (fun v => φ v = i) := by
      ext v; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hvQ, _⟩, hφ⟩ => ⟨hvQ, hφ⟩, fun ⟨hvQ, hφ⟩ => ⟨⟨hvQ, hφ ▸ (Finset.mem_filter.mp hi).2⟩, hφ⟩⟩
    rw [hsub, hprof Q hQ i]
  have hVne : Nonempty V := by
    obtain ⟨Q₀, hQ₀⟩ := hTne
    obtain ⟨v₀, _⟩ := Finset.card_pos.mp (by rw [hT.card_eq Q₀ hQ₀]; omega : 0 < Q₀.card)
    exact ⟨v₀⟩
  let v₀ : V := Classical.arbitrary V
  have hsubseq_cube : ∀ ds : ℕ → V → V → ℝ, (∀ n, IsPseudometric (ds n)) → (∀ n, Cq (ds n) = 1) →
      ∃ (dbar : V → V → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
        IsPseudometric dbar ∧ Cq dbar = 1 ∧
        ∀ u v, Tendsto (fun n => ds (φ n) u v) atTop (nhds (dbar u v)) := by
    intro ds hds_p hds_Cq
    have hmem : ∀ n, ds n ∈ Set.pi Set.univ (fun _ : V => Set.pi Set.univ (fun _ : V => Icc (0 : ℝ) 1)) :=
      fun n u _ v _ => ⟨(hds_p n).nonneg u v, hds_Cq n ▸ dist_le_Cq (hds_p n) u v⟩
    have hcomp : IsCompact (Set.pi Set.univ (fun _ : V => Set.pi Set.univ (fun _ : V => Icc (0 : ℝ) 1))) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨dbar, -, φ, hφ, htend⟩ := hcomp.tendsto_subseq hmem
    have hpt : ∀ u v, Tendsto (fun n => ds (φ n) u v) atTop (nhds (dbar u v)) := fun u v =>
      ((continuous_apply v).comp (continuous_apply u : Continuous (fun f : V → V → ℝ => f u))).continuousAt.tendsto.comp htend
    have hdbar_p : IsPseudometric dbar :=
      ⟨fun u => tendsto_nhds_unique (hpt u u) (by
          have h0 : (fun n => ds (φ n) u u) = fun _ => 0 := funext fun n => (hds_p (φ n)).self_eq_zero u
          rw [h0]; exact tendsto_const_nhds),
       fun u v => tendsto_nhds_unique (hpt u v) (by
          have hs : (fun n => ds (φ n) u v) = fun n => ds (φ n) v u := funext fun n => (hds_p (φ n)).symm u v
          rw [hs]; exact hpt v u),
       fun u v w => le_of_tendsto_of_tendsto (hpt u w) ((hpt u v).add (hpt v w))
         (Eventually.of_forall fun n => (hds_p (φ n)).triangle u v w)⟩
    have hdbar_Cq : Cq dbar = 1 :=
      tendsto_nhds_unique
        (tendsto_Cq_of_tendsto hpt)
        (by
          have h1 : (fun n => Cq (ds (φ n))) = fun _ => 1 := funext fun n => hds_Cq (φ n)
          rw [h1]; exact tendsto_const_nhds)
    exact ⟨dbar, φ, hφ, hdbar_p, hdbar_Cq, hpt⟩
  have hii_to_v : kappaTree G = val → HasConstOrderedProfile T s := by
    intro htree_eq
    have htree_scale : ∀ (d : V → V → ℝ) (c : ℝ), IsTreeConfig d → 0 < c → IsTreeConfig (fun u v => c * d u v) := by
      rintro d c ⟨Y, mY, hY, x, hx⟩ hc
      let mY' : MetricSpace Y :=
        { dist := fun a b => c * @dist Y mY.toDist a b
          dist_self := fun a => by rw [@dist_self Y mY.toPseudoMetricSpace, mul_zero]
          dist_comm := fun a b => by rw [@dist_comm Y mY.toPseudoMetricSpace]
          dist_triangle := fun a b e => by
            have := @dist_triangle Y mY.toPseudoMetricSpace a b e; nlinarith
          eq_of_dist_eq_zero := fun {a b} h =>
            (@dist_eq_zero Y mY).mp ((mul_eq_zero.mp h).resolve_left (ne_of_gt hc)) }
      have hgeod_map : ∀ {a b : Y} {γ : ℝ → Y},
          @IsGeodesicPath Y mY γ a b → @IsGeodesicPath Y mY' (fun t => γ (t / c)) a b := by
        intro a b γ hγ
        refine ⟨by simp [hγ.1], by
          change γ ((c * @dist Y mY.toDist a b) / c) = b
          rw [mul_div_cancel_left₀ _ (ne_of_gt hc), hγ.2.1], fun s hs t ht => ?_⟩
        change c * @dist Y mY.toDist (γ (s / c)) (γ (t / c)) = |s - t|
        have hs2 : s ≤ c * @dist Y mY.toDist a b := hs.2
        have ht2 : t ≤ c * @dist Y mY.toDist a b := ht.2
        have hs' : s / c ∈ Icc 0 (@dist Y mY.toDist a b) :=
          ⟨div_nonneg hs.1 (le_of_lt hc), (div_le_iff₀ hc).mpr (by linarith)⟩
        have ht' : t / c ∈ Icc 0 (@dist Y mY.toDist a b) :=
          ⟨div_nonneg ht.1 (le_of_lt hc), (div_le_iff₀ hc).mpr (by linarith)⟩
        rw [hγ.2.2 _ hs' _ ht', ← sub_div, abs_div, abs_of_pos hc, mul_div_cancel₀ _ (ne_of_gt hc)]
      have hgeod_unmap : ∀ {a b : Y} {γ : ℝ → Y},
          @IsGeodesicPath Y mY' γ a b → @IsGeodesicPath Y mY (fun t => γ (c * t)) a b := by
        intro a b γ hγ
        refine ⟨by simp [hγ.1], by
          change γ (c * @dist Y mY.toDist a b) = b; exact hγ.2.1, fun s hs t ht => ?_⟩
        have hs' : c * s ∈ Icc 0 (@dist Y mY'.toDist a b) :=
          ⟨mul_nonneg (le_of_lt hc) hs.1, mul_le_mul_of_nonneg_left hs.2 (le_of_lt hc)⟩
        have ht' : c * t ∈ Icc 0 (@dist Y mY'.toDist a b) :=
          ⟨mul_nonneg (le_of_lt hc) ht.1, mul_le_mul_of_nonneg_left ht.2 (le_of_lt hc)⟩
        have h1 := hγ.2.2 _ hs' _ ht'
        change c * @dist Y mY.toDist (γ (c * s)) (γ (c * t)) = |c * s - c * t| at h1
        rw [← mul_sub, abs_mul, abs_of_pos hc] at h1
        exact mul_left_cancel₀ (ne_of_gt hc) h1
      have hseg_eq : ∀ a b : Y, @geodSeg Y mY' a b = @geodSeg Y mY a b := fun a b => by
        ext w; constructor
        · rintro ⟨γ, hγ, t, ht, rfl⟩
          have ht2 : t ≤ c * @dist Y mY.toDist a b := ht.2
          refine ⟨fun s => γ (c * s), hgeod_unmap hγ, t / c,
            ⟨div_nonneg ht.1 (le_of_lt hc), (div_le_iff₀ hc).mpr (by linarith)⟩,
            by dsimp only; rw [mul_div_cancel₀ _ (ne_of_gt hc)]⟩
        · rintro ⟨γ, hγ, t, ht, rfl⟩
          refine ⟨fun s => γ (s / c), hgeod_map hγ, c * t,
            ⟨mul_nonneg (le_of_lt hc) ht.1, mul_le_mul_of_nonneg_left ht.2 (le_of_lt hc)⟩,
            by dsimp only; rw [mul_div_cancel_left₀ _ (ne_of_gt hc)]⟩
      have hY' : @Geom.IsRTree Y mY' := by
        refine ⟨⟨fun a b => let ⟨γ, hγ⟩ := hY.1.1 a b; ⟨_, hgeod_map hγ⟩,
          fun a b γ₁ γ₂ h1 h2 t ht => ?_⟩, fun x y z h => by
            simp only [hseg_eq] at h ⊢; exact hY.2 x y z h⟩
        have ht2 : t ≤ c * @dist Y mY.toDist a b := ht.2
        have hu := hY.1.2 a b _ _ (hgeod_unmap h1) (hgeod_unmap h2)
          ⟨div_nonneg ht.1 (le_of_lt hc), (div_le_iff₀ hc).mpr (by linarith)⟩
        dsimp only at hu; rwa [mul_div_cancel₀ _ (ne_of_gt hc)] at hu
      exact ⟨Y, mY', hY', x, fun u v => by dsimp only; rw [hx]; rfl⟩
    obtain ⟨ds, hds_cls, hds_Cq, hds_tend⟩ :=
      exists_max_seq_of_kappaOver_eq G IsTreeConfig htree_pm htree_scale hval_pos htree_eq
    obtain ⟨dbar, φ, hφ, hdbar_p, hdbar_Cq, hpt⟩ :=
      hsubseq_cube ds (fun n => htree_pm _ (hds_cls n)) hds_Cq
    have h4 : ∀ a b c e : V, dbar a b + dbar c e ≤ max (dbar a c + dbar b e) (dbar a e + dbar b c) := by
      intro a b c e
      refine le_of_tendsto_of_tendsto ((hpt a b).add (hpt c e))
        (((hpt a c).add (hpt b e)).max ((hpt a e).add (hpt b c)))
        (Eventually.of_forall fun n => ?_)
      obtain ⟨Y, _, hY, x, hx⟩ := hds_cls (φ n)
      simp only [hx]; exact rTree_fourPoint hY (x a) (x b) (x c) (x e)
    have hES_bar : edgeSum G dbar = val :=
      tendsto_nhds_unique (tendsto_edgeSum_of_tendsto G hpt) (hds_tend.comp hφ.tendsto_atTop)
    obtain ⟨Q, _, hQ_snt, f, hf⟩ := exists_strictNegType_of_fourPoint hdbar_p h4
    have hdbar_ne : (fun u v => dist (f u) (f v)) ≠ 0 := by
      intro h0
      have h1 : dbar = 0 := funext fun u => funext fun v => (hf u v).trans (congrFun (congrFun h0 u) v)
      have hES0 : edgeSum G dbar = 0 := by rw [h1]; exact edgeSum_zero G
      linarith
    exact hprofile_of_att Q hQ_snt f hdbar_ne (by
      have hfeq : (fun u v => dist (f u) (f v)) = dbar := funext fun u => funext fun v => (hf u v).symm
      rw [hfeq, hES_bar, hdbar_Cq, mul_one])
  have hiii_to_v : kappaHilb G = val → HasConstOrderedProfile T s := by
    intro hhilb_eq
    have hhilb_scale : ∀ (d : V → V → ℝ) (c : ℝ), IsHilbConfig d → 0 < c → IsHilbConfig (fun u v => c * d u v) := by
      rintro d c ⟨H, _, _, _, x, hx⟩ hc
      refine ⟨H, inferInstance, inferInstance, inferInstance, fun v => c • x v, fun u v => ?_⟩
      dsimp only; rw [hx, dist_smul₀, Real.norm_eq_abs, abs_of_pos hc]
    obtain ⟨ds, hds_cls, hds_Cq, hds_tend⟩ :=
      exists_max_seq_of_kappaOver_eq G IsHilbConfig hhilb_pm hhilb_scale hval_pos hhilb_eq
    let M := Fintype.card V
    have hex_fn : ∀ n : ℕ, ∃ f : V → EuclideanSpace ℝ (Fin M),
        (∀ v, ‖f v‖ ≤ 1) ∧ ∀ u v, dist (f u) (f v) = ds n u v := by
      intro n
      obtain ⟨H, _, _, _, x, hx⟩ := hds_cls n
      let x0 : V → H := fun v => x v - x v₀
      let Ssub : Submodule ℝ H := Submodule.span ℝ (Finset.univ.image x0 : Set H)
      have _ : FiniteDimensional ℝ Ssub := FiniteDimensional.span_of_finite ℝ (Finset.univ.image x0).finite_toSet
      let k := Module.finrank ℝ Ssub
      have hk_le : k ≤ M := by
        have h1 : k ≤ (Finset.univ.image x0).card := by
          simpa using finrank_span_le_card (R := ℝ) (Finset.univ.image x0 : Set H)
        exact h1.trans (Finset.card_image_le.trans (by simp [M]))
      let b : OrthonormalBasis (Fin k) ℝ Ssub := stdOrthonormalBasis ℝ Ssub
      let f : V → EuclideanSpace ℝ (Fin M) := fun v =>
        WithLp.toLp 2 (fun j : Fin M =>
          if hj : j.1 < k then b.repr ⟨x0 v, Submodule.subset_span (Finset.mem_image_of_mem x0 (Finset.mem_univ v))⟩ ⟨j.1, hj⟩ else 0)
      have hf_dist : ∀ u v, dist (f u) (f v) = ds n u v := by
        intro u v
        have hsq : dist (f u) (f v) ^ 2 = dist (x0 u) (x0 v) ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq]
          let emb : Fin k → Fin M := fun i => ⟨i.1, lt_of_lt_of_le i.2 hk_le⟩
          have hemb_inj : Function.Injective emb := fun a b h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
          rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (Fin k)).image emb))]
          · rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
            have h1 : ∑ i : Fin k, dist (f u (emb i)) (f v (emb i)) ^ 2 =
                dist (b.repr ⟨x0 u, Submodule.subset_span (Finset.mem_image_of_mem x0 (Finset.mem_univ u))⟩)
                     (b.repr ⟨x0 v, Submodule.subset_span (Finset.mem_image_of_mem x0 (Finset.mem_univ v))⟩) ^ 2 := by
              rw [EuclideanSpace.dist_sq_eq]
              refine Finset.sum_congr rfl fun i _ => by simp only [f, emb, i.2, ↓reduceDIte]
            rw [h1, b.repr.isometry.dist_eq]; rfl
          · intro j _ hj
            have hnot : ¬ j.1 < k := fun hlt =>
              hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp [f, hnot]
        have h0 : dist (x0 u) (x0 v) = ds n u v := by
          rw [hx]; dsimp [x0]; rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
        rw [← h0]; nlinarith [dist_nonneg (x := f u) (y := f v), dist_nonneg (x := x0 u) (y := x0 v)]
      have hf0 : f v₀ = 0 := by
        ext j; simp only [f, PiLp.zero_apply]
        split_ifs with hj
        · have hx00 : (⟨x0 v₀, Submodule.subset_span (Finset.mem_image_of_mem x0 (Finset.mem_univ v₀))⟩ : Ssub) = 0 :=
            Subtype.ext (sub_self _)
          rw [hx00, map_zero]; rfl
        · rfl
      refine ⟨f, fun v => ?_, hf_dist⟩
      rw [show ‖f v‖ = ds n v v₀ by rw [← hf_dist v v₀, hf0, dist_zero_right]]
      exact hds_Cq n ▸ dist_le_Cq (hhilb_pm _ (hds_cls n)) v v₀
    choose fn hfn_le1 hfn_dist using hex_fn
    have hcomp : IsCompact (Set.pi Set.univ fun _ : V => Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) 1) :=
      isCompact_univ_pi fun _ => isCompact_closedBall 0 1
    obtain ⟨fbar, -, φ, hφ, htend⟩ := hcomp.tendsto_subseq fun n v _ => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hfn_le1 n v
    have hpt : ∀ u v, Tendsto (fun n => ds (φ n) u v) atTop (nhds (dist (fbar u) (fbar v))) := fun u v => by
      have hu : Tendsto (fun n => fn (φ n) u) atTop (nhds (fbar u)) :=
        (continuous_apply u).continuousAt.tendsto.comp htend
      have hv : Tendsto (fun n => fn (φ n) v) atTop (nhds (fbar v)) :=
        (continuous_apply v).continuousAt.tendsto.comp htend
      exact (hu.dist hv).congr fun n => hfn_dist (φ n) u v
    have hdbar_Cq : Cq (fun u v => dist (fbar u) (fbar v)) = 1 :=
      tendsto_nhds_unique
        (tendsto_Cq_of_tendsto hpt)
        (by
          have h1 : (fun n => Cq (ds (φ n))) = fun _ => 1 := funext fun n => hds_Cq (φ n)
          rw [h1]; exact tendsto_const_nhds)
    have hES_bar : edgeSum G (fun u v => dist (fbar u) (fbar v)) = val :=
      tendsto_nhds_unique (tendsto_edgeSum_of_tendsto G hpt) (hds_tend.comp hφ.tendsto_atTop)
    have hd_ne : (fun u v => dist (fbar u) (fbar v)) ≠ 0 := by
      intro h0
      have hES0 : edgeSum G (fun u v => dist (fbar u) (fbar v)) = 0 := by rw [h0]; exact edgeSum_zero G
      linarith
    exact hprofile_of_att (EuclideanSpace ℝ (Fin M)) (euclidean_strictNegType M) fbar hd_ne
      (by rw [hES_bar, hdbar_Cq, mul_one])
  have hiv_to_v : kappaHyp G = val → HasConstOrderedProfile T s := by
    intro hhyp_eq
    have hne : {r : ℝ | ∃ d : V → V → ℝ, IsHypConfig d ∧ d ≠ 0 ∧ r = edgeSum G d / Cq d}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      unfold kappaHyp kappaOver at hhyp_eq; rw [hemp, Real.sSup_empty] at hhyp_eq; linarith
    let M : ℕ := max 2 (Fintype.card V - 1)
    have hM1 : 1 ≤ M := by dsimp [M]; omega
    have hex_seq : ∀ n : ℕ, ∃ x : V → HypSpace M, x v₀ = hypOrigin M ∧
        0 < Cq (fun u v => dist (x u) (x v)) ∧
        val - 1 / ((n : ℝ) + 1) < edgeSum G (fun u v => dist (x u) (x v)) / Cq (fun u v => dist (x u) (x v)) := by
      intro n
      have hlt : val - 1 / ((n : ℝ) + 1) < kappaHyp G := by
        rw [hhyp_eq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      obtain ⟨_, ⟨d0, ⟨N, _, x0, hx0⟩, hd0_ne, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hlt
      obtain ⟨y, hy0, hydist⟩ := exists_hyp_iso_embed x0 v₀
      have hdeq : (fun u v => dist (y u) (y v)) = d0 := funext fun u => funext fun v => (hydist u v).trans (hx0 u v).symm
      rw [← hdeq] at hd0_ne hr
      have hps : IsPseudometric (fun u v => dist (y u) (y v)) :=
        ⟨fun a => dist_self _, fun a b => dist_comm _ _, fun a b e => dist_triangle _ _ _⟩
      have hCq_pos : 0 < Cq (fun u v => dist (y u) (y v)) := by
        have hex_p : ∃ u v : V, 0 < dist (y u) (y v) := by
          by_contra hall; push Not at hall
          apply hd0_ne; funext u v; exact le_antisymm (hall u v) dist_nonneg
        obtain ⟨u, v, huv⟩ := hex_p
        exact lt_of_lt_of_le huv (dist_le_Cq hps u v)
      exact ⟨y, hy0, hCq_pos, hr⟩
    choose xm hxm0 hcm_pos hxm_gt using hex_seq
    let cm : ℕ → ℝ := fun n => Cq (fun u v => dist (xm n u) (xm n v))
    let ds : ℕ → V → V → ℝ := fun n u v => dist (xm n u) (xm n v) / cm n
    have hds_p : ∀ n, IsPseudometric (ds n) := fun n =>
      ⟨fun u => by simp [ds], fun u v => by simp [ds, dist_comm],
       fun u v w => by dsimp [ds]; rw [← add_div]; exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (le_of_lt (hcm_pos n))⟩
    have hds_Cq : ∀ n, Cq (ds n) = 1 := fun n => by
      have hsc : ds n = fun u v => (cm n)⁻¹ * dist (xm n u) (xm n v) := by
        funext u v; dsimp [ds]; ring
      rw [hsc, Cq_smul_nonneg (inv_nonneg.mpr (le_of_lt (hcm_pos n)))]
      exact inv_mul_cancel₀ (ne_of_gt (hcm_pos n))
    have hds_ES_eq : ∀ n, edgeSum G (ds n) = edgeSum G (fun u v => dist (xm n u) (xm n v)) / cm n := fun n => by
      unfold edgeSum; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun e _ => ?_
      induction e using Sym2.ind with | h u v => simp only [Sym2.lift_mk, ds]; ring
    have hds_tend : Tendsto (fun n => edgeSum G (ds n)) atTop (nhds val) := by
      have hds_le : ∀ n, edgeSum G (ds n) ≤ val := fun n => by
        rw [hds_ES_eq n, div_le_iff₀ (hcm_pos n), ← hhyp_eq]
        exact edgeSum_le_kappaOver_of G IsHypConfig hhyp_pm ⟨M, le_max_left 2 _, xm n, fun _ _ => rfl⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hds_le n)), neg_sub]
      have h1 : 1 / ((n : ℝ) + 1) < ε := by
        have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hpos]
        have h2 : 1 < ε * (N : ℝ) := by have := (div_lt_iff₀ hε).mp hN; linarith
        nlinarith
      rw [hds_ES_eq n]; linarith [hxm_gt n]
    obtain ⟨dbar, φ, hφ, hdbar_p, hdbar_Cq, hpt⟩ := hsubseq_cube ds hds_p hds_Cq
    have hES_bar : edgeSum G dbar = val :=
      tendsto_nhds_unique (tendsto_edgeSum_of_tendsto G hpt) (hds_tend.comp hφ.tendsto_atTop)
    by_cases hunb : ∀ B : ℝ, ∀ m : ℕ, ∃ j ≥ m, B < cm (φ j)
    · have h4 : ∀ a b c e : V, dbar a b + dbar c e ≤ max (dbar a c + dbar b e) (dbar a e + dbar b c) := by
        intro a b c e
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hclose : ∀ᶠ j in atTop,
            |ds (φ j) a b - dbar a b| < ε / 5 ∧ |ds (φ j) c e - dbar c e| < ε / 5 ∧
            |ds (φ j) a c - dbar a c| < ε / 5 ∧ |ds (φ j) b e - dbar b e| < ε / 5 ∧
            |ds (φ j) a e - dbar a e| < ε / 5 ∧ |ds (φ j) b c - dbar b c| < ε / 5 := by
          have ha := eventually_atTop.mpr (Metric.tendsto_atTop.mp (hpt a b) (ε / 5) (by linarith))
          have hb := eventually_atTop.mpr (Metric.tendsto_atTop.mp (hpt c e) (ε / 5) (by linarith))
          have hc := eventually_atTop.mpr (Metric.tendsto_atTop.mp (hpt a c) (ε / 5) (by linarith))
          have hd := eventually_atTop.mpr (Metric.tendsto_atTop.mp (hpt b e) (ε / 5) (by linarith))
          have he := eventually_atTop.mpr (Metric.tendsto_atTop.mp (hpt a e) (ε / 5) (by linarith))
          have hf := eventually_atTop.mpr (Metric.tendsto_atTop.mp (hpt b c) (ε / 5) (by linarith))
          filter_upwards [ha, hb, hc, hd, he, hf] with j h1 h2 h3 h4 h5 h6
          simpa [Real.dist_eq] using ⟨h1, h2, h3, h4, h5, h6⟩
        obtain ⟨K1, hK1⟩ := eventually_atTop.mp hclose
        obtain ⟨j, hj, hcj⟩ := hunb (40 / ε) K1
        have ⟨h1, h2, h3, h4, h5, h6⟩ := hK1 j hj
        rw [abs_lt] at h1 h2 h3 h4 h5 h6
        have hhyp4 := hypDist_four_point (xm (φ j) a) (xm (φ j) b) (xm (φ j) c) (xm (φ j) e)
        have hdiv := div_le_div_of_nonneg_right hhyp4 (le_of_lt (hcm_pos (φ j)))
        have h8 : 8 / cm (φ j) < ε / 5 := by
          rw [div_lt_iff₀ (hcm_pos (φ j))]
          have : 40 < ε * cm (φ j) := by have := (div_lt_iff₀ hε).mp hcj; linarith
          linarith
        have hmax_div : max (dist (xm (φ j) a) (xm (φ j) c) + dist (xm (φ j) b) (xm (φ j) e))
            (dist (xm (φ j) a) (xm (φ j) e) + dist (xm (φ j) b) (xm (φ j) c)) / cm (φ j) =
            max (ds (φ j) a c + ds (φ j) b e) (ds (φ j) a e + ds (φ j) b c) := by
          dsimp only [ds]; rw [← add_div, ← add_div]
          rcases le_total (dist (xm (φ j) a) (xm (φ j) c) + dist (xm (φ j) b) (xm (φ j) e))
              (dist (xm (φ j) a) (xm (φ j) e) + dist (xm (φ j) b) (xm (φ j) c)) with hle | hle
          · rw [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right hle (le_of_lt (hcm_pos (φ j))))]
          · rw [max_eq_left hle, max_eq_left (div_le_div_of_nonneg_right hle (le_of_lt (hcm_pos (φ j))))]
        have hL : ds (φ j) a b + ds (φ j) c e ≤
            max (ds (φ j) a c + ds (φ j) b e) (ds (φ j) a e + ds (φ j) b c) + 8 / cm (φ j) := by
          dsimp only [ds]; rw [← add_div, ← hmax_div, ← add_div]; exact hdiv
        have hmax_le : max (ds (φ j) a c + ds (φ j) b e) (ds (φ j) a e + ds (φ j) b c) ≤
            max (dbar a c + dbar b e) (dbar a e + dbar b c) + 2 * (ε / 5) :=
          max_le (by linarith [le_max_left (dbar a c + dbar b e) (dbar a e + dbar b c)])
                 (by linarith [le_max_right (dbar a c + dbar b e) (dbar a e + dbar b c)])
        linarith
      obtain ⟨Q, _, hQ_snt, f, hf⟩ := exists_strictNegType_of_fourPoint hdbar_p h4
      have hd_ne : (fun u v => dist (f u) (f v)) ≠ 0 := by
        intro h0
        have h1 : dbar = 0 := funext fun u => funext fun v => (hf u v).trans (congrFun (congrFun h0 u) v)
        have hES0 : edgeSum G dbar = 0 := by rw [h1]; exact edgeSum_zero G
        linarith
      exact hprofile_of_att Q hQ_snt f hd_ne (by
        have hfeq : (fun u v => dist (f u) (f v)) = dbar := funext fun u => funext fun v => (hf u v).symm
        rw [hfeq, hES_bar, hdbar_Cq, mul_one])
    · push Not at hunb
      obtain ⟨B0, m0, hm0⟩ := hunb
      let B := max 1 B0
      have hcm_bdd : ∀ k : ℕ, cm (φ (m0 + k)) ∈ Icc (0 : ℝ) B := fun k =>
        ⟨le_of_lt (hcm_pos _), (hm0 (m0 + k) (Nat.le_add_right m0 k)).trans (le_max_right 1 B0)⟩
      obtain ⟨c0, hc0_mem, ψ0, hψ0, hc0_tend⟩ := isCompact_Icc.tendsto_subseq hcm_bdd
      let ψ : ℕ → ℕ := fun k => φ (m0 + ψ0 k)
      have hpt' : ∀ u v, Tendsto (fun k => ds (ψ k) u v) atTop (nhds (dbar u v)) := fun u v =>
        (hpt u v).comp ((strictMono_nat_of_lt_succ fun n => by omega).comp hψ0).tendsto_atTop
      by_cases hc0_pos : 0 < c0
      · let uk : ℕ → V → EuclideanSpace ℝ (Fin M) := fun k v => hypLog (xm (ψ k) v)
        have huk_bdd : ∀ k v, ‖uk k v‖ ≤ B := fun k v => by
          dsimp only [uk]; rw [norm_hypLog]
          have hle1 : ds (ψ k) v₀ v ≤ 1 := hds_Cq (ψ k) ▸ dist_le_Cq (hds_p (ψ k)) v₀ v
          have hcm_le : cm (ψ k) ≤ B := (hcm_bdd (ψ0 k)).2
          have hdist_eq : dist (hypOrigin M) (xm (ψ k) v) = ds (ψ k) v₀ v * cm (ψ k) := by
            rw [← hxm0 (ψ k)]; dsimp only [ds]; exact (div_mul_cancel₀ _ (ne_of_gt (hcm_pos (ψ k)))).symm
          rw [hdist_eq]; nlinarith [hcm_pos (ψ k)]
        have hcomp_u : IsCompact (Set.pi Set.univ fun _ : V => Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) B) :=
          isCompact_univ_pi fun _ => isCompact_closedBall 0 B
        obtain ⟨ubar, -, χ, hχ, hutend⟩ := hcomp_u.tendsto_subseq fun k v _ => by
          rw [Metric.mem_closedBall, dist_zero_right]; exact huk_bdd k v
        let ybar : V → HypSpace M := fun v => hypExp (ubar v)
        have hcont_val : Continuous (fun u : EuclideanSpace ℝ (Fin M) => (hypExp u).val) := by
          rw [continuous_pi_iff]
          intro k
          refine Fin.cases ?_ (fun i => ?_) k
          · simp only [hypExp, Fin.cases_zero]; fun_prop
          · simp only [hypExp, Fin.cases_succ]
            rw [continuous_iff_continuousAt]
            intro u
            by_cases hu0 : ‖u‖ = 0
            · rw [Metric.continuousAt_iff]
              intro ε hε
              refine ⟨min 1 (ε / 2), lt_min (by norm_num) (by linarith), fun v hv => ?_⟩
              have hu_z : u = 0 := norm_eq_zero.mp hu0
              rw [hu_z, dist_zero_right] at hv
              have hv1 : ‖v‖ < 1 := lt_of_lt_of_le hv (min_le_left _ _)
              have hvε : ‖v‖ < ε / 2 := lt_of_lt_of_le hv (min_le_right _ _)
              simp only [hu0, ↓reduceIte, Real.dist_eq, sub_zero]
              by_cases hv0 : ‖v‖ = 0
              · simp [hv0, hε]
              · simp only [hv0, ↓reduceIte]
                have hsh_le : |Real.sinh ‖v‖ / ‖v‖| ≤ 2 := by
                  have h1 := sinh_taylor_err (norm_nonneg v) (le_of_lt hv1)
                  have hnv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
                  rw [abs_div, abs_of_pos hnv_pos, div_le_iff₀ hnv_pos]
                  rw [abs_le] at h1
                  rw [abs_of_nonneg (sinh_nonneg_of_nonneg (norm_nonneg v))]
                  nlinarith [sq_nonneg ‖v‖]
                have hvi : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
                rw [abs_mul]
                calc |Real.sinh ‖v‖ / ‖v‖| * |v i| ≤ 2 * ‖v‖ :=
                      mul_le_mul hsh_le hvi (abs_nonneg _) (by norm_num)
                  _ < ε := by linarith
            · have hne_ev : ∀ᶠ v in nhds u, ‖v‖ ≠ 0 :=
                (isOpen_ne.preimage continuous_norm).mem_nhds hu0
              have hloc : (fun v : EuclideanSpace ℝ (Fin M) =>
                    if ‖v‖ = 0 then (0 : ℝ) else Real.sinh ‖v‖ / ‖v‖ * v i) =ᶠ[nhds u]
                  (fun v : EuclideanSpace ℝ (Fin M) => Real.sinh ‖v‖ / ‖v‖ * v i) :=
                hne_ev.mono fun v hv => by simp [hv]
              refine ContinuousAt.congr ?_ hloc.symm
              refine ContinuousAt.mul (ContinuousAt.div ?_ continuous_norm.continuousAt hu0)
                (PiLp.continuous_apply 2 (fun _ : Fin M => ℝ) i).continuousAt
              exact Real.continuous_sinh.continuousAt.comp continuous_norm.continuousAt
        have harcosh_cont : ContinuousOn arcosh (Set.Ici 1) := by
          intro t ht
          have hpos : t + Real.sqrt (t ^ 2 - 1) ≠ 0 := by
            have : 0 ≤ Real.sqrt (t ^ 2 - 1) := Real.sqrt_nonneg _
            linarith [Set.mem_Ici.mp ht]
          have hcont_in : Continuous (fun r : ℝ => r + Real.sqrt (r ^ 2 - 1)) := by fun_prop
          exact (Real.continuousAt_log hpos).comp_continuousWithinAt
            (f := fun r : ℝ => r + Real.sqrt (r ^ 2 - 1)) hcont_in.continuousWithinAt
        have hdist_exp_cont : Continuous (fun p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) =>
            dist (hypExp p.1) (hypExp p.2)) := by
          have hin_cont : Continuous (fun p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) =>
              hypInner (hypExp p.1).val (hypExp p.2).val) := by
            unfold hypInner
            exact (((continuous_apply 0).comp (hcont_val.comp continuous_fst)).mul
                ((continuous_apply 0).comp (hcont_val.comp continuous_snd))).sub
              (continuous_finsetSum _ fun i _ =>
                ((continuous_apply i.succ).comp (hcont_val.comp continuous_fst)).mul
                ((continuous_apply i.succ).comp (hcont_val.comp continuous_snd)))
          exact harcosh_cont.comp_continuous hin_cont fun p => hypInner_ge_one (hypExp p.1) (hypExp p.2)
        have hybar_dist : ∀ u v : V, dist (ybar u) (ybar v) = c0 * dbar u v := by
          intro u v
          have hu_t : Tendsto (fun k => uk (χ k) u) atTop (nhds (ubar u)) :=
            (continuous_apply u).continuousAt.tendsto.comp hutend
          have hv_t : Tendsto (fun k => uk (χ k) v) atTop (nhds (ubar v)) :=
            (continuous_apply v).continuousAt.tendsto.comp hutend
          have hL : Tendsto (fun k => dist (xm (ψ (χ k)) u) (xm (ψ (χ k)) v)) atTop (nhds (dist (ybar u) (ybar v))) := by
            have h1 := (hdist_exp_cont.continuousAt.tendsto).comp (hu_t.prodMk_nhds hv_t)
            simpa only [Function.comp_def, uk, hypExp_hypLog] using h1
          have hR : Tendsto (fun k => dist (xm (ψ (χ k)) u) (xm (ψ (χ k)) v)) atTop (nhds (c0 * dbar u v)) := by
            have h1 : Tendsto (fun k => cm (ψ (χ k)) * ds (ψ (χ k)) u v) atTop (nhds (c0 * dbar u v)) :=
              (hc0_tend.comp hχ.tendsto_atTop).mul ((hpt' u v).comp hχ.tendsto_atTop)
            refine h1.congr fun k => ?_
            dsimp only [ds]; exact mul_div_cancel₀ _ (ne_of_gt (hcm_pos (ψ (χ k))))
          exact tendsto_nhds_unique hL hR
        have hES_y : edgeSum G (fun u v => dist (ybar u) (ybar v)) = c0 * val := by
          have hsc : edgeSum G (fun u v => dist (ybar u) (ybar v)) = c0 * edgeSum G dbar := by
            unfold edgeSum; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            induction e using Sym2.ind with | h u v => simp only [Sym2.lift_mk, hybar_dist]; ring
          rw [hsc, hES_bar]
        have hCq_y : Cq (fun u v => dist (ybar u) (ybar v)) = c0 := by
          have hfn : (fun u v => dist (ybar u) (ybar v)) = fun u v => c0 * dbar u v :=
            funext fun u => funext fun v => hybar_dist u v
          rw [hfn, Cq_smul_nonneg (le_of_lt hc0_pos), hdbar_Cq, mul_one]
        have hd_y_ne : (fun u v => dist (ybar u) (ybar v)) ≠ 0 := by
          intro h0
          have hES0 : edgeSum G (fun u v => dist (ybar u) (ybar v)) = 0 := by rw [h0]; exact edgeSum_zero G
          nlinarith
        exact hprofile_of_att (HypSpace M) (hypSpace_strictNegType M hM1) ybar hd_y_ne
          (by rw [hES_y, hCq_y]; ring)
      · have hc0_eq0 : c0 = 0 := le_antisymm (le_of_not_gt hc0_pos) hc0_mem.1
        rw [hc0_eq0] at hc0_tend
        let vk : ℕ → V → EuclideanSpace ℝ (Fin M) := fun k v => (cm (ψ k))⁻¹ • hypLog (xm (ψ k) v)
        have hvk_le1 : ∀ k v, ‖vk k v‖ ≤ 1 := fun k v => by
          dsimp only [vk]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hcm_pos (ψ k))), norm_hypLog,
            ← hxm0 (ψ k), inv_mul_eq_div]
          exact hds_Cq (ψ k) ▸ dist_le_Cq (hds_p (ψ k)) v₀ v
        have hcomp_v : IsCompact (Set.pi Set.univ fun _ : V => Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) 1) :=
          isCompact_univ_pi fun _ => isCompact_closedBall 0 1
        obtain ⟨vbar, -, χ, hχ, hvtend⟩ := hcomp_v.tendsto_subseq fun k v _ => by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hvk_le1 k v
        have hvbar_dist : ∀ u v : V, dist (vbar u) (vbar v) = dbar u v := by
          intro u v
          have hu_t : Tendsto (fun k => vk (χ k) u) atTop (nhds (vbar u)) :=
            (continuous_apply u).continuousAt.tendsto.comp hvtend
          have hv_t : Tendsto (fun k => vk (χ k) v) atTop (nhds (vbar v)) :=
            (continuous_apply v).continuousAt.tendsto.comp hvtend
          have hc_t : Tendsto (fun k => cm (ψ (χ k))) atTop (nhds 0) := hc0_tend.comp hχ.tendsto_atTop
          have hd_t : Tendsto (fun k => ds (ψ (χ k)) u v) atTop (nhds (dbar u v)) :=
            (hpt' u v).comp hχ.tendsto_atTop
          have hnorm_t : Tendsto (fun k => ‖vk (χ k) u - vk (χ k) v‖) atTop (nhds (dist (vbar u) (vbar v))) := by
            simpa only [dist_eq_norm] using hu_t.dist hv_t
          have hdiff_t : Tendsto (fun k => ds (ψ (χ k)) u v - ‖vk (χ k) u - vk (χ k) v‖) atTop
              (nhds (dbar u v - dist (vbar u) (vbar v))) := hd_t.sub hnorm_t
          have hzero_t : Tendsto (fun k => ds (ψ (χ k)) u v - ‖vk (χ k) u - vk (χ k) v‖) atTop (nhds 0) := by
            refine squeeze_zero_norm' ?_ (by simpa using hc_t.const_mul (10 : ℝ))
            have hev1 : ∀ᶠ k in atTop, cm (ψ (χ k)) ≤ 1 :=
              (eventually_atTop.mpr (Metric.tendsto_atTop.mp hc_t 1 (by norm_num))).mono fun k hk => by
                rw [Real.dist_eq, sub_zero, abs_of_pos (hcm_pos _)] at hk; exact le_of_lt hk
            refine hev1.mono fun k hk1 => ?_
            have hbd := hypDist_exp_scale_bound (hcm_pos (ψ (χ k))) hk1 (vk (χ k) u) (vk (χ k) v)
              (hvk_le1 (χ k) u) (hvk_le1 (χ k) v)
            have hsmul_u : cm (ψ (χ k)) • vk (χ k) u = hypLog (xm (ψ (χ k)) u) := by
              dsimp only [vk]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hcm_pos _)), one_smul]
            have hsmul_v : cm (ψ (χ k)) • vk (χ k) v = hypLog (xm (ψ (χ k)) v) := by
              dsimp only [vk]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hcm_pos _)), one_smul]
            rw [hsmul_u, hsmul_v, hypExp_hypLog, hypExp_hypLog] at hbd
            simpa only [Real.norm_eq_abs, ds] using hbd
          have heq0 : dbar u v - dist (vbar u) (vbar v) = 0 := tendsto_nhds_unique hdiff_t hzero_t
          linarith
        have hdeq : (fun u v => dist (vbar u) (vbar v)) = dbar := funext fun u => funext fun v => hvbar_dist u v
        have hd_ne : (fun u v => dist (vbar u) (vbar v)) ≠ 0 := by
          intro h0; rw [hdeq] at h0
          have hES0 : edgeSum G dbar = 0 := by rw [h0]; exact edgeSum_zero G
          linarith
        exact hprofile_of_att (EuclideanSpace ℝ (Fin M)) (euclidean_strictNegType M) vbar hd_ne
          (by rw [hdeq, hES_bar, hdbar_Cq, mul_one])
  have hi_to_ii : L G = val → kappaTree G = val := fun h => le_antisymm htree_le (h ▸ hL_tree)
  have hi_to_iii : L G = val → kappaHilb G = val := fun h => le_antisymm hhilb_le (h ▸ hL_hilb)
  have hi_to_iv : L G = val → kappaHyp G = val := fun h => le_antisymm hhyp_le (h ▸ hL_hyp)
  have hv_to_i : HasConstOrderedProfile T s → L G = val := fun h => hvi_to_i (hv_to_vi h)
  exact ⟨⟨hi_to_ii, fun h => hv_to_i (hii_to_v h)⟩,
         ⟨fun h => hi_to_iii (hv_to_i (hii_to_v h)), fun h => hi_to_ii (hv_to_i (hiii_to_v h))⟩,
         ⟨fun h => hi_to_iv (hv_to_i (hiii_to_v h)), fun h => hi_to_iii (hv_to_i (hiv_to_v h))⟩,
         ⟨hiv_to_v, fun h => hi_to_iv (hv_to_i h)⟩,
         ⟨hv_to_vi, fun h => hii_to_v (hi_to_ii (hvi_to_i h))⟩⟩

/-! ## Corollary 1.4: Odd-regular line-graph three-factor equivalence -/

/-- **Corollary 1.4 (`Corollary_Ks_LineOdd`)**. -/
theorem _root_.CapsetPaper.PartII.corollary_ks_lineOdd : Corollary_Ks_LineOdd := by
  classical
  intro W _ _ hWne X _ _ s hs3 hsodd hreg val hasThreeFactors
  let stars : Finset (Finset X.edgeSet) :=
    Finset.univ.image (fun v : W => (X.incidenceFinset v).subtype (· ∈ X.edgeSet))
  obtain ⟨hT, hTcard⟩ := lineGraph_star_partition X (by omega : 2 ≤ s) hreg
  have hTne : stars.Nonempty :=
    Finset.card_pos.mp (by rw [hTcard]; exact Fintype.card_pos)
  have hnoiso : HasNoIsolated X.lineGraph := by
    intro e
    rcases e with ⟨e, heX⟩
    induction e using Sym2.ind with
    | h u v =>
      have hdeg : (X.neighborFinset u).card = s := hreg.degree_eq u
      have hne_other : ((X.neighborFinset u).erase v).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ((X.mem_neighborFinset u v).mpr heX), hdeg]; omega
      obtain ⟨w, hw⟩ := hne_other
      have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
      have huw : X.Adj u w := (X.mem_neighborFinset u w).mp (Finset.mem_of_mem_erase hw)
      refine ⟨⟨s(u, w), huw⟩, SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨?_, u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u w⟩⟩
      intro hsub
      have hp := congrArg Subtype.val hsub
      rw [Sym2.eq_iff] at hp
      rcases hp with ⟨_, hvw⟩ | ⟨huw_eq, _⟩
      · exact hwv hvw.symm
      · exact X.ne_of_adj huw huw_eq
  have hval_eq : (s : ℝ) ^ 2 / 4 * (stars.card : ℝ) = val := by
    dsimp only [val]; rw [hTcard]
  obtain ⟨-, h12, h23, h34, h45, h56⟩ :=
    theorem_ks_strictNegType_equiv (X.edgeSet) X.lineGraph stars s hnoiso hT hTne hs3 hsodd
  rw [hval_eq] at h12 h23 h34 h45
  have hprof_iff : HasConstBalanced3Profile stars s ↔ hasThreeFactors := by
    constructor
    · rintro ⟨π, m, hmbds, hprof⟩
      let F : Fin 3 → SimpleGraph W := fun i =>
        { Adj := fun u v => ∃ h : X.Adj u v, π ⟨s(u, v), h⟩ = i
          symm := ⟨fun u v ⟨h, hπ⟩ => ⟨h.symm, by
            have heq : (⟨s(v, u), h.symm⟩ : X.edgeSet) = ⟨s(u, v), h⟩ := Subtype.ext Sym2.eq_swap
            rw [heq]; exact hπ⟩⟩
          loopless := ⟨fun u ⟨h, _⟩ => X.loopless.irrefl u h⟩ }
      let hdecF : ∀ i, DecidableRel (F i).Adj := fun i u v => by
        dsimp only [F]; infer_instance
      have hsum_m : ∑ i : Fin 3, m i = s := by
        obtain ⟨Q₀, hQ₀⟩ := hTne
        have h1 := Finset.card_eq_sum_card_fiberwise (s := Q₀) (t := (Finset.univ : Finset (Fin 3)))
          (f := π) (fun _ _ => Finset.mem_univ _)
        rw [hT.card_eq Q₀ hQ₀] at h1
        rw [← Finset.sum_congr rfl fun i _ => hprof Q₀ hQ₀ i]
        exact h1.symm
      refine ⟨m, F, hdecF, hmbds, hsum_m, fun i => ⟨fun u v ⟨h, _⟩ => h, fun v => ?_⟩, fun u v huv => ?_⟩
      · let Qv : Finset X.edgeSet := (X.incidenceFinset v).subtype (· ∈ X.edgeSet)
        have hQv_mem : Qv ∈ stars := Finset.mem_image_of_mem _ (Finset.mem_univ v)
        have hcard_eq : ((F i).neighborFinset v).card = (Qv.filter (fun e => π e = i)).card := by
          refine Finset.card_bij
            (fun u hu => ⟨s(v, u), ((SimpleGraph.mem_neighborFinset (F i) v u).mp hu).1⟩)
            (fun u hu => ?_) (fun u₁ _ u₂ _ h => ?_) (fun e he => ?_)
          · obtain ⟨hvu, hπ⟩ := (SimpleGraph.mem_neighborFinset (F i) v u).mp hu
            refine Finset.mem_filter.mpr ⟨Finset.mem_subtype.mpr ?_, hπ⟩
            exact SimpleGraph.mem_incidenceFinset.mpr ⟨hvu, Sym2.mem_mk_left v u⟩
          · have hp := congrArg Subtype.val h
            rw [Sym2.eq_iff] at hp
            rcases hp with ⟨_, hu⟩ | ⟨h1, h2⟩
            · exact hu
            · exact h2.trans h1
          · obtain ⟨heQ, hπ⟩ := Finset.mem_filter.mp he
            obtain ⟨heX, hve⟩ := SimpleGraph.mem_incidenceFinset.mp (Finset.mem_subtype.mp heQ)
            rcases e with ⟨e, he'⟩
            induction e using Sym2.ind with
            | h a b =>
              rcases Sym2.mem_iff.mp hve with h1 | h1
              · subst h1
                exact ⟨b, (SimpleGraph.mem_neighborFinset (F i) v b).mpr ⟨he', hπ⟩, rfl⟩
              · subst h1
                have hba : X.Adj v a := he'.symm
                have hπ' : π ⟨s(v, a), hba⟩ = i := by
                  have : (⟨s(v, a), hba⟩ : X.edgeSet) = ⟨s(a, v), he'⟩ := Subtype.ext Sym2.eq_swap
                  rwa [this]
                exact ⟨a, (SimpleGraph.mem_neighborFinset (F i) v a).mpr ⟨hba, hπ'⟩, Subtype.ext Sym2.eq_swap⟩
        change ((F i).neighborFinset v).card = m i
        rw [hcard_eq]
        exact hprof Qv hQv_mem i
      · exact ⟨π ⟨s(u, v), huv⟩, ⟨huv, rfl⟩, fun j ⟨_, hj⟩ => hj.symm⟩
    · rintro ⟨m, F, _, hmbds, _, hfac, hpart⟩
      have hex_col : ∀ e : X.edgeSet, ∃ i : Fin 3, ∀ u v : W, e.1 = s(u, v) → (F i).Adj u v := by
        rintro ⟨e, heX⟩
        induction e using Sym2.ind with
        | h u v =>
          obtain ⟨i, hi, _⟩ := hpart u v heX
          refine ⟨i, fun a b hab => ?_⟩
          rw [Sym2.eq_iff] at hab
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hi
          · exact hi.symm
      choose π hπ using hex_col
      refine ⟨π, m, hmbds, fun Q hQ i => ?_⟩
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hQ
      unfold profileOf
      have hcard_eq : (((X.incidenceFinset v).subtype (· ∈ X.edgeSet)).filter (fun e => π e = i)).card =
          ((F i).neighborFinset v).card := by
        refine Finset.card_bij
          (fun e he => by
            have heQ := Finset.mem_subtype.mp (Finset.mem_filter.mp he).1
            exact (SimpleGraph.mem_incidenceFinset.mp heQ).2 |> fun hve =>
              Classical.choose (Sym2.mem_iff_exists.mp hve))
          (fun e he => ?_) (fun e₁ he₁ e₂ he₂ h => ?_) (fun u hu => ?_)
        · have heQ := Finset.mem_subtype.mp (Finset.mem_filter.mp he).1
          have hve := (SimpleGraph.mem_incidenceFinset.mp heQ).2
          have hπi := (Finset.mem_filter.mp he).2
          have hspec := Classical.choose_spec (Sym2.mem_iff_exists.mp hve)
          rw [SimpleGraph.mem_neighborFinset]
          have hFi := hπ e v (Classical.choose (Sym2.mem_iff_exists.mp hve)) hspec
          rwa [hπi] at hFi
        · have heQ1 := Finset.mem_subtype.mp (Finset.mem_filter.mp he₁).1
          have heQ2 := Finset.mem_subtype.mp (Finset.mem_filter.mp he₂).1
          have hspec1 := Classical.choose_spec (Sym2.mem_iff_exists.mp (SimpleGraph.mem_incidenceFinset.mp heQ1).2)
          have hspec2 := Classical.choose_spec (Sym2.mem_iff_exists.mp (SimpleGraph.mem_incidenceFinset.mp heQ2).2)
          exact Subtype.ext (hspec1.trans ((congrArg (fun x => s(v, x)) h).trans hspec2.symm))
        · have hFuv : (F i).Adj v u := (SimpleGraph.mem_neighborFinset (F i) v u).mp hu
          have hXuv : X.Adj v u := (hfac i).1 hFuv
          let e : X.edgeSet := ⟨s(v, u), hXuv⟩
          have hπe : π e = i := by
            obtain ⟨j, hj, huniq⟩ := hpart v u hXuv
            have h1 := huniq (π e) (hπ e v u rfl)
            have h2 := huniq i hFuv
            exact h1.trans h2.symm
          have he_mem : e ∈ ((X.incidenceFinset v).subtype (· ∈ X.edgeSet)).filter (fun e => π e = i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_subtype.mpr
              (SimpleGraph.mem_incidenceFinset.mpr ⟨hXuv, Sym2.mem_mk_left v u⟩), hπe⟩
          refine ⟨e, he_mem, ?_⟩
          have hspec := Classical.choose_spec (Sym2.mem_iff_exists.mp (SimpleGraph.mem_incidenceFinset.mp
            (Finset.mem_subtype.mp (Finset.mem_filter.mp he_mem).1)).2)
          have hp : s(v, u) = s(v, Classical.choose (Sym2.mem_iff_exists.mp (SimpleGraph.mem_incidenceFinset.mp
              (Finset.mem_subtype.mp (Finset.mem_filter.mp he_mem).1)).2)) := hspec
          rw [Sym2.eq_iff] at hp
          rcases hp with ⟨_, hu'⟩ | ⟨_, hu'⟩
          · exact hu'.symm
          · exact absurd hu'.symm (X.ne_of_adj hXuv)
      rw [hcard_eq]
      exact (hfac i).2.degree_eq v
  refine ⟨h12, h23, h34, (h45.trans h56).trans hprof_iff, ?_⟩
  rintro ⟨m, F, hdecF, hmbds, hsum_m, hfac, _⟩
  rw [Fin.sum_univ_three] at hsum_m
  have hex_odd : ∃ i : Fin 3, Odd (m i) := by
    by_contra hall; push Not at hall
    have h0 := Nat.not_odd_iff_even.mp (hall 0)
    have h1 := Nat.not_odd_iff_even.mp (hall 1)
    have h2 := Nat.not_odd_iff_even.mp (hall 2)
    have hev : Even s := hsum_m ▸ (h0.add h1).add h2
    exact (Nat.not_odd_iff_even.mpr hev) hsodd
  obtain ⟨i, hi_odd⟩ := hex_odd
  exact ⟨m i, hi_odd, (hmbds i).1, (hmbds i).2, F i, hdecF i, hfac i⟩

/-! ## Theorem 3.4: Sharp failure of CAT(0) and Ptolemaic converses for every odd `s ≥ 5` -/

/-- **Theorem 3.4 (`Theorem_Ks_ConverseFailure`)**. -/
theorem _root_.CapsetPaper.PartII.theorem_ks_converseFailure : Theorem_Ks_ConverseFailure := by
  classical
  intro s hs5 hsodd t
  obtain ⟨X, hdecX, hdecL, hconn, htf, hreg, hno_odd⟩ := exists_noOddKFactorGraph s hs5 hsodd
  let _ : DecidableRel X.Adj := hdecX
  let _ : DecidableRel X.lineGraph.Adj := hdecL
  have _ : Nonempty (Fin t) := ⟨⟨0, by
    dsimp only [t, noOddKFactorOrder]; omega⟩⟩
  obtain ⟨hK_eq, hKP_eq⟩ := proposition_ks_cubicalCAT0.2 (Fin t) X s hs5 htf hreg
  rw [Fintype.card_fin] at hK_eq hKP_eq
  obtain ⟨h12, h23, h34, h4f, hf_odd⟩ := corollary_ks_lineOdd (Fin t) X s (by omega) hsodd hreg
  rw [Fintype.card_fin] at h12 h23 h34 h4f
  have hnot_f : ¬ (∃ (m : Fin 3 → ℕ) (F : Fin 3 → SimpleGraph (Fin t)) (_ : ∀ i, DecidableRel (F i).Adj),
      (∀ i, 1 ≤ m i ∧ 2 * m i < s) ∧ (∑ i : Fin 3, m i = s) ∧
      (∀ i, IsDFactor X (F i) (m i)) ∧
      (∀ u v, X.Adj u v → ∃! i : Fin 3, (F i).Adj u v)) := by
    intro hf
    obtain ⟨k, hk_odd, hk1, h2k, F, hdecF, hfac⟩ := hf_odd hf
    exact hno_odd k hk_odd hk1 (by omega) ⟨F, hdecF, hfac⟩
  have hne_hyp : kappaHyp X.lineGraph ≠ (s : ℝ) ^ 2 / 4 * (t : ℝ) := fun h => hnot_f (h4f.mp h)
  have hne_hilb : kappaHilb X.lineGraph ≠ (s : ℝ) ^ 2 / 4 * (t : ℝ) := fun h => hne_hyp (h34.mp h)
  have hne_tree : kappaTree X.lineGraph ≠ (s : ℝ) ^ 2 / 4 * (t : ℝ) := fun h => hne_hilb (h23.mp h)
  have hne_L : L X.lineGraph ≠ (s : ℝ) ^ 2 / 4 * (t : ℝ) := fun h => hne_tree (h12.mp h)
  obtain ⟨hT, hTcard⟩ := lineGraph_star_partition X (by omega : 2 ≤ s) hreg
  have hKM_le : kappaM X.lineGraph ≤ (s : ℝ) ^ 2 / 4 * (t : ℝ) := by
    have := kappaM_le_cliquePartition hT
    rw [hTcard, Fintype.card_fin] at this; linarith
  obtain ⟨hL_tree, _, _⟩ := L_le_kappa_classes X.lineGraph
  have htree_le : kappaTree X.lineGraph ≤ (s : ℝ) ^ 2 / 4 * (t : ℝ) :=
    (kappaOver_le_of X.lineGraph IsTreeConfig
      (fun _ ⟨_, _, _, x, hx⟩ => ⟨fun u => by rw [hx, dist_self], fun u v => by rw [hx, hx, dist_comm],
        fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _⟩)
      (kappaOver_nonneg_of X.lineGraph IsPseudometric fun _ h => h)
      fun _ hd => edgeSum_le_kappaOver_of X.lineGraph IsPseudometric (fun _ h => h)
        (let ⟨_, _, _, x, hx⟩ := hd
         ⟨fun u => by rw [hx, dist_self], fun u v => by rw [hx, hx, dist_comm],
          fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _⟩)).trans hKM_le
  have hhilb_le : kappaHilb X.lineGraph ≤ (s : ℝ) ^ 2 / 4 * (t : ℝ) :=
    (kappaOver_le_of X.lineGraph IsHilbConfig
      (fun _ ⟨_, _, _, _, x, hx⟩ => ⟨fun u => by rw [hx, dist_self], fun u v => by rw [hx, hx, dist_comm],
        fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _⟩)
      (kappaOver_nonneg_of X.lineGraph IsPseudometric fun _ h => h)
      fun _ hd => edgeSum_le_kappaOver_of X.lineGraph IsPseudometric (fun _ h => h)
        (let ⟨_, _, _, _, x, hx⟩ := hd
         ⟨fun u => by rw [hx, dist_self], fun u v => by rw [hx, hx, dist_comm],
          fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _⟩)).trans hKM_le
  have hhyp_le : kappaHyp X.lineGraph ≤ (s : ℝ) ^ 2 / 4 * (t : ℝ) :=
    (kappaOver_le_of X.lineGraph IsHypConfig
      (fun _ ⟨_, _, x, hx⟩ => ⟨fun u => by rw [hx, dist_self], fun u v => by rw [hx, hx, dist_comm],
        fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _⟩)
      (kappaOver_nonneg_of X.lineGraph IsPseudometric fun _ h => h)
      fun _ hd => edgeSum_le_kappaOver_of X.lineGraph IsPseudometric (fun _ h => h)
        (let ⟨_, _, x, hx⟩ := hd
         ⟨fun u => by rw [hx, dist_self], fun u v => by rw [hx, hx, dist_comm],
          fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _⟩)).trans hKM_le
  exact ⟨X, hdecX, hdecL, hconn, htf, hreg, hno_odd,
    lt_of_le_of_ne (hL_tree.trans htree_le) hne_L,
    lt_of_le_of_ne htree_le hne_tree,
    lt_of_le_of_ne hhilb_le hne_hilb,
    lt_of_le_of_ne hhyp_le hne_hyp,
    hK_eq, hKP_eq⟩

end CapsetPaper.PartII.KsDecomp
