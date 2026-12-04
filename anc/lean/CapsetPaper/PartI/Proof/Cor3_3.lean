module

public import CapsetPaper.PartI.Proof.Prop3_2
public import CapsetPaper.PartI.Proof.Lemma3_1
public import CapsetPaper.PartI.Proof.Thm4_6
public import CapsetPaper.Tensor.Strassen.Main

/-!
# Corollary 3.3 (Fermat–Weber criterion), and Theorem 4.6

"Let `F` be a spectral point on three parties.  It is a spectral space on at most three points with
`δ = 1`.  By (H5) and (H6) this space embeds, with prices, into a Hadamard spectral space `Y`, in
which three sites `xᵢ` realize `F`.  Let `p ∈ X` be a weighted Fermat point (Lemma 3.1).
Proposition 3.2 gives `log F(T) ≤ ∑ᵢ log(rᵢ) d(p, xᵢ) ≤ log D · f_w(p) = log D · FW_w(x) ≤ log D`.
Now apply (2)."

Lean: (H1)'s quotient clause gives the spectral space on at most three points, (H5) the embedding,
(H6) curvature; (2) is Strassen's duality (`strassenDuality`).
-/

@[expose] public section

namespace CapsetPaper.PartI

open Set CapsetPaper.Geom CapsetPaper.Tensor

universe u

/-- Every spectral point on three parties is realized by three sites of a Hadamard spectral
space. -/
theorem exists_realization {k : Type u} [Field k] (hcalc : H_calc k) (hgeod : H_geod k)
    (hcat : H_cat k) (F : SpectralPoint k (Fin 3)) :
    ∃ (Z : Type) (_ : MetricSpace Z) (P : SpectralSpace k Z) (x : Fin 3 → Z),
      IsHadamard Z ∧ P.Realizes x F := by
  obtain ⟨Q, _, PQ, π, -, -, hprice⟩ := hcalc.2.2.2 (Fin 3) F
  obtain ⟨Z, _, PZ, e, hcomp, hU, hiso, hpres⟩ := hgeod.1 Q PQ
  have hcat0 : IsCAT0 Z := hcat Z ⟨PZ⟩ hcomp hU.1
  refine ⟨Z, inferInstance, PZ, e ∘ π, ⟨hcat0, hcomp⟩, ?_, fun T hT => ?_⟩
  · -- `δ(x) = 1`
    have h1 := hpres (Fin 3) (Tensor.unit 2) (Euclid.unit_two_nonzero (Fin 3)) π
    have h2 := hprice (Fin 3) (Tensor.unit 2) (Euclid.unit_two_nonzero (Fin 3)) id
    have hid : (fun i => π i) = π ∘ id := rfl
    rw [h1, show (π : Fin 3 → Q) = π ∘ id from rfl, h2]
    unfold SpectralPoint.priceAt SpectralPoint.price
    have hF : F ((Tensor.unit 2 : Tensor k (Fin 3)).group id) = 2 := by
      rw [le_antisymm (F.mono' _ _ (group_id_le _)) (F.mono' _ _ (le_group_id _)), F.map_unit' 2]
      norm_num
    rw [hF]
    norm_num
  · -- the prices of `F`
    have h1 := hpres (Fin 3) T hT π
    have h2 := hprice (Fin 3) T hT id
    show Real.logb 2 (F T : ℝ) = PZ.price T (e ∘ π)
    rw [h1, show (π : Fin 3 → Q) = π ∘ id from rfl, h2]
    unfold SpectralPoint.priceAt SpectralPoint.price
    rw [le_antisymm (F.mono' _ _ (group_id_le T)) (F.mono' _ _ (le_group_id T))]

/-- **Corollary 3.3 (Fermat–Weber criterion).** -/
theorem cor3_3 : Cor3_3.{u} := by
  intro k _ hcalc hstar hgeod hcat w hw h7 D hD T hT
  obtain ⟨⟨F₀, hF₀⟩, -⟩ := strassenDuality k (Fin 3) (by decide) T
  rw [← hF₀]
  -- realize `F₀`
  obtain ⟨Z, _, P, x, hHad, hreal⟩ := exists_realization hcalc hgeod hcat F₀
  obtain ⟨p, hpX, hpmin⟩ := lemma3_1 Z hHad x w hw
  have hstar32 := prop3_2 k hcalc hstar hgeod Z P hHad x F₀ hreal p hpX T
  have hD0 : (0 : ℝ) < D := by linarith
  have hlogD : 0 ≤ Real.logb 2 D := Real.logb_nonneg (by norm_num) hD
  -- `log rᵢ ≤ wᵢ log D`
  have hr : ∀ i, Real.logb 2 (T.localRank i) ≤ w i * Real.logb 2 D := by
    intro i
    rcases Nat.eq_zero_or_pos (T.localRank i) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.logb_zero]
      exact mul_nonneg (hw i) hlogD
    · have hpos' : (0 : ℝ) < T.localRank i := by exact_mod_cast hpos
      calc Real.logb 2 (T.localRank i) ≤ Real.logb 2 (D ^ w i) :=
            Real.logb_le_logb_of_le (by norm_num) hpos' (hT i)
        _ = w i * Real.logb 2 D := Real.logb_rpow_eq_mul_logb_of_pos hD0
  -- `f_w(p) = FW_w(x) ≤ δ(x) = 1`
  have hfw : fw w x p ≤ 1 := by
    have : Nonempty Z := ⟨p⟩
    have hFW : FW w x = fw w x p := by
      refine le_antisymm (ciInf_le ⟨0, ?_⟩ p) (le_ciInf hpmin)
      rintro _ ⟨q, rfl⟩
      exact Euclid.fw_nonneg hw x q
    have := h7 Z P hHad x
    rw [hFW] at this
    have h1 : δ3 P x = 1 := hreal.1
    linarith
  have hsum : ∑ i, Real.logb 2 (T.localRank i) * dist p (x i) ≤ Real.logb 2 D := by
    calc ∑ i, Real.logb 2 (T.localRank i) * dist p (x i)
        ≤ ∑ i, (w i * Real.logb 2 D) * dist p (x i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hr i) dist_nonneg
      _ = Real.logb 2 D * fw w x p := by
          unfold fw; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ Real.logb 2 D * 1 := mul_le_mul_of_nonneg_left hfw hlogD
      _ = Real.logb 2 D := mul_one _
  have hlog : Real.logb 2 (F₀ T : ℝ) ≤ Real.logb 2 D := hstar32.trans hsum
  rcases (NNReal.coe_nonneg (F₀ T)).eq_or_lt with h0 | hpos
  · show ((F₀ T : NNReal) : ℝ) ≤ D
    rw [← h0]; exact hD0.le
  · exact (Real.logb_le_logb (by norm_num) hpos hD0).1 hlog

/-- **Theorem 4.6.** -/
theorem thm4_6 : Thm4_6.{u} := thm4_6_of_cor3_3 cor3_3

end CapsetPaper.PartI

end

#print axioms CapsetPaper.PartI.cor3_3
#print axioms CapsetPaper.PartI.thm4_6
