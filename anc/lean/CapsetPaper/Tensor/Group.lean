module

public import CapsetPaper.Tensor.AsymptoticRank
public import CapsetPaper.Tensor.Strassen.Laws

/-!
# Grouping parties does not increase (asymptotic) rank

For `T` on parties `ι` and `x : ι → J`, `T.group x` groups the parties of each fibre of `x`.
* `hasDecomp_group`: a decomposition of `T` into `r` simple tensors groups to one of `T.group x`;
* `group_tpow`: `(T^{⊗m}).group x ≅ (T.group x)^{⊗m}`;
* `asymptoticRank_group_le`: `R̃(T.group x) ≤ R̃(T)`.
-/

@[expose] public section

namespace CapsetPaper.Tensor

universe u

variable {K : Type u} [Field K] {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
  [DecidableEq J]

theorem hasDecomp_group {T : Tensor K ι} {r : ℕ} (h : HasDecomp T r) (x : ι → J) :
    HasDecomp (T.group x) r := by
  obtain ⟨v, hv⟩ := h
  refine ⟨fun s j (g : (i : {i : ι // x i = j}) → T.idx i.1) => ∏ i, v s i.1 (g i), fun g => ?_⟩
  show T.coeff (fun i => g (x i) ⟨i, rfl⟩) = _
  rw [hv]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Fintype.prod_fiberwise (fun i => x i) (fun i => v s i (g (x i) ⟨i, rfl⟩))]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨i, rfl⟩ := i
  rfl

theorem group_tpow (T : Tensor K ι) (x : ι → J) (m : ℕ) :
    RestrEq ((T.tpow m).group x) ((T.group x).tpow m) := by
  refine restrEq_of_equivs (fun j => Equiv.piComm _) ?_
  intro g
  rfl

theorem rank_group_le [Nonempty ι] (T : Tensor K ι) (x : ι → J) :
    (T.group x).rank ≤ T.rank :=
  rank_le_of_hasDecomp (hasDecomp_group (exists_decomp_rank T) x)

/-- **Grouping does not increase asymptotic rank.** -/
theorem asymptoticRank_group_le [Nonempty ι] [Nonempty J] (T : Tensor K ι) (x : ι → J) :
    (T.group x).asymptoticRank ≤ T.asymptoticRank := by
  refine le_csInf ⟨_, 1, Set.mem_Ici.2 le_rfl, rfl⟩ ?_
  rintro _ ⟨m, hm, rfl⟩
  have hm0 : m ≠ 0 := by have : 1 ≤ m := hm; omega
  have h1 := asymptoticRank_le_rpow (T.group x) hm0
  have hr : ((T.group x).tpow m).rank ≤ (T.tpow m).rank := by
    have e := group_tpow T x m
    calc ((T.group x).tpow m).rank ≤ ((T.tpow m).group x).rank := rank_mono e.2
      _ ≤ (T.tpow m).rank := rank_group_le _ x
  calc (T.group x).asymptoticRank ≤ (((T.group x).tpow m).rank : ℝ) ^ ((m : ℝ)⁻¹) := h1
    _ ≤ ((T.tpow m).rank : ℝ) ^ ((m : ℝ)⁻¹) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hr) (by positivity)

end CapsetPaper.Tensor

end
