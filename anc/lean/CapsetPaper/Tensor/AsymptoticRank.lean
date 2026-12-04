module

public import CapsetPaper.Tensor.Lemmas
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotic rank: Fekete's lemma and basic properties

* `asymptoticRankIsLimit` — the statement `AsymptoticRankIsLimit K J` (nonempty party set):
  `R(T^{⊗m})^{1/m} → R̃(T)` (Fekete's lemma, Mathlib's `Submultiplicative.tendsto_lim`, whose
  limit is by definition our `asymptoticRank`).
* `asymptoticRank_le_rpow`, `asymptoticRank_mono`, `asymptoticRank_tpow`,
  `one_le_asymptoticRank`.
-/

@[expose] public section

namespace CapsetPaper.Tensor

open Filter Topology

universe u

variable {K : Type u} {J : Type}

section Semiring

variable [CommSemiring K] [Fintype J] [Nonempty J]

theorem rank_tpow_submultiplicative [DecidableEq J] (T : Tensor K J) :
    Submultiplicative (fun m : ℕ => ((T.tpow m).rank : ℝ)) := fun m n => by
  show ((T.tpow (m + n)).rank : ℝ) ≤ ((T.tpow m).rank : ℝ) * ((T.tpow n).rank : ℝ)
  exact_mod_cast rank_tpow_add_le T m n

/-- Fekete: `R(T^{⊗m})^{1/m} → R̃(T)`. -/
theorem tendsto_asymptoticRank (T : Tensor K J) :
    Tendsto (fun m : ℕ => ((T.tpow m).rank : ℝ) ^ ((m : ℝ)⁻¹)) atTop (𝓝 T.asymptoticRank) := by
  classical
  exact (rank_tpow_submultiplicative T).tendsto_lim (fun _ => Nat.cast_nonneg _)

/-- The statement `AsymptoticRankIsLimit K J`, for a nonempty party set. -/
theorem asymptoticRankIsLimit : AsymptoticRankIsLimit K J :=
  fun T => tendsto_asymptoticRank T

theorem asymptoticRank_le_rpow (T : Tensor K J) {m : ℕ} (hm : m ≠ 0) :
    T.asymptoticRank ≤ ((T.tpow m).rank : ℝ) ^ ((m : ℝ)⁻¹) := by
  classical
  exact (rank_tpow_submultiplicative T).lim_le_rpow (fun _ => Nat.cast_nonneg _) hm

omit [Nonempty J] in
theorem asymptoticRank_nonneg (T : Tensor K J) : 0 ≤ T.asymptoticRank :=
  le_csInf ⟨_, 1, Set.mem_Ici.2 le_rfl, rfl⟩ (by
    rintro _ ⟨m, -, rfl⟩
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- `R̃` is monotone under restriction. -/
theorem asymptoticRank_mono [DecidableEq J] {X Y : Tensor K J} (h : X ≤ Y) :
    X.asymptoticRank ≤ Y.asymptoticRank := by
  refine le_csInf ⟨_, 1, Set.mem_Ici.2 le_rfl, rfl⟩ ?_
  rintro _ ⟨m, hm, rfl⟩
  have hm0 : m ≠ 0 := by
    have : 1 ≤ m := hm
    omega
  refine (asymptoticRank_le_rpow X hm0).trans ?_
  refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  exact_mod_cast rank_mono (tpow_mono h m)

/-- Restriction-equivalent tensors have equal rank. -/
theorem rank_eq_of_le_of_le [DecidableEq J] {X Y : Tensor K J} (h₁ : X ≤ Y) (h₂ : Y ≤ X) :
    X.rank = Y.rank :=
  le_antisymm (rank_mono h₁) (rank_mono h₂)

/-- `R̃(T^{⊗m}) = R̃(T)^m` for `m ≥ 1`. -/
theorem asymptoticRank_tpow [DecidableEq J] (T : Tensor K J) {m : ℕ} (hm : 0 < m) :
    (T.tpow m).asymptoticRank = T.asymptoticRank ^ m := by
  have hA := tendsto_asymptoticRank (T.tpow m)
  have hmk : Tendsto (fun k : ℕ => m * k) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun k hk => le_trans hk (Nat.le_mul_of_pos_left k hm)⟩
  have hB := ((tendsto_asymptoticRank T).comp hmk).pow m
  refine tendsto_nhds_unique hA (hB.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp only [Function.comp]
  have hr : ((T.tpow m).tpow k).rank = (T.tpow (m * k)).rank :=
    rank_eq_of_le_of_le (tpow_tpow_le T m k) (le_tpow_tpow T m k)
  rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  have hk' : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

end Semiring

section Field

variable [Field K] [Fintype J] [Nonempty J]

omit [Fintype J] [Nonempty J] in
/-- A tensor power of a nonzero tensor is nonzero. -/
theorem tpow_nonzero {T : Tensor K J} (hT : T.Nonzero) (k : ℕ) : (T.tpow k).Nonzero := by
  obtain ⟨i, hi⟩ := hT
  refine ⟨(fun j (_ : Fin k) => i j : (j : J) → Fin k → T.idx j), ?_⟩
  show ∏ _t : Fin k, T.coeff (fun j => i j) ≠ 0
  rw [Finset.prod_const]
  exact pow_ne_zero _ hi

/-- A nonzero tensor has rank at least `1`. -/
theorem one_le_rank [DecidableEq J] {T : Tensor K J} (hT : T.Nonzero) : 1 ≤ T.rank := by
  by_contra h
  have h0 : T.rank = 0 := by omega
  obtain ⟨v, hv⟩ := exists_decomp_rank T
  obtain ⟨i, hi⟩ := hT
  apply hi
  rw [hv i]
  have : IsEmpty (Fin T.rank) := by rw [h0]; exact Fin.isEmpty'
  exact Fintype.sum_empty _

/-- A nonzero tensor has asymptotic rank at least `1`. -/
theorem one_le_asymptoticRank {T : Tensor K J} (hT : T.Nonzero) : 1 ≤ T.asymptoticRank := by
  classical
  refine le_csInf ⟨_, 1, Set.mem_Ici.2 le_rfl, rfl⟩ ?_
  rintro _ ⟨m, -, rfl⟩
  have h1 : (1 : ℝ) ≤ ((T.tpow m).rank : ℝ) := by exact_mod_cast one_le_rank (tpow_nonzero hT m)
  exact Real.one_le_rpow h1 (inv_nonneg.2 (Nat.cast_nonneg _))

end Field

/-- `asymptoticRankIsLimit` with exactly the binders of the statement `AsymptoticRankIsLimit K J`
(explicit `K` and `J`). -/
theorem asymptoticRankIsLimit_exact (K : Type u) [CommSemiring K] (J : Type) [Fintype J]
    [Nonempty J] : AsymptoticRankIsLimit K J :=
  asymptoticRankIsLimit

end CapsetPaper.Tensor

end
