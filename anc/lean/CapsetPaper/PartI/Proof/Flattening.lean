module

public import CapsetPaper.Tensor.AsymptoticRank
public import CapsetPaper.Tensor.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The flattening lower bound `R̃(T) ≥ r₁(T)`

Classical: the local rank `r₁(T)` is the rank of the flattening `T₁ : K^{n₁} ← K^{n₂} ⊗ K^{n₃}`.
* `flatRank_le_rank`: a decomposition into `R` simple tensors factors every flattening through
  `K^R`, so flattening ranks are at most the tensor rank.
* `exists_isUnit_submatrix`: a matrix of rank `r` has an invertible `r × r` submatrix `N`.
* The flattening of `T^{⊗m}` contains the `m`-th Kronecker power of `N`, which is invertible (its
  inverse is the Kronecker power of `N⁻¹`); so `r^m ≤ R(T^{⊗m})` and
  `r ≤ inf_m R(T^{⊗m})^{1/m} = R̃(T)`: `flatRank_le_asymptoticRank` (every flattening, every party
  set), `localRank_le_asymptoticRank'` (every party), `localRank_le_asymptoticRank` (party `1` of a
  three-tensor).
-/

@[expose] public section

namespace CapsetPaper.PartI

open Matrix

universe u

section MatrixLemmas

variable {k : Type u} [Field k] {R C : Type} [Fintype R] [Fintype C]

omit [Fintype R] in
/-- A matrix of rank `r` has `r` linearly independent columns. -/
theorem exists_col_li (M : Matrix R C k) :
    ∃ b : Fin M.rank → C, LinearIndependent k (fun β => M.col (b β)) := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' k M.col
  have : Fintype κ := Fintype.ofInjective a ha
  have hcard : Fintype.card κ = M.rank := by
    rw [rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  let e : Fin M.rank ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨a ∘ e, hli.comp e e.injective⟩

/-- A matrix of rank `r` has an invertible `r × r` submatrix. -/
theorem exists_isUnit_submatrix (M : Matrix R C k) :
    ∃ (a : Fin M.rank → R) (b : Fin M.rank → C), IsUnit (M.submatrix a b) := by
  classical
  obtain ⟨b, hb⟩ := exists_col_li M
  set M' : Matrix R (Fin M.rank) k := M.submatrix id b with hM'
  have hcol : M'.col = fun β => M.col (b β) := rfl
  have hrank' : M'.rank = M.rank := by
    rw [rank_eq_finrank_span_cols, hcol, finrank_span_eq_card hb, Fintype.card_fin]
  have hrankT : M'ᵀ.rank = M.rank := by rw [rank_transpose, hrank']
  obtain ⟨a', ha'⟩ := exists_col_li M'ᵀ
  refine ⟨a' ∘ Fin.cast hrankT.symm, b, ?_⟩
  rw [← linearIndependent_row_iff_isUnit]
  have : (M.submatrix (a' ∘ Fin.cast hrankT.symm) b).row =
      (fun α => M'ᵀ.col (a' α)) ∘ Fin.cast hrankT.symm := by
    funext α β; rfl
  rw [this]
  exact ha'.comp _ (Fin.cast_injective _)

end MatrixLemmas

section TensorLemmas

variable {k : Type u} [Field k]

/-- Flattening ranks are at most the tensor rank. -/
theorem flatRank_le_rank {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] (T : Tensor k J)
    (A : Finset J) : T.flatRank A ≤ T.rank := by
  classical
  obtain ⟨v, hv⟩ := Tensor.exists_decomp_rank T
  let U : Matrix ((j : A) → T.idx j) (Fin T.rank) k :=
    fun a s => ∏ j : J, if h : j ∈ A then v s j (a ⟨j, h⟩) else 1
  let W : Matrix (Fin T.rank) ((j : {j // j ∉ A}) → T.idx j) k :=
    fun s b => ∏ j : J, if h : j ∈ A then 1 else v s j (b ⟨j, h⟩)
  have hUW : T.flatten A = U * W := by
    ext a b
    rw [Matrix.mul_apply]
    show T.coeff _ = _
    rw [hv]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [U, W]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ A
    · simp only [hj, dite_true, mul_one]
    · simp only [hj, dite_false, one_mul]
  unfold Tensor.flatRank
  rw [hUW]
  exact (Matrix.rank_mul_le_left U W).trans ((Matrix.rank_le_card_width U).trans (Fintype.card_fin _).le)

/-- **The flattening lower bound**: every flattening rank is at most the asymptotic rank,
`rank(T_A) ≤ R̃(T)` for every set `A` of parties. -/
theorem flatRank_le_asymptoticRank {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (T : Tensor k J) (A : Finset J) : (T.flatRank A : ℝ) ≤ T.asymptoticRank := by
  classical
  set r := T.flatRank A with hr
  obtain ⟨a, b, hN⟩ := exists_isUnit_submatrix (T.flatten A)
  set N := (T.flatten A).submatrix a b with hNdef
  have hdet : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).1 hN
  have hNinv : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N hdet
  have key : ∀ m : ℕ, r ^ m ≤ (T.tpow m).rank := by
    intro m
    let rowIdx : (Fin m → Fin (T.flatten A).rank) →
        (j : A) → (T.tpow m).idx j :=
      fun α j => (fun t => a (α t) j : Fin m → T.idx j)
    let colIdx : (Fin m → Fin (T.flatten A).rank) →
        (j : {j : J // j ∉ A}) → (T.tpow m).idx j :=
      fun β j => (fun t => b (β t) j : Fin m → T.idx j)
    let Mm : Matrix (Fin m → Fin (T.flatten A).rank) (Fin m → Fin (T.flatten A).rank) k :=
      fun α β => ∏ t : Fin m, N (α t) (β t)
    let Nm : Matrix (Fin m → Fin (T.flatten A).rank) (Fin m → Fin (T.flatten A).rank) k :=
      fun α β => ∏ t : Fin m, N⁻¹ (α t) (β t)
    have hsub : ((T.tpow m).flatten A).submatrix rowIdx colIdx = Mm := by
      ext α β
      show ∏ t : Fin m, T.coeff _ = ∏ t : Fin m, T.coeff _
      refine Finset.prod_congr rfl fun t _ => ?_
      congr 1
      funext j
      by_cases hj : j ∈ A
      · simp only [hj, ↓reduceDIte]; rfl
      · simp only [hj, ↓reduceDIte]; rfl
    have hprod : Mm * Nm = 1 := by
      ext α γ
      rw [Matrix.mul_apply]
      have h1 : ∑ β : Fin m → Fin (T.flatten A).rank, Mm α β * Nm β γ =
          ∏ t : Fin m, ∑ c, N (α t) c * N⁻¹ c (γ t) := by
        rw [Finset.prod_univ_sum]
        simp only [Fintype.piFinset_univ]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [← Finset.prod_mul_distrib]
      rw [h1]
      simp_rw [← Matrix.mul_apply, hNinv, Matrix.one_apply]
      by_cases hαγ : α = γ
      · subst hαγ; simp
      · obtain ⟨t, ht⟩ : ∃ t, α t ≠ γ t := by
          by_contra hcon
          push Not at hcon
          exact hαγ (funext hcon)
        simp only [hαγ, ↓reduceIte]
        exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
    have hrank1 : (1 : Matrix (Fin m → Fin (T.flatten A).rank)
        (Fin m → Fin (T.flatten A).rank) k).rank = r ^ m := by
      rw [Matrix.rank_one, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      rfl
    calc r ^ m = (Mm * Nm).rank := by rw [hprod, hrank1]
      _ ≤ Mm.rank := Matrix.rank_mul_le_left Mm Nm
      _ = (((T.tpow m).flatten A).submatrix rowIdx colIdx).rank := by rw [hsub]
      _ ≤ ((T.tpow m).flatten A).rank := Matrix.rank_submatrix_le _ _ _
      _ ≤ (T.tpow m).rank := flatRank_le_rank (T.tpow m) A
  refine le_csInf ⟨_, 1, Set.mem_Ici.2 le_rfl, rfl⟩ ?_
  rintro _ ⟨m, hm, rfl⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (Set.mem_Ici.1 hm)
  calc (r : ℝ) = ((r : ℝ) ^ m) ^ ((m : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hm0.ne',
          Real.rpow_one]
    _ ≤ ((T.tpow m).rank : ℝ) ^ ((m : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast key m) (by positivity)

/-- **The flattening lower bound** at every party: `r_j(T) ≤ R̃(T)`. -/
theorem localRank_le_asymptoticRank' {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (T : Tensor k J) (j : J) : (T.localRank j : ℝ) ≤ T.asymptoticRank :=
  flatRank_le_asymptoticRank T {j}

/-- `R̃(T) ≥ r₁(T)` for three-tensors (the form used in Theorems A and B). -/
theorem localRank_le_asymptoticRank (T : Tensor k (Fin 3)) :
    (T.localRank 0 : ℝ) ≤ T.asymptoticRank :=
  localRank_le_asymptoticRank' T 0

end TensorLemmas

end CapsetPaper.PartI

end

#print axioms CapsetPaper.PartI.flatRank_le_asymptoticRank
#print axioms CapsetPaper.PartI.localRank_le_asymptoticRank'
#print axioms CapsetPaper.PartI.localRank_le_asymptoticRank
