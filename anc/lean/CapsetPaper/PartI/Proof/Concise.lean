module

public import CapsetPaper.PartI.Proof.Flattening

/-!
# Concise forms

`exists_le_ofArray_localRank`: every tensor is a restriction of a tensor of format at most its
local ranks (`T = (B₁ ⊗ ⋯ ⊗ B_J) T'`, the Tucker form).  For each party `j`, `B_j` is a basis of
the span of the `j`-slices (columns of `sliceMat T j`, whose rank is at most `r_j(T)`), `L_j` a left
inverse of `B_j` (`exists_proj`); `P_j = B_j L_j` fixes every slice, hence (`multi_fix`) the product
of the `P_j` fixes `T`, and `T' = (L₁ ⊗ ⋯ ⊗ L_J) T`.
-/

@[expose] public section

namespace CapsetPaper.PartI

open Matrix

universe u

section Concise

variable {k : Type u} [Field k] {J : Type} [Fintype J] [DecidableEq J]

/-- The `j`-slice matrix: rows `T.idx j`, columns full index tuples (whose `j`-entry is replaced). -/
noncomputable def sliceMat (T : Tensor k J) (j : J) : Matrix (T.idx j) ((l : J) → T.idx l) k :=
  fun a i => T.coeff (Function.update i j a)

theorem rank_sliceMat_le (T : Tensor k J) (j : J) : (sliceMat T j).rank ≤ T.localRank j := by
  classical
  let e : T.idx j → ((l : ({j} : Finset J)) → T.idx l) :=
    fun a l => cast (congrArg T.idx (Finset.mem_singleton.1 l.2).symm) a
  let c : ((l : J) → T.idx l) → ((l : {l // l ∉ ({j} : Finset J)}) → T.idx l) := fun i l => i l
  have h : sliceMat T j = (T.flatten {j}).submatrix e c := by
    ext a i
    show T.coeff (Function.update i j a) = T.coeff _
    congr 1
    funext l
    by_cases hl : l = j
    · subst hl
      simp [e]
    · have : l ∉ ({j} : Finset J) := by simpa using hl
      simp [Function.update_of_ne hl, this, c]
  unfold Tensor.localRank Tensor.flatRank
  rw [h]
  exact Matrix.rank_submatrix_le _ _ _

/-- A projection `P = B L` through `k^ρ`, `ρ ≤ r_j(T)`, fixing every `j`-slice of `T`. -/
theorem exists_proj (T : Tensor k J) (j : J) :
    ∃ (ρ : ℕ) (B : Matrix (T.idx j) (Fin ρ) k) (L : Matrix (Fin ρ) (T.idx j) k),
      ρ ≤ T.localRank j ∧
      ∀ (i : (l : J) → T.idx l) (a : T.idx j),
        ∑ a', (B * L) a a' * T.coeff (Function.update i j a') =
          T.coeff (Function.update i j a) := by
  classical
  set M := sliceMat T j with hM
  obtain ⟨b, hb⟩ := exists_col_li M
  set B : Matrix (T.idx j) (Fin M.rank) k := M.submatrix id b with hB
  have hBcol : B.col = fun β => M.col (b β) := rfl
  -- the columns of `M` lie in the span of the columns of `B`
  have hspan : Submodule.span k (Set.range B.col) = Submodule.span k (Set.range M.col) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_mono
      rintro _ ⟨β, rfl⟩
      exact ⟨b β, rfl⟩
    · rw [hBcol, finrank_span_eq_card hb, Fintype.card_fin, ← rank_eq_finrank_span_cols]
  -- a left inverse of `B`, through an invertible square submatrix
  have hrankB : Bᵀ.rank = M.rank := by
    rw [rank_transpose, rank_eq_finrank_span_cols, hBcol, finrank_span_eq_card hb, Fintype.card_fin]
  obtain ⟨a, ha⟩ := exists_col_li Bᵀ
  let a' : Fin M.rank → T.idx j := a ∘ Fin.cast hrankB.symm
  let N : Matrix (Fin M.rank) (Fin M.rank) k := B.submatrix a' id
  have hN : IsUnit N := by
    rw [← linearIndependent_row_iff_isUnit]
    have : N.row = (fun α => Bᵀ.col (a α)) ∘ Fin.cast hrankB.symm := by
      funext α β; rfl
    rw [this]
    exact ha.comp _ (Fin.cast_injective _)
  let S : Matrix (Fin M.rank) (T.idx j) k := fun α a₀ => if a' α = a₀ then 1 else 0
  have hSB : S * B = N := by
    ext α β
    rw [Matrix.mul_apply]
    simp only [S, N, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Matrix.submatrix_apply, id]
  have hLB : (N⁻¹ * S) * B = 1 := by
    rw [Matrix.mul_assoc, hSB, Matrix.nonsing_inv_mul N ((Matrix.isUnit_iff_isUnit_det N).1 hN)]
  refine ⟨M.rank, B, N⁻¹ * S, rank_sliceMat_le T j, fun i a₀ => ?_⟩
  set L := N⁻¹ * S with hL
  -- the slice through `i` is a combination of the columns of `B`
  have hmem : M.col i ∈ Submodule.span k (Set.range B.col) :=
    hspan ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hmem
  have hv : ∀ x, T.coeff (Function.update i j x) = ∑ β, c β * B x β := by
    intro x
    have h1 := congrFun hc x
    rw [Finset.sum_apply] at h1
    refine h1.symm.trans (Finset.sum_congr rfl fun β _ => ?_)
    rfl
  have hBLB : ∀ β, ∑ x, (B * L) a₀ x * B x β = B a₀ β := by
    intro β
    have h := congrFun (congrFun (show (B * L) * B = B by
      rw [Matrix.mul_assoc, hLB, Matrix.mul_one]) a₀) β
    rwa [Matrix.mul_apply] at h
  simp_rw [hv]
  calc ∑ x, (B * L) a₀ x * ∑ β, c β * B x β
      = ∑ β, c β * ∑ x, (B * L) a₀ x * B x β := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ β, c β * B a₀ β := by simp_rw [hBLB]

/-- If each `P_j` fixes every `j`-slice of `T`, the product `⊗_j P_j` fixes `T`. -/
theorem multi_fix (T : Tensor k J) (P : (j : J) → Matrix (T.idx j) (T.idx j) k)
    (hP : ∀ j (i : (l : J) → T.idx l) (a : T.idx j),
      ∑ a', P j a a' * T.coeff (Function.update i j a') = T.coeff (Function.update i j a))
    (i : (l : J) → T.idx l) :
    ∑ i' : (l : J) → T.idx l, (∏ j, P j (i j) (i' j)) * T.coeff i' = T.coeff i := by
  classical
  suffices H : ∀ s : Finset J, ∀ i : (l : J) → T.idx l,
      ∑ i' : (l : J) → T.idx l, (∏ j ∈ s, P j (i j) (i' j)) *
        (∏ j ∈ sᶜ, if i' j = i j then (1 : k) else 0) * T.coeff i' = T.coeff i by
    have h := H Finset.univ i
    simp only [Finset.compl_univ, Finset.prod_empty, mul_one] at h
    exact h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro i
    simp only [Finset.prod_empty, one_mul, Finset.compl_empty]
    have e : ∀ i' : (l : J) → T.idx l, (∏ j, if i' j = i j then (1 : k) else 0) =
        if i' = i then 1 else 0 := by
      intro i'
      rw [Fintype.prod_boole]
      exact if_congr funext_iff.symm rfl rfl
    simp_rw [e, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ i]
    simp
  | insert j₀ s hj₀ ih =>
    intro i
    have hsplit : ∀ i' : (l : J) → T.idx l, ∀ x : T.idx j₀,
        (∏ j ∈ sᶜ, if i' j = Function.update i j₀ x j then (1 : k) else 0) =
          (if i' j₀ = x then 1 else 0) *
            ∏ j ∈ (insert j₀ s)ᶜ, if i' j = i j then (1 : k) else 0 := by
      intro i' x
      have hmem : j₀ ∈ sᶜ := Finset.mem_compl.2 hj₀
      rw [← Finset.mul_prod_erase _ _ hmem, Finset.compl_insert]
      congr 1
      · rw [Function.update_self]
      · refine Finset.prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hs : ∀ i' : (l : J) → T.idx l, ∀ x : T.idx j₀,
        (∏ j ∈ s, P j (Function.update i j₀ x j) (i' j)) = ∏ j ∈ s, P j (i j) (i' j) := by
      intro i' x
      refine Finset.prod_congr rfl fun j hj => ?_
      have : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
      rw [Function.update_of_ne this]
    have hT : T.coeff i = ∑ x, P j₀ (i j₀) x * T.coeff (Function.update i j₀ x) := by
      rw [hP j₀ i (i j₀), Function.update_eq_self]
    rw [hT]
    simp_rw [← ih (Function.update i j₀ _), hsplit, hs, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.prod_insert hj₀]
    have hcol : ∀ x : T.idx j₀, P j₀ (i j₀) x * ((∏ j ∈ s, P j (i j) (i' j)) *
        ((if i' j₀ = x then (1 : k) else 0) *
          ∏ j ∈ (insert j₀ s)ᶜ, if i' j = i j then (1 : k) else 0) * T.coeff i') =
        if i' j₀ = x then P j₀ (i j₀) (i' j₀) * ((∏ j ∈ s, P j (i j) (i' j)) *
          (∏ j ∈ (insert j₀ s)ᶜ, if i' j = i j then (1 : k) else 0) * T.coeff i') else 0 := by
      intro x
      by_cases hx : i' j₀ = x
      · subst hx; simp
      · simp [hx]
    simp_rw [hcol]
    rw [Finset.sum_ite_eq Finset.univ (i' j₀)]
    simp only [Finset.mem_univ, ite_true]
    ring

/-- **Concise form**: every tensor is a restriction of a tensor of format at most its local
ranks. -/
theorem exists_le_ofArray_localRank (T : Tensor k J) :
    ∃ (n : J → ℕ) (f : ((j : J) → Fin (n j)) → k), (∀ j, n j ≤ T.localRank j) ∧
      T ≤ Tensor.ofArray n f := by
  classical
  choose ρ B L hρ hfix using fun j => exists_proj T j
  refine ⟨ρ, fun γ => ∑ i', (∏ j, L j (γ j) (i' j)) * T.coeff i', hρ, ⟨B, fun i => ?_⟩⟩
  show T.coeff i = ∑ γ : (j : J) → Fin (ρ j), (∏ j, B j (i j) (γ j)) *
    ∑ i', (∏ j, L j (γ j) (i' j)) * T.coeff i'
  rw [← multi_fix T (fun j => B j * L j) hfix i]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  simp_rw [Matrix.mul_apply]
  rw [Fintype.prod_sum (fun j c => B j (i j) c * L j c (i' j)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

end Concise

end CapsetPaper.PartI

end

#print axioms CapsetPaper.PartI.exists_le_ofArray_localRank
