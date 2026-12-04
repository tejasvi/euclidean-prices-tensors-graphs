module

public import CapsetPaper.PartI.Proof.Flattening
public import CapsetPaper.Tensor.Strassen.All

/-!
# Every tensor is restriction-equivalent to a concise one

`exists_concise`: for every tensor `T` there is `T'` with `T ≤ T'`, `T' ≤ T` and local bases of
sizes `r_j(T)` (the local ranks).  ("We may assume that `T` is concise in
`𝕜^{r₁} ⊗ 𝕜^{r₂} ⊗ 𝕜^{r₃}`", proof of Proposition 3.2.)

* `exists_proj_factor` — a matrix `M` of rank `r` has `B : R × r`, `L : r × R` with `B L M = M`
  (`B` = `r` columns of `M` through an invertible `r × r` submatrix `N` (
  `exists_isUnit_submatrix`), `L = N⁻¹ ·` (rows of `N`); `range B = range M` by rank).
* `applyLoc A y` — local matrices `A j` applied to a coefficient array; `applyLoc_comp`,
  `applyLoc_one`, `applyLoc_single` (a matrix at one party), `applyLoc_fix` (if each `P a`
  fixes `y` at party `a`, then `(P_j)_j` fixes `y`; induction over the set of parties).
* `T' = (L'_j)_j · T` with `L'_j`, `B'_j` the factors of the flattening at `j` (rows `𝕜^{T.idx j}`
  through `rowEquiv`); `T = (B'_j)_j · T'` because `B'_j L'_j` fixes `T` at every party.
-/

@[expose] public section

namespace CapsetPaper.Tensor

open Finset

universe u

variable {k : Type u} [Field k]

/-! ### Linear algebra -/

/-- A matrix `M` of rank `r` factors as `B L M = M` with `B : R × r`, `L : r × R`. -/
theorem exists_proj_factor {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (M : Matrix R C k) :
    ∃ (B : Matrix R (Fin M.rank) k) (L : Matrix (Fin M.rank) R k), B * L * M = M := by
  obtain ⟨a, b, hN⟩ := CapsetPaper.PartI.exists_isUnit_submatrix M
  set N := M.submatrix a b with hNdef
  set B : Matrix R (Fin M.rank) k := M.submatrix id b with hBdef
  set Sel : Matrix (Fin M.rank) R k := Matrix.of fun t ρ => if ρ = a t then 1 else 0 with hSel
  set S : Matrix C (Fin M.rank) k := Matrix.of fun c s => if c = b s then 1 else 0 with hS
  have hSelB : Sel * B = N := by
    ext t s
    simp [Sel, B, N, Matrix.mul_apply]
  have hMS : M * S = B := by
    ext ρ s
    simp [S, B, Matrix.mul_apply]
  have hdet : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).1 hN
  have hLB : N⁻¹ * Sel * B = 1 := by
    rw [Matrix.mul_assoc, hSelB, Matrix.nonsing_inv_mul N hdet]
  -- `range B = range M`
  have hle : LinearMap.range B.mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rw [← hMS, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hrB : B.rank = M.rank := by
    apply le_antisymm
    · rw [← hMS]; exact Matrix.rank_mul_le_left M S
    · have h1 : N.rank = M.rank := by rw [Matrix.rank_of_isUnit N hN, Fintype.card_fin]
      have h2 : N.rank ≤ B.rank := Matrix.rank_submatrix_le B a id
      omega
  have heq : LinearMap.range B.mulVecLin = LinearMap.range M.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle hrB
  -- each column of `M` is `B z`
  have hcol : ∀ c, ∃ z : Fin M.rank → k, B.mulVec z = fun ρ => M ρ c := by
    intro c
    have hm : (fun ρ => M ρ c) ∈ LinearMap.range M.mulVecLin := by
      refine ⟨Pi.single c 1, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
      rfl
    rw [← heq] at hm
    obtain ⟨z, hz⟩ := hm
    exact ⟨z, by rw [← Matrix.mulVecLin_apply]; exact hz⟩
  choose z hz using hcol
  set Z : Matrix (Fin M.rank) C k := Matrix.of fun s c => z c s with hZ
  have hBZ : B * Z = M := by
    ext ρ c
    have := congrFun (hz c) ρ
    simp only [Matrix.mulVec, dotProduct] at this
    simp only [Matrix.mul_apply, Z, Matrix.of_apply]
    exact this
  refine ⟨B, N⁻¹ * Sel, ?_⟩
  calc B * (N⁻¹ * Sel) * M = B * (N⁻¹ * Sel) * (B * Z) := by rw [hBZ]
    _ = B * (N⁻¹ * Sel * B) * Z := by simp only [Matrix.mul_assoc]
    _ = M := by rw [hLB, Matrix.mul_one, hBZ]

/-! ### Local matrices acting on coefficient arrays -/

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The local matrices `A j` applied to the coefficient array `y`. -/
def applyLoc {α β : J → Type} [∀ j, Fintype (β j)] (A : ∀ j, Matrix (α j) (β j) k)
    (y : ((j : J) → β j) → k) : ((j : J) → α j) → k :=
  fun i => ∑ i', (∏ j, A j (i j) (i' j)) * y i'

theorem applyLoc_comp {α β γ : J → Type} [∀ j, Fintype (β j)] [∀ j, Fintype (γ j)]
    (A : ∀ j, Matrix (α j) (β j) k) (B : ∀ j, Matrix (β j) (γ j) k) (y : ((j : J) → γ j) → k) :
    applyLoc A (applyLoc B y) = applyLoc (fun j => A j * B j) y := by
  funext i
  simp only [applyLoc]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i'' _ => ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  congr 1
  simp_rw [Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]

theorem applyLoc_one {α : J → Type} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (y : ((j : J) → α j) → k) : applyLoc (fun j => (1 : Matrix (α j) (α j) k)) y = y := by
  funext i
  simp only [applyLoc, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    obtain ⟨j, hj⟩ : ∃ j, i j ≠ i' j := by
      by_contra h
      push Not at h
      exact hi' (funext h).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), zero_mul]
  · simp

/-- A matrix at the single party `a` (identity elsewhere). -/
theorem applyLoc_single {α : J → Type} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (Q : ∀ j, Matrix (α j) (α j) k) (a : J) (hQ : ∀ j, j ≠ a → Q j = 1)
    (y : ((j : J) → α j) → k) (i : (j : J) → α j) :
    applyLoc Q y i = ∑ t, Q a (i a) t * y (Function.update i a t) := by
  simp only [applyLoc]
  have hcond : ∀ i' : (j : J) → α j,
      (∀ j ∈ Finset.univ.erase a, i j = i' j) ↔ i' = Function.update i a (i' a) := by
    intro i'
    constructor
    · intro h
      funext j
      by_cases hj : j = a
      · subst hj; rw [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact (h j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)).symm
    · intro h j hj
      rw [h, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hprod : ∀ i' : (j : J) → α j, (∏ j, Q j (i j) (i' j)) =
      if i' = Function.update i a (i' a) then Q a (i a) (i' a) else 0 := by
    intro i'
    rw [← Finset.mul_prod_erase Finset.univ (fun j => Q j (i j) (i' j)) (Finset.mem_univ a)]
    have hrest : (∏ j ∈ Finset.univ.erase a, Q j (i j) (i' j)) =
        ∏ j ∈ Finset.univ.erase a, (if i j = i' j then (1 : k) else 0) :=
      Finset.prod_congr rfl fun j hj => by
        rw [hQ j (Finset.ne_of_mem_erase hj), Matrix.one_apply]
    rw [hrest, Finset.prod_boole]
    by_cases h : i' = Function.update i a (i' a)
    · rw [ite_eq_left ((hcond i').2 h), ite_eq_left h, mul_one]
    · rw [ite_eq_right (fun h' => h ((hcond i').1 h')), ite_eq_right h, mul_zero]
  simp_rw [hprod, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have himg : (Finset.univ.filter fun i' : (j : J) → α j => i' = Function.update i a (i' a)) =
      Finset.univ.image (Function.update i a) := by
    ext i'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact ⟨i' a, h.symm⟩
    · rintro ⟨t, rfl⟩; simp
  rw [himg, Finset.sum_image (fun t _ t' _ h => Function.update_injective i a h)]
  simp [Function.update_self]

/-- If each `P a` fixes `y` at the party `a`, then the family `(P_j)_j` fixes `y`. -/
theorem applyLoc_fix {α : J → Type} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (P : ∀ j, Matrix (α j) (α j) k) (y : ((j : J) → α j) → k)
    (hP : ∀ a i, ∑ t, P a (i a) t * y (Function.update i a t) = y i) : applyLoc P y = y := by
  have key : ∀ A : Finset J,
      applyLoc (fun j => if j ∈ A then P j else (1 : Matrix (α j) (α j) k)) y = y := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ite_false]
      exact applyLoc_one y
    | insert a A ha ih =>
      have hfac : (fun j => if j ∈ insert a A then P j else (1 : Matrix (α j) (α j) k)) =
          fun j => (if j = a then P j else 1) * (if j ∈ A then P j else 1) := by
        funext j
        by_cases hja : j = a
        · subst hja; simp [ha]
        · by_cases hjA : j ∈ A <;> simp [hja, hjA]
      rw [hfac, ← applyLoc_comp, ih]
      funext i
      rw [applyLoc_single _ a (fun j hj => ite_eq_right hj), ite_eq_left rfl]
      exact hP a i
  have := key Finset.univ
  simp only [Finset.mem_univ, ite_true] at this
  exact this

/-! ### Concise tensors -/

/-- Local bases at `j` as rows of the flattening at `{j}`. -/
def rowEquiv (T : Tensor k J) (j : J) : T.idx j ≃ ((j' : ↥({j} : Finset J)) → T.idx j') where
  toFun a j' := cast (congrArg T.idx (Finset.mem_singleton.1 j'.2).symm) a
  invFun ρ := ρ ⟨j, Finset.mem_singleton_self j⟩
  left_inv a := rfl
  right_inv ρ := by
    funext j'
    obtain ⟨j'', h⟩ := j'
    have : j'' = j := Finset.mem_singleton.1 h
    subst this
    rfl

omit [Field k] [Fintype J] in
theorem flatten_rowEquiv (T : Tensor k J) (j : J) (t : T.idx j) (i : (j : J) → T.idx j) :
    T.flatten {j} (rowEquiv T j t) (fun j' => i j'.1) = T.coeff (Function.update i j t) := by
  unfold Tensor.flatten
  congr 1
  funext j'
  by_cases hj : j' = j
  · subst hj
    rw [dite_eq_left (Finset.mem_singleton_self j'), Function.update_self]
    rfl
  · rw [dite_eq_right (by simpa using hj), Function.update_of_ne hj]

/-- **Every tensor is restriction-equivalent to a concise one.** -/
theorem exists_concise (T : Tensor k J) :
    ∃ T' : Tensor k J, T ≤ T' ∧ T' ≤ T ∧ ∀ j, Fintype.card (T'.idx j) = T.localRank j := by
  classical
  have hfac : ∀ j, ∃ (B : Matrix ((j' : ↥({j} : Finset J)) → T.idx j') (Fin (T.localRank j)) k)
      (L : Matrix (Fin (T.localRank j)) ((j' : ↥({j} : Finset J)) → T.idx j') k),
      B * L * T.flatten {j} = T.flatten {j} := fun j => exists_proj_factor (T.flatten {j})
  choose B L hBL using hfac
  set B' : ∀ j, Matrix (T.idx j) (Fin (T.localRank j)) k :=
    fun j => Matrix.of fun a s => B j (rowEquiv T j a) s with hB'
  set L' : ∀ j, Matrix (Fin (T.localRank j)) (T.idx j) k :=
    fun j => Matrix.of fun s t => L j s (rowEquiv T j t) with hL'
  let T' : Tensor k J := { idx := fun j => Fin (T.localRank j), coeff := applyLoc L' T.coeff }
  refine ⟨T', ⟨B', fun i => ?_⟩, ⟨L', fun s => rfl⟩, fun j => Fintype.card_fin _⟩
  show T.coeff i = applyLoc B' (applyLoc L' T.coeff) i
  rw [applyLoc_comp, applyLoc_fix]
  intro a i
  have h := congrFun (congrFun (hBL a) (rowEquiv T a (i a))) (fun j' => i j'.1)
  rw [Matrix.mul_apply, ← Equiv.sum_comp (rowEquiv T a)] at h
  simp only [flatten_rowEquiv, Function.update_eq_self] at h
  rw [← h]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1

end CapsetPaper.Tensor

end
