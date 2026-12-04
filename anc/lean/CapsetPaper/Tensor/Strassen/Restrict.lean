module

public import CapsetPaper.Tensor.Lemmas
public import Mathlib.Data.Matrix.Block

/-!
# Restriction: preorder, monotonicity of `⊕` and `⊗`, coefficient lemmas

* `le_trans'` — restriction is transitive (local maps compose), so `≤` is a preorder.
* `le_of_equivs`, `ge_of_equivs` — restriction both ways along coordinate bijections.
* `tmul_mono`, `dsum_mono` — `⊗` and `⊕` are monotone in both arguments.
* `dsum_inl`, `dsum_inr`, `dsum_mixed`, `pi_sum_cases` — coefficients of a direct sum (nonempty
  party set).
* `unit_coeff` — `⟨n⟩_i = 1` if all `i_j` are equal and `0` otherwise (nonempty party set).
-/

@[expose] public section

namespace CapsetPaper.Tensor

open Finset

universe u

variable {K : Type u} {J : Type}

section Coeff

variable [AddMonoid K] [Fintype J]

/-- The coefficient formula of a direct sum, unfolded (with the standard decidability
instances). -/
theorem dsum_coeff (X Y : Tensor K J) (i : (j : J) → X.idx j ⊕ Y.idx j) :
    (X.dsum Y).coeff i =
      (if h : ∀ j, (i j).isLeft then X.coeff (fun j => (i j).getLeft (h j)) else 0) +
      (if h : ∀ j, (i j).isRight then Y.coeff (fun j => (i j).getRight (h j)) else 0) := by
  unfold dsum
  dsimp only
  congr 1 <;> exact dite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem dsum_inl [Nonempty J] (X Y : Tensor K J) (a : (j : J) → X.idx j) :
    (X.dsum Y).coeff (fun j => Sum.inl (a j)) = X.coeff a := by
  rw [dsum_coeff]
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  have h2 : ¬ ∀ j, (Sum.inl (a j) : X.idx j ⊕ Y.idx j).isRight := fun h => by simpa using h j₀
  rw [dite_eq_right h2, add_zero]
  simp

theorem dsum_inr [Nonempty J] (X Y : Tensor K J) (b : (j : J) → Y.idx j) :
    (X.dsum Y).coeff (fun j => Sum.inr (b j)) = Y.coeff b := by
  rw [dsum_coeff]
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  have h1 : ¬ ∀ j, (Sum.inr (b j) : X.idx j ⊕ Y.idx j).isLeft := fun h => by simpa using h j₀
  rw [dite_eq_right h1, zero_add]
  simp

theorem dsum_mixed (X Y : Tensor K J) {i : (j : J) → X.idx j ⊕ Y.idx j}
    (hl : ¬ ∀ j, (i j).isLeft) (hr : ¬ ∀ j, (i j).isRight) : (X.dsum Y).coeff i = 0 := by
  rw [dsum_coeff, dite_eq_right hl, dite_eq_right hr, add_zero]

end Coeff

section Restrict

variable [CommSemiring K] [Fintype J] [DecidableEq J]

/-- Restriction is transitive: the local maps compose. -/
theorem le_trans' {X Y Z : Tensor K J} (h₁ : X ≤ Y) (h₂ : Y ≤ Z) : X ≤ Z := by
  obtain ⟨A, hA⟩ := h₁
  obtain ⟨B, hB⟩ := h₂
  refine ⟨fun j => A j * B j, fun i => ?_⟩
  rw [hA i]
  simp_rw [hB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i'' _ => ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  congr 1
  simp_rw [Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]

/-- Restriction along coordinate bijections `e_j` with `X_i = Y_{e(i)}`. -/
theorem le_of_equivs {X Y : Tensor K J} (e : ∀ j, X.idx j ≃ Y.idx j)
    (h : ∀ i, X.coeff i = Y.coeff (fun j => e j (i j))) : X ≤ Y :=
  le_of_maps (fun j => e j) h

/-- The reverse restriction along coordinate bijections. -/
theorem ge_of_equivs {X Y : Tensor K J} (e : ∀ j, X.idx j ≃ Y.idx j)
    (h : ∀ i, X.coeff i = Y.coeff (fun j => e j (i j))) : Y ≤ X :=
  le_of_maps (fun j => (e j).symm) (fun i' => by rw [h]; simp)

/-- `⊗` is monotone under restriction in both arguments (local maps `A_j ⊗ B_j`). -/
theorem tmul_mono {X X' Y Y' : Tensor K J} (hX : X ≤ X') (hY : Y ≤ Y') :
    X.tmul Y ≤ X'.tmul Y' := by
  obtain ⟨A, hA⟩ := hX
  obtain ⟨B, hB⟩ := hY
  refine ⟨fun j (p : X.idx j × Y.idx j) (q : X'.idx j × Y'.idx j) => A j p.1 q.1 * B j p.2 q.2,
    fun i => ?_⟩
  show X.coeff (fun j => (i j).1) * Y.coeff (fun j => (i j).2) =
    ∑ i' : (j : J) → X'.idx j × Y'.idx j, (∏ j, A j (i j).1 (i' j).1 * B j (i j).2 (i' j).2) *
      (X'.coeff (fun j => (i' j).1) * Y'.coeff (fun j => (i' j).2))
  rw [hA, hB, Finset.sum_mul_sum]
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow J X'.idx Y'.idx).symm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow_symm_apply, Finset.prod_mul_distrib]
  ring

/-- Summing against the left block of a direct-sum coefficient. -/
theorem sum_dsum_left {α β : J → Type} [∀ j, Fintype (α j)] [∀ j, Fintype (β j)]
    (g : ((j : J) → α j ⊕ β j) → K) (X' : ((j : J) → α j) → K) :
    ∑ i' : (j : J) → α j ⊕ β j,
      g i' * (if h : ∀ j, (i' j).isLeft then X' (fun j => (i' j).getLeft (h j)) else 0) =
    ∑ a' : (j : J) → α j, g (fun j => Sum.inl (a' j)) * X' a' := by
  symm
  refine Fintype.sum_of_injective (fun a' j => Sum.inl (a' j)) ?_ _ _ ?_ ?_
  · intro a b hab
    funext j
    exact Sum.inl_injective (congrFun hab j)
  · intro i' hi'
    rw [dite_eq_right, mul_zero]
    intro h
    exact hi' ⟨fun j => (i' j).getLeft (h j), funext fun j => Sum.inl_getLeft _ _⟩
  · intro a'
    simp

/-- Summing against the right block of a direct-sum coefficient. -/
theorem sum_dsum_right {α β : J → Type} [∀ j, Fintype (α j)] [∀ j, Fintype (β j)]
    (g : ((j : J) → α j ⊕ β j) → K) (Y' : ((j : J) → β j) → K) :
    ∑ i' : (j : J) → α j ⊕ β j,
      g i' * (if h : ∀ j, (i' j).isRight then Y' (fun j => (i' j).getRight (h j)) else 0) =
    ∑ b' : (j : J) → β j, g (fun j => Sum.inr (b' j)) * Y' b' := by
  symm
  refine Fintype.sum_of_injective (fun b' j => Sum.inr (b' j)) ?_ _ _ ?_ ?_
  · intro a b hab
    funext j
    exact Sum.inr_injective (congrFun hab j)
  · intro i' hi'
    rw [dite_eq_right, mul_zero]
    intro h
    exact hi' ⟨fun j => (i' j).getRight (h j), funext fun j => Sum.inr_getRight _ _⟩
  · intro b'
    simp

/-- `⊕` is monotone under restriction in both arguments (block-diagonal local maps). -/
theorem dsum_mono {X X' Y Y' : Tensor K J} (hX : X ≤ X') (hY : Y ≤ Y') :
    X.dsum Y ≤ X'.dsum Y' := by
  classical
  obtain ⟨A, hA⟩ := hX
  obtain ⟨B, hB⟩ := hY
  refine ⟨fun j => Matrix.fromBlocks (A j) 0 0 (B j),
    fun (i : (j : J) → X.idx j ⊕ Y.idx j) => ?_⟩
  show (X.dsum Y).coeff i = ∑ i' : (j : J) → X'.idx j ⊕ Y'.idx j,
    (∏ j, Matrix.fromBlocks (A j) 0 0 (B j) (i j) (i' j)) * (X'.dsum Y').coeff i'
  rw [dsum_coeff]
  simp_rw [dsum_coeff, mul_add, Finset.sum_add_distrib]
  rw [sum_dsum_left, sum_dsum_right]
  congr 1
  · by_cases h : ∀ j, (i j).isLeft
    · rw [dite_eq_left h, hA]
      refine Finset.sum_congr rfl fun a' _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      conv_rhs => rw [← Sum.inl_getLeft (i j) (h j)]
      rfl
    · rw [dite_eq_right h]
      symm
      refine Finset.sum_eq_zero fun a' _ => ?_
      push Not at h
      obtain ⟨j, hj⟩ := h
      have hj' : (i j).isRight := by simpa using hj
      rw [Finset.prod_eq_zero (Finset.mem_univ j), zero_mul]
      rw [← Sum.inr_getRight (i j) hj']
      rfl
  · by_cases h : ∀ j, (i j).isRight
    · rw [dite_eq_left h, hB]
      refine Finset.sum_congr rfl fun b' _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      conv_rhs => rw [← Sum.inr_getRight (i j) (h j)]
      rfl
    · rw [dite_eq_right h]
      symm
      refine Finset.sum_eq_zero fun b' _ => ?_
      push Not at h
      obtain ⟨j, hj⟩ := h
      have hj' : (i j).isLeft := by simpa using hj
      rw [Finset.prod_eq_zero (Finset.mem_univ j), zero_mul]
      rw [← Sum.inl_getLeft (i j) hj']
      rfl

end Restrict


/-- Every index tuple of a direct sum is all-left, all-right, or mixed. -/
theorem pi_sum_cases {α β : J → Type} (i : (j : J) → α j ⊕ β j) :
    (∃ a : (j : J) → α j, i = fun j => Sum.inl (a j)) ∨
    (∃ b : (j : J) → β j, i = fun j => Sum.inr (b j)) ∨
    ((¬ ∀ j, (i j).isLeft) ∧ (¬ ∀ j, (i j).isRight)) := by
  by_cases hl : ∀ j, (i j).isLeft
  · exact Or.inl ⟨fun j => (i j).getLeft (hl j), funext fun j => (Sum.inl_getLeft _ _).symm⟩
  · by_cases hr : ∀ j, (i j).isRight
    · exact Or.inr (Or.inl ⟨fun j => (i j).getRight (hr j),
        funext fun j => (Sum.inr_getRight _ _).symm⟩)
    · exact Or.inr (Or.inr ⟨hl, hr⟩)

section Unit

variable [CommSemiring K] [Fintype J]

/-- Coefficients of the unit tensor: `⟨n⟩_i = 1` if all `i_j` are equal, else `0`. -/
theorem unit_coeff [Nonempty J] (n : ℕ) (i : (j : J) → Fin n) :
    (unit n : Tensor K J).coeff i = if ∃ s, ∀ j, i j = s then 1 else 0 := by
  classical
  show ∑ s : Fin n, ∏ j, (if i j = s then (1 : K) else 0) = _
  simp_rw [Fintype.prod_boole]
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  by_cases h : ∃ s, ∀ j, i j = s
  · obtain ⟨s₀, hs₀⟩ := h
    rw [ite_eq_left ⟨s₀, hs₀⟩]
    have : ∀ s, (∀ j, i j = s) ↔ s = s₀ := fun s =>
      ⟨fun hs => (hs j₀).symm.trans (hs₀ j₀), fun hs j => hs ▸ hs₀ j⟩
    simp_rw [this]
    simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [ite_eq_right]
    exact fun hs => h ⟨s, hs⟩

end Unit

end CapsetPaper.Tensor

end
