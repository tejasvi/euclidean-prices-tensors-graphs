module

public import CapsetPaper.Tensor.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Basic lemmas on tensors: restriction and rank

* `le_of_maps` — restriction along coordinate maps `e_j : X.idx j → Y.idx j` with
  `X_i = Y_{e(i)}`; `le_refl'`.
* `HasDecomp T r` — `T` is a sum of `r` simple tensors; `exists_decomp_rank` (the rank is
  attained, for a nonempty party set).
* `rank_mono` — rank is monotone under restriction.
* `rank_tpow_add_le`, `rank_tpow_zero_le` — submultiplicativity of `m ↦ R(T^{⊗m})`.
* `tpow_mono` — restriction passes to tensor powers.
-/

@[expose] public section

namespace CapsetPaper.Tensor

open Finset

universe u

variable {K : Type u} {J : Type}

section Restrict

variable [CommSemiring K] [Fintype J] [DecidableEq J]

theorem le_iff_restricts (X Y : Tensor K J) : X ≤ Y ↔ Restricts X Y := Iff.rfl

/-- Restriction along coordinate maps: if `X_i = Y_{(e_j(i_j))_j}` for maps
`e_j : X.idx j → Y.idx j`, then `X ≤ Y` (the local maps are the `0/1` matrices of the `e_j`). -/
theorem le_of_maps {X Y : Tensor K J} (e : ∀ j, X.idx j → Y.idx j)
    (h : ∀ i, X.coeff i = Y.coeff (fun j => e j (i j))) : X ≤ Y := by
  classical
  refine ⟨fun j a b => if b = e j a then 1 else 0, fun i => ?_⟩
  have key : ∀ i' : (j : J) → Y.idx j,
      (∏ j, (if i' j = e j (i j) then (1 : K) else 0)) =
        if i' = (fun j => e j (i j)) then 1 else 0 := by
    intro i'
    rw [Fintype.prod_boole]
    exact if_congr funext_iff.symm rfl rfl
  simp_rw [key, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (fun j => e j (i j)) (fun i' => Y.coeff i')]
  simp [h i]

theorem le_refl' (X : Tensor K J) : X ≤ X := le_of_maps (fun _ a => a) (fun _ => rfl)

end Restrict

section Rank

variable [CommSemiring K] [Fintype J]

/-- `T` is a sum of `r` simple tensors. -/
def HasDecomp (T : Tensor K J) (r : ℕ) : Prop :=
  ∃ v : Fin r → (j : J) → T.idx j → K, ∀ i, T.coeff i = ∑ s, ∏ j, v s j (i j)

theorem rank_le_of_hasDecomp {T : Tensor K J} {r : ℕ} (h : HasDecomp T r) : T.rank ≤ r :=
  Nat.sInf_le h

/-- Every tensor on a nonempty party set is a sum of simple tensors (one for each index tuple). -/
theorem hasDecomp_card [Nonempty J] [DecidableEq J] (T : Tensor K J) :
    HasDecomp T (Fintype.card ((j : J) → T.idx j)) := by
  classical
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  set e := (Fintype.equivFin ((j : J) → T.idx j)).symm
  refine ⟨fun s j a => (if a = e s j then 1 else 0) * (if j = j₀ then T.coeff (e s) else 1),
    fun i => ?_⟩
  have key : ∀ s, (∏ j, ((if i j = e s j then (1 : K) else 0) *
      (if j = j₀ then T.coeff (e s) else 1))) = if i = e s then T.coeff (e s) else 0 := by
    intro s
    rw [Finset.prod_mul_distrib, Fintype.prod_boole, Finset.prod_ite_eq' Finset.univ j₀]
    simp only [Finset.mem_univ, ite_true]
    by_cases hs : i = e s
    · simp [hs]
    · have : ¬ ∀ j, i j = e s j := fun h => hs (funext h)
      simp [hs, this]
  simp_rw [key]
  rw [Equiv.sum_comp e (fun y => if i = y then T.coeff y else 0)]
  simp

/-- On a nonempty party set the rank is attained. -/
theorem exists_decomp_rank [Nonempty J] [DecidableEq J] (T : Tensor K J) :
    HasDecomp T T.rank := by
  have h := Nat.sInf_mem (s := {r : ℕ | HasDecomp T r}) ⟨_, hasDecomp_card T⟩
  exact h

/-- Rank is monotone under restriction. -/
theorem rank_mono [Nonempty J] [DecidableEq J] {X Y : Tensor K J} (h : X ≤ Y) :
    X.rank ≤ Y.rank := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨v, hv⟩ := exists_decomp_rank Y
  refine rank_le_of_hasDecomp ⟨fun s j a => ∑ b, A j a b * v s j b, fun i => ?_⟩
  rw [hA i]
  simp_rw [hv, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]

/-- `R(T^{⊗0}) ≤ 1`. -/
theorem rank_tpow_zero_le (T : Tensor K J) : (T.tpow 0).rank ≤ 1 :=
  rank_le_of_hasDecomp ⟨fun _ _ _ => 1, fun i => by simp [tpow]⟩

omit [Fintype J] in
/-- Coefficients of a tensor power, with the index written as a function of the factor. -/
theorem tpow_coeff (T : Tensor K J) (m : ℕ) (i : (j : J) → Fin m → T.idx j) :
    (T.tpow m).coeff i = ∏ k, T.coeff (fun j => i j k) := rfl

/-- Submultiplicativity: `R(T^{⊗(m+n)}) ≤ R(T^{⊗m}) R(T^{⊗n})`. -/
theorem rank_tpow_add_le [Nonempty J] [DecidableEq J] (T : Tensor K J) (m n : ℕ) :
    (T.tpow (m + n)).rank ≤ (T.tpow m).rank * (T.tpow n).rank := by
  obtain ⟨v, hv⟩ := exists_decomp_rank (T.tpow m)
  obtain ⟨w, hw⟩ := exists_decomp_rank (T.tpow n)
  have hv' : ∀ i : (j : J) → Fin m → T.idx j,
      ∏ k, T.coeff (fun j => i j k) = ∑ s, ∏ j, v s j (i j) := fun i => hv i
  have hw' : ∀ i : (j : J) → Fin n → T.idx j,
      ∏ k, T.coeff (fun j => i j k) = ∑ s, ∏ j, w s j (i j) := fun i => hw i
  refine rank_le_of_hasDecomp ⟨fun s j (x : Fin (m + n) → T.idx j) =>
    v (finProdFinEquiv.symm s).1 j (fun t => x (Fin.castAdd n t)) *
      w (finProdFinEquiv.symm s).2 j (fun t => x (Fin.natAdd m t)),
    fun (i : (j : J) → Fin (m + n) → T.idx j) => ?_⟩
  show ∏ k, T.coeff (fun j => i j k) = ∑ s, ∏ j,
    (v (finProdFinEquiv.symm s).1 j (fun t => i j (Fin.castAdd n t)) *
      w (finProdFinEquiv.symm s).2 j (fun t => i j (Fin.natAdd m t)))
  rw [Fin.prod_univ_add, hv' (fun j t => i j (Fin.castAdd n t)),
    hw' (fun j t => i j (Fin.natAdd m t)), Finset.sum_mul_sum]
  conv_rhs => rw [← Equiv.sum_comp finProdFinEquiv]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Equiv.symm_apply_apply, Finset.prod_mul_distrib]

end Rank

section Power

variable [CommSemiring K] [Fintype J] [DecidableEq J]

/-- Restriction passes to tensor powers: `X ≤ Y → X^{⊗k} ≤ Y^{⊗k}` (local maps `A_j^{⊗k}`). -/
theorem tpow_mono {X Y : Tensor K J} (h : X ≤ Y) (k : ℕ) : X.tpow k ≤ Y.tpow k := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun j (a : Fin k → X.idx j) (b : Fin k → Y.idx j) => ∏ t, A j (a t) (b t),
    fun (i : (j : J) → Fin k → X.idx j) => ?_⟩
  show ∏ t, X.coeff (fun j => i j t) = ∑ i' : (j : J) → Fin k → Y.idx j,
    (∏ j, ∏ t, A j (i j t) (i' j t)) * ∏ t, Y.coeff (fun j => i' j t)
  simp_rw [hA]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  rw [← Equiv.sum_comp (Equiv.piComm fun (_ : Fin k) (j : J) => Y.idx j)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_comm]
  rfl

/-- Reindexing: `(T^{⊗m})^{⊗k} ≤ T^{⊗(m k)}`. -/
theorem tpow_tpow_le (T : Tensor K J) (m k : ℕ) : (T.tpow m).tpow k ≤ T.tpow (m * k) := by
  refine le_of_maps (X := (T.tpow m).tpow k) (Y := T.tpow (m * k))
    (fun j (x : Fin k → Fin m → T.idx j) (u : Fin (m * k)) =>
      x (finProdFinEquiv.symm u).2 (finProdFinEquiv.symm u).1)
    (fun (i : (j : J) → Fin k → Fin m → T.idx j) => ?_)
  show ∏ t, ∏ s, T.coeff (fun j => i j t s) =
    ∏ u : Fin (m * k), T.coeff (fun j => i j (finProdFinEquiv.symm u).2 (finProdFinEquiv.symm u).1)
  rw [← Equiv.prod_comp finProdFinEquiv
    (fun u => T.coeff (fun j => i j (finProdFinEquiv.symm u).2 (finProdFinEquiv.symm u).1))]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.prod_prod_type, Finset.prod_comm]

/-- Reindexing: `T^{⊗(m k)} ≤ (T^{⊗m})^{⊗k}`. -/
theorem le_tpow_tpow (T : Tensor K J) (m k : ℕ) : T.tpow (m * k) ≤ (T.tpow m).tpow k := by
  refine le_of_maps (X := T.tpow (m * k)) (Y := (T.tpow m).tpow k)
    (fun j (y : Fin (m * k) → T.idx j) (t : Fin k) (s : Fin m) => y (finProdFinEquiv (s, t)))
    (fun (i : (j : J) → Fin (m * k) → T.idx j) => ?_)
  show ∏ u, T.coeff (fun j => i j u) = ∏ t : Fin k, ∏ s : Fin m,
    T.coeff (fun j => i j (finProdFinEquiv (s, t)))
  rw [← Equiv.prod_comp finProdFinEquiv (fun u => T.coeff (fun j => i j u)),
    Fintype.prod_prod_type, Finset.prod_comm]

end Power

end CapsetPaper.Tensor

end
