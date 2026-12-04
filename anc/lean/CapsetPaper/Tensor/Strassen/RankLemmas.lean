module

public import CapsetPaper.Tensor.Strassen.Quotient
public import CapsetPaper.Tensor.Strassen.Abstract.Basic
public import CapsetPaper.Tensor.AsymptoticRank

/-!
# Rank, unit tensors, and the Strassen axioms for tensor classes

* `le_unit_iff` — `T ≤ ⟨n⟩ ↔ R(T) ≤ n` (nonempty party set);
* `le_rank_unit` — `n ≤ R(⟨n⟩)` for at least two parties (the identity matrix is a 2-party
  slice of `⟨n⟩`, and it factors through `R(⟨n⟩)` dimensions);
* `zero_le`, `le_unit_zero_of_not_nonzero`, `unit_one_le` — `⟨0⟩ ≤ T`; `T ≤ ⟨0⟩` if all
  coefficients vanish; `⟨1⟩ ≤ T` if some coefficient is nonzero (over a field);
* `TensorClass.isStrassen` — restriction is a Strassen preorder on tensor classes (`|J| ≥ 2`);
* `TensorClass.ark_mk` — the abstract asymptotic rank of the class of `T` is `R̃(T)`.
-/

@[expose] public section

namespace CapsetPaper.Tensor

open Finset

universe u

variable {K : Type u} {J : Type}

section Semiring

variable [CommSemiring K] [Fintype J] [DecidableEq J]

/-- A sum of `r` simple tensors is a restriction of `⟨r⟩`. -/
theorem le_unit_of_hasDecomp {X : Tensor K J} {r : ℕ} (h : HasDecomp X r) : X ≤ unit r := by
  obtain ⟨v, hv⟩ := h
  refine ⟨fun j a (s : Fin r) => v s j a, fun i => ?_⟩
  rw [hv i]
  show ∑ s, ∏ j, v s j (i j) = ∑ i' : (j : J) → Fin r, (∏ j, v (i' j) j (i j)) *
    ∑ s : Fin r, ∏ j, (if i' j = s then (1 : K) else 0)
  simp_rw [Finset.mul_sum, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Eq.trans ?_
    (Fintype.prod_sum (fun j (t : Fin r) => v t j (i j) * if t = s then (1 : K) else 0))
  refine Finset.prod_congr rfl fun j _ => ?_
  simp

omit [DecidableEq J] in
/-- Decompositions can be padded with zero terms (nonempty party set). -/
theorem hasDecomp_mono [Nonempty J] {X : Tensor K J} {r r' : ℕ} (h : HasDecomp X r)
    (hr : r ≤ r') : HasDecomp X r' := by
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  obtain ⟨v, hv⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  refine ⟨fun s j a => if hs : (s : ℕ) < r then v ⟨s, hs⟩ j a else 0, fun i => ?_⟩
  rw [hv i, Fin.sum_univ_add]
  have h2 : ∑ s : Fin d, ∏ j, (if hs : ((Fin.natAdd r s : Fin (r + d)) : ℕ) < r
      then v ⟨Fin.natAdd r s, hs⟩ j (i j) else 0) = 0 := by
    refine Finset.sum_eq_zero fun s _ => Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [dite_eq_right]
    simp
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun j _ => ?_
  simp

omit [DecidableEq J] in
theorem rank_unit_le (n : ℕ) : (unit n : Tensor K J).rank ≤ n :=
  rank_le_of_hasDecomp ⟨fun s _ (a : Fin n) => if a = s then 1 else 0, fun _ => rfl⟩

/-- `T ≤ ⟨n⟩ ↔ R(T) ≤ n` (nonempty party set). -/
theorem le_unit_iff [Nonempty J] {X : Tensor K J} {n : ℕ} : X ≤ unit n ↔ X.rank ≤ n :=
  ⟨fun h => (rank_mono h).trans (rank_unit_le n),
    fun h => le_unit_of_hasDecomp (hasDecomp_mono (exists_decomp_rank X) h)⟩

theorem zero_le [Nonempty J] (X : Tensor K J) : unit 0 ≤ X := by
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  exact le_of_maps (fun j (s : Fin 0) => (Fin.elim0 s : X.idx j))
    (fun (i : (j : J) → Fin 0) => Fin.elim0 (i j₀))

theorem le_unit_zero_of_not_nonzero [Nonempty J] {X : Tensor K J} (h : ¬ X.Nonzero) :
    X ≤ unit 0 := by
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  have : IsEmpty ((j : J) → (unit 0 : Tensor K J).idx j) := ⟨fun f => Fin.elim0 (f j₀)⟩
  refine ⟨fun j _ (s : Fin 0) => Fin.elim0 s, fun i => ?_⟩
  have hi : X.coeff i = 0 := by
    by_contra hne
    exact h ⟨i, hne⟩
  rw [hi]
  exact (Fintype.sum_empty _).symm

end Semiring

section Field

variable [Field K] [Fintype J] [DecidableEq J]

/-- `⟨1⟩ ≤ T` when some coefficient of `T` is nonzero. -/
theorem unit_one_le [Nonempty J] {X : Tensor K J} (h : X.Nonzero) : unit 1 ≤ X := by
  classical
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  obtain ⟨i₀, hi₀⟩ := h
  refine ⟨fun j (_ : Fin 1) (b : X.idx j) =>
    if b = i₀ j then (if j = j₀ then (X.coeff i₀)⁻¹ else 1) else 0,
    fun (i : (j : J) → Fin 1) => ?_⟩
  rw [unit_one_coeff]
  simp_rw [Fintype.prod_ite_zero]
  have key : ∀ i' : (j : J) → X.idx j,
      (if ∀ j, i' j = i₀ j then ∏ j, (if j = j₀ then (X.coeff i₀)⁻¹ else (1 : K)) else 0) *
        X.coeff i' = if i' = i₀ then (X.coeff i₀)⁻¹ * X.coeff i₀ else 0 := by
    intro i'
    by_cases hi' : i' = i₀
    · subst hi'
      rw [ite_eq_left (fun j => rfl), ite_eq_left rfl, Fintype.prod_ite_eq']
    · rw [ite_eq_right (fun h' => hi' (funext h')), ite_eq_right hi', zero_mul]
  simp_rw [key]
  rw [Finset.sum_ite_eq' Finset.univ i₀, ite_eq_left (Finset.mem_univ _), inv_mul_cancel₀ hi₀]

/-- `n ≤ R(⟨n⟩)` for at least two parties. -/
theorem le_rank_unit (h2 : 2 ≤ Fintype.card J) (n : ℕ) : n ≤ (unit n : Tensor K J).rank := by
  classical
  have hne : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j₀⟩ := id hne
  obtain ⟨j₁, hj₁⟩ := Fintype.exists_ne_of_one_lt_card (by omega) j₀
  obtain ⟨v, hv⟩ := exists_decomp_rank (unit n : Tensor K J)
  let U : Matrix (Fin n) (Fin (unit n : Tensor K J).rank) K := fun α s => v s j₀ α
  let W : Matrix (Fin (unit n : Tensor K J).rank) (Fin n) K :=
    fun s β => ∏ j, if j = j₀ then 1 else v s j β
  have hUW : (1 : Matrix (Fin n) (Fin n) K) = U * W := by
    ext α β
    let i : (j : J) → Fin n := fun j => if j = j₀ then α else β
    have e1 : (unit n : Tensor K J).coeff i = (1 : Matrix (Fin n) (Fin n) K) α β := by
      rw [unit_coeff, Matrix.one_apply]
      congr 1
      apply propext
      constructor
      · rintro ⟨s, hs⟩
        have a1 := hs j₀
        have a2 := hs j₁
        simp only [i, ite_true] at a1
        simp only [i, hj₁, ite_false] at a2
        rw [a1, a2]
      · intro hab
        refine ⟨α, fun j => ?_⟩
        simp only [i]
        split_ifs
        · rfl
        · exact hab.symm
    have e2 : ∀ s, ∏ j, v s j (i j) = v s j₀ α * ∏ j, (if j = j₀ then 1 else v s j β) := by
      intro s
      have : ∀ j, v s j (i j) =
          (if j = j₀ then v s j₀ α else 1) * (if j = j₀ then 1 else v s j β) := by
        intro j
        by_cases hj : j = j₀
        · subst hj
          simp [i]
        · simp [i, hj]
      simp_rw [this]
      rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
    rw [← e1, hv i, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun s _ => e2 s
  have := Matrix.rank_one (R := K) (n := Fin n)
  rw [Fintype.card_fin, hUW] at this
  calc n = (U * W).rank := this.symm
    _ ≤ U.rank := Matrix.rank_mul_le_left U W
    _ ≤ (unit n : Tensor K J).rank := Matrix.rank_le_width U

end Field

namespace TensorClass

open Strassen

variable [Field K] [Fintype J] [DecidableEq J]

/-- Restriction is a Strassen preorder on tensor classes (at least two parties). -/
theorem isStrassen [Nonempty J] (h2 : 2 ≤ Fintype.card J) :
    IsStrassen (Le : TensorClass K J → TensorClass K J → Prop) where
  refl x := by
    induction x using ind
    exact le_refl' _
  trans x y z := by
    induction x using ind; induction y using ind; induction z using ind
    exact le_trans'
  add_right x y z := by
    induction x using ind; induction y using ind; induction z using ind
    exact fun h => dsum_mono h (le_refl' _)
  mul_right x y z := by
    induction x using ind; induction y using ind; induction z using ind
    exact fun h => tmul_mono h (le_refl' _)
  nonneg x := by
    induction x using ind
    exact zero_le _
  one_le x := by
    induction x using ind with
    | h X =>
      intro hX
      by_cases hnz : X.Nonzero
      · exact unit_one_le hnz
      · exact absurd (sound ⟨le_unit_zero_of_not_nonzero hnz, zero_le X⟩) hX
  le_nat x := by
    induction x using ind with
    | h X => exact ⟨X.rank, (le_unit_iff (X := X)).2 le_rfl⟩
  nat_strict n h := by
    have h' : (unit (n + 1) : Tensor K J) ≤ unit n := le_trans' (unit_succ n).1 h
    have := (rank_mono h').trans (rank_unit_le n)
    have := le_rank_unit (K := K) h2 (n + 1)
    omega

theorem rk_mk [Nonempty J] (X : Tensor K J) : rk Le (mk X) = X.rank := by
  apply le_antisymm
  · exact Nat.sInf_le (show Le (mk X) ((X.rank : ℕ) : TensorClass K J) from
      (le_unit_iff (X := X)).2 le_rfl)
  · exact le_csInf ⟨X.rank, (le_unit_iff (X := X)).2 le_rfl⟩
      (fun n hn => (le_unit_iff (X := X)).1 hn)

/-- The abstract asymptotic rank of the class of `T` is `R̃(T)`. -/
theorem ark_mk [Nonempty J] (T : Tensor K J) : ark Le (mk T) = T.asymptoticRank := by
  unfold ark asymptoticRank
  simp only [mk_pow, rk_mk]

end TensorClass

end CapsetPaper.Tensor

end
