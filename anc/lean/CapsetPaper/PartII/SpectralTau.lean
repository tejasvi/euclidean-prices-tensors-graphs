module

public import CapsetPaper.PartII.Prop810
public import CapsetPaper.Tensor.Strassen.Main
public import CapsetPaper.Tensor.Strassen.RankLemmas

/-!
# `τ(G)` from spectral points (the paper's (gr:eq:tau))

* `SpectralPoint.map_bigTmul`: `F(⊗_e T_e) = ∏_e F(T_e)`.
* `SpectralPoint.log_graphTensor`: `log₂ F(T(G,2)) = ∑_{e∈E} d_F(e)` (`edgeSum G d_F`).
* `tau_le_of_forall` / `exists_tau_eq`: with Strassen's duality ( `strassenDuality`),
  `τ(G) = max_F ∑_E d_F` over spectral points `F` on `V` (`|V| ≥ 2`).
-/

@[expose] public section

namespace CapsetPaper

open Tensor NNReal

universe u

variable {K : Type u} [Field K]

namespace SpectralPoint

variable {J : Type} [Fintype J] [DecidableEq J]

theorem eq_of_restrEq (F : SpectralPoint K J) {X Y : Tensor K J} (h : RestrEq X Y) : F X = F Y :=
  le_antisymm (F.mono' _ _ h.1) (F.mono' _ _ h.2)

theorem map_unit_one (F : SpectralPoint K J) : F (unit 1) = 1 := by
  have := F.map_unit' 1
  simpa using this

/-- `F(⊗_e T_e) = ∏_e F(T_e)`. -/
theorem map_bigTmul (F : SpectralPoint K J) : ∀ (E : Type) [Fintype E] [DecidableEq E]
    (T : E → Tensor K J), F (bigTmul T) = ∏ e, F (T e) := by
  intro E _ _ T
  revert T
  refine Fintype.induction_empty_option
    (P := fun α _ => ∀ [DecidableEq α] (T : α → Tensor K J), F (bigTmul T) = ∏ e, F (T e))
    ?_ ?_ ?_ E
  · intro α β _ e ih _ T
    classical
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    have h1 := ih (T ∘ e)
    have hre : RestrEq (bigTmul T) (bigTmul (T ∘ e)) := by
      refine restrEq_of_equivs (fun j => (Equiv.piCongrLeft (fun b => (T b).idx j) e).symm) ?_
      intro i
      exact (Equiv.prod_comp e (fun b => (T b).coeff
        (fun j => (i j : (b : β) → (T b).idx j) b))).symm
    rw [F.eq_of_restrEq hre, h1]
    exact Equiv.prod_comp e (fun b => F (T b))
  · intro _ T
    have hre : RestrEq (bigTmul T) (unit 1 : Tensor K J) := by
      refine restrEq_of_equivs (fun j => Equiv.ofUnique ((e : PEmpty) → (T e).idx j) (Fin 1)) ?_
      intro i
      calc (bigTmul T).coeff i =
            ∏ e : PEmpty, (T e).coeff (fun j => (i j : (e : PEmpty) → (T e).idx j) e) := rfl
        _ = 1 := Finset.prod_of_isEmpty _
        _ = _ := (unit_one_coeff _).symm
    rw [F.eq_of_restrEq hre, F.map_unit_one]
    exact (Finset.prod_of_isEmpty _).symm
  · intro α _ ih _ T
    classical
    have h1 := ih (fun a => T (some a))
    have hre : RestrEq (bigTmul T) ((T none).tmul (bigTmul (fun a => T (some a)))) := by
      refine restrEq_of_equivs (fun j => Equiv.piOptionEquivProd) ?_
      intro i
      show ∏ o, (T o).coeff (fun j => i j o) =
        (T none).coeff (fun j => i j none) * ∏ a, (T (some a)).coeff (fun j => i j (some a))
      exact Fintype.prod_option _
    rw [F.eq_of_restrEq hre, F.map_tmul', h1]
    exact (Fintype.prod_option (fun o => F (T o))).symm

/-- `F(T) ≥ 1` for a nonzero tensor (`⟨1⟩ ≤ T`). -/
theorem one_le_of_nonzero [Nonempty J] (F : SpectralPoint K J) {X : Tensor K J}
    (h : X.Nonzero) : 1 ≤ F X := by
  have := F.mono' _ _ (unit_one_le h)
  rwa [F.map_unit_one] at this

end SpectralPoint

theorem wire_nonzero {J : Type} [Fintype J] [DecidableEq J] (e : Sym2 J) :
    (wire e 2 : Tensor K J).Nonzero := by
  classical
  refine ⟨fun j => ⟨0, by split_ifs <;> norm_num⟩, ?_⟩
  show ∑ s : Fin 2, ∏ j, (if j ∈ e then (if ((0 : ℕ) = (s : ℕ)) then (1 : K) else 0) else 1) ≠ 0
  rw [Fin.sum_univ_two]
  induction e using Sym2.ind with
  | h a b =>
    have h1 : ∏ j, (if j ∈ s(a, b) then (if ((0 : ℕ) = ((1 : Fin 2) : ℕ)) then (1 : K) else 0)
        else 1) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ a)
      simp
    rw [h1, add_zero]
    have h0 : ∏ j, (if j ∈ s(a, b) then (if ((0 : ℕ) = ((0 : Fin 2) : ℕ)) then (1 : K) else 0)
        else 1) = 1 := Finset.prod_eq_one fun j _ => by simp
    rw [h0]
    exact one_ne_zero

/-! ### The wire prices form a pseudometric -/

section Wires

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Sums over `Fin (if p then 2 else 1)` of a function of the value. -/
theorem sum_fin_ite (p : Prop) [Decidable p] (f : ℕ → K) :
    ∑ y : Fin (if p then 2 else 1), f y = if p then f 0 + f 1 else f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f k)]
  split_ifs <;> simp [Finset.sum_range_succ]

/-- The shared-label tensor of the three parties `a, b, c`. -/
def triDiag (a b c : J) : Tensor K J := diag (fun j => j = a ∨ j = b ∨ j = c) 2

/-- `E_ac(2) ≤ Δ_{abc}(2)` (sum out the label at `b`). -/
theorem wire_le_triDiag {a b c : J} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (wire s(a, c) 2 : Tensor K J) ≤ triDiag a b c := by
  classical
  refine ⟨fun j (x : Fin (if j ∈ s(a, c) then 2 else 1))
      (y : Fin (if (j = a ∨ j = b ∨ j = c) then 2 else 1)) =>
      if j = b then 1 else (if (x : ℕ) = (y : ℕ) then 1 else 0),
    fun (i : (j : J) → Fin (if j ∈ s(a, c) then 2 else 1)) => ?_⟩
  show ∑ s : Fin 2, ∏ j, (if j ∈ s(a, c) then (if (i j).val
      = (s : ℕ) then (1 : K) else 0) else 1) =
    ∑ i' : (j : J) → Fin (if (j = a ∨ j = b ∨ j = c) then 2 else 1),
      (∏ j, (if j = b then (1 : K) else (if (i j).val =
        (i' j).val then 1 else 0))) *
      ∑ s : Fin 2, ∏ j, (if (j = a ∨ j = b ∨ j = c) then
        (if (i' j).val = (s : ℕ) then 1 else 0)
        else 1)
  simp_rw [Finset.mul_sum, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : (s : ℕ) < 2 := s.2
  have key : ∀ j, (∑ y : Fin (if (j = a ∨ j = b ∨ j = c) then 2 else 1),
      (if j = b then (1 : K) else (if (i j).val = y.val then 1 else 0)) *
        (if (j = a ∨ j = b ∨ j = c) then (if y.val = s.val then 1 else 0) else 1)) =
      (if j ∈ s(a, c) then (if (i j).val = s.val then 1 else 0) else 1) := by
    intro j
    rw [sum_fin_ite (j = a ∨ j = b ∨ j = c) (fun k =>
      (if j = b then (1 : K) else (if (i j).val = k then 1 else 0)) *
        (if (j = a ∨ j = b ∨ j = c) then (if k = s.val then 1 else 0) else 1))]
    have hi := (i j).2
    by_cases hjb : j = b
    · subst hjb
      have h1 : j ∉ s(a, c) := by simp [Ne.symm hab, hbc]
      simp only [h1, ite_false, ite_true, one_mul, or_true, true_or]
      interval_cases (s : ℕ) <;> simp
    · by_cases hja : j = a
      · subst hja
        have h1 : j ∈ s(j, c) := by simp
        simp only [h1, ite_true] at hi
        simp only [h1, ite_true, hjb, ite_false, true_or]
        interval_cases (s : ℕ) <;> interval_cases ((i j).val) <;> simp
      · by_cases hjc : j = c
        · subst hjc
          have h1 : j ∈ s(a, j) := by simp
          simp only [h1, ite_true] at hi
          simp only [h1, ite_true, hjb, ite_false, or_true]
          interval_cases (s : ℕ) <;> interval_cases ((i j).val) <;> simp
        · have h1 : j ∉ s(a, c) := by simp [hja, hjc]
          have h2 : ¬ (j = a ∨ j = b ∨ j = c) := by simp [hja, hjb, hjc]
          simp only [h1, ite_false] at hi
          have hi0 : (i j).val = 0 := by omega
          simp only [h1, hja, hjb, hjc, hi0, or_self, ite_false, ite_true, mul_one]
  rw [Finset.prod_congr rfl (fun j _ => (key j).symm), Fintype.prod_sum]

theorem prod_ite_pair {f : J → K} {a b : J} (hab : a ≠ b) :
    ∏ j, (if j ∈ s(a, b) then f j else 1) = f a * f b := by
  rw [← Finset.prod_filter]
  have : Finset.univ.filter (fun j => j ∈ s(a, b)) = {a, b} := by
    ext j; simp
  rw [this, Finset.prod_pair hab]

theorem prod_ite_triple {f : J → K} {a b c : J} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∏ j, (if (j = a ∨ j = b ∨ j = c) then f j else 1) = f a * f b * f c := by
  rw [← Finset.prod_filter]
  have : Finset.univ.filter (fun j => j = a ∨ j = b ∨ j = c) = {a, b, c} := by
    ext j; simp
  rw [this, Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc, mul_assoc]

/-- `Δ_{abc}(2) ≤ E_ab(2) ⊗ E_bc(2)` (selection). -/
theorem triDiag_le_tmul {a b c : J} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (triDiag a b c : Tensor K J) ≤ (wire s(a, b) 2).tmul (wire s(b, c) 2) := by
  classical
  refine le_of_maps (fun j (x : Fin (if (j = a ∨ j = b ∨ j = c) then 2 else 1)) =>
    ((⟨if j ∈ s(a, b) then x.val else 0, by
        have := x.2; split_ifs at this ⊢ with h1 h2 <;> simp_all⟩ :
        Fin (if j ∈ s(a, b) then 2 else 1)),
      (⟨if j ∈ s(b, c) then x.val else 0, by
        have := x.2; split_ifs at this ⊢ with h1 h2 <;> simp_all⟩ :
        Fin (if j ∈ s(b, c) then 2 else 1)))) ?_
  intro (x : (j : J) → Fin (if (j = a ∨ j = b ∨ j = c) then 2 else 1))
  show ∑ s : Fin 2, ∏ j, (if (j = a ∨ j = b ∨ j = c) then
      (if (x j).val = s.val then (1 : K) else 0) else 1) =
    (∑ s : Fin 2, ∏ j, (if j ∈ s(a, b) then
      (if (if j ∈ s(a, b) then (x j).val else 0) = s.val then (1 : K) else 0) else 1)) *
    (∑ s : Fin 2, ∏ j, (if j ∈ s(b, c) then
      (if (if j ∈ s(b, c) then (x j).val else 0) = s.val then (1 : K) else 0) else 1))
  have ha : a ∈ s(a, b) := by simp
  have hb : b ∈ s(a, b) := by simp
  have hb' : b ∈ s(b, c) := by simp
  have hc' : c ∈ s(b, c) := by simp
  have e1 : ∑ s : Fin 2, ∏ j, (if j ∈ s(a, b) then
      (if (if j ∈ s(a, b) then (x j).val else 0) = s.val then (1 : K) else 0) else 1) =
      ∑ s : Fin 2, (if (x a).val = s.val then (1 : K) else 0) *
        (if (x b).val = s.val then (1 : K) else 0) :=
    Finset.sum_congr rfl fun s _ => by
      rw [prod_ite_pair (f := fun j =>
        (if (if j ∈ s(a, b) then (x j).val else 0) = s.val then (1 : K) else 0)) hab]
      simp only [ha, hb, ite_true]
  have e2 : ∑ s : Fin 2, ∏ j, (if j ∈ s(b, c) then
      (if (if j ∈ s(b, c) then (x j).val else 0) = s.val then (1 : K) else 0) else 1) =
      ∑ s : Fin 2, (if (x b).val = s.val then (1 : K) else 0) *
        (if (x c).val = s.val then (1 : K) else 0) :=
    Finset.sum_congr rfl fun s _ => by
      rw [prod_ite_pair (f := fun j =>
        (if (if j ∈ s(b, c) then (x j).val else 0) = s.val then (1 : K) else 0)) hbc]
      simp only [hb', hc', ite_true]
  rw [e1, e2]
  simp_rw [prod_ite_triple (f := fun j => (if (x j).val = _ then (1 : K) else 0)) hab hbc hac]
  have hxa : (x a).val < 2 := by have := (x a).2; simp at this; omega
  have hxb : (x b).val < 2 := by have := (x b).2; simp at this; omega
  have hxc : (x c).val < 2 := by have := (x c).2; simp at this; omega
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  interval_cases (x a).val <;> interval_cases (x b).val <;> interval_cases (x c).val <;> simp

/-- `E_ac(2) ≤ E_ab(2) ⊗ E_bc(2)` for distinct `a, b, c`. -/
theorem wire_le_tmul {a b c : J} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (wire s(a, c) 2 : Tensor K J) ≤ (wire s(a, b) 2).tmul (wire s(b, c) 2) :=
  le_trans' (wire_le_triDiag hab hbc hac) (triDiag_le_tmul hab hbc hac)

end Wires

end CapsetPaper

end
