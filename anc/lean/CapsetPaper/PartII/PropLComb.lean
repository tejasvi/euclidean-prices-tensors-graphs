module

public import CapsetPaper.PartII.Lemma89

/-!
# Proposition L: edges of `C̄_n` leaving a class

`C̄_n` is the complete graph on `ℤ/n` minus the `n` sides `{u, u+1}` (the cycle of sides).  For a
set `P` of vertices with `|P| = a`:
* `leave_count`: the number of edges of `C̄_n` with exactly one end in `P`, plus the number
  `sides P` of sides with exactly one end in `P`, is `a(n - a)` (`n ≥ 3`);
* `two_le_sides`: `sides P ≥ 2` when `P` is neither empty nor everything (there is an exit
  `u ∈ P, u+1 ∉ P` and an entry, `exists_exit`).
* `pairSum_add_sides`: for `π : ℤ/n → {0,1,2}`, the pair sums `w₀₁ + w₀₂`, `w₀₁ + w₁₂`,
  `w₀₂ + w₁₂` are the numbers of edges leaving the classes `0`, `1`, `2`.
-/

@[expose] public section

namespace CapsetPaper.PartII.PropL

open Finset

variable {n : ℕ}

/-- The cyclic successor `u ↦ u + 1 mod n`. -/
def csucc (u : Fin n) : Fin n := ⟨((u : ℕ) + 1) % n, Nat.mod_lt _ ((Nat.zero_le _).trans_lt u.isLt)⟩

theorem csucc_val (u : Fin n) : ((csucc u : Fin n) : ℕ) = ((u : ℕ) + 1) % n := rfl

theorem csucc_iterate_val (u : Fin n) (j : ℕ) :
    ((csucc^[j] u : Fin n) : ℕ) = ((u : ℕ) + j) % n := by
  induction j with
  | zero => simp [Nat.mod_eq_of_lt u.isLt]
  | succ j ih =>
    rw [Function.iterate_succ_apply', csucc_val, ih, Nat.mod_add_mod]
    ring_nf

/-- A predicate that holds at `u₀` and fails at `v₀` has an **exit**: `P u` and `¬ P (u+1)`. -/
theorem exists_exit (P : Fin n → Prop) {u₀ v₀ : Fin n} (hu : P u₀) (hv : ¬ P v₀) :
    ∃ u, P u ∧ ¬ P (csucc u) := by
  classical
  have hex : ∃ j, ¬ P (csucc^[j] u₀) := by
    refine ⟨(v₀ : ℕ) + n - u₀, ?_⟩
    have h : csucc^[(v₀ : ℕ) + n - u₀] u₀ = v₀ := by
      ext
      rw [csucc_iterate_val]
      have e : (u₀ : ℕ) + ((v₀ : ℕ) + n - u₀) = v₀ + n := by have := u₀.isLt; omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt v₀.isLt]
    rw [h]; exact hv
  have hj := Nat.find_spec hex
  have hj0 : Nat.find hex ≠ 0 := by
    intro h; rw [h] at hj; exact hj hu
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  refine ⟨csucc^[i] u₀, ?_, ?_⟩
  · have := Nat.find_min hex (by omega : i < Nat.find hex)
    exact not_not.1 this
  · rw [← Function.iterate_succ_apply' csucc i u₀, ← hi]; exact hj

/-- The number of sides `{u, u+1}` with exactly one end in `P` (exits plus entries). -/
def sides (P : Fin n → Prop) [DecidablePred P] : ℕ :=
  (univ.filter fun u => P u ∧ ¬ P (csucc u)).card + (univ.filter fun u => ¬ P u ∧ P (csucc u)).card

/-- A nonempty proper subset of the cycle has at least two sides leaving it. -/
theorem two_le_sides (P : Fin n → Prop) [DecidablePred P] {u₀ v₀ : Fin n} (hu : P u₀)
    (hv : ¬ P v₀) : 2 ≤ sides P := by
  obtain ⟨u, hu1, hu2⟩ := exists_exit P hu hv
  obtain ⟨v, hv1, hv2⟩ := exists_exit (fun w => ¬ P w) hv (not_not.2 hu)
  have h1 : 1 ≤ (univ.filter fun u => P u ∧ ¬ P (csucc u)).card :=
    Finset.card_pos.2 ⟨u, by simp [hu1, hu2]⟩
  have h2 : 1 ≤ (univ.filter fun u => ¬ P u ∧ P (csucc u)).card :=
    Finset.card_pos.2 ⟨v, by simp only [not_not] at hv2; simp [hv1, hv2]⟩
  unfold sides
  omega

/-- No two vertices are each other's successor when `n ≥ 3`. -/
theorem not_succ_succ (hn : 3 ≤ n) (u v : Fin n) : ¬ (v = csucc u ∧ u = csucc v) := by
  rintro ⟨h1, h2⟩
  have e1 := congrArg Fin.val h1
  have e2 := congrArg Fin.val h2
  rw [csucc_val, succ_mod_of_lt u.isLt] at e1
  rw [csucc_val, succ_mod_of_lt v.isLt] at e2
  have := u.isLt
  have := v.isLt
  split_ifs at e1 e2 <;> omega

/-- **Edges leaving `P`** plus sides leaving `P` make `|P| (n - |P|)`. -/
theorem leave_count (hn : 3 ≤ n) (P : Fin n → Prop) [DecidablePred P] :
    (∑ u : Fin n, ∑ v : Fin n,
        if u < v ∧ (cycleCompl n).Adj u v ∧ ((P u ∧ ¬ P v) ∨ (¬ P u ∧ P v)) then 1 else 0) +
      sides P = (univ.filter P).card * (n - (univ.filter P).card) := by
  set A := fun u v : Fin n => (cycleCompl n).Adj u v with hA
  have hsymm : ∀ u v, A u v ↔ A v u := fun u v => ⟨fun h => h.symm, fun h => h.symm⟩
  -- (1) split the "exactly one end" condition and symmetrize
  have h1 : (∑ u : Fin n, ∑ v : Fin n,
      if u < v ∧ A u v ∧ ((P u ∧ ¬ P v) ∨ (¬ P u ∧ P v)) then 1 else 0) =
      ∑ u : Fin n, ∑ v : Fin n, if A u v ∧ P u ∧ ¬ P v then 1 else 0 := by
    have split : ∀ u v : Fin n,
        (if u < v ∧ A u v ∧ ((P u ∧ ¬ P v) ∨ (¬ P u ∧ P v)) then 1 else 0) =
          (if u < v ∧ A u v ∧ P u ∧ ¬ P v then 1 else 0) +
            (if u < v ∧ A u v ∧ ¬ P u ∧ P v then 1 else 0) := by
      intro u v
      by_cases hu : P u <;> by_cases hv : P v <;> simp [hu, hv]
    simp_rw [split, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun u v => if u < v ∧ A u v ∧ ¬ P u ∧ P v then 1 else 0),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hu : P u <;> by_cases hv : P v
    · simp [hu, hv]
    · have huv : u ≠ v := fun h => hv (h ▸ hu)
      rcases lt_or_gt_of_ne huv with hlt | hlt
      · simp [hu, hv, hlt, not_lt.2 hlt.le]
      · simp only [hu, hv, ite_false, true_and, not_false_eq_true,
          and_true, zero_add, not_lt.2 hlt.le, false_and, hlt, (hsymm u v)]
    · simp [hu, hv]
    · simp [hu, hv]
  -- (2) the sides as double sums
  have h2 : sides P = ∑ u : Fin n, ∑ v : Fin n,
      ((if P u ∧ ¬ P v ∧ v = csucc u then 1 else 0) + (if P u ∧ ¬ P v ∧ u = csucc v then 1 else 0)) := by
    unfold sides
    rw [Finset.card_filter, Finset.card_filter]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single (csucc u)]
      · simp
      · intro v _ hv; simp [hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_eq_single (csucc v)]
      · by_cases ha : P v <;> by_cases hb : P (csucc v) <;> simp [ha, hb]
      · intro u _ hu; simp [hu]
      · intro h; exact absurd (Finset.mem_univ _) h
  -- (3) pointwise: an adjacent pair or a side, exclusively
  have h3 : ∀ u v : Fin n, (if A u v ∧ P u ∧ ¬ P v then 1 else 0) +
      ((if P u ∧ ¬ P v ∧ v = csucc u then 1 else 0) + (if P u ∧ ¬ P v ∧ u = csucc v then 1 else 0)) =
      if P u ∧ ¬ P v then 1 else 0 := by
    intro u v
    by_cases hu : P u
    · by_cases hv : P v
      · simp [hu, hv]
      · have huv : u ≠ v := fun h => hv (h ▸ hu)
        have hadj : A u v ↔ ¬ v = csucc u ∧ ¬ u = csucc v := by
          rw [hA]
          simp only [cycleCompl_adj_iff, Fin.ext_iff, csucc_val]
          constructor
          · rintro ⟨-, h1, h2⟩; exact ⟨fun h => h1 h.symm, fun h => h2 h.symm⟩
          · rintro ⟨h1, h2⟩; exact ⟨fun h => huv (Fin.ext h), fun h => h1 h.symm, fun h => h2 h.symm⟩
        have hex := not_succ_succ hn u v
        simp only [hu, hv, not_false_eq_true, true_and, and_true, and_self, ↓reduceIte]
        by_cases e1 : v = csucc u <;> by_cases e2 : u = csucc v
        · exact absurd ⟨e1, e2⟩ hex
        · have : ¬ A u v := fun h => (hadj.1 h).1 e1
          rw [ite_eq_right this, ite_eq_left e1, ite_eq_right e2]
        · have : ¬ A u v := fun h => (hadj.1 h).2 e2
          rw [ite_eq_right this, ite_eq_right e1, ite_eq_left e2]
        · have : A u v := hadj.2 ⟨e1, e2⟩
          rw [ite_eq_left this, ite_eq_right e1, ite_eq_right e2]
    · simp [hu]
  -- (4) the full count
  have h4 : (∑ u : Fin n, ∑ v : Fin n, if P u ∧ ¬ P v then 1 else 0) =
      (univ.filter P).card * (univ.filter fun v => ¬ P v).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hu : P u <;> by_cases hv : P v <;> simp [hu, hv]
  have hcompl : (univ.filter fun v => ¬ P v).card = n - (univ.filter P).card := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) P
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  show (∑ u : Fin n, ∑ v : Fin n,
      if u < v ∧ A u v ∧ ((P u ∧ ¬ P v) ∨ (¬ P u ∧ P v)) then 1 else 0) + sides P = _
  rw [h1, h2, ← hcompl, ← h4, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => h3 u v

/-- The pair sums of the weights count the edges leaving each class. -/
theorem pairSum_eq (π : Fin n → Fin 3) :
    crossWeight (cycleCompl n) π 0 1 + crossWeight (cycleCompl n) π 0 2 =
        (∑ u : Fin n, ∑ v : Fin n, if u < v ∧ (cycleCompl n).Adj u v ∧
          ((π u = 0 ∧ ¬ π v = 0) ∨ (¬ π u = 0 ∧ π v = 0)) then 1 else 0) ∧
      crossWeight (cycleCompl n) π 0 1 + crossWeight (cycleCompl n) π 1 2 =
        (∑ u : Fin n, ∑ v : Fin n, if u < v ∧ (cycleCompl n).Adj u v ∧
          ((π u = 1 ∧ ¬ π v = 1) ∨ (¬ π u = 1 ∧ π v = 1)) then 1 else 0) ∧
      crossWeight (cycleCompl n) π 0 2 + crossWeight (cycleCompl n) π 1 2 =
        (∑ u : Fin n, ∑ v : Fin n, if u < v ∧ (cycleCompl n).Adj u v ∧
          ((π u = 2 ∧ ¬ π v = 2) ∨ (¬ π u = 2 ∧ π v = 2)) then 1 else 0) := by
  have k0 : ∀ a b : Fin 3, (s(a, b) = s(0, 1) ∨ s(a, b) = s(0, 2)) ↔
      ((a = 0 ∧ ¬ b = 0) ∨ (¬ a = 0 ∧ b = 0)) := by decide
  have k1 : ∀ a b : Fin 3, (s(a, b) = s(0, 1) ∨ s(a, b) = s(1, 2)) ↔
      ((a = 1 ∧ ¬ b = 1) ∨ (¬ a = 1 ∧ b = 1)) := by decide
  have k2 : ∀ a b : Fin 3, (s(a, b) = s(0, 2) ∨ s(a, b) = s(1, 2)) ↔
      ((a = 2 ∧ ¬ b = 2) ∨ (¬ a = 2 ∧ b = 2)) := by decide
  have d01 : ∀ a b : Fin 3, ¬ (s(a, b) = s(0, 1) ∧ s(a, b) = s(0, 2)) := by decide
  have d02 : ∀ a b : Fin 3, ¬ (s(a, b) = s(0, 1) ∧ s(a, b) = s(1, 2)) := by decide
  have d12 : ∀ a b : Fin 3, ¬ (s(a, b) = s(0, 2) ∧ s(a, b) = s(1, 2)) := by decide
  have gen : ∀ (i j i' j' : Fin 3) (Q : Fin 3 → Fin 3 → Prop) [DecidableRel Q],
      (∀ a b : Fin 3, (s(a, b) = s(i, j) ∨ s(a, b) = s(i', j')) ↔ Q a b) →
      (∀ a b : Fin 3, ¬ (s(a, b) = s(i, j) ∧ s(a, b) = s(i', j'))) →
      crossWeight (cycleCompl n) π i j + crossWeight (cycleCompl n) π i' j' =
        ∑ u : Fin n, ∑ v : Fin n,
          if u < v ∧ (cycleCompl n).Adj u v ∧ Q (π u) (π v) then 1 else 0 := by
    intro i j i' j' Q _ hQ hd
    rw [crossWeight_eq_sum, crossWeight_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hq := hQ (π u) (π v)
    have hdd := hd (π u) (π v)
    by_cases hc : u < v ∧ (cycleCompl n).Adj u v
    · simp only [hc.1, hc.2, true_and]
      by_cases h1 : s(π u, π v) = s(i, j) <;> by_cases h2 : s(π u, π v) = s(i', j')
      · exact absurd ⟨h1, h2⟩ hdd
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (hq.1 (Or.inl h1))]
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (hq.1 (Or.inr h2))]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => (hq.2 h).elim h1 h2)]
    · have e : ∀ R : Prop, ¬ (u < v ∧ (cycleCompl n).Adj u v ∧ R) := fun R h => hc ⟨h.1, h.2.1⟩
      rw [ite_eq_right (e _), ite_eq_right (e _), ite_eq_right (e _)]
  exact ⟨gen 0 1 0 2 _ k0 d01, gen 0 1 1 2 _ k1 d02, gen 0 2 1 2 _ k2 d12⟩

/-- **Weights and sides**: `c_k + t_k = a_k (n - a_k)` for the three classes. -/
theorem pairSum_add_sides (hn : 3 ≤ n) (π : Fin n → Fin 3) :
    crossWeight (cycleCompl n) π 0 1 + crossWeight (cycleCompl n) π 0 2 + sides (π · = 0) =
        (univ.filter (π · = 0)).card * (n - (univ.filter (π · = 0)).card) ∧
      crossWeight (cycleCompl n) π 0 1 + crossWeight (cycleCompl n) π 1 2 + sides (π · = 1) =
        (univ.filter (π · = 1)).card * (n - (univ.filter (π · = 1)).card) ∧
      crossWeight (cycleCompl n) π 0 2 + crossWeight (cycleCompl n) π 1 2 + sides (π · = 2) =
        (univ.filter (π · = 2)).card * (n - (univ.filter (π · = 2)).card) := by
  obtain ⟨e0, e1, e2⟩ := pairSum_eq π
  refine ⟨?_, ?_, ?_⟩
  · rw [e0]; exact leave_count hn (π · = 0)
  · rw [e1]; exact leave_count hn (π · = 1)
  · rw [e2]; exact leave_count hn (π · = 2)

end CapsetPaper.PartII.PropL

end

#print axioms CapsetPaper.PartII.PropL.pairSum_add_sides
#print axioms CapsetPaper.PartII.PropL.two_le_sides
