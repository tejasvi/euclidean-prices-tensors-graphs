module

public import CapsetPaper.PartII.Lemma85
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Proposition 8.11: the metric parts

Offset sums `T_k = ∑_u d(u, u+k)` on `ℤ/n`: `T_0 = 0`, `T_{-k} = T_k`, `T_j ≤ j T_1` (routing along
the forward arc), `∑_{u,v} d = ∑_k T_k`, and the edge sum of `C̄_n` is `(∑_k T_k)/2 − T_1`.
* `prop_8_10_a_ineq`: `∑_{E(C̄_{2m})} d ≤ (m²−2) C(d)` (pair `k` with `k+m`: `T_j + T_{m−j} ≤ m T_1`).
* `prop_8_10_a_L`: `L(C̄_{2m}) = maxcut(C̄_{2m}) = m² − 2`.
* `prop_8_10_b`: `κ_m(C̄_{2m+1}) = (2m+1)²(m−1)(m+2)/(4m(m+1)) = L_m + (m−1)/(2m(m+1))`; the
  maximizer is half the sum of the cut pseudometrics of the `2m+1` arcs of `m+1` vertices.
-/

@[expose] public section

namespace CapsetPaper.PartII

open Finset

/-! ### Edge sums as halves of double sums -/

theorem sum_sum_eq_pairForm {n : ℕ} {d : Fin n → Fin n → ℝ} (hd : IsPseudometric d)
    (t : Fin n → Fin n → ℝ) (ht : ∀ u v, t u v = t v u) :
    ∑ u, ∑ v, t u v * d u v = 2 * pairForm t d := by
  have hsplit : ∀ u v, t u v * d u v =
      (if u < v then t u v * d u v else 0) + (if v < u then t v u * d v u else 0) := by
    intro u v
    rcases lt_trichotomy u v with h | h | h
    · simp [h, not_lt.2 h.le]
    · subst h; simp [hd.self_eq_zero]
    · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h, hd.symm v u, ht v u]; ring
  rw [show (∑ u, ∑ v, t u v * d u v) = ∑ u, ∑ v, ((if u < v then t u v * d u v else 0) +
      (if v < u then t v u * d v u else 0)) from
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hsplit u v]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun u v => if v < u then t v u * d v u else 0)]
  simp only [pairForm]
  ring

theorem edgeSum_eq_half {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : Fin n → Fin n → ℝ} (hd : IsPseudometric d) :
    edgeSum G d = (∑ u, ∑ v, (if G.Adj u v then (1 : ℝ) else 0) * d u v) / 2 := by
  rw [edgeSum_eq_pairForm G hd, sum_sum_eq_pairForm hd _ (fun u v => by
    by_cases h : G.Adj u v
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)])]
  ring

/-! ### Offset sums on `ℤ/n` -/

section Cyclic

variable {n : ℕ} [NeZero n]

open Fin.NatCast

/-- Offset sums `T_k = ∑_u d(u, u + k)`. -/
noncomputable def offSum (d : Fin n → Fin n → ℝ) (k : Fin n) : ℝ := ∑ u, d u (u + k)

theorem sum_sum_shift (g : Fin n → Fin n → ℝ) : ∑ u, ∑ v, g u v = ∑ k, ∑ u, g u (u + k) := by
  rw [Finset.sum_comm (f := fun k u => g u (u + k))]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact (Equiv.sum_comp (Equiv.addLeft u) (g u)).symm

theorem sum_sum_eq_offSum (d : Fin n → Fin n → ℝ) : ∑ u, ∑ v, d u v = ∑ k, offSum d k :=
  sum_sum_shift d

theorem offSum_zero {d : Fin n → Fin n → ℝ} (hd : IsPseudometric d) : offSum d 0 = 0 := by
  simp [offSum, hd.self_eq_zero]

theorem offSum_neg {d : Fin n → Fin n → ℝ} (hd : IsPseudometric d) (k : Fin n) :
    offSum d (-k) = offSum d k := by
  unfold offSum
  rw [← Equiv.sum_comp (Equiv.addRight k) (fun u => d u (u + -k))]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Equiv.coe_addRight, add_neg_cancel_right]
  exact hd.symm _ _

omit [NeZero n] in
theorem offSum_nonneg {d : Fin n → Fin n → ℝ} (hd : IsPseudometric d) (k : Fin n) :
    0 ≤ offSum d k :=
  Finset.sum_nonneg fun _ _ => hd.nonneg _ _

/-- Routing along the forward arc: `T_j ≤ j T_1`. -/
theorem offSum_le {d : Fin n → Fin n → ℝ} (hd : IsPseudometric d) (j : ℕ) :
    offSum d (j : Fin n) ≤ j * offSum d 1 := by
  induction j with
  | zero => simp [offSum, hd.self_eq_zero]
  | succ j ih =>
    have h1 : offSum d ((j + 1 : ℕ) : Fin n) ≤
        offSum d (j : Fin n) + ∑ u, d (u + (j : Fin n)) (u + (j : Fin n) + 1) := by
      unfold offSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Nat.cast_succ, ← add_assoc]
      exact hd.triangle _ _ _
    have h2 : ∑ u, d (u + (j : Fin n)) (u + (j : Fin n) + 1) = offSum d 1 :=
      Equiv.sum_comp (Equiv.addRight (j : Fin n)) (fun u => d u (u + 1))
    have h3 : ((j + 1 : ℕ) : ℝ) = j + 1 := by push_cast; ring
    rw [h3]
    linarith

theorem fin_one_val (hn : 2 ≤ n) : ((1 : Fin n) : ℕ) = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

theorem fin_zero_ne_one (hn : 2 ≤ n) : (0 : Fin n) ≠ 1 := fun h => by
  have := congrArg Fin.val h
  rw [Fin.val_zero, fin_one_val hn] at this
  omega

theorem fin_one_ne_neg_one (hn : 3 ≤ n) : (1 : Fin n) ≠ -1 := fun h => by
  have h2 : (1 : Fin n) + 1 = 0 := by rw [← eq_neg_iff_add_eq_zero]; exact h
  have := congrArg Fin.val h2
  rw [Fin.val_add, fin_one_val (by omega), Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- Adjacency in `C̄_n` in terms of the offset. -/
theorem cycleCompl_adj_add (hn : 2 ≤ n) (u k : Fin n) :
    (cycleCompl n).Adj u (u + k) ↔ k ≠ 0 ∧ k ≠ 1 ∧ k ≠ -1 := by
  have h1 : ∀ w : Fin n, ((w : ℕ) + 1) % n = ((w + 1 : Fin n) : ℕ) := fun w => by
    rw [Fin.val_add, fin_one_val hn]
  rw [cycleCompl_adj_iff, h1, h1, Fin.val_ne_iff, Fin.val_ne_iff, Fin.val_ne_iff]
  have e1 : u = u + k ↔ k = 0 := by
    constructor
    · intro h
      have h' : u + k = u + 0 := by rw [add_zero]; exact h.symm
      exact add_left_cancel h'
    · intro h; rw [h, add_zero]
  have e2 : u + 1 = u + k ↔ k = 1 := by
    constructor
    · intro h; exact (add_left_cancel h).symm
    · intro h; rw [h]
  have e3 : u + k + 1 = u ↔ k = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    constructor
    · intro h
      have h' : u + (k + 1) = u + 0 := by rw [add_zero, ← add_assoc]; exact h
      exact add_left_cancel h'
    · intro h; rw [add_assoc, h, add_zero]
  rw [Ne, e1, Ne, e2, Ne, e3]

theorem sum_adj_eq (hn : 3 ≤ n) {d : Fin n → Fin n → ℝ} (hd : IsPseudometric d) :
    ∑ u, ∑ v, (if (cycleCompl n).Adj u v then (1 : ℝ) else 0) * d u v =
      ∑ k, offSum d k - 2 * offSum d 1 := by
  rw [sum_sum_shift]
  simp_rw [cycleCompl_adj_add (by omega : 2 ≤ n)]
  have hpt : ∀ k : Fin n, (if k ≠ 0 ∧ k ≠ 1 ∧ k ≠ -1 then (1 : ℝ) else 0) =
      1 - (if k = 0 then 1 else 0) - (if k = 1 then 1 else 0) - (if k = -1 then 1 else 0) := by
    intro k
    have h01 := fin_zero_ne_one (n := n) (by omega)
    have h0m : (0 : Fin n) ≠ -1 := fun h => h01 (neg_eq_zero.1 h.symm).symm
    have h1m := fin_one_ne_neg_one (n := n) hn
    by_cases a : k = 0
    · subst a; simp [h01, h0m]
    · by_cases b : k = 1
      · subst b; simp [h01.symm, h1m]
      · by_cases c : k = -1
        · subst c; simp [h0m.symm, h1m.symm]
        · simp [a, b, c]
  simp_rw [← Finset.mul_sum, hpt]
  simp only [sub_mul, one_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have e0 := offSum_zero hd
  have em := offSum_neg hd 1
  simp only [offSum] at e0 em ⊢
  linarith

/-- `∑_k T_k ≤ m² T_1` on `ℤ/2m` (pair `j` with `j + m`). -/
theorem sum_offSum_even {m : ℕ} [NeZero (2 * m)] {d : Fin (2 * m) → Fin (2 * m) → ℝ}
    (hd : IsPseudometric d) : ∑ k, offSum d k ≤ (m : ℝ) ^ 2 * offSum d 1 := by
  have hf : ∀ k : Fin (2 * m), offSum d k = offSum d ((k : ℕ) : Fin (2 * m)) := fun k => by
    rw [Fin.cast_val_eq_self]
  rw [Finset.sum_congr rfl (fun k _ => hf k),
    Fin.sum_univ_eq_sum_range (fun j => offSum d (j : Fin (2 * m))) (2 * m),
    show Finset.range (2 * m) = Finset.range (m + m) by rw [two_mul], Finset.sum_range_add,
    ← Finset.sum_add_distrib]
  have key : ∀ j ∈ Finset.range m,
      offSum d (j : Fin (2 * m)) + offSum d ((m + j : ℕ) : Fin (2 * m)) ≤ m * offSum d 1 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hrefl : ((m + j : ℕ) : Fin (2 * m)) = -((m - j : ℕ) : Fin (2 * m)) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, show m + j + (m - j) = 2 * m by omega, Fin.natCast_self]
    rw [hrefl, offSum_neg hd]
    have h1 := offSum_le hd (n := 2 * m) j
    have h2 := offSum_le hd (n := 2 * m) (m - j)
    rw [Nat.cast_sub hj.le] at h2
    linarith
  calc ∑ j ∈ Finset.range m, (offSum d (j : Fin (2 * m)) + offSum d ((m + j : ℕ) : Fin (2 * m)))
      ≤ ∑ j ∈ Finset.range m, (m : ℝ) * offSum d 1 := Finset.sum_le_sum key
    _ = (m : ℝ) ^ 2 * offSum d 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- `∑_k T_k ≤ m(m+1) T_1` on `ℤ/(2m+1)` (pair `j + 1` with `m + 1 + j`). -/
theorem sum_offSum_odd {m : ℕ} {d : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ}
    (hd : IsPseudometric d) : ∑ k, offSum d k ≤ (m : ℝ) * (m + 1) * offSum d 1 := by
  have hf : ∀ k : Fin (2 * m + 1), offSum d k = offSum d ((k : ℕ) : Fin (2 * m + 1)) :=
    fun k => by rw [Fin.cast_val_eq_self]
  rw [Finset.sum_congr rfl (fun k _ => hf k),
    Fin.sum_univ_eq_sum_range (fun j => offSum d (j : Fin (2 * m + 1))) (2 * m + 1),
    show Finset.range (2 * m + 1) = Finset.range ((m + 1) + m) by congr 1; ring,
    Finset.sum_range_add, Finset.sum_range_succ']
  simp only [Nat.cast_zero, offSum_zero hd, add_zero]
  rw [← Finset.sum_add_distrib]
  have key : ∀ j ∈ Finset.range m, offSum d ((j + 1 : ℕ) : Fin (2 * m + 1)) +
      offSum d ((m + 1 + j : ℕ) : Fin (2 * m + 1)) ≤ (m + 1) * offSum d 1 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hrefl : ((m + 1 + j : ℕ) : Fin (2 * m + 1)) = -((m - j : ℕ) : Fin (2 * m + 1)) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, show m + 1 + j + (m - j) = 2 * m + 1 by omega, Fin.natCast_self]
    rw [hrefl, offSum_neg hd]
    have h1 := offSum_le hd (n := 2 * m + 1) (j + 1)
    have h2 := offSum_le hd (n := 2 * m + 1) (m - j)
    rw [Nat.cast_sub hj.le] at h2
    have h3 : ((j + 1 : ℕ) : ℝ) = j + 1 := by push_cast; ring
    rw [h3] at h1
    linarith
  calc ∑ j ∈ Finset.range m, (offSum d ((j + 1 : ℕ) : Fin (2 * m + 1)) +
        offSum d ((m + 1 + j : ℕ) : Fin (2 * m + 1)))
      ≤ ∑ j ∈ Finset.range m, ((m : ℝ) + 1) * offSum d 1 := Finset.sum_le_sum key
    _ = (m : ℝ) * (m + 1) * offSum d 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end Cyclic

/-- The uniform vector: `2 ∑_{u,v} d(u,v)/n² ≤ C(d)`. -/
theorem uniform_le_Cq {n : ℕ} (hn : 0 < n) (d : Fin n → Fin n → ℝ) :
    2 * (∑ u, ∑ v, d u v) / (n : ℝ) ^ 2 ≤ Cq d := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : (fun _ : Fin n => 1 / (n : ℝ)) ∈ probVec (Fin n) := by
    refine ⟨fun _ => by positivity, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h := le_Cq d hw
  have e : ∑ u : Fin n, ∑ v : Fin n, 1 / (n : ℝ) * (1 / (n : ℝ)) * d u v =
      (∑ u, ∑ v, d u v) / (n : ℝ) ^ 2 := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    field_simp
  rw [e] at h
  rw [mul_div_assoc]
  exact h

/-- **Proposition 8.11 (a)**, the inequality: `∑_{E(C̄_{2m})} d ≤ (m²−2) C(d)`. -/
theorem prop_8_10_a_ineq (m : ℕ) (hm : 2 ≤ m) (d : Fin (2 * m) → Fin (2 * m) → ℝ)
    (hd : IsPseudometric d) :
    edgeSum (cycleCompl (2 * m)) d ≤ ((m : ℝ) ^ 2 - 2) * Cq d := by
  have : NeZero (2 * m) := ⟨by omega⟩
  rw [edgeSum_eq_half _ hd, sum_adj_eq (by omega) hd]
  have hXS := sum_offSum_even hd
  have hS0 := offSum_nonneg hd 1
  have hC := uniform_le_Cq (n := 2 * m) (by omega) d
  rw [sum_sum_eq_offSum] at hC
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn : ((2 * m : ℕ) : ℝ) = 2 * m := by push_cast; ring
  rw [hn, div_le_iff₀ (by positivity)] at hC
  have hm2 : (2 : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hm2) (sub_nonneg.2 hC), pow_pos hm0 2]

/-! ### `maxcut ≤ L`, `L ≤` metric bounds -/

section Cut

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem crossWeight_two_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → Fin 3)
    (h : ∀ v, π v ≠ 2) (j : Fin 3) : crossWeight G π j 2 = 0 := by
  unfold crossWeight
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.map_mk, Sym2.eq_iff]
    rintro (⟨-, hb⟩ | ⟨ha, -⟩)
    · exact h b hb
    · exact h a ha

/-- `maxcut` as a maximum of weights `w₁₂` of two-class maps. -/
theorem maxcut_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxcut G = Finset.univ.sup fun A : Finset V =>
      crossWeight G (fun u => if u ∈ A then 0 else 1) 0 1 := by
  classical
  unfold maxcut crossWeight
  congr 1
  funext A
  congr 1
  apply Finset.filter_congr
  intro e _
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.map_mk, Sym2.eq_iff]
    constructor
    · rintro ⟨u, hu, v, hv, he⟩
      rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; simp [hu, hv]
      · right; simp [hu, hv]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have ha : a ∈ A := by by_contra hc; simp [hc] at h1
        have hb : b ∉ A := by intro hc; simp [hc] at h2
        exact ⟨a, ha, b, hb, rfl⟩
      · have ha : a ∉ A := by intro hc; simp [hc] at h1
        have hb : b ∈ A := by by_contra hc; simp [hc] at h2
        exact ⟨b, hb, a, ha, Sym2.eq_swap⟩

/-- `maxcut(G) ≤ L(G)` (a map with an empty class). -/
theorem maxcut_le_L (G : SimpleGraph V) [DecidableRel G.Adj] : (maxcut G : ℝ) ≤ L G := by
  rw [maxcut_eq]
  obtain ⟨A, -, hA⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun A : Finset V => crossWeight G (fun u => if u ∈ A then 0 else 1) 0 1)
  rw [hA]
  have h := le_L G (fun u => if u ∈ A then 0 else 1)
  have h2 : ∀ v, (if v ∈ A then (0 : Fin 3) else 1) ≠ 2 := fun v => by split_ifs <;> decide
  rw [crossWeight_two_eq_zero G _ h2 0, crossWeight_two_eq_zero G _ h2 1, Nat.cast_zero,
    ω_x_zero_zero _ (Nat.cast_nonneg _)] at h
  exact h

/-- A bound `∑_E d ≤ B C(d)` for all pseudometrics gives `L(G) ≤ B` (Lemma 8.5). -/
theorem L_le_of_bound (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty)
    {B : ℝ} (hB : ∀ d : V → V → ℝ, IsPseudometric d → edgeSum G d ≤ B * Cq d) : L G ≤ B := by
  obtain ⟨π, -, hπ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun π : V → Fin 3 => ω (crossWeight G π 0 1) (crossWeight G π 0 2) (crossWeight G π 1 2))
  obtain ⟨Y, _, -, x, -, hsum, hpos⟩ := lemma_8_5 V G hE π hπ.symm
  have hb := hB (fun u v => dist (x u) (x v))
    ⟨fun _ => dist_self _, fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩
  rw [hsum] at hb
  have hL1 := one_le_L G hE
  have hC : 0 < Cq (fun u v => dist (x u) (x v)) := by
    by_contra hc
    push Not at hc
    nlinarith
  exact le_of_mul_le_mul_right hb hC

end Cut

theorem cbar_even_cut (m : ℕ) (hm : 2 ≤ m) :
    crossWeight (cycleCompl (2 * m))
      (fun u => if u ∈ (Finset.univ.filter fun u : Fin (2 * m) => (u : ℕ) < m) then 0 else 1)
      0 1 = m ^ 2 - 2 := by
  rw [crossWeight_eq_sum]
  have key : ∀ u v : Fin (2 * m), (u < v ∧ (cycleCompl (2 * m)).Adj u v ∧
      s((if u ∈ (Finset.univ.filter fun u : Fin (2 * m) => (u : ℕ) < m) then (0 : Fin 3) else 1),
        (if v ∈ (Finset.univ.filter fun u : Fin (2 * m) => (u : ℕ) < m) then (0 : Fin 3)
          else 1)) = s(0, 1)) ↔
      ((u : ℕ) < m ∧ m ≤ (v : ℕ) ∧ ¬ ((u : ℕ) + 1 = m ∧ (v : ℕ) = m) ∧
        ¬ ((u : ℕ) = 0 ∧ (v : ℕ) + 1 = 2 * m)) := by
    intro u v
    have hu := u.isLt
    have hv := v.isLt
    rw [cycleCompl_adj_iff, succ_mod_of_lt hu, succ_mod_of_lt hv, Fin.lt_def]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff]
    split_ifs <;> simp <;> omega
  simp_rw [key]
  rw [sum_fin_fin_ite (fun u v => u < m ∧ m ≤ v ∧ ¬ (u + 1 = m ∧ v = m) ∧
    ¬ (u = 0 ∧ v + 1 = 2 * m))]
  have hset : ((range (2 * m) ×ˢ range (2 * m)).filter fun p : ℕ × ℕ =>
      p.1 < m ∧ m ≤ p.2 ∧ ¬ (p.1 + 1 = m ∧ p.2 = m) ∧ ¬ (p.1 = 0 ∧ p.2 + 1 = 2 * m)) =
      ((range m ×ˢ Ico m (2 * m)).erase (m - 1, m)).erase (0, 2 * m - 1) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_erase,
      Finset.mem_Ico, ne_eq, Prod.mk.injEq]
    omega
  rw [hset, Finset.card_erase_of_mem (by simp; omega), Finset.card_erase_of_mem (by simp; omega),
    Finset.card_product, Finset.card_range, Nat.card_Ico, show 2 * m - m = m by omega, sq,
    Nat.sub_sub]

theorem cbar_edge (n : ℕ) (hn : 4 ≤ n) : (cycleCompl n).edgeFinset.Nonempty := by
  refine ⟨s(⟨0, by omega⟩, ⟨2, by omega⟩), ?_⟩
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, cycleCompl_adj_iff]
  refine ⟨by simp, ?_, ?_⟩
  · show (0 + 1) % n ≠ 2
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · show (2 + 1) % n ≠ 0
    rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- **Proposition 8.11 (a)**, the values: `L(C̄_{2m}) = maxcut(C̄_{2m}) = m² − 2`. -/
theorem prop_8_10_a_L (m : ℕ) (hm : 2 ≤ m) :
    L (cycleCompl (2 * m)) = (m : ℝ) ^ 2 - 2 ∧
      (maxcut (cycleCompl (2 * m)) : ℝ) = (m : ℝ) ^ 2 - 2 := by
  have hcut : ((m ^ 2 - 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 - 2 := by
    rw [Nat.cast_sub (by nlinarith), Nat.cast_pow]; norm_num
  have h1 : m ^ 2 - 2 ≤ maxcut (cycleCompl (2 * m)) := by
    rw [← cbar_even_cut m hm, maxcut_eq]
    exact Finset.le_sup (f := fun A : Finset (Fin (2 * m)) =>
      crossWeight (cycleCompl (2 * m)) (fun u => if u ∈ A then 0 else 1) 0 1) (Finset.mem_univ _)
  have h1' : (m : ℝ) ^ 2 - 2 ≤ maxcut (cycleCompl (2 * m)) := by
    rw [← hcut]; exact_mod_cast h1
  have h2 := maxcut_le_L (cycleCompl (2 * m))
  have h3 : L (cycleCompl (2 * m)) ≤ (m : ℝ) ^ 2 - 2 :=
    L_le_of_bound _ (cbar_edge _ (by omega)) (fun d hd => prop_8_10_a_ineq m hm d hd)
  constructor <;> linarith

/-! ### Proposition 8.11 (b) -/

/-- The upper bound for all pseudometrics on `ℤ/(2m+1)`. -/
theorem cbar_odd_bound (m : ℕ) (hm : 2 ≤ m) (d : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ)
    (hd : IsPseudometric d) :
    edgeSum (cycleCompl (2 * m + 1)) d ≤
      (2 * (m : ℝ) + 1) ^ 2 * ((m : ℝ) - 1) * ((m : ℝ) + 2) / (4 * m * ((m : ℝ) + 1)) * Cq d := by
  rw [edgeSum_eq_half _ hd, sum_adj_eq (by omega) hd]
  have hXS := sum_offSum_odd hd
  have hS0 := offSum_nonneg hd 1
  have hC := uniform_le_Cq (n := 2 * m + 1) (by omega) d
  rw [sum_sum_eq_offSum] at hC
  have hm0 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : ((2 * m + 1 : ℕ) : ℝ) = 2 * m + 1 := by push_cast; ring
  rw [hn, div_le_iff₀ (by positivity)] at hC
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hQ : (0 : ℝ) ≤ ((m : ℝ) - 1) * ((m : ℝ) + 2) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hQ (sub_nonneg.2 hC)]

section Arc

variable (m : ℕ)

/-- `χ_s(u) = [u ∈ {s, s+1, …, s+m}]` on `ℤ/(2m+1)`. -/
noncomputable def arcInd (s u : Fin (2 * m + 1)) : ℝ :=
  if ((u - s : Fin (2 * m + 1)) : ℕ) ≤ m then 1 else 0

/-- The cut pseudometric of the arc `{s, …, s+m}`. -/
noncomputable def arcCut (s u v : Fin (2 * m + 1)) : ℝ :=
  arcInd m s u + arcInd m s v - 2 * arcInd m s u * arcInd m s v

/-- Half the sum of the arc cuts (it is the cyclic distance). -/
noncomputable def arcMetric (u v : Fin (2 * m + 1)) : ℝ := (∑ s, arcCut m s u v) / 2

theorem arcMetric_pseudo : IsPseudometric (arcMetric m) := by
  refine ⟨fun u => ?_, fun u v => ?_, fun u v w => ?_⟩
  · have : ∀ s, arcCut m s u u = 0 := fun s => by
      unfold arcCut arcInd; split_ifs <;> norm_num
    simp [arcMetric, this]
  · unfold arcMetric arcCut
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  · unfold arcMetric
    rw [← add_div, ← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine Finset.sum_le_sum fun s _ => ?_
    unfold arcCut arcInd
    split_ifs <;> norm_num

theorem sum_le_m : ∑ t : Fin (2 * m + 1), (if (t : ℕ) ≤ m then (1 : ℝ) else 0) = m + 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ m then (1 : ℝ) else 0) (2 * m + 1),
    show Finset.range (2 * m + 1) = Finset.range ((m + 1) + m) by congr 1; ring,
    Finset.sum_range_add]
  have h1 : ∀ j ∈ Finset.range (m + 1), (if j ≤ m then (1 : ℝ) else 0) = 1 := fun j hj => by
    rw [Finset.mem_range] at hj; rw [ite_eq_left (by omega)]
  have h2 : ∀ j ∈ Finset.range m, (if m + 1 + j ≤ m then (1 : ℝ) else 0) = 0 := fun j _ => by
    rw [ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  simp

theorem sum_arcInd_u (s : Fin (2 * m + 1)) : ∑ u, arcInd m s u = m + 1 := by
  rw [← Equiv.sum_comp (Equiv.addRight s)]
  simp only [arcInd, Equiv.coe_addRight, add_sub_cancel_right]
  exact sum_le_m m

theorem sum_arcInd_s (u : Fin (2 * m + 1)) : ∑ s, arcInd m s u = m + 1 := by
  rw [← Equiv.sum_comp (Equiv.subLeft u)]
  simp only [arcInd, Equiv.subLeft_apply, sub_sub_cancel]
  exact sum_le_m m

/-- The summand of `∑_i δ_s(i, i+1)` after rotating `s` to `0`. -/
noncomputable def sideF (j : ℕ) : ℝ :=
  (if j ≤ m then (1 : ℝ) else 0) + (if (j + 1) % (2 * m + 1) ≤ m then 1 else 0) -
    2 * (if j ≤ m then (1 : ℝ) else 0) * (if (j + 1) % (2 * m + 1) ≤ m then 1 else 0)

/-- Every arc has exactly two boundary sides. -/
theorem sum_arcCut_side (hm : 1 ≤ m) (s : Fin (2 * m + 1)) :
    ∑ i, arcCut m s i (i + 1) = 2 := by
  rw [← Equiv.sum_comp (Equiv.addRight s)]
  have h1 : ∀ t : Fin (2 * m + 1), ((t + 1 : Fin (2 * m + 1)) : ℕ) = ((t : ℕ) + 1) % (2 * m + 1) :=
    fun t => by rw [Fin.val_add, fin_one_val (by omega)]
  have e : ∀ t : Fin (2 * m + 1),
      arcCut m s ((Equiv.addRight s) t) ((Equiv.addRight s) t + 1) = sideF m (t : ℕ) := by
    intro t
    simp only [arcCut, arcInd, sideF, Equiv.coe_addRight, add_sub_cancel_right,
      show t + s + 1 - s = t + 1 by abel, h1]
  rw [Finset.sum_congr rfl (fun t _ => e t), Fin.sum_univ_eq_sum_range (sideF m) (2 * m + 1)]
  have h2 : ∀ j ∈ Finset.range (2 * m + 1), sideF m j =
      (if j = m then (1 : ℝ) else 0) + (if j = 2 * m then 1 else 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    unfold sideF
    rw [succ_mod_of_lt hj]
    split_ifs <;> (try norm_num) <;> omega
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_range, show m < 2 * m + 1 by omega, show 2 * m < 2 * m + 1 by omega,
    ite_true]
  norm_num

theorem sum_sum_arcCut (s : Fin (2 * m + 1)) :
    ∑ u, ∑ v, arcCut m s u v = 2 * (2 * m + 1) * (m + 1) - 2 * ((m : ℝ) + 1) ^ 2 := by
  have hN := sum_arcInd_u m s
  have e : ∀ u, ∑ v, arcCut m s u v =
      (2 * m + 1) * arcInd m s u + (m + 1) - 2 * arcInd m s u * (m + 1) := fun u => by
    simp only [arcCut, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hN]
    push_cast; ring
  rw [Finset.sum_congr rfl (fun u _ => e u)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hN]
  push_cast; ring

theorem arc_X : ∑ u, ∑ v, arcMetric m u v = (2 * m + 1) * m * (m + 1) := by
  unfold arcMetric
  simp_rw [← Finset.sum_div]
  have : ∀ u, ∑ v, ∑ s, arcCut m s u v = ∑ s, ∑ v, arcCut m s u v := fun u => Finset.sum_comm
  rw [Finset.sum_congr rfl (fun u _ => this u), Finset.sum_comm]
  simp_rw [sum_sum_arcCut]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

theorem arc_S (hm : 1 ≤ m) : offSum (arcMetric m) 1 = 2 * m + 1 := by
  unfold offSum arcMetric
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [sum_arcCut_side m hm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- `C(d) ≤ 2m(m+1)/(2m+1)` for the arc metric (concavity of `λ(A)(1 − λ(A))` and
Cauchy–Schwarz over the arcs). -/
theorem arc_quad (w : Fin (2 * m + 1) → ℝ) (hw : w ∈ probVec (Fin (2 * m + 1))) :
    2 * ∑ u, ∑ v, w u * w v * arcMetric m u v ≤ 2 * m * (m + 1) / (2 * m + 1) := by
  have h1 : ∀ s, ∑ u, ∑ v, w u * w v * arcCut m s u v =
      2 * (∑ u, w u * arcInd m s u) - 2 * (∑ u, w u * arcInd m s u) ^ 2 := by
    intro s
    have e : 2 * (∑ u, w u * arcInd m s u) - 2 * (∑ u, w u * arcInd m s u) ^ 2 =
        (∑ u, w u * arcInd m s u) * (∑ v, w v) + (∑ u, w u) * (∑ v, w v * arcInd m s v) -
          2 * ((∑ u, w u * arcInd m s u) * (∑ v, w v * arcInd m s v)) := by
      rw [hw.2]; ring
    rw [e, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold arcCut; ring
  have h2 : 2 * ∑ u, ∑ v, w u * w v * arcMetric m u v =
      ∑ s, ∑ u, ∑ v, w u * w v * arcCut m s u v := by
    have e : ∀ u v, w u * w v * arcMetric m u v = (∑ s, w u * w v * arcCut m s u v) / 2 :=
      fun u v => by unfold arcMetric; rw [mul_div_assoc', Finset.mul_sum]
    simp_rw [e, ← Finset.sum_div]
    rw [show ∀ X : ℝ, 2 * (X / 2) = X from fun X => by ring]
    have : ∀ u, ∑ v, ∑ s, w u * w v * arcCut m s u v = ∑ s, ∑ v, w u * w v * arcCut m s u v :=
      fun u => Finset.sum_comm
    rw [Finset.sum_congr rfl (fun u _ => this u), Finset.sum_comm]
  have h3 : ∑ s, ∑ u, w u * arcInd m s u = m + 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_arcInd_s]
    rw [← Finset.sum_mul, hw.2, one_mul]
  have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun s => ∑ u, w u * arcInd m s u)
  rw [h3, Finset.card_univ, Fintype.card_fin] at h4
  rw [h2]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3, le_div_iff₀ (by positivity)]
  push_cast at h4
  nlinarith [h4]

theorem arc_Cq (hm : 1 ≤ m) : Cq (arcMetric m) = 2 * m * (m + 1) / (2 * m + 1) := by
  apply le_antisymm
  · exact Cq_le_of_forall fun w hw => arc_quad m w hw
  · have h := uniform_le_Cq (n := 2 * m + 1) (by omega) (arcMetric m)
    rw [arc_X] at h
    have hn : ((2 * m + 1 : ℕ) : ℝ) = 2 * m + 1 := by push_cast; ring
    rw [hn] at h
    have hn0 : (0 : ℝ) < 2 * m + 1 := by positivity
    calc 2 * (m : ℝ) * (m + 1) / (2 * m + 1) =
          2 * ((2 * m + 1) * m * (m + 1)) / (2 * (m : ℝ) + 1) ^ 2 := by
          field_simp
      _ ≤ Cq (arcMetric m) := h

theorem arc_edgeSum (hm : 1 ≤ m) : edgeSum (cycleCompl (2 * m + 1)) (arcMetric m) =
    ((2 * m + 1) * m * (m + 1) - 2 * (2 * m + 1)) / 2 := by
  rw [edgeSum_eq_half _ (arcMetric_pseudo m), sum_adj_eq (by omega) (arcMetric_pseudo m),
    ← sum_sum_eq_offSum, arc_X, arc_S m hm]

end Arc

/-- **Proposition 8.11 (b)**: `κ_m(C̄_{2m+1}) = (2m+1)²(m−1)(m+2)/(4m(m+1))`. -/
theorem prop_8_10_b : Proposition_8_10_b := by
  intro m hm
  have hm1 : 1 ≤ m := by omega
  have hm0 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmne : (m : ℝ) ≠ 0 := by positivity
  have hm1ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hnne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨?_, by unfold Lm; field_simp; ring⟩
  unfold kappaM kappaOver
  apply IsGreatest.csSup_eq
  refine ⟨⟨arcMetric m, arcMetric_pseudo m, ?_, ?_⟩, ?_⟩
  · intro h
    have hS := arc_S m hm1
    rw [h] at hS
    have h0 : offSum (0 : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ) 1 = 0 := by simp [offSum]
    rw [h0] at hS
    have : (0 : ℝ) < 2 * m + 1 := by positivity
    linarith
  · rw [arc_edgeSum m hm1, arc_Cq m hm1]
    field_simp
    ring
  · rintro r ⟨d, hd, hne, rfl⟩
    have hC : 0 < Cq d := by
      obtain ⟨u, hu⟩ := Function.ne_iff.1 hne
      obtain ⟨v, hv⟩ := Function.ne_iff.1 hu
      have h0 := hd.nonneg u v
      have h1 := dist_le_Cq hd u v
      simp only [Pi.zero_apply] at hv
      exact lt_of_lt_of_le (lt_of_le_of_ne h0 (Ne.symm hv)) h1
    rw [div_le_iff₀ hC]
    exact cbar_odd_bound m hm d hd

end CapsetPaper.PartII


end
