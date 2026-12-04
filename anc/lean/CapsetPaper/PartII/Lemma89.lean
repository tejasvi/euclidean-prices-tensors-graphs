module

public import CapsetPaper.PartII.Identity

/-!
# Lemma 8.9

For `m ≥ 2` the partition `A = {0,…,m−1}`, `B = {m,…,2m−1}`, `{2m}` of `ℤ/(2m+1)` has weights
`(m²−1, m−1, m−1)` on `C̄_{2m+1}`, hence `L(C̄_{2m+1}) ≥ (m−1) ω(m+1,1,1) = L_m`.
-/

@[expose] public section

namespace CapsetPaper.PartII

open Finset

/-- `w_ij(π)` as a count of pairs `u < v`. -/
theorem crossWeight_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (π : Fin n → Fin 3) (i j : Fin 3) :
    crossWeight G π i j = ∑ u : Fin n, ∑ v : Fin n,
      if u < v ∧ G.Adj u v ∧ s(π u, π v) = s(i, j) then 1 else 0 := by
  unfold crossWeight
  rw [Finset.card_filter, sum_edgeFinset_eq]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [Sym2.map_mk]
  by_cases h1 : u < v <;> by_cases h2 : G.Adj u v <;> by_cases h3 : s(π u, π v) = s(i, j) <;>
    simp [h1, h2, h3]

theorem succ_mod_of_lt {u n : ℕ} (h : u < n) : (u + 1) % n = if u + 1 = n then 0 else u + 1 := by
  split_ifs with h'
  · rw [h', Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem cycleCompl_adj_iff {n : ℕ} (u v : Fin n) :
    (cycleCompl n).Adj u v ↔ (u : ℕ) ≠ v ∧ ((u : ℕ) + 1) % n ≠ v ∧ ((v : ℕ) + 1) % n ≠ u := by
  simp only [cycleCompl, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, h2.1, h2.2⟩
    · exact ⟨h1, h2.2, h2.1⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, Or.inl ⟨h2, h3⟩⟩

/-- Sum over `Fin n × Fin n` of an indicator depending on values as the card of a set of pairs. -/
theorem sum_fin_fin_ite {n : ℕ} (P : ℕ → ℕ → Prop) [DecidableRel P] :
    (∑ u : Fin n, ∑ v : Fin n, if P u v then 1 else 0) =
      ((range n ×ˢ range n).filter fun p => P p.1 p.2).card := by
  rw [Finset.card_filter, Finset.sum_product]
  rw [Fin.sum_univ_eq_sum_range (fun u => ∑ v : Fin n, if P u v then 1 else 0)]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun v => if P u v then 1 else 0) n

theorem lemma89_w01 (m : ℕ) (hm : 2 ≤ m) :
    crossWeight (cycleCompl (2 * m + 1)) (lemma89Partition m) 0 1 = m ^ 2 - 1 := by
  rw [crossWeight_eq_sum]
  have key : ∀ u v : Fin (2 * m + 1), (u < v ∧ (cycleCompl (2 * m + 1)).Adj u v ∧
      s(lemma89Partition m u, lemma89Partition m v) = s(0, 1)) ↔
      ((u : ℕ) < m ∧ m ≤ (v : ℕ) ∧ (v : ℕ) < 2 * m ∧ ¬ ((u : ℕ) + 1 = m ∧ (v : ℕ) = m)) := by
    intro u v
    have hu := u.isLt
    have hv := v.isLt
    rw [cycleCompl_adj_iff, succ_mod_of_lt hu, succ_mod_of_lt hv, Fin.lt_def]
    simp only [lemma89Partition, Sym2.eq_iff, Fin.ext_iff]
    split_ifs <;> simp <;> omega
  simp_rw [key]
  rw [sum_fin_fin_ite (fun u v => u < m ∧ m ≤ v ∧ v < 2 * m ∧ ¬ (u + 1 = m ∧ v = m))]
  have hset : ((range (2 * m + 1) ×ˢ range (2 * m + 1)).filter fun p : ℕ × ℕ =>
      p.1 < m ∧ m ≤ p.2 ∧ p.2 < 2 * m ∧ ¬ (p.1 + 1 = m ∧ p.2 = m)) =
      (range m ×ˢ Ico m (2 * m)).erase (m - 1, m) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_erase,
      Finset.mem_Ico, ne_eq, Prod.mk.injEq]
    omega
  rw [hset, Finset.card_erase_of_mem (by simp; omega), Finset.card_product, Finset.card_range,
    Nat.card_Ico]
  rw [show 2 * m - m = m by omega, sq]

theorem lemma89_w02 (m : ℕ) (_hm : 2 ≤ m) :
    crossWeight (cycleCompl (2 * m + 1)) (lemma89Partition m) 0 2 = m - 1 := by
  rw [crossWeight_eq_sum]
  have key : ∀ u v : Fin (2 * m + 1), (u < v ∧ (cycleCompl (2 * m + 1)).Adj u v ∧
      s(lemma89Partition m u, lemma89Partition m v) = s(0, 2)) ↔
      (1 ≤ (u : ℕ) ∧ (u : ℕ) < m ∧ (v : ℕ) = 2 * m) := by
    intro u v
    have hu := u.isLt
    have hv := v.isLt
    rw [cycleCompl_adj_iff, succ_mod_of_lt hu, succ_mod_of_lt hv, Fin.lt_def]
    simp only [lemma89Partition, Sym2.eq_iff, Fin.ext_iff]
    split_ifs <;> simp <;> omega
  simp_rw [key]
  rw [sum_fin_fin_ite (fun u v => 1 ≤ u ∧ u < m ∧ v = 2 * m)]
  have hset : ((range (2 * m + 1) ×ˢ range (2 * m + 1)).filter fun p : ℕ × ℕ =>
      1 ≤ p.1 ∧ p.1 < m ∧ p.2 = 2 * m) = Ico 1 m ×ˢ {2 * m} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico,
      Finset.mem_singleton]
    omega
  rw [hset, Finset.card_product, Nat.card_Ico, Finset.card_singleton, mul_one]

theorem lemma89_w12 (m : ℕ) (hm : 2 ≤ m) :
    crossWeight (cycleCompl (2 * m + 1)) (lemma89Partition m) 1 2 = m - 1 := by
  rw [crossWeight_eq_sum]
  have key : ∀ u v : Fin (2 * m + 1), (u < v ∧ (cycleCompl (2 * m + 1)).Adj u v ∧
      s(lemma89Partition m u, lemma89Partition m v) = s(1, 2)) ↔
      (m ≤ (u : ℕ) ∧ (u : ℕ) + 1 < 2 * m ∧ (v : ℕ) = 2 * m) := by
    intro u v
    have hu := u.isLt
    have hv := v.isLt
    rw [cycleCompl_adj_iff, succ_mod_of_lt hu, succ_mod_of_lt hv, Fin.lt_def]
    simp only [lemma89Partition, Sym2.eq_iff, Fin.ext_iff]
    split_ifs <;> simp <;> omega
  simp_rw [key]
  rw [sum_fin_fin_ite (fun u v => m ≤ u ∧ u + 1 < 2 * m ∧ v = 2 * m)]
  have hset : ((range (2 * m + 1) ×ˢ range (2 * m + 1)).filter fun p : ℕ × ℕ =>
      m ≤ p.1 ∧ p.1 + 1 < 2 * m ∧ p.2 = 2 * m) = Ico m (2 * m - 1) ×ˢ {2 * m} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico,
      Finset.mem_singleton]
    omega
  rw [hset, Finset.card_product, Nat.card_Ico, Finset.card_singleton, mul_one]
  omega

/-- **Lemma 8.9**. -/
theorem lemma_8_9 : Lemma_8_9 := by
  intro m hm
  have hw01 := lemma89_w01 m hm
  have hw02 := lemma89_w02 m hm
  have hw12 := lemma89_w12 m hm
  refine ⟨⟨hw01, hw02, hw12⟩, ?_, ?_⟩
  · have h := le_L (cycleCompl (2 * m + 1)) (lemma89Partition m)
    rw [hw01, hw02, hw12] at h
    have hm1 : (1 : ℝ) ≤ m - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have e1 : (((m ^ 2 - 1 : ℕ) : ℝ)) = (m - 1) * (m + 1) := by
      rw [Nat.cast_sub (by nlinarith)]
      push_cast
      ring
    have e2 : (((m - 1 : ℕ) : ℝ)) = (m - 1) * 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e1, e2, ω_smul _ _ _ _ (by linarith)] at h
    exact h
  · have hm1 : (1 : ℝ) ≤ m := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    rw [ω_succ_one_one _ hm1, Lm]
    have : (m : ℝ) + 1 ≠ 0 := by linarith
    field_simp

end CapsetPaper.PartII

end
