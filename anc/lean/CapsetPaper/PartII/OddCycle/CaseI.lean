module

public import CapsetPaper.PartII.OddCycle.SmallCases
public import CapsetPaper.PartII.OddCycle.Certs.Tri

/-!
# Case I of Theorem 8.31: the longest edge lies on the odd cycle

Label the odd cycle `C` with `C.f 0 = A₀`, `C.f 1 = A₁` (positions `1, …, n` along `1, 2, …, n − 1, 0`).
Then `η_1 = 1 > 0` and `η_n = −1 < 0`, and the first sign change `y ∈ [1, n − 1]` selects the window:
* `n ≥ 9`: R39's fourteen windows (left `y ≤ 3`, interior `4 ≤ y ≤ n − 4`, right `y ≥ n − 3`);
* `n = 5, 7`: the whole window (`SmallCases`), with the certificates for the pure cycle when `N = n`;
* `n = 3`: the triangle window (Lemma 3.6, `Certs.Tri`).
-/

@[expose] public section

namespace CapsetPaper.PartII.OddCycle

open Finset CapsetPaper CapsetPaper.PartII

variable {V : Type} {G : SimpleGraph V}

section

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {d : V → V → ℝ} {A₀ A₁ : V}

/-- Case I, `n ≥ 9`: R39's fourteen windows. -/
theorem caseI_big (F : Frame G d A₀ A₁) (C : OddCyc G) (h0 : C.f 0 = A₀) (h1 : C.f 1 = A₁)
    (hn : 9 ≤ C.n) (y : ℕ) (hy1 : 1 ≤ y) (hyn : y ≤ C.n - 1)
    (hpos : ∀ x : ℤ, 1 ≤ x → x ≤ y → 0 < etaOf (dlt C d A₀ A₁) x)
    (hneg : etaOf (dlt C d A₀ A₁) ((y : ℤ) + 1) ≤ 0) :
    edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  have hN := C.n_le_card
  have hav : ∀ p : ℤ, 2 ≤ p → p ≤ (C.n : ℤ) - 1 → C.f p ≠ A₀ ∧ C.f p ≠ A₁ := fun p h2 h3 => by
    rw [← h0, ← h1]
    exact ⟨C.ne' (by omega) (by omega) (by omega), C.ne' (by omega) (by omega) (by omega)⟩
  have k7 : 7 + 2 ≤ G.edgeFinset.card := by omega
  rcases (show y ≤ 3 ∨ (4 ≤ y ∧ y + 4 ≤ C.n) ∨ C.n ≤ y + 3 by omega) with hy | ⟨hy4, hy⟩ | hy
  · -- left windows `2, …, 6, n − 1`
    interval_cases y
    · by_cases hs : 0 < etaOf (dlt C d A₀ A₁) (((1 : ℕ) : ℤ) + 2)
      · exact left_win F C h0 h1 hn Certs.R39.region_L1b rfl rfl rfl k7 rfl _ _ (by norm_num)
          (etaFacts_pos C 1 hpos hneg hs) (by decide)
      · exact left_win F C h0 h1 hn Certs.R39.region_L1a rfl rfl rfl k7 rfl _ _ (by norm_num)
          (etaFacts_neg C 1 hpos hneg hs) (by decide)
    · by_cases hs : 0 < etaOf (dlt C d A₀ A₁) (((2 : ℕ) : ℤ) + 2)
      · exact left_win F C h0 h1 hn Certs.R39.region_L2b rfl rfl rfl k7 rfl _ _ (by norm_num)
          (etaFacts_pos C 2 hpos hneg hs) (by decide)
      · exact left_win F C h0 h1 hn Certs.R39.region_L2a rfl rfl rfl k7 rfl _ _ (by norm_num)
          (etaFacts_neg C 2 hpos hneg hs) (by decide)
    · by_cases hs : 0 < etaOf (dlt C d A₀ A₁) (((3 : ℕ) : ℤ) + 2)
      · exact left_win F C h0 h1 hn Certs.R39.region_L3b rfl rfl rfl k7 rfl _ _ (by norm_num)
          (etaFacts_pos C 3 hpos hneg hs) (by decide)
      · exact left_win F C h0 h1 hn Certs.R39.region_L3a rfl rfl rfl k7 rfl _ _ (by norm_num)
          (etaFacts_neg C 3 hpos hneg hs) (by decide)
  · -- interior windows `y − 2, …, y + 3`
    have hav' : ∀ i : ℕ, i < 6 → C.f ((y : ℤ) - 2 + i) ≠ A₀ ∧ C.f ((y : ℤ) - 2 + i) ≠ A₁ :=
      fun i hi => hav _ (by omega) (by omega)
    rcases Nat.even_or_odd y with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hb : (y : ℤ) % 2 = 0 := by omega
      by_cases hs : 0 < etaOf (dlt C d A₀ A₁) ((y : ℤ) + 2)
      · exact interior_win F C Certs.R39.region_C2 rfl rfl rfl k7 rfl (by omega) _ _ _
          (by omega) hb hav' (etaFacts_pos C y hpos hneg hs) (by decide)
      · exact interior_win F C Certs.R39.region_A2 rfl rfl rfl k7 rfl (by omega) _ _ _
          (by omega) hb hav' (etaFacts_neg C y hpos hneg hs) (by decide)
    · have hb : (y : ℤ) % 2 = 1 := by omega
      by_cases hs : 0 < etaOf (dlt C d A₀ A₁) ((y : ℤ) + 2)
      · exact interior_win F C Certs.R39.region_C rfl rfl rfl k7 rfl (by omega) _ _ _
          (by omega) hb hav' (etaFacts_pos C y hpos hneg hs) (by decide)
      · exact interior_win F C Certs.R39.region_A rfl rfl rfl k7 rfl (by omega) _ _ _
          (by omega) hb hav' (etaFacts_neg C y hpos hneg hs) (by decide)
  · -- right windows `2, n − 5, …, n − 1`, `y = n − k`
    obtain ⟨k, hk1, hk3, hyk⟩ : ∃ k : ℤ, 1 ≤ k ∧ k ≤ 3 ∧ (y : ℤ) = C.n - k :=
      ⟨C.n - y, by omega, by omega, by omega⟩
    have H0 := etaFacts_zero C y hpos hneg
    rw [hyk] at H0
    interval_cases k
    · exact right_win F C h0 h1 hn Certs.R39.region_R0 rfl rfl rfl k7 rfl 1 0 le_rfl (by norm_num)
        H0 (by decide)
    · exact right_win F C h0 h1 hn Certs.R39.region_R1 rfl rfl rfl k7 rfl 2 0 (by norm_num)
        (by norm_num) H0 (by decide)
    · by_cases hs : 0 < etaOf (dlt C d A₀ A₁) ((y : ℤ) + 2)
      · have H := etaFacts_pos C y hpos hneg hs
        rw [hyk] at H
        exact right_win F C h0 h1 hn Certs.R39.region_R2b rfl rfl rfl k7 rfl 3 1 (by norm_num)
          le_rfl H (by decide)
      · have H := etaFacts_neg C y hpos hneg hs
        rw [hyk] at H
        exact right_win F C h0 h1 hn Certs.R39.region_R2a rfl rfl rfl k7 rfl 3 (-1) (by norm_num)
          le_rfl H (by decide)

/-- **Case I.** The longest edge `A₀A₁` lies on the odd cycle `C` (`C.f 0 = A₀`, `C.f 1 = A₁`). -/
theorem caseI (F : Frame G d A₀ A₁) (C : OddCyc G) (h0 : C.f 0 = A₀) (h1 : C.f 1 = A₁) :
    edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  have hN := C.n_le_card
  have h3 := C.three_le
  have hodd := C.odd
  -- `η_1 = 1 > 0`, `η_n = −1 ≤ 0`
  have he1 : 0 < etaOf (dlt C d A₀ A₁) 1 := by
    unfold etaOf dlt
    rw [ite_eq_left (by decide), h1, F.pm.self_eq_zero, F.pm.symm, F.one]
    norm_num
  have hen : etaOf (dlt C d A₀ A₁) (((C.n - 1 : ℕ) : ℤ) + 1) ≤ 0 := by
    have e : ((C.n - 1 : ℕ) : ℤ) + 1 = 0 + C.n := by omega
    unfold etaOf dlt
    rw [e, ite_eq_left (by omega), C.per, h0, F.pm.self_eq_zero, F.one]
    norm_num
  obtain ⟨y, hy1, hyn, hpos, hneg⟩ := exists_first_nonpos _ he1 _ hen
  rcases (show C.n = 3 ∨ C.n = 5 ∨ C.n = 7 ∨ 9 ≤ C.n by omega) with h | h | h | h
  · -- the triangle (Lemma 3.6)
    refine win_bound F C Certs.Tri.region_T (fun _ => 2) ?_ ?_ ?_ ?_ ?_
      (Or.inr ⟨rfl, by show 1 + 2 ≤ _; omega⟩)
    · intro i j hi hj hij
      have : Certs.Tri.spec_T.nw = 1 := rfl
      omega
    · intro i _
      rw [← h0, ← h1]
      exact ⟨C.ne' (by omega) (by omega) (by omega), C.ne' (by omega) (by omega) (by omega)⟩
    · intro e he
      exact absurd he (List.not_mem_nil)
    · intro c hc _
      simp only [Certs.Tri.spec_T, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · show G.Adj (C.f 2) (if (0 : ℕ) = 0 then A₀ else A₁)
        rw [ite_eq_left rfl, ← h0]
        have := C.adj 2
        rwa [show (2 : ℤ) + 1 = 0 + C.n by omega, C.per] at this
      · show G.Adj (C.f 2) (if (1 : ℕ) = 0 then A₀ else A₁)
        rw [ite_eq_right one_ne_zero, ← h1]
        exact C.adj' 1
    · intro i hi
      have : getZ Certs.Tri.region_T.sv i = 0 := by
        have : Certs.Tri.spec_T.nw = 1 := rfl
        rw [this] at hi
        interval_cases i; rfl
      rw [this]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · rcases (show G.edgeFinset.card = 5 ∨ 6 ≤ G.edgeFinset.card by omega) with hN5 | hN6
    · exact caseI_small_R39m2 F C h0 h1 h hN5.symm y hy1 (by omega) hpos hneg
    · exact caseI_small_SmallIm2 F C h0 h1 h hN6 y hy1 (by omega) hpos hneg
  · rcases (show G.edgeFinset.card = 7 ∨ 8 ≤ G.edgeFinset.card by omega) with hN7 | hN8
    · exact caseI_small_R39m3 F C h0 h1 h hN7.symm y hy1 (by omega) hpos hneg
    · exact caseI_small_SmallIm3 F C h0 h1 h hN8 y hy1 (by omega) hpos hneg
  · exact caseI_big F C h0 h1 h y hy1 hyn hpos hneg

end

end CapsetPaper.PartII.OddCycle
