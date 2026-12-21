module

public import CapsetPaper.PartII.OddCycle.SmallCases

/-!
# Cases IIa and IIi of Theorem 8.31: the longest edge is not on an odd cycle

* **Case IIa** (`caseIIa`): `A₁ = a` lies on the odd cycle and `A₀` does not.  With positions
  `x ↦ C.f (x − 1)` the signs `η_1 = 1`, `η_{n+1} = −1`; after the reflection fixing `a`
  (Lemma 3.1) the first sign change is `y ≤ (n + 1)/2`, so the left windows of `IIaK8` or R39's
  interior windows apply (`n ≥ 9`); cycles of length `3, 5, 7` use the whole window.
* **Case IIi** (`caseIIi`): neither end of the longest edge lies on the odd cycle.  Lemma 3.3 gives
  three consecutive vertices of one colour (window `D5`, after exchanging `A₀, A₁` if needed) or the
  pattern (mono, bi, bi) (windows `A`, `A2`), certified on `[0, 1/6]` (`InnerK6`); cycles of
  length `3, 5` use the closed windows of `SmallIIim1` and `SmallIIim2disc`.
-/

@[expose] public section

namespace CapsetPaper.PartII.OddCycle

open Finset CapsetPaper CapsetPaper.PartII

variable {V : Type} {G : SimpleGraph V}

theorem dlt_swap (C : OddCyc G) (d : V → V → ℝ) (A₀ A₁ : V) (y : ℤ) :
    dlt C d A₁ A₀ y = -dlt C d A₀ A₁ y := by
  unfold dlt; ring

theorem dlt_per (C : OddCyc G) (d : V → V → ℝ) (A₀ A₁ : V) (y : ℤ) :
    dlt C d A₀ A₁ (y + C.n) = dlt C d A₀ A₁ y := by
  unfold dlt; rw [C.per]

theorem dlt_rot (C : OddCyc G) (d : V → V → ℝ) (A₀ A₁ : V) (k y : ℤ) :
    dlt (C.rot k) d A₀ A₁ y = dlt C d A₀ A₁ (y + k) := rfl

theorem dlt_refl (C : OddCyc G) (d : V → V → ℝ) (A₀ A₁ : V) (k y : ℤ) :
    dlt (C.refl k) d A₀ A₁ y = dlt C d A₀ A₁ (k - y) := rfl

/-- The closed `5`-windows: every 2-colouring of `C₅` is, after a rotation and possibly exchanging
the colours, one of `+++++`, `++++−`, `+++−−`, `++−+−`. -/
theorem pat5 : ∀ b0 b1 b2 b3 b4 : Bool, ∃ j < 5, ∃ fl : Bool, ∃ t < 4, ∀ i < 5,
    [b0, b1, b2, b3, b4].getD ((j + i) % 5) false =
      (fl != decide (getZ ([[1, 1, 1, 1, 1], [1, 1, 1, 1, -1], [1, 1, 1, -1, -1],
        [1, 1, -1, 1, -1]].getD t []) i = 1)) := by
  decide

/-- The closed `3`-windows: `+++` or `++−` after a rotation and possibly exchanging the colours. -/
theorem pat3 : ∀ b0 b1 b2 : Bool, ∃ j < 3, ∃ fl : Bool, ∃ t < 2, ∀ i < 3,
    [b0, b1, b2].getD ((j + i) % 3) false =
      (fl != decide (getZ ([[1, 1, 1], [1, 1, -1]].getD t []) i = 1)) := by
  decide

section

variable {d : V → V → ℝ} {A₀ A₁ : V}

theorem eta_one_IIa (F : Frame G d A₀ A₁) (D : OddCyc G) (h1 : D.f 1 = A₁) :
    0 < etaOf (dlt D d A₀ A₁) 1 := by
  unfold etaOf dlt
  rw [ite_eq_left (by decide), h1, F.pm.self_eq_zero, F.pm.symm, F.one]
  norm_num

/-- The colour of a cycle vertex: `δ ≥ 0`. -/
abbrev colr (C : OddCyc G) (d : V → V → ℝ) (A₀ A₁ : V) (y : ℤ) : Prop := 0 ≤ dlt C d A₀ A₁ y

theorem hsg_of_col (C : OddCyc G) (sv : List ℤ) (pos : ℕ → ℤ) (nw : ℕ)
    (h : ∀ i < nw, decide (colr C d A₀ A₁ (pos i)) = decide (getZ sv i = 1)) :
    ∀ i < nw, (getZ sv i = 1 → 0 ≤ dlt C d A₀ A₁ (pos i)) ∧
      (getZ sv i = -1 → dlt C d A₀ A₁ (pos i) ≤ 0) := by
  intro i hi
  have e := decide_eq_decide.mp (h i hi)
  refine ⟨fun h1 => e.mpr h1, fun h1 => ?_⟩
  have : ¬ colr C d A₀ A₁ (pos i) := fun hc => by have := e.mp hc; omega
  exact le_of_lt (not_le.mp this)

theorem hsg_of_col_swap (C : OddCyc G) (sv : List ℤ) (pos : ℕ → ℤ) (nw : ℕ)
    (h : ∀ i < nw, decide (colr C d A₀ A₁ (pos i)) = !decide (getZ sv i = 1)) :
    ∀ i < nw, (getZ sv i = 1 → 0 ≤ dlt C d A₁ A₀ (pos i)) ∧
      (getZ sv i = -1 → dlt C d A₁ A₀ (pos i) ≤ 0) := by
  intro i hi
  have h' := h i hi
  rw [← decide_not] at h'
  have e := decide_eq_decide.mp h'
  rw [dlt_swap]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have : ¬ colr C d A₀ A₁ (pos i) := fun hc => e.mp hc h1
    linarith [not_le.mp this]
  · have : colr C d A₀ A₁ (pos i) := e.mpr (by omega)
    linarith [show (0 : ℝ) ≤ dlt C d A₀ A₁ (pos i) from this]

theorem colr_emod (C : OddCyc G) (y : ℤ) : colr C d A₀ A₁ y ↔ colr C d A₀ A₁ (y % C.n) := by
  unfold colr dlt; rw [← C.f_emod]

end

section

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {d : V → V → ℝ} {A₀ A₁ : V}

/-! ## Case IIa -/

/-- Case IIa, `n ≥ 9`, first sign change `y ≤ (n + 1) / 2`. -/
theorem IIa_big (F : Frame G d A₀ A₁) (C : OddCyc G) (h1 : C.f 1 = A₁) (hA : ¬ C.Mem A₀)
    (hn : 9 ≤ C.n) (y : ℕ) (hy1 : 1 ≤ y) (hy : y ≤ (C.n + 1) / 2)
    (hpos : ∀ x : ℤ, 1 ≤ x → x ≤ y → 0 < etaOf (dlt C d A₀ A₁) x)
    (hneg : etaOf (dlt C d A₀ A₁) ((y : ℤ) + 1) ≤ 0) :
    edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  have hN := C.succ_le_card F.adj hA
  have k8 : 8 + 2 ≤ G.edgeFinset.card := by omega
  have k7 : 7 + 2 ≤ G.edgeFinset.card := by omega
  have hav : ∀ p : ℤ, 2 ≤ p → p ≤ (C.n : ℤ) → C.f p ≠ A₀ ∧ C.f p ≠ A₁ := fun p h2 h3 =>
    ⟨fun h => hA ⟨_, h⟩, by rw [← h1]; exact C.ne' (by omega) (by omega) (by omega)⟩
  rcases (show y ≤ 3 ∨ 4 ≤ y by omega) with hy3 | hy4
  · interval_cases y
    · by_cases hs : 0 < etaOf (dlt C d A₀ A₁) (((1 : ℕ) : ℤ) + 2)
      · exact IIa_left_win F C h1 hA hn Certs.IIaK8.region_L1b rfl rfl rfl k8 rfl _ _
          (by norm_num) (etaFacts_pos C 1 hpos hneg hs) (by decide)
      · exact IIa_left_win F C h1 hA hn Certs.IIaK8.region_L1a rfl rfl rfl k8 rfl _ _
          (by norm_num) (etaFacts_neg C 1 hpos hneg hs) (by decide)
    · by_cases hs : 0 < etaOf (dlt C d A₀ A₁) (((2 : ℕ) : ℤ) + 2)
      · exact IIa_left_win F C h1 hA hn Certs.IIaK8.region_L2b rfl rfl rfl k8 rfl _ _
          (by norm_num) (etaFacts_pos C 2 hpos hneg hs) (by decide)
      · exact IIa_left_win F C h1 hA hn Certs.IIaK8.region_L2a rfl rfl rfl k8 rfl _ _
          (by norm_num) (etaFacts_neg C 2 hpos hneg hs) (by decide)
    · by_cases hs : 0 < etaOf (dlt C d A₀ A₁) (((3 : ℕ) : ℤ) + 2)
      · exact IIa_left_win F C h1 hA hn Certs.IIaK8.region_L3b rfl rfl rfl k8 rfl _ _
          (by norm_num) (etaFacts_pos C 3 hpos hneg hs) (by decide)
      · exact IIa_left_win F C h1 hA hn Certs.IIaK8.region_L3a rfl rfl rfl k8 rfl _ _
          (by norm_num) (etaFacts_neg C 3 hpos hneg hs) (by decide)
  · have hav' : ∀ i : ℕ, i < 6 → C.f ((y : ℤ) - 2 + i) ≠ A₀ ∧ C.f ((y : ℤ) - 2 + i) ≠ A₁ :=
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

/-- **Case IIa.** `A₁ = C.f 0` lies on the odd cycle, `A₀` does not. -/
theorem caseIIa (F : Frame G d A₀ A₁) (C : OddCyc G) (h0 : C.f 0 = A₁) (hA : ¬ C.Mem A₀) :
    edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  have hN := C.succ_le_card F.adj hA
  have h3 := C.three_le
  have hodd := C.odd
  -- positions `x ↦ C.f (x − 1)`
  let D := C.rot (-1)
  have hD1 : D.f 1 = A₁ := by show C.f (1 + -1) = A₁; rw [show (1 : ℤ) + -1 = 0 by norm_num, h0]
  have hDA : ¬ D.Mem A₀ := fun ⟨i, hi⟩ => hA ⟨i + -1, hi⟩
  have hDn : D.n = C.n := rfl
  have he1 := eta_one_IIa F D hD1
  have hen : etaOf (dlt D d A₀ A₁) (((C.n : ℕ) : ℤ) + 1) ≤ 0 := by
    unfold etaOf dlt
    rw [ite_eq_right (by omega), show ((C.n : ℕ) : ℤ) + 1 = 1 + D.n by rw [hDn]; ring, D.per, hD1,
      F.pm.self_eq_zero, F.pm.symm, F.one]
    norm_num
  obtain ⟨y, hy1, hyn, hpos, hneg⟩ := exists_first_nonpos _ he1 _ hen
  rcases (show C.n = 3 ∨ C.n = 5 ∨ C.n = 7 ∨ 9 ≤ C.n by omega) with h | h | h | h
  · exact IIa_small_SmallIIam1 F D hD1 hDA h (by omega) y hy1 (by omega) hpos hneg
  · exact IIa_small_SmallIIam2 F D hD1 hDA h (by omega) y hy1 (by omega) hpos hneg
  · exact IIa_small_SmallIIam3 F D hD1 hDA h (by omega) y hy1 (by omega) hpos hneg
  · rcases (show y ≤ (C.n + 1) / 2 ∨ (C.n + 1) / 2 + 1 ≤ y by omega) with hy | hy
    · exact IIa_big F D hD1 hDA h y hy1 hy hpos hneg
    · -- reflection fixing `a`: `D' x = C.f (1 − x)`
      let D' := C.refl 1
      have hD'1 : D'.f 1 = A₁ := by show C.f (1 - 1) = A₁; rw [sub_self, h0]
      have hD'A : ¬ D'.Mem A₀ := fun ⟨i, hi⟩ => hA ⟨1 - i, hi⟩
      set m : ℕ := C.n / 2 with hm
      have hm2 : 0 < etaOf (dlt D d A₀ A₁) ((m : ℤ) + 2) := hpos _ (by omega) (by omega)
      have hrel : etaOf (dlt D' d A₀ A₁) ((m : ℤ) + 1) = -etaOf (dlt D d A₀ A₁) ((m : ℤ) + 2) := by
        have hv : D'.f ((m : ℤ) + 1) = D.f ((m : ℤ) + 2) := by
          show C.f (1 - ((m : ℤ) + 1)) = C.f ((m : ℤ) + 2 + -1)
          rw [show (1 : ℤ) - ((m : ℤ) + 1) = (m : ℤ) + 2 + -1 - C.n by omega, C.per_sub]
        unfold etaOf dlt
        rw [hv]
        by_cases hp : ((m : ℤ) + 1) % 2 = 1
        · rw [ite_eq_left hp, ite_eq_right (by omega)]; ring
        · rw [ite_eq_right hp, ite_eq_left (by omega)]
      have hen' : etaOf (dlt D' d A₀ A₁) ((m : ℤ) + 1) ≤ 0 := by rw [hrel]; linarith
      obtain ⟨y', hy1', hym', hpos', hneg'⟩ := exists_first_nonpos _ (eta_one_IIa F D' hD'1) _ hen'
      have hD'n : D'.n = C.n := rfl
      exact IIa_big F D' hD'1 hD'A (by omega) y' hy1' (by omega) hpos' hneg'

/-! ## Case IIi -/

/-- Case IIi, `n ≥ 7`: Lemma 3.3 and the windows `D5`, `A`, `A2`. -/
theorem IIi_big (F : Frame G d A₀ A₁) (C : OddCyc G) (hA0 : ¬ C.Mem A₀) (hA1 : ¬ C.Mem A₁)
    (hn : 7 ≤ C.n) : edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  have hN := C.succ_le_card F.adj hA0
  have k6 : 6 + 2 ≤ G.edgeFinset.card := by omega
  have hav : ∀ y : ℤ, C.f y ≠ A₀ ∧ C.f y ≠ A₁ := fun y => ⟨fun h => hA0 ⟨_, h⟩, fun h => hA1 ⟨_, h⟩⟩
  have hav' : ∀ y : ℤ, C.f y ≠ A₁ ∧ C.f y ≠ A₀ := fun y => ⟨(hav y).2, (hav y).1⟩
  have hper : ∀ i, colr C d A₀ A₁ (i + C.n) ↔ colr C d A₀ A₁ i := fun i => by
    unfold colr; rw [dlt_per]
  by_cases h3 : ∃ j, (colr C d A₀ A₁ j ↔ colr C d A₀ A₁ (j + 1)) ∧
      (colr C d A₀ A₁ (j + 1) ↔ colr C d A₀ A₁ (j + 2))
  · obtain ⟨j, hj1, hj2⟩ := h3
    by_cases hcj : colr C d A₀ A₁ j
    · have c1 : 0 ≤ dlt C d A₀ A₁ (j + 1) := hj1.mp hcj
      have c2 : 0 ≤ dlt C d A₀ A₁ (j + 2) := hj2.mp c1
      refine consec_win F C Certs.InnerK6.region_D5 (path_succ (by decide) rfl) rfl
        (by show 5 ≤ C.n; omega) (j - 1) 1 (Or.inl rfl) (fun i _ => hav _) ?_
        (Or.inr ⟨rfl, k6⟩)
      intro i hi
      have : Certs.InnerK6.spec_D5.nw = 5 := rfl
      rw [this] at hi
      interval_cases i
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        rw [show j - 1 + 1 * ((1 : ℕ) : ℤ) = j by push_cast; ring]; exact hcj
      · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        rw [show j - 1 + 1 * ((2 : ℕ) : ℤ) = j + 1 by push_cast; ring]; exact c1
      · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        rw [show j - 1 + 1 * ((3 : ℕ) : ℤ) = j + 2 by push_cast; ring]; exact c2
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · have c0 : dlt C d A₀ A₁ j < 0 := not_le.mp hcj
      have c1 : dlt C d A₀ A₁ (j + 1) < 0 := not_le.mp (fun h => hcj (hj1.mpr h))
      have c2 : dlt C d A₀ A₁ (j + 2) < 0 := not_le.mp (fun h => hcj (hj1.mpr (hj2.mpr h)))
      refine consec_win F.swap C Certs.InnerK6.region_D5 (path_succ (by decide) rfl) rfl
        (by show 5 ≤ C.n; omega) (j - 1) 1 (Or.inl rfl) (fun i _ => hav' _) ?_
        (Or.inr ⟨rfl, k6⟩)
      intro i hi
      have : Certs.InnerK6.spec_D5.nw = 5 := rfl
      rw [this] at hi
      interval_cases i
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        rw [show j - 1 + 1 * ((1 : ℕ) : ℤ) = j by push_cast; ring, dlt_swap]; linarith
      · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        rw [show j - 1 + 1 * ((2 : ℕ) : ℤ) = j + 1 by push_cast; ring, dlt_swap]; linarith
      · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        rw [show j - 1 + 1 * ((3 : ℕ) : ℤ) = j + 2 by push_cast; ring, dlt_swap]; linarith
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · rcases colour_pattern C.n C.odd (colr C d A₀ A₁) hper with h | ⟨j, hj1, hj2, hj3⟩
    · exact absurd h h3
    · -- no three equal colours at `j − 1, j, j + 1`
      have hjm : ¬ (colr C d A₀ A₁ (j - 1) ↔ colr C d A₀ A₁ j) := by
        intro hm
        apply h3
        refine ⟨j - 1, ?_, ?_⟩
        · rw [sub_add_cancel]; exact hm
        · rw [sub_add_cancel, show j - 1 + 2 = j + 1 by ring]; exact hj1
      by_cases hc3 : colr C d A₀ A₁ (j + 3)
      · have c2 : ¬ colr C d A₀ A₁ (j + 2) := fun h => (hj3.mp h) hc3
        have c1 : colr C d A₀ A₁ (j + 1) := hj2.mpr c2
        have c0 : colr C d A₀ A₁ j := hj1.mpr c1
        have cm : ¬ colr C d A₀ A₁ (j - 1) := fun h => hjm ⟨fun _ => c0, fun _ => h⟩
        refine consec_win F C Certs.InnerK6.region_A (path_succ (by decide) rfl) rfl
          (by show 6 ≤ C.n; omega) (j + 3) (-1) (Or.inr rfl) (fun i _ => hav _) ?_
          (Or.inr ⟨rfl, k6⟩)
        intro i hi
        have : Certs.InnerK6.spec_A.nw = 6 := rfl
        rw [this] at hi
        interval_cases i
        · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          rw [show j + 3 + -1 * ((0 : ℕ) : ℤ) = j + 3 by push_cast; ring]; exact hc3
        · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          rw [show j + 3 + -1 * ((1 : ℕ) : ℤ) = j + 2 by push_cast; ring]
          exact le_of_lt (not_le.mp c2)
        · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          rw [show j + 3 + -1 * ((2 : ℕ) : ℤ) = j + 1 by push_cast; ring]; exact c1
        · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          rw [show j + 3 + -1 * ((3 : ℕ) : ℤ) = j by push_cast; ring]; exact c0
        · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          rw [show j + 3 + -1 * ((4 : ℕ) : ℤ) = j - 1 by push_cast; ring]
          exact le_of_lt (not_le.mp cm)
        · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · have c2 : colr C d A₀ A₁ (j + 2) := hj3.mpr hc3
        have c1 : ¬ colr C d A₀ A₁ (j + 1) := fun h => (hj2.mp h) c2
        have c0 : ¬ colr C d A₀ A₁ j := fun h => c1 (hj1.mp h)
        have cm : colr C d A₀ A₁ (j - 1) := by
          by_contra h
          exact hjm ⟨fun h' => absurd h' h, fun h' => absurd h' c0⟩
        refine consec_win F C Certs.InnerK6.region_A2 (path_succ (by decide) rfl) rfl
          (by show 6 ≤ C.n; omega) (j + 3) (-1) (Or.inr rfl) (fun i _ => hav _) ?_
          (Or.inr ⟨rfl, k6⟩)
        intro i hi
        have : Certs.InnerK6.spec_A2.nw = 6 := rfl
        rw [this] at hi
        interval_cases i
        · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          rw [show j + 3 + -1 * ((0 : ℕ) : ℤ) = j + 3 by push_cast; ring]
          exact le_of_lt (not_le.mp hc3)
        · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          rw [show j + 3 + -1 * ((1 : ℕ) : ℤ) = j + 2 by push_cast; ring]; exact c2
        · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          rw [show j + 3 + -1 * ((2 : ℕ) : ℤ) = j + 1 by push_cast; ring]
          exact le_of_lt (not_le.mp c1)
        · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          rw [show j + 3 + -1 * ((3 : ℕ) : ℤ) = j by push_cast; ring]
          exact le_of_lt (not_le.mp c0)
        · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          rw [show j + 3 + -1 * ((4 : ℕ) : ℤ) = j - 1 by push_cast; ring]; exact cm
        · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-- A closed window with the colour pattern of its region (after possibly exchanging `A₀, A₁`). -/
theorem closed_apply (F : Frame G d A₀ A₁) (C : OddCyc G) (hA0 : ¬ C.Mem A₀) (hA1 : ¬ C.Mem A₁)
    {spec : WinSpec} (R : RegionCert spec) (hnw : spec.nw = C.n)
    (hin : ∀ e ∈ spec.inner, e.2 = e.1 + 1 ∨ (e.1 = 0 ∧ e.2 + 1 = spec.nw))
    (hco : spec.coord = []) (j : ℤ) (fl : Bool)
    (hN : spec.k1Den + 2 ≤ G.edgeFinset.card) (hfree : R.free = true)
    (h : ∀ i < spec.nw, decide (colr C d A₀ A₁ (j + 1 * i)) = (fl != decide (getZ R.sv i = 1))) :
    edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  cases fl
  · refine closed_win F C R hnw hin hco j 1 (Or.inl rfl)
      (fun i _ => ⟨fun h => hA0 ⟨_, h⟩, fun h => hA1 ⟨_, h⟩⟩) ?_ (Or.inr ⟨hfree, hN⟩)
    exact hsg_of_col C R.sv (fun i => j + 1 * i) spec.nw (fun i hi => by
      rw [h i hi]; cases decide (getZ R.sv i = 1) <;> rfl)
  · refine closed_win F.swap C R hnw hin hco j 1 (Or.inl rfl)
      (fun i _ => ⟨fun h => hA1 ⟨_, h⟩, fun h => hA0 ⟨_, h⟩⟩) ?_ (Or.inr ⟨hfree, hN⟩)
    exact hsg_of_col_swap C R.sv (fun i => j + 1 * i) spec.nw (fun i hi => by
      rw [h i hi]; cases decide (getZ R.sv i = 1) <;> rfl)

/-- Case IIi, `n = 5` (closed window, `SmallIIim2disc`). -/
theorem IIi_closed5 (F : Frame G d A₀ A₁) (C : OddCyc G) (hA0 : ¬ C.Mem A₀) (hA1 : ¬ C.Mem A₁)
    (hn : C.n = 5) : edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  have hN := C.succ_le_card F.adj hA0
  have k4 : 4 + 2 ≤ G.edgeFinset.card := by omega
  let col : ℤ → Bool := fun y => decide (colr C d A₀ A₁ y)
  obtain ⟨j, hj, fl, t, ht, hpat⟩ := pat5 (col 0) (col 1) (col 2) (col 3) (col 4)
  have hlook : ∀ k < 5, [col 0, col 1, col 2, col 3, col 4].getD k false = col (k : ℤ) := by
    intro k hk; interval_cases k <;> rfl
  have hcol : ∀ i : ℕ, i < 5 → decide (colr C d A₀ A₁ ((j : ℤ) + 1 * i)) = [col 0, col 1, col 2, col 3, col 4].getD
      ((j + i) % 5) false := by
    intro i hi
    rw [hlook _ (Nat.mod_lt _ (by norm_num))]
    have key : ((j : ℤ) + 1 * i) % (C.n : ℤ) = ((((j + i) % 5 : ℕ) : ℤ)) % (C.n : ℤ) := by
      rw [hn]; push_cast; omega
    have hcolr : colr C d A₀ A₁ ((j : ℤ) + 1 * i) ↔ colr C d A₀ A₁ (((j + i) % 5 : ℕ) : ℤ) := by
      unfold colr dlt
      rw [C.f_emod ((j : ℤ) + 1 * i), C.f_emod ((((j + i) % 5 : ℕ) : ℤ)), key]
    exact decide_eq_decide.mpr hcolr
  have hinC : ∀ e ∈ Certs.SmallIIim2disc.spec_sppppp.inner,
      e.2 = e.1 + 1 ∨ (e.1 = 0 ∧ e.2 + 1 = Certs.SmallIIim2disc.spec_sppppp.nw) := by decide
  interval_cases t
  · exact closed_apply F C hA0 hA1 Certs.SmallIIim2disc.region_sppppp (by rw [hn]; rfl) hinC rfl
      j fl k4 rfl (fun i hi => by rw [hcol i hi, hpat i hi]; rfl)
  · exact closed_apply F C hA0 hA1 Certs.SmallIIim2disc.region_sppppm (by rw [hn]; rfl) hinC rfl
      j fl k4 rfl (fun i hi => by rw [hcol i hi, hpat i hi]; rfl)
  · exact closed_apply F C hA0 hA1 Certs.SmallIIim2disc.region_spppmm (by rw [hn]; rfl) hinC rfl
      j fl k4 rfl (fun i hi => by rw [hcol i hi, hpat i hi]; rfl)
  · exact closed_apply F C hA0 hA1 Certs.SmallIIim2disc.region_sppmpm (by rw [hn]; rfl) hinC rfl
      j fl k4 rfl (fun i hi => by rw [hcol i hi, hpat i hi]; rfl)

/-- Case IIi, `n = 3`, `N ≥ 5` (closed window, `SmallIIim1`). -/
theorem IIi_closed3 (F : Frame G d A₀ A₁) (C : OddCyc G) (hA0 : ¬ C.Mem A₀) (hA1 : ¬ C.Mem A₁)
    (hn : C.n = 3) (hN : 5 ≤ G.edgeFinset.card) :
    edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  have k3 : 3 + 2 ≤ G.edgeFinset.card := hN
  let col : ℤ → Bool := fun y => decide (colr C d A₀ A₁ y)
  obtain ⟨j, hj, fl, t, ht, hpat⟩ := pat3 (col 0) (col 1) (col 2)
  have hlook : ∀ k < 3, [col 0, col 1, col 2].getD k false = col (k : ℤ) := by
    intro k hk; interval_cases k <;> rfl
  have hcol : ∀ i : ℕ, i < 3 → decide (colr C d A₀ A₁ ((j : ℤ) + 1 * i)) = [col 0, col 1, col 2].getD
      ((j + i) % 3) false := by
    intro i hi
    rw [hlook _ (Nat.mod_lt _ (by norm_num))]
    have key : ((j : ℤ) + 1 * i) % (C.n : ℤ) = ((((j + i) % 3 : ℕ) : ℤ)) % (C.n : ℤ) := by
      rw [hn]; push_cast; omega
    have hcolr : colr C d A₀ A₁ ((j : ℤ) + 1 * i) ↔ colr C d A₀ A₁ (((j + i) % 3 : ℕ) : ℤ) := by
      unfold colr dlt
      rw [C.f_emod ((j : ℤ) + 1 * i), C.f_emod ((((j + i) % 3 : ℕ) : ℤ)), key]
    exact decide_eq_decide.mpr hcolr
  have hinC : ∀ e ∈ Certs.SmallIIim1.spec_sppp.inner,
      e.2 = e.1 + 1 ∨ (e.1 = 0 ∧ e.2 + 1 = Certs.SmallIIim1.spec_sppp.nw) := by decide
  interval_cases t
  · exact closed_apply F C hA0 hA1 Certs.SmallIIim1.region_sppp (by rw [hn]; rfl) hinC rfl
      j fl k3 rfl (fun i hi => by rw [hcol i hi, hpat i hi]; rfl)
  · exact closed_apply F C hA0 hA1 Certs.SmallIIim1.region_sppm (by rw [hn]; rfl) hinC rfl
      j fl k3 rfl (fun i hi => by rw [hcol i hi, hpat i hi]; rfl)

/-- **Case IIi.** Neither end of the longest edge lies on the odd cycle `C`; if `C` is a triangle,
`G` is not `K₃ ⊔ K₂` up to isolated vertices (`N ≠ 4`). -/
theorem caseIIi (F : Frame G d A₀ A₁) (C : OddCyc G) (hA0 : ¬ C.Mem A₀) (hA1 : ¬ C.Mem A₁)
    (hK : C.n = 3 → G.edgeFinset.card ≠ 4) :
    edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  have hN := C.succ_le_card F.adj hA0
  have h3 := C.three_le
  have hodd := C.odd
  rcases (show C.n = 3 ∨ C.n = 5 ∨ 7 ≤ C.n by omega) with h | h | h
  · exact IIi_closed3 F C hA0 hA1 h (by have := hK h; omega)
  · exact IIi_closed5 F C hA0 hA1 h
  · exact IIi_big F C hA0 hA1 h

end

end CapsetPaper.PartII.OddCycle
