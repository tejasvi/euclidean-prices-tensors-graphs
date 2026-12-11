module

public import CapsetPaper.PartII.Colour.Chain
public import CapsetPaper.PartII.G10

/-!
# Theorem 8.23: the clique cover bound and the gap

* `sQ_le_Cq`, `edgeSum_le_cover` — the uniform vector on a triangle gives `s_Q ≤ (9/4) C(d)`;
  summing over the partition, `∑_E d ≤ (9t/4) C(d)` (the special case of Lemma `gr:lem:cliquecover`
  with weight `1` on each triangle; it gives `κ_m ≤ 9t/4`).
* `numeric_chain` — the constants of step (d) with `γ = 1/200`: if `t ≥ 1`, `h ≥ 0` and
  `t² h² < γ`, then `η* ≤ 1/4` and `2(t − 1) μ* < 3/4 − η*` (in the proof `h = √ε`).
* `colorable_of_edgeSum` — for a Ptolemaic pseudometric with `C(d) ≤ 1` (mass rows with bound `1`)
  and `∑_E d > 9t/4 − 1/(200t²)`, `G` is `3`-colourable (steps (a)–(d)).
* `edgeSum_le_of_not_colorable` — if `G` is not `3`-colourable, every Ptolemaic `d` satisfies
  `∑_E d ≤ (9t/4 − 1/(200t²)) C(d)` (normalization `d/C(d)`).
* `theorem_8_23_gap : Theorem_8_23_gap`.
-/

@[expose] public section

namespace CapsetPaper.PartII.Colour

open Finset CapsetPaper.PartII

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### The clique cover bound -/

/-- The uniform vector on a triangle: `s_Q ≤ (9/4) C(d)`. -/
theorem sQ_le_Cq {d : V → V → ℝ} (hd : IsPseudometric d) {Q : Finset V} (hQ : Q.card = 3) :
    sQ d Q ≤ 9 / 4 * Cq d := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hQ
  rw [sQ_three hd hab hac hbc]
  have h := le_pts (fun w hw => le_Cq d hw) ![a, b, c] ![1 / 3, 1 / 3, 1 / 3]
    (fun i => by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h
  linarith [hd.self_eq_zero a, hd.self_eq_zero b, hd.self_eq_zero c, hd.symm b a, hd.symm c a,
    hd.symm c b]

/-- **Clique cover** (weight `1` on each triangle of the partition): `∑_E d ≤ (9t/4) C(d)`. -/
theorem edgeSum_le_cover {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}
    (hT : IsTriangleDecomposition G T) {d : V → V → ℝ} (hd : IsPseudometric d) :
    edgeSum G d ≤ 9 / 4 * (T.card : ℝ) * Cq d := by
  rw [edgeSum_eq_sum_sQ hT d]
  calc ∑ Q ∈ T, sQ d Q ≤ ∑ _Q ∈ T, 9 / 4 * Cq d :=
        Finset.sum_le_sum fun Q hQ => sQ_le_Cq hd (hT.card_eq_three Q hQ)
    _ = 9 / 4 * (T.card : ℝ) * Cq d := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-! ### The constants of step (d) -/

/-- The numeric chain of step (d) with `γ = 1/200`: for `t ≥ 1`, `h ≥ 0` and `t² h² < 1/200`,
`η* = 2h + h²/3 ≤ 1/4` and `2(t − 1) μ* < 3/4 − η*`. -/
theorem numeric_chain {t h : ℝ} (ht : 1 ≤ t) (hh : 0 ≤ h) (hth : t ^ 2 * h ^ 2 < 1 / 200) :
    2 * h + h ^ 2 / 3 ≤ 1 / 4 ∧ 2 * ((t - 1) * muB h) < 3 / 4 - (2 * h + h ^ 2 / 3) := by
  have hu0 : 0 ≤ t * h := mul_nonneg (by linarith) hh
  have hu : t * h < 177 / 2500 := by
    nlinarith [sq_nonneg (t * h), mul_pow t h 2]
  have hhu : h ≤ t * h := by nlinarith
  have hh1 : h < 177 / 2500 := lt_of_le_of_lt hhu hu
  have hw0 : 0 ≤ (t - 1) * h := mul_nonneg (by linarith) hh
  have hwe : (t - 1) * h = t * h - h := by ring
  have hh2 : h ^ 2 ≤ 177 / 2500 * h := by nlinarith
  have hh3 : h ^ 3 ≤ (177 / 2500) ^ 2 * h := by
    have : h ^ 3 = h * h ^ 2 := by ring
    rw [this]
    have h2' : h ^ 2 ≤ (177 / 2500) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2' hh]
  have hwh : (t - 1) * h * h ≤ 177 / 2500 * h :=
    mul_le_mul_of_nonneg_right (by linarith) hh
  have hwh3 : (t - 1) * h * h ^ 3 ≤ 177 / 2500 * h ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e : 2 * ((t - 1) * muB h) =
      8 * ((t - 1) * h) + 220 / 3 * ((t - 1) * h * h) + 64 * ((t - 1) * h * h ^ 3) := by
    unfold muB; ring
  constructor
  · nlinarith
  · rw [e]
    nlinarith

/-! ### Normalization -/

omit [Fintype V] [DecidableEq V] in
theorem isPseudometric_div {d : V → V → ℝ} (hd : IsPseudometric d) {C : ℝ} (hC : 0 < C) :
    IsPseudometric (fun u v => d u v / C) where
  self_eq_zero x := by simp [hd.self_eq_zero]
  symm x y := by simp only [hd.symm x y]
  triangle x y z := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hd.triangle x y z) hC.le

omit [Fintype V] [DecidableEq V] in
theorem isPtolemaic_div {d : V → V → ℝ} (hP : IsPtolemaic d) {C : ℝ} (hC : 0 < C) :
    IsPtolemaic (fun u v => d u v / C) := by
  intro a b c e
  simp only [div_mul_div_comm, ← add_div]
  exact div_le_div_of_nonneg_right (hP a b c e) (by positivity)

omit [DecidableEq V] in
theorem edgeSum_div (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → V → ℝ) (C : ℝ) :
    edgeSum G (fun u v => d u v / C) = edgeSum G d / C := by
  unfold edgeSum
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | h u v =>
    simp only [Sym2.lift_mk]
    ring

/-! ### Steps (a)–(d) assembled -/

/-- **Steps (a)–(d)**: a Ptolemaic pseudometric with mass rows bounded by `1` and
`∑_E d > 9t/4 − 1/(200t²)` forces a proper `3`-colouring. -/
theorem colorable_of_edgeSum {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}
    (hT : IsTriangleDecomposition G T) (hT1 : 1 ≤ T.card) {d : V → V → ℝ}
    (hd : IsPseudometric d) (hP : IsPtolemaic d) (hM : MassBound d)
    (hgap : 9 / 4 * (T.card : ℝ) - 1 / (200 * (T.card : ℝ) ^ 2) < edgeSum G d) :
    G.Colorable 3 := by
  have ht1 : (1 : ℝ) ≤ T.card := by exact_mod_cast hT1
  -- the defects `δ_Q = 9/4 − s_Q ≥ 0` and their sum `ε = 9t/4 − ∑_E d`
  have hδ0 : ∀ Q ∈ T, 0 ≤ 9 / 4 - sQ d Q := by
    intro Q hQ
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 (hT.card_eq_three Q hQ)
    rw [sQ_three hd hab hac hbc]
    linarith [sum_le_nine_fourths hd hM a b c]
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = ∑ Q ∈ T, (9 / 4 - sQ d Q) := ⟨_, rfl⟩
  have hε : ε = 9 / 4 * (T.card : ℝ) - edgeSum G d := by
    rw [edgeSum_eq_sum_sQ hT d, hεdef, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hε0 : 0 ≤ ε := by rw [hεdef]; exact Finset.sum_nonneg hδ0
  have hεlt : ε < 1 / (200 * (T.card : ℝ) ^ 2) := by rw [hε]; linarith
  have hδle : ∀ Q ∈ T, 9 / 4 - sQ d Q ≤ ε := fun Q hQ => by
    rw [hεdef]; exact Finset.single_le_sum hδ0 hQ
  have hΔle : ∀ Q ∈ T, ∀ Q' ∈ T, Q ≠ Q' → (9 / 4 - sQ d Q) + (9 / 4 - sQ d Q') ≤ ε := by
    intro Q hQ Q' hQ' hne
    have hsub : ({Q, Q'} : Finset (Finset V)) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hQ
      · exact hQ'
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hδ0 x hx)
    rw [Finset.sum_pair hne, ← hεdef] at this
    exact this
  -- `h = √ε`
  have hh0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hh2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0
  have hth : (T.card : ℝ) ^ 2 * Real.sqrt ε ^ 2 < 1 / 200 := by
    rw [hh2]
    have htpos : 0 < (T.card : ℝ) ^ 2 := by positivity
    calc (T.card : ℝ) ^ 2 * ε < (T.card : ℝ) ^ 2 * (1 / (200 * (T.card : ℝ) ^ 2)) :=
          mul_lt_mul_of_pos_left hεlt htpos
      _ = 1 / 200 := by field_simp
  obtain ⟨hsmall, hnum⟩ := numeric_chain ht1 hh0 hth
  have S : Setup G T d (Real.sqrt ε) :=
    { hT := hT, hd := hd, hP := hP, hM := hM, hh := hh0,
      hδ := fun Q hQ => by rw [hh2]; exact hδle Q hQ,
      hΔ := fun Q hQ Q' hQ' hne => by
        rw [hh2]
        have := hΔle Q hQ Q' hQ' hne
        linarith,
      hsmall := hsmall }
  exact S.colorable hT1 hnum

/-- **The gap**: if `G` is not `3`-colourable, every Ptolemaic pseudometric satisfies
`∑_E d ≤ (9t/4 − 1/(200t²)) C(d)`. -/
theorem edgeSum_le_of_not_colorable {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset (Finset V)} (hT : IsTriangleDecomposition G T) (hT1 : 1 ≤ T.card)
    (hG : ¬ G.Colorable 3) {d : V → V → ℝ} (hd : IsPseudometric d) (hP : IsPtolemaic d) :
    edgeSum G d ≤ (9 / 4 * (T.card : ℝ) - 1 / (200 * (T.card : ℝ) ^ 2)) * Cq d := by
  by_contra hlt
  push Not at hlt
  have hC0 : 0 ≤ Cq d := Cq_nonneg hd.nonneg
  have hcov := edgeSum_le_cover hT hd
  have hCpos : 0 < Cq d := by
    rcases hC0.eq_or_lt with h0 | h0
    · exfalso
      rw [← h0] at hlt hcov
      linarith
    · exact h0
  apply hG
  refine colorable_of_edgeSum hT hT1 (d := fun u v => d u v / Cq d) (isPseudometric_div hd hCpos)
    (isPtolemaic_div hP hCpos) (massBound_div hCpos le_rfl) ?_
  rw [edgeSum_div, lt_div_iff₀ hCpos]
  exact hlt

end CapsetPaper.PartII.Colour

namespace CapsetPaper.PartII

open Colour

/-- **Theorem 8.23**, the gap: if `G` is not `3`-colourable, then `κ_P(G) ≤ 9t/4 − 1/(200t²)`. -/
theorem theorem_8_23_gap : Theorem_8_23_gap := by
  intro V _ _ G _ T hT hT1 hG
  have ht1 : (1 : ℝ) ≤ T.card := by exact_mod_cast hT1
  have hB0 : 0 ≤ 9 / 4 * (T.card : ℝ) - 1 / (200 * (T.card : ℝ) ^ 2) := by
    have : 1 / (200 * (T.card : ℝ) ^ 2) ≤ 1 / 200 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  unfold kappaP
  exact kappaOver_le G _ (fun d hd => hd.1) hB0
    (fun d hd => edgeSum_le_of_not_colorable hT hT1 hG hd.1 hd.2)

end CapsetPaper.PartII

end
