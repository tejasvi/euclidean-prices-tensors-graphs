module

public import CapsetPaper.PartII.Prop82

/-!
# Part II asymptotic statements: Theorem 8.12 (iii) and Proposition 8.11 (a)

* `kappaOver_le`: a bound `∑_E d ≤ B C(d)` on a class bounds its `κ`.
* `theorem_8_11_iii`: `τ(C̄₇) = 81/8`, `τ(C̄₉) = 363/20`, `τ(C̄₁₁) = 169/6`, `τ(C̄₁₃) = 1125/28`,
  `τ(C̄₁₅) = 867/16` (Propositions 8.2, 8.4, Theorem 8.12 (i), (ii)).
* `prop_8_10_a : Proposition_8_10_a`.
-/

@[expose] public section

namespace CapsetPaper

open PartII

universe u

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A bound on a class of pseudometrics bounds `κ` over the class. -/
theorem kappaOver_le (G : SimpleGraph V) [DecidableRel G.Adj] (cls : (V → V → ℝ) → Prop)
    (hcls : ∀ d, cls d → IsPseudometric d) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ d, cls d → edgeSum G d ≤ B * Cq d) : kappaOver G cls ≤ B := by
  unfold kappaOver
  rcases Set.eq_empty_or_nonempty
      {r : ℝ | ∃ d : V → V → ℝ, cls d ∧ d ≠ 0 ∧ r = edgeSum G d / Cq d} with he | hne
  · rw [he, Real.sSup_empty]; exact hB0
  · refine csSup_le hne ?_
    rintro _ ⟨d, hd, hne', rfl⟩
    have hpm := hcls d hd
    have hCpos : 0 < Cq d := by
      obtain ⟨u, hu⟩ := Function.ne_iff.1 hne'
      obtain ⟨v, hv⟩ := Function.ne_iff.1 hu
      have h0 := hpm.nonneg u v
      have h1 := dist_le_Cq hpm u v
      simp only [Pi.zero_apply] at hv
      exact lt_of_lt_of_le (lt_of_le_of_ne h0 (Ne.symm hv)) h1
    rw [div_le_iff₀ hCpos]
    exact hB d hd

omit [Fintype V] [DecidableEq V] in
theorem isPtolemaic_of_cat0Config {d : V → V → ℝ} (h : IsCAT0Config d) : IsPtolemaic d := by
  obtain ⟨Y, _, hY, x, hx⟩ := h
  intro a b c e
  rw [hx a b, hx c e, hx a c, hx b e, hx a e, hx b c]
  exact Geom.cat0_Ptolemaic Y hY (x a) (x b) (x c) (x e)

theorem Lm_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Lm m := by
  unfold Lm
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  apply div_pos _ (by positivity)
  nlinarith

/-- `τ(C̄_{2m+1}) = L_m` for `m = 3, 4, 5, 6, 7` under (H1), (H5), (H6), (H13), (H14). -/
theorem tau_cbar_eq {K : Type u} [Field K] (hcalc : H_calc K) (hgeod : H_geod K) (hcat : H_cat K)
    (hR : H_rect K) (hZ : H_zhou K) (m : ℕ) (hm : m ∈ ({3, 4, 5, 6, 7} : Finset ℕ)) :
    tau K (cycleCompl (2 * m + 1)) = Lm m := by
  have hm2 : 2 ≤ m := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
  apply le_antisymm
  · have h1 := prop_8_4.1 K hcalc hgeod hcat hZ (Fin (2 * m + 1)) (cycleCompl (2 * m + 1))
    refine h1.trans ?_
    unfold kappa
    refine kappaOver_le _ IsCAT0Config (fun d hd => isPseudometric_of_cat0Config hd)
      (Lm_pos hm2).le (fun d hd => ?_)
    exact theorem_8_11_i m hm d (isPseudometric_of_cat0Config hd) (isPtolemaic_of_cat0Config hd)
  · rw [← theorem_8_11_ii m hm]
    exact prop_8_2.1 K hR (Fin (2 * m + 1)) (cycleCompl (2 * m + 1))

/-- **Theorem 8.12 (iii)**. -/
theorem theorem_8_11_iii : Theorem_8_11_iii.{u} := by
  intro K _ hcalc hgeod hcat hR hZ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show (7 : ℕ) = 2 * 3 + 1 by norm_num, tau_cbar_eq hcalc hgeod hcat hR hZ 3 (by simp)]
    unfold Lm; norm_num
  · rw [show (9 : ℕ) = 2 * 4 + 1 by norm_num, tau_cbar_eq hcalc hgeod hcat hR hZ 4 (by simp)]
    unfold Lm; norm_num
  · rw [show (11 : ℕ) = 2 * 5 + 1 by norm_num, tau_cbar_eq hcalc hgeod hcat hR hZ 5 (by simp)]
    unfold Lm; norm_num
  · rw [show (13 : ℕ) = 2 * 6 + 1 by norm_num, tau_cbar_eq hcalc hgeod hcat hR hZ 6 (by simp)]
    unfold Lm; norm_num
  · rw [show (15 : ℕ) = 2 * 7 + 1 by norm_num, tau_cbar_eq hcalc hgeod hcat hR hZ 7 (by simp)]
    unfold Lm; norm_num

/-- **Proposition 8.11 (a)**. -/
theorem prop_8_10_a : Proposition_8_10_a.{u} := by
  refine ⟨fun m hm d hd => prop_8_10_a_ineq m hm d hd, fun m hm => prop_8_10_a_L m hm,
    fun K _ m hm => ?_, fun K _ hZ m hm => ?_⟩
  · rw [← (prop_8_10_a_L m hm).2]
    exact maxcut_le_tau (cycleCompl (2 * m))
  · have hm2 : (2 : ℝ) ≤ (m : ℝ) ^ 2 - 2 + 2 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    refine (prop_8_4.2 K hZ (Fin (2 * m)) (cycleCompl (2 * m))).trans ?_
    unfold kappaM
    exact kappaOver_le _ IsPseudometric (fun d hd => hd) (by linarith)
      (fun d hd => prop_8_10_a_ineq m hm d hd)

end CapsetPaper

end
