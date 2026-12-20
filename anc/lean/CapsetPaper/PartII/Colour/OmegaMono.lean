module

public import CapsetPaper.PartII.Colour.TwoTriangles
public import CapsetPaper.PartII.Colour.Weights
public import CapsetPaper.Metric.Proof.Ptolemy

/-!
# Proposition 8.27: `L(G) ≤ κ_P(G)` and `(9/4) (t - β(G)) ≤ L(G)`

* `nine_fourths_le_ω`: for `0 ≤ m ≤ x, y, z`, `(9/4) m ≤ ω(x, y, z)` (two lines of algebra,
  without differentiating `ω`).
* `L_ge_sub_betaTri`: if `π` attains `β(G)` on a triangle decomposition `T`, every rainbow triangle
  contributes `1` to each `w_{ij}(π)`, so `w_{ij}(π) ≥ t - β(G)` and
  `L(G) ≥ (9/4)(t - β(G))`.
* `L_le_kappaP_direct`: direct proof of `L(G) ≤ κ_P(G)` via a 3-point tripod pseudometric (every
  pullback of a 3-point pseudometric is trivially Ptolemaic, and the stationary quadratic identity
  gives `C(d) ≤ α₀ + α₁ + α₂ - 1/s`).
* `kappa_le_kappaP_direct`: `κ(G) ≤ κ_P(G)` from `cat0_Ptolemaic`.
* `proposition_8_27 : Proposition_8_27`.
-/

@[expose] public section

namespace CapsetPaper.PartII.Colour

open Finset CapsetPaper.PartII

/-! ## Lower bound `(9/4) m ≤ ω(x, y, z)` for `0 ≤ m ≤ x, y, z` -/

theorem nine_fourths_le_ω {x y z m : ℝ} (hm : 0 ≤ m) (hx : m ≤ x) (hy : m ≤ y) (hz : m ≤ z) :
    9 / 4 * m ≤ ω x y z := by
  unfold ω
  dsimp only
  set a := max x (max y z)
  set c := min x (min y z)
  set b := x + y + z - a - c
  have hca : c ≤ a := le_trans (min_le_left _ _) (le_max_left _ _)
  have hcb : c ≤ b := by
    have h1 : c ≤ x := min_le_left _ _
    have h2 : c ≤ y := le_trans (min_le_right _ _) (min_le_left _ _)
    have h3 : c ≤ z := le_trans (min_le_right _ _) (min_le_right _ _)
    have ha : a = x ∨ a = y ∨ a = z := by
      rcases max_choice x (max y z) with h | h
      · exact Or.inl h
      · rcases max_choice y z with hyz | hyz
        · exact Or.inr (Or.inl (h.trans hyz))
        · exact Or.inr (Or.inr (h.trans hyz))
    rcases ha with ha | ha | ha <;> linarith
  have hba : b ≤ a := by
    have h1 : x ≤ a := le_max_left _ _
    have h2 : y ≤ a := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : z ≤ a := le_trans (le_max_right _ _) (le_max_right _ _)
    have hc : c = x ∨ c = y ∨ c = z := by
      rcases min_choice x (min y z) with h | h
      · exact Or.inl h
      · rcases min_choice y z with hyz | hyz
        · exact Or.inr (Or.inl (h.trans hyz))
        · exact Or.inr (Or.inr (h.trans hyz))
    rcases hc with hc | hc | hc <;> linarith
  have hmc : m ≤ c := le_min hx (le_min hy hz)
  split_ifs with hcond
  · have hmpos : 0 < c := by
      by_contra h0
      have hc0 : c = 0 := by linarith
      rw [hc0, mul_zero] at hcond
      have : 0 ≤ a * b := mul_nonneg (by linarith) (by linarith)
      linarith
    have hxpos : 0 < x := lt_of_lt_of_le hmpos (min_le_left _ _)
    have hypos : 0 < y := lt_of_lt_of_le hmpos (le_trans (min_le_right _ _) (min_le_left _ _))
    have hzpos : 0 < z := lt_of_lt_of_le hmpos (le_trans (min_le_right _ _) (min_le_right _ _))
    have hden : 0 < 4 * x * y * z := by positivity
    rw [le_div_iff₀ hden]
    have h1 : 3 * x * y * z * (x + y + z) ≤ (x * y + y * z + z * x) ^ 2 := by
      nlinarith [sq_nonneg (x * y - y * z), sq_nonneg (y * z - z * x), sq_nonneg (z * x - x * y)]
    have h2 : 3 * m ≤ x + y + z := by linarith
    have h3 : 9 * m * (x * y * z) ≤ 3 * x * y * z * (x + y + z) := by nlinarith
    linarith
  · have hle : (a + b) * c ≤ a * b := le_of_not_gt hcond
    have h4ab : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
    rcases eq_or_lt_of_le (show 0 ≤ a + b by linarith) with hab0 | habpos
    · have hc0 : c = 0 := by linarith
      have hm0 : m = 0 := by linarith
      linarith
    · have h4c : 4 * c ≤ a + b := by nlinarith
      linarith

/-! ## `L(G) ≥ (9/4) (t - β(G))` -/

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem rainbow_triangle_weight {π : V → Fin 3} {Q : Finset V} (hQ : Q.card = 3)
    (hrb : IsRainbow π Q) {i j : Fin 3} (hij : i ≠ j) :
    ∑ e ∈ triEdges Q, (if e.map π = s(i, j) then 1 else 0) = 1 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hQ
  rw [sum_triEdges_three _ hab hac hbc]
  simp only [Sym2.map_mk]
  have h1 : π a ≠ π b := hrb a (by simp) b (by simp) hab
  have h2 : π a ≠ π c := hrb a (by simp) c (by simp) hac
  have h3 : π b ≠ π c := hrb b (by simp) c (by simp) hbc
  exact rainbow_count _ _ _ h1 h2 h3 i j hij

theorem L_ge_sub_betaTri {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}
    (hT : IsTriangleDecomposition G T) :
    9 / 4 * ((T.card : ℝ) - (betaTri T : ℝ)) ≤ L G := by
  obtain ⟨π, -, hπ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun π : V → Fin 3 => nonRainbowCount T π)
  have hβ : nonRainbowCount T π = betaTri T := hπ.symm
  have hrb_card : (T.filter (fun Q => IsRainbow π Q)).card + betaTri T = T.card := by
    rw [← hβ, nonRainbowCount,
      ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not T T (fun Q => IsRainbow π Q)),
      Finset.filter_union_filter_not_eq]
  have hcw : ∀ i j : Fin 3, i ≠ j →
      (T.card : ℝ) - (betaTri T : ℝ) ≤ (crossWeight G π i j : ℝ) := by
    intro i j hij
    have hnat : (T.filter (fun Q => IsRainbow π Q)).card ≤ crossWeight G π i j := by
      rw [crossWeight_eq_sum hT]
      calc (T.filter (fun Q => IsRainbow π Q)).card
          = ∑ _Q ∈ T.filter (fun Q => IsRainbow π Q), 1 := by simp
        _ = ∑ Q ∈ T.filter (fun Q => IsRainbow π Q),
              ∑ e ∈ triEdges Q, (if e.map π = s(i, j) then 1 else 0) :=
            Finset.sum_congr rfl fun Q hQ =>
              (rainbow_triangle_weight (hT.card_eq_three Q (Finset.mem_filter.mp hQ).1)
                (Finset.mem_filter.mp hQ).2 hij).symm
        _ ≤ ∑ Q ∈ T, ∑ e ∈ triEdges Q, (if e.map π = s(i, j) then 1 else 0) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hR : ((T.filter (fun Q => IsRainbow π Q)).card : ℝ) ≤ (crossWeight G π i j : ℝ) := by
      exact_mod_cast hnat
    have hsumR : ((T.filter (fun Q => IsRainbow π Q)).card : ℝ) + (betaTri T : ℝ) = (T.card : ℝ) := by
      exact_mod_cast hrb_card
    linarith
  have hm0 : (0 : ℝ) ≤ (T.card : ℝ) - (betaTri T : ℝ) := by
    have : betaTri T ≤ T.card := by omega
    have : (betaTri T : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast this
    linarith
  have hω := nine_fourths_le_ω hm0 (hcw 0 1 (by decide)) (hcw 0 2 (by decide)) (hcw 1 2 (by decide))
  exact le_trans hω (le_L G π)

/-! ## Direct proofs of `L(G) ≤ κ_P(G)` and `κ(G) ≤ κ_P(G)` -/

omit [Fintype V] [DecidableEq V] in
/-- Any pullback of a `3`-point pseudometric is Ptolemaic. -/
theorem isPtolemaic_pullback_fin3 (π : V → Fin 3) {d₀ : Fin 3 → Fin 3 → ℝ}
    (hd₀ : IsPseudometric d₀) : IsPtolemaic (fun u v => d₀ (π u) (π v)) := by
  intro a b c e
  dsimp only
  have h0 : ∀ i j, 0 ≤ d₀ i j := hd₀.nonneg
  by_cases hab : π a = π b
  · rw [hab, hd₀.self_eq_zero, zero_mul]
    exact add_nonneg (mul_nonneg (h0 _ _) (h0 _ _)) (mul_nonneg (h0 _ _) (h0 _ _))
  by_cases hce : π c = π e
  · rw [hce, hd₀.self_eq_zero, mul_zero]
    exact add_nonneg (mul_nonneg (h0 _ _) (h0 _ _)) (mul_nonneg (h0 _ _) (h0 _ _))
  by_cases hac : π a = π c
  · rw [hac, hd₀.self_eq_zero, zero_mul, zero_add, hd₀.symm (π b) (π c), mul_comm]
  by_cases hbe : π b = π e
  · rw [hbe, hd₀.self_eq_zero, mul_zero, zero_add, hd₀.symm (π c) (π e), mul_comm]
  by_cases hae : π a = π e
  · rw [hae, hd₀.self_eq_zero, zero_mul, add_zero, hd₀.symm (π e) (π b), hd₀.symm (π c) (π e), mul_comm]
  by_cases hbc : π b = π c
  · rw [hbc, hd₀.self_eq_zero, mul_zero, add_zero]
  exfalso
  have : ∀ p q r s : Fin 3, p ≠ q → r ≠ s → p ≠ r → q ≠ s → p ≠ s → q ≠ r → False := by
    intro p q r s
    omega
  exact this (π a) (π b) (π c) (π e) hab hce hac hbe hae hbc

/-- The tripod pseudometric on `Fin 3` with leg lengths `α : Fin 3 → ℝ` (`α i ≥ 0`). -/
noncomputable def tripodD (α : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  if i = j then 0 else α i + α j

theorem tripodD_isPseudometric {α : Fin 3 → ℝ} (hα : ∀ i, 0 ≤ α i) :
    IsPseudometric (tripodD α) where
  self_eq_zero i := by simp [tripodD]
  symm i j := by
    unfold tripodD
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), add_comm]
  triangle i j k := by
    unfold tripodD
    by_cases hij : i = j
    · subst hij; split_ifs <;> linarith [hα i, hα k]
    · by_cases hjk : j = k
      · subst hjk; split_ifs <;> linarith [hα i, hα j]
      · split_ifs <;> linarith [hα i, hα j, hα k]

theorem kappaOver_nonneg_of (G : SimpleGraph V) [DecidableRel G.Adj] (cls : (V → V → ℝ) → Prop)
    (hcls : ∀ d, cls d → IsPseudometric d) : 0 ≤ kappaOver G cls := by
  unfold kappaOver
  rcases Set.eq_empty_or_nonempty
      {r : ℝ | ∃ d : V → V → ℝ, cls d ∧ d ≠ 0 ∧ r = edgeSum G d / Cq d} with he | hne
  · rw [he, Real.sSup_empty]
  · obtain ⟨r₀, d₀, hd₀, hne₀, rfl⟩ := hne
    have hpm := hcls d₀ hd₀
    have hCpos : 0 < Cq d₀ := by
      obtain ⟨u, hu⟩ := Function.ne_iff.1 hne₀
      obtain ⟨v, hv⟩ := Function.ne_iff.1 hu
      simp only [Pi.zero_apply] at hv
      exact lt_of_lt_of_le (lt_of_le_of_ne (hpm.nonneg u v) (Ne.symm hv)) (dist_le_Cq hpm u v)
    have hes0 : 0 ≤ edgeSum G d₀ := by
      rw [edgeSum]
      refine Finset.sum_nonneg fun e _ => ?_
      induction e using Sym2.ind with
      | h u v => simp only [Sym2.lift_mk]; linarith [hpm.nonneg u v, hpm.nonneg v u]
    have hbdd : BddAbove {r : ℝ | ∃ d : V → V → ℝ, cls d ∧ d ≠ 0 ∧ r = edgeSum G d / Cq d} := by
      refine ⟨(G.edgeFinset.card : ℝ), ?_⟩
      rintro _ ⟨d, hd, hne', rfl⟩
      have hpm' := hcls d hd
      have hCp : 0 < Cq d := by
        obtain ⟨u, hu⟩ := Function.ne_iff.1 hne'
        obtain ⟨v, hv⟩ := Function.ne_iff.1 hu
        simp only [Pi.zero_apply] at hv
        exact lt_of_lt_of_le (lt_of_le_of_ne (hpm'.nonneg u v) (Ne.symm hv)) (dist_le_Cq hpm' u v)
      rw [div_le_iff₀ hCp]
      calc edgeSum G d ≤ ∑ _e ∈ G.edgeFinset, Cq d := by
            rw [edgeSum]
            refine Finset.sum_le_sum fun e _ => ?_
            induction e using Sym2.ind with
            | h u v => simp only [Sym2.lift_mk]; linarith [dist_le_Cq hpm' u v, dist_le_Cq hpm' v u]
        _ = (G.edgeFinset.card : ℝ) * Cq d := by rw [Finset.sum_const, nsmul_eq_mul]
    exact le_trans (div_nonneg hes0 hCpos.le) (le_csSup hbdd ⟨d₀, hd₀, hne₀, rfl⟩)

theorem edgeSum_le_kappaOver_of (G : SimpleGraph V) [DecidableRel G.Adj] (cls : (V → V → ℝ) → Prop)
    (hcls : ∀ d, cls d → IsPseudometric d) {d : V → V → ℝ} (hd : cls d) :
    edgeSum G d ≤ kappaOver G cls * Cq d := by
  have hpm := hcls d hd
  by_cases hd0 : d = 0
  · subst hd0
    have hes : edgeSum G 0 = 0 := by
      rw [edgeSum]; refine Finset.sum_eq_zero fun e _ => ?_
      induction e using Sym2.ind with | h u v => simp
    rw [hes]
    exact mul_nonneg (kappaOver_nonneg_of G cls hcls) (Cq_nonneg hpm.nonneg)
  · have hCpos : 0 < Cq d := by
      obtain ⟨u, hu⟩ := Function.ne_iff.1 hd0
      obtain ⟨v, hv⟩ := Function.ne_iff.1 hu
      simp only [Pi.zero_apply] at hv
      exact lt_of_lt_of_le (lt_of_le_of_ne (hpm.nonneg u v) (Ne.symm hv)) (dist_le_Cq hpm u v)
    have hbdd : BddAbove {r : ℝ | ∃ d : V → V → ℝ, cls d ∧ d ≠ 0 ∧ r = edgeSum G d / Cq d} := by
      refine ⟨(G.edgeFinset.card : ℝ), ?_⟩
      rintro _ ⟨d', hd', hne', rfl⟩
      have hpm' := hcls d' hd'
      have hCp : 0 < Cq d' := by
        obtain ⟨u, hu⟩ := Function.ne_iff.1 hne'
        obtain ⟨v, hv⟩ := Function.ne_iff.1 hu
        simp only [Pi.zero_apply] at hv
        exact lt_of_lt_of_le (lt_of_le_of_ne (hpm'.nonneg u v) (Ne.symm hv)) (dist_le_Cq hpm' u v)
      rw [div_le_iff₀ hCp]
      calc edgeSum G d' ≤ ∑ _e ∈ G.edgeFinset, Cq d' := by
            rw [edgeSum]
            refine Finset.sum_le_sum fun e _ => ?_
            induction e using Sym2.ind with
            | h u v => simp only [Sym2.lift_mk]; linarith [dist_le_Cq hpm' u v, dist_le_Cq hpm' v u]
        _ = (G.edgeFinset.card : ℝ) * Cq d' := by rw [Finset.sum_const, nsmul_eq_mul]
    have hle : edgeSum G d / Cq d ≤ kappaOver G cls :=
      le_csSup hbdd ⟨d, hd, hd0, rfl⟩
    rwa [div_le_iff₀ hCpos] at hle

theorem d0_eq_ites {d₀ : Fin 3 → Fin 3 → ℝ} (hd₀ : IsPseudometric d₀) (a b : Fin 3) :
    d₀ a b =
      (if s(a, b) = s(0, 1) then d₀ 0 1 else 0) +
      (if s(a, b) = s(0, 2) then d₀ 0 2 else 0) +
      (if s(a, b) = s(1, 2) then d₀ 1 2 else 0) := by
  fin_cases a <;> fin_cases b <;> simp [hd₀.self_eq_zero, hd₀.symm 1 0, hd₀.symm 2 0, hd₀.symm 2 1]

omit [DecidableEq V] in
/-- `edgeSum G (d₀ ∘ π)` for a symmetric `d₀ : Fin 3 → Fin 3 → ℝ` with zero diagonal. -/
theorem edgeSum_pullback_fin3 (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → Fin 3)
    {d₀ : Fin 3 → Fin 3 → ℝ} (hd₀ : IsPseudometric d₀) :
    edgeSum G (fun u v => d₀ (π u) (π v)) =
      (crossWeight G π 0 1 : ℝ) * d₀ 0 1 + (crossWeight G π 0 2 : ℝ) * d₀ 0 2 +
        (crossWeight G π 1 2 : ℝ) * d₀ 1 2 := by
  have hterm : ∀ e : Sym2 V,
      Sym2.lift ⟨fun u v => (d₀ (π u) (π v) + d₀ (π v) (π u)) / 2,
        fun u v => by simp only [add_comm]⟩ e =
      (if e.map π = s(0, 1) then d₀ 0 1 else 0) +
      (if e.map π = s(0, 2) then d₀ 0 2 else 0) +
      (if e.map π = s(1, 2) then d₀ 1 2 else 0) := by
    intro e
    induction e using Sym2.ind with
    | h u v =>
      simp only [Sym2.lift_mk, Sym2.map_mk]
      rw [hd₀.symm (π v) (π u)]
      have hmid : (d₀ (π u) (π v) + d₀ (π u) (π v)) / 2 = d₀ (π u) (π v) := by ring
      rw [hmid]
      exact d0_eq_ites hd₀ (π u) (π v)
  rw [edgeSum]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

omit [DecidableEq V] in
/-- `2 ∑ w_u w_v d_tripod(π u, π v) = 4 ∑_k α_k W_k (1 - W_k)` where `W_k = ∑_{π u = k} w_u`. -/
theorem quad_pullback_tripod (π : V → Fin 3) (α : Fin 3 → ℝ) {w : V → ℝ} (hw : w ∈ probVec V) :
    2 * ∑ u, ∑ v, w u * w v * tripodD α (π u) (π v) =
      4 * (α 0 * (∑ u with π u = 0, w u) * (1 - ∑ u with π u = 0, w u) +
           α 1 * (∑ u with π u = 1, w u) * (1 - ∑ u with π u = 1, w u) +
           α 2 * (∑ u with π u = 2, w u) * (1 - ∑ u with π u = 2, w u)) := by
  let W : Fin 3 → ℝ := fun k => ∑ u with π u = k, w u
  have hWsum : W 0 + W 1 + W 2 = 1 := by
    have h1 : ∑ k : Fin 3, W k = ∑ u : V, w u :=
      Finset.sum_fiberwise_of_maps_to (fun u _ => Finset.mem_univ (π u)) w
    rw [Fin.sum_univ_three] at h1
    rw [h1, hw.2]
  have hsplit : ∀ f : V → ℝ, ∑ u : V, f u =
      (∑ u with π u = 0, f u) + (∑ u with π u = 1, f u) + (∑ u with π u = 2, f u) := by
    intro f
    have h1 : ∑ k : Fin 3, ∑ u with π u = k, f u = ∑ u : V, f u :=
      Finset.sum_fiberwise_of_maps_to (fun u _ => Finset.mem_univ (π u)) f
    rw [Fin.sum_univ_three] at h1
    exact h1.symm
  have hpair : ∀ k l : Fin 3,
      ∑ u with π u = k, ∑ v with π v = l, w u * w v * tripodD α (π u) (π v) =
        W k * W l * tripodD α k l := by
    intro k l
    have e1 : ∑ u with π u = k, ∑ v with π v = l, w u * w v * tripodD α (π u) (π v) =
        ∑ u with π u = k, ∑ v with π v = l, w u * w v * tripodD α k l := by
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
      rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
    rw [e1]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
  have hfull : ∑ u, ∑ v, w u * w v * tripodD α (π u) (π v) =
      ∑ k : Fin 3, ∑ l : Fin 3, W k * W l * tripodD α k l := by
    rw [hsplit]
    simp_rw [fun u => hsplit (fun v => w u * w v * tripodD α (π u) (π v)),
      Finset.sum_add_distrib, hpair, Fin.sum_univ_three]
  rw [hfull]
  simp only [Fin.sum_univ_three, tripodD, ↓reduceIte,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  change 2 * (W 0 * W 0 * 0 + W 0 * W 1 * (α 0 + α 1) + W 0 * W 2 * (α 0 + α 2) +
    (W 1 * W 0 * (α 1 + α 0) + W 1 * W 1 * 0 + W 1 * W 2 * (α 1 + α 2)) +
    (W 2 * W 0 * (α 2 + α 0) + W 2 * W 1 * (α 2 + α 1) + W 2 * W 2 * 0)) =
    4 * (α 0 * W 0 * (1 - W 0) + α 1 * W 1 * (1 - W 1) + α 2 * W 2 * (1 - W 2))
  have hW2 : W 2 = 1 - W 0 - W 1 := by linarith
  rw [hW2]
  ring

omit [DecidableEq V] in
theorem Cq_le_of_quad_le {d : V → V → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (h : ∀ w ∈ probVec V, 2 * ∑ u, ∑ v, w u * w v * d u v ≤ B) : Cq d ≤ B := by
  unfold Cq
  rcases Set.eq_empty_or_nonempty (probVec V) with he | hne
  · rw [he, Set.image_empty, Real.sSup_empty, mul_zero]
    exact hB0
  · have hle : sSup ((fun w : V → ℝ => ∑ u, ∑ v, w u * w v * d u v) '' probVec V) ≤ B / 2 := by
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      linarith [h w hw]
    linarith

/-- Cut pseudometric bound for `π : V → Fin 3`: each pair sum of cross-weights is `≤ κ_P(G)`. -/
theorem cut_le_kappaP_direct (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → Fin 3) (i : Fin 3) :
    (if i = 0 then (crossWeight G π 0 1 : ℝ) + (crossWeight G π 0 2 : ℝ)
      else if i = 1 then (crossWeight G π 0 1 : ℝ) + (crossWeight G π 1 2 : ℝ)
      else (crossWeight G π 0 2 : ℝ) + (crossWeight G π 1 2 : ℝ)) ≤ kappaP G := by
  have hκ0 : 0 ≤ kappaP G :=
    kappaOver_nonneg_of G (fun d => IsPseudometric d ∧ IsPtolemaic d) (fun _ h => h.1)
  let α : Fin 3 → ℝ := fun k => if k = i then 1 else 0
  have hα : ∀ k, 0 ≤ α k := fun k => by dsimp only [α]; split_ifs <;> norm_num
  let d : V → V → ℝ := fun u v => tripodD α (π u) (π v)
  have hd0 : IsPseudometric (tripodD α) := tripodD_isPseudometric hα
  have hd : IsPseudometric d :=
    { self_eq_zero := fun u => hd0.self_eq_zero (π u)
      symm := fun u v => hd0.symm (π u) (π v)
      triangle := fun u v w => hd0.triangle (π u) (π v) (π w) }
  have hP : IsPtolemaic d := isPtolemaic_pullback_fin3 π hd0
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hCq : Cq d ≤ 1 := by
    refine Cq_le_of_quad_le (by norm_num) fun w hw => ?_
    rw [quad_pullback_tripod π α hw]
    rcases hcases with rfl | rfl | rfl <;>
      simp only [α, ↓reduceIte,
        show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
        zero_mul, one_mul, add_zero, zero_add] <;>
      nlinarith [sq_nonneg (1 - 2 * ∑ u with π u = 0, w u),
        sq_nonneg (1 - 2 * ∑ u with π u = 1, w u),
        sq_nonneg (1 - 2 * ∑ u with π u = 2, w u)]
  have hle := edgeSum_le_kappaOver_of G (fun d => IsPseudometric d ∧ IsPtolemaic d)
    (fun _ h => h.1) ⟨hd, hP⟩
  have hes : edgeSum G d =
      (if i = 0 then (crossWeight G π 0 1 : ℝ) + (crossWeight G π 0 2 : ℝ)
        else if i = 1 then (crossWeight G π 0 1 : ℝ) + (crossWeight G π 1 2 : ℝ)
        else (crossWeight G π 0 2 : ℝ) + (crossWeight G π 1 2 : ℝ)) := by
    rw [edgeSum_pullback_fin3 G π hd0]
    rcases hcases with rfl | rfl | rfl <;> simp [tripodD, α]
  rw [hes] at hle
  exact le_trans hle (mul_le_of_le_one_right hκ0 hCq)

/-- Generic-case tripod bound for `π : V → Fin 3`: when `x, y, z > 0` and pairwise products satisfy
the strict triangle inequalities, `(xy + yz + zx)^2 / (4xyz) ≤ κ_P(G)`. -/
theorem generic_le_kappaP_direct (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → Fin 3)
    (hxpos : 0 < (crossWeight G π 0 1 : ℝ)) (hypos : 0 < (crossWeight G π 0 2 : ℝ))
    (hzpos : 0 < (crossWeight G π 1 2 : ℝ))
    (hd0p : 0 < (crossWeight G π 0 1 : ℝ) * (crossWeight G π 1 2 : ℝ) +
      (crossWeight G π 0 2 : ℝ) * (crossWeight G π 1 2 : ℝ) -
      (crossWeight G π 0 1 : ℝ) * (crossWeight G π 0 2 : ℝ))
    (hd1p : 0 < (crossWeight G π 0 1 : ℝ) * (crossWeight G π 0 2 : ℝ) +
      (crossWeight G π 0 2 : ℝ) * (crossWeight G π 1 2 : ℝ) -
      (crossWeight G π 0 1 : ℝ) * (crossWeight G π 1 2 : ℝ))
    (hd2p : 0 < (crossWeight G π 0 1 : ℝ) * (crossWeight G π 0 2 : ℝ) +
      (crossWeight G π 0 1 : ℝ) * (crossWeight G π 1 2 : ℝ) -
      (crossWeight G π 0 2 : ℝ) * (crossWeight G π 1 2 : ℝ)) :
    ((crossWeight G π 0 1 : ℝ) * (crossWeight G π 0 2 : ℝ) +
      (crossWeight G π 0 2 : ℝ) * (crossWeight G π 1 2 : ℝ) +
      (crossWeight G π 1 2 : ℝ) * (crossWeight G π 0 1 : ℝ)) ^ 2 /
      (4 * (crossWeight G π 0 1 : ℝ) * (crossWeight G π 0 2 : ℝ) * (crossWeight G π 1 2 : ℝ)) ≤
      kappaP G := by
  set x : ℝ := (crossWeight G π 0 1 : ℝ)
  set y : ℝ := (crossWeight G π 0 2 : ℝ)
  set z : ℝ := (crossWeight G π 1 2 : ℝ)
  have hκ0 : 0 ≤ kappaP G :=
    kappaOver_nonneg_of G (fun d => IsPseudometric d ∧ IsPtolemaic d) (fun _ h => h.1)
  set s : ℝ := x * y + y * z + z * x
  set d0 : ℝ := x * z + y * z - x * y
  set d1 : ℝ := x * y + y * z - x * z
  set d2 : ℝ := x * y + x * z - y * z
  have hspos : 0 < s := by positivity
  let α : Fin 3 → ℝ := ![1 / d0, 1 / d1, 1 / d2]
  have hα : ∀ k, 0 ≤ α k := fun k => by fin_cases k <;> simp [α] <;> positivity
  let d : V → V → ℝ := fun u v => tripodD α (π u) (π v)
  have hd_pm0 : IsPseudometric (tripodD α) := tripodD_isPseudometric hα
  have hd_pm : IsPseudometric d :=
    { self_eq_zero := fun u => hd_pm0.self_eq_zero (π u)
      symm := fun u v => hd_pm0.symm (π u) (π v)
      triangle := fun u v w => hd_pm0.triangle (π u) (π v) (π w) }
  have hP : IsPtolemaic d := isPtolemaic_pullback_fin3 π hd_pm0
  let M : ℝ := 1 / d0 + 1 / d1 + 1 / d2 - 1 / s
  set E : ℝ := x * (1 / d0 + 1 / d1) + y * (1 / d0 + 1 / d2) + z * (1 / d1 + 1 / d2)
  have hM_eq : M = 4 * x * y * z * E / s ^ 2 := by
    dsimp only [M, E]
    field_simp [hd0p.ne', hd1p.ne', hd2p.ne', hspos.ne']
    dsimp only [s, d0, d1, d2]
    ring
  have hMpos : 0 < M := by rw [hM_eq]; positivity
  have hCq : Cq d ≤ M := by
    refine Cq_le_of_quad_le hMpos.le fun w hw => ?_
    rw [quad_pullback_tripod π α hw]
    set W0 := ∑ u with π u = 0, w u
    set W1 := ∑ u with π u = 1, w u
    set W2 := ∑ u with π u = 2, w u
    have hWsum : W0 + W1 + W2 = 1 := by
      have h1 : ∑ k : Fin 3, ∑ u with π u = k, w u = ∑ u : V, w u :=
        Finset.sum_fiberwise_of_maps_to (fun u _ => Finset.mem_univ (π u)) w
      rw [Fin.sum_univ_three] at h1
      rw [h1, hw.2]
    have hdiff : M - 4 * (α 0 * W0 * (1 - W0) + α 1 * W1 * (1 - W1) + α 2 * W2 * (1 - W2)) =
        1 / d0 * ((1 - 2 * W0) - d0 / s) ^ 2 +
        1 / d1 * ((1 - 2 * W1) - d1 / s) ^ 2 +
        1 / d2 * ((1 - 2 * W2) - d2 / s) ^ 2 := by
      have hW2 : W2 = 1 - W0 - W1 := by linarith
      have hdsum : d0 + d1 + d2 = s := by dsimp only [s, d0, d1, d2]; ring
      rw [hW2]
      simp only [M, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      field_simp [hd0p.ne', hd1p.ne', hd2p.ne', hspos.ne']
      rw [← hdsum]
      ring
    have hnn : 0 ≤ 1 / d0 * ((1 - 2 * W0) - d0 / s) ^ 2 +
        1 / d1 * ((1 - 2 * W1) - d1 / s) ^ 2 +
        1 / d2 * ((1 - 2 * W2) - d2 / s) ^ 2 := by positivity
    linarith
  have hle := edgeSum_le_kappaOver_of G (fun d => IsPseudometric d ∧ IsPtolemaic d)
    (fun _ h => h.1) ⟨hd_pm, hP⟩
  have hes : edgeSum G d = E := by
    rw [edgeSum_pullback_fin3 G π hd_pm0]
    simp [tripodD, α, E]
    rfl
  have hprod_le : E ≤ kappaP G * M := by
    rw [← hes]
    exact le_trans hle (mul_le_mul_of_nonneg_left hCq hκ0)
  have hes_pos : 0 < E := by positivity
  rw [hM_eq] at hprod_le
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * x * y * z)]
  have h1 : E * s ^ 2 ≤ kappaP G * (4 * x * y * z) * E := by
    have hm := mul_le_mul_of_nonneg_right hprod_le (by positivity : (0 : ℝ) ≤ s ^ 2)
    have hmul : kappaP G * (4 * x * y * z * E / s ^ 2) * s ^ 2 =
        kappaP G * (4 * x * y * z) * E := by
      field_simp [hspos.ne']
    linarith
  rw [mul_comm E (s ^ 2)] at h1
  exact le_of_mul_le_mul_right h1 hes_pos

/-- **Direct `L(G) ≤ κ_P(G)`** (no CAT(0) or `Lemma 8.5` needed). -/
theorem L_le_kappaP_direct (G : SimpleGraph V) [DecidableRel G.Adj] : L G ≤ kappaP G := by
  unfold L
  refine Finset.sup'_le _ _ fun π _ => ?_
  set x : ℝ := (crossWeight G π 0 1 : ℝ)
  set y : ℝ := (crossWeight G π 0 2 : ℝ)
  set z : ℝ := (crossWeight G π 1 2 : ℝ)
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := Nat.cast_nonneg _
  have hz0 : 0 ≤ z := Nat.cast_nonneg _
  unfold ω
  dsimp only
  set a := max x (max y z)
  set c := min x (min y z)
  set b := x + y + z - a - c
  split_ifs with hcond
  · have htri : 0 < x ∧ 0 < y ∧ 0 < z ∧
        0 < x * z + y * z - x * y ∧ 0 < x * y + y * z - x * z ∧ 0 < x * y + x * z - y * z := by
      rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
        rcases le_total x z with h3 | h3
      all_goals
        have ha : a = max x (max y z) := rfl
        have hc : c = min x (min y z) := rfl
        have hb : b = x + y + z - a - c := rfl
        simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h1, h2, h3] at ha hc
        rw [ha, hc] at hb hcond
        rw [hb] at hcond
        refine ⟨by nlinarith, by nlinarith, by nlinarith,
          by nlinarith, by nlinarith, by nlinarith⟩
    exact generic_le_kappaP_direct G π htri.1 htri.2.1 htri.2.2.1
      htri.2.2.2.1 htri.2.2.2.2.1 htri.2.2.2.2.2
  · have h0 := cut_le_kappaP_direct G π 0
    have h1 := cut_le_kappaP_direct G π 1
    have h2 := cut_le_kappaP_direct G π 2
    simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide] at h0 h1 h2
    have hab : a + b = x + y ∨ a + b = x + z ∨ a + b = y + z := by
      rcases min_choice x (min y z) with h | h
      · exact Or.inr (Or.inr (by linarith))
      · rcases min_choice y z with hyz | hyz
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inl (by linarith)
    rcases hab with h | h | h <;> linarith

/-- `κ(G) ≤ κ_P(G)` from `Geom.cat0_Ptolemaic`. -/
theorem kappa_le_kappaP_direct (G : SimpleGraph V) [DecidableRel G.Adj] : kappa G ≤ kappaP G := by
  refine kappaOver_le_of G IsCAT0Config ?_
    (kappaOver_nonneg_of G (fun d => IsPseudometric d ∧ IsPtolemaic d) (fun _ h => h.1)) ?_
  · rintro d ⟨Y, _, _, x, hx⟩
    exact
      { self_eq_zero := fun u => by rw [hx, dist_self]
        symm := fun u v => by rw [hx, hx, dist_comm]
        triangle := fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _ }
  · intro d hd
    have hpm : IsPseudometric d := by
      obtain ⟨Y, _, _, x, hx⟩ := hd
      exact
        { self_eq_zero := fun u => by rw [hx, dist_self]
          symm := fun u v => by rw [hx, hx, dist_comm]
          triangle := fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _ }
    have hP : IsPtolemaic d := by
      obtain ⟨Y, _, hY, x, hx⟩ := hd
      intro a b c e
      rw [hx a b, hx c e, hx a c, hx b e, hx a e, hx b c]
      exact Geom.cat0_Ptolemaic Y hY (x a) (x b) (x c) (x e)
    exact edgeSum_le_kappaOver_of G (fun d => IsPseudometric d ∧ IsPtolemaic d)
      (fun _ h => h.1) ⟨hpm, hP⟩

end CapsetPaper.PartII.Colour

namespace CapsetPaper.PartII

open Colour

/-- **Proposition 8.27**. -/
theorem proposition_8_27 : Proposition_8_27 := by
  intro V _ _ G _ T hT _
  have h1 := kappaP_le_sub_betaTri hT
  have h2 := L_le_kappaP_direct G
  have h3 := L_ge_sub_betaTri hT
  exact ⟨by linarith, by linarith, by linarith⟩

end CapsetPaper.PartII
