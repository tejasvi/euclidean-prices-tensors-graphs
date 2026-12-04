module

public import CapsetPaper.PartII.StarTree
public import CapsetPaper.PartII.Theorem811
public import CapsetPaper.Metric.Proof.Ptolemy

/-!
# Lemma 8.5 (tripod configurations) and Theorem 8.12 (ii)

* `edgeSum_classes`, `sum_classes`: edge sums and `λᵀ d λ` of a pseudometric that factors through
  `π : V → Fin 3` only see the weights `w_ij(π)` and the class masses.
* `tripod_quad`: the exact quadratic identity behind `C(d) = D*(α)` for tripod distances
  `d_ij = α_i + α_j` (stationary class masses `Λ`, `2 α_i Λ_i = α_i − h`).
* `lemma_8_5`: in the generic case of Definition 8.1 the legs are `α_i = 1/(s − 2 w_jk w_jl)`
  (the paper's `(r − c_i)^{-1/2}` up to the factor `2√(xyz)`), the stationary masses are
  `(xy, xz, yz)/s`; in the degenerate case one class sits at distance `1` from the others.
  The tree is `metricStar 3 ℓ` (`metricStar_isRTree`).
* `theorem_8_11_ii`: `L(C̄_{2m+1}) = L_m` for `m = 3, 4, 5, 6, 7` (Lemma 8.9, Lemma 8.5,
  Theorem 8.12 (i), `RTree_CAT0_proof` and `cat0_Ptolemaic`).
-/

@[expose] public section

namespace CapsetPaper.PartII

open Finset Set Geom

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Class sums -/

/-- The mass of class `i` under `w`. -/
noncomputable def mass (π : V → Fin 3) (w : V → ℝ) (i : Fin 3) : ℝ :=
  ∑ u ∈ univ.filter (fun u => π u = i), w u

omit [DecidableEq V] in
theorem sum_mul_classes (π : V → Fin 3) (w : V → ℝ) (a : Fin 3 → ℝ) :
    ∑ v, w v * a (π v) = ∑ j, mass π w j * a j := by
  rw [← Finset.sum_fiberwise Finset.univ π (fun v => w v * a (π v))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mass, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [(Finset.mem_filter.1 hv).2]

omit [DecidableEq V] in
theorem sum_classes (π : V → Fin 3) (w : V → ℝ) (D : Fin 3 → Fin 3 → ℝ) :
    ∑ u, ∑ v, w u * w v * D (π u) (π v) = ∑ i, ∑ j, mass π w i * mass π w j * D i j := by
  have h1 : ∀ u, ∑ v, w u * w v * D (π u) (π v) = w u * ∑ j, mass π w j * D (π u) j := by
    intro u
    rw [← sum_mul_classes π w (D (π u)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  simp_rw [h1]
  rw [sum_mul_classes π w (fun i => ∑ j, mass π w j * D i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq V] in
theorem mass_nonneg (π : V → Fin 3) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (i : Fin 3) :
    0 ≤ mass π w i :=
  Finset.sum_nonneg fun v _ => hw v

omit [DecidableEq V] in
theorem sum_mass (π : V → Fin 3) (w : V → ℝ) :
    mass π w 0 + mass π w 1 + mass π w 2 = ∑ v, w v := by
  rw [← Finset.sum_fiberwise Finset.univ π w, Fin.sum_univ_three]
  rfl

omit [DecidableEq V] in
theorem edgeSum_classes (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → Fin 3)
    (D : Fin 3 → Fin 3 → ℝ) (hD0 : ∀ i, D i i = 0) (hDs : ∀ i j, D i j = D j i) :
    edgeSum G (fun u v => D (π u) (π v)) = crossWeight G π 0 1 * D 0 1 +
      crossWeight G π 0 2 * D 0 2 + crossWeight G π 1 2 * D 1 2 := by
  unfold edgeSum crossWeight
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have aux : ∀ a b : Fin 3, (D a b + D b a) / 2 =
      (if s(a, b) = s(0, 1) then 1 else 0) * D 0 1 + (if s(a, b) = s(0, 2) then 1 else 0) * D 0 2 +
        (if s(a, b) = s(1, 2) then 1 else 0) * D 1 2 := by
    have h10 := hDs 1 0
    have h20 := hDs 2 0
    have h21 := hDs 2 1
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hD0, h10, h20, h21]
  induction e using Sym2.ind with
  | h u v =>
    simp only [Sym2.lift_mk, Sym2.map_mk]
    exact aux (π u) (π v)

omit [DecidableEq V] in
theorem exists_of_crossWeight_pos (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → Fin 3)
    {i j : Fin 3} (h : 0 < crossWeight G π i j) : ∃ u v, π u = i ∧ π v = j := by
  obtain ⟨e, he⟩ := Finset.card_pos.1 h
  rw [Finset.mem_filter] at he
  obtain ⟨-, he⟩ := he
  induction e using Sym2.ind with
  | h u v =>
    rw [Sym2.map_mk, Sym2.eq_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨u, v, h1, h2⟩
    · exact ⟨v, u, h2, h1⟩

theorem one_le_L (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) :
    1 ≤ L G := by
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.ind with
  | h u v =>
    have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.1 he
    let π : V → Fin 3 := fun t => if t = u then 1 else 0
    have h01 : 1 ≤ crossWeight G π 0 1 := by
      unfold crossWeight
      apply Finset.card_pos.2
      refine ⟨s(u, v), Finset.mem_filter.2 ⟨he, ?_⟩⟩
      simp [π, hadj.ne.symm, Sym2.eq_swap]
    have hz : ∀ j : Fin 3, crossWeight G π j 2 = 0 := by
      intro j
      unfold crossWeight
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _
      induction e using Sym2.ind with
      | h a b =>
        simp only [π, Sym2.map_mk, Sym2.eq_iff]
        split_ifs <;> simp
    have := le_L G π
    rw [hz 0, hz 1] at this
    simp only [Nat.cast_zero] at this
    rw [ω_x_zero_zero _ (Nat.cast_nonneg _)] at this
    exact le_trans (by exact_mod_cast h01) this

/-! ### `C(d)` -/

theorem Cq_le_of_forall [Nonempty V] {d : V → V → ℝ} {B : ℝ}
    (h : ∀ w ∈ probVec V, 2 * ∑ u, ∑ v, w u * w v * d u v ≤ B) : Cq d ≤ B := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hw : (fun v => if v = v₀ then (1 : ℝ) else 0) ∈ probVec V := by
    refine ⟨fun v => ?_, ?_⟩
    · show 0 ≤ (if v = v₀ then (1 : ℝ) else 0)
      split_ifs <;> norm_num
    · simp
  unfold Cq
  have hne : ((fun w : V → ℝ => ∑ u, ∑ v, w u * w v * d u v) '' probVec V).Nonempty :=
    ⟨_, ⟨_, hw, rfl⟩⟩
  have : sSup ((fun w : V → ℝ => ∑ u, ∑ v, w u * w v * d u v) '' probVec V) ≤ B / 2 :=
    csSup_le hne (by rintro _ ⟨w, hw, rfl⟩; linarith [h w hw])
  linarith

/-! ### Tripods -/

/-- Tripod distances: classes `i ≠ j` at distance `α i + α j`. -/
noncomputable def tD (α : Fin 3 → ℝ) (i j : Fin 3) : ℝ := if i = j then 0 else α i + α j

theorem tripod_quad (α Λ m : Fin 3 → ℝ) (h : ℝ) (hR : ∀ i, 2 * α i * Λ i = α i - h)
    (hS : Λ 0 + Λ 1 + Λ 2 = 1) (hT : m 0 + m 1 + m 2 = 1) :
    (α 0 + α 1 + α 2 - h) - 4 * (m 0 * m 1 * (α 0 + α 1) + m 0 * m 2 * (α 0 + α 2) +
      m 1 * m 2 * (α 1 + α 2)) =
    4 * (α 0 * (m 0 - Λ 0) ^ 2 + α 1 * (m 1 - Λ 1) ^ 2 + α 2 * (m 2 - Λ 2) ^ 2) := by
  linear_combination (4 * m 0 - 1 - 2 * Λ 0) * hR 0 + (4 * m 1 - 1 - 2 * Λ 1) * hR 1 +
    (4 * m 2 - 1 - 2 * Λ 2) * hR 2 - 4 * (α 0 * m 0 + α 1 * m 1 + α 2 * m 2 + h) * hT +
    2 * h * hS

omit [DecidableEq V] in
theorem two_sum_tD (π : V → Fin 3) (w : V → ℝ) (α : Fin 3 → ℝ) :
    2 * ∑ u, ∑ v, w u * w v * tD α (π u) (π v) =
      4 * (mass π w 0 * mass π w 1 * (α 0 + α 1) + mass π w 0 * mass π w 2 * (α 0 + α 2) +
        mass π w 1 * mass π w 2 * (α 1 + α 2)) := by
  rw [sum_classes]
  simp only [Fin.sum_univ_three, tD]
  simp only [Fin.reduceEq, ite_true, ite_false]
  ring

omit [DecidableEq V] in
/-- Upper bound `C(d) ≤ α₀ + α₁ + α₂ − h` for tripod distances with nonnegative legs. -/
theorem Cq_tD_le [Nonempty V] (π : V → Fin 3) (α Λ : Fin 3 → ℝ) (h : ℝ) (hα : ∀ i, 0 ≤ α i)
    (hR : ∀ i, 2 * α i * Λ i = α i - h) (hS : Λ 0 + Λ 1 + Λ 2 = 1) :
    Cq (fun u v => tD α (π u) (π v)) ≤ α 0 + α 1 + α 2 - h := by
  classical
  refine Cq_le_of_forall fun w hw => ?_
  rw [two_sum_tD]
  have hT : mass π w 0 + mass π w 1 + mass π w 2 = 1 := by rw [sum_mass]; exact hw.2
  have key := tripod_quad α Λ (mass π w) h hR hS hT
  have : 0 ≤ 4 * (α 0 * (mass π w 0 - Λ 0) ^ 2 + α 1 * (mass π w 1 - Λ 1) ^ 2 +
      α 2 * (mass π w 2 - Λ 2) ^ 2) := by
    have := hα 0; have := hα 1; have := hα 2
    positivity
  linarith

theorem tripod_mem (α : Fin 3 → ℝ) (hα : ∀ i, 0 ≤ α i) (i : Fin 3) :
    α i ∈ Icc (0 : ℝ) (∑ j, α j) :=
  ⟨hα i, Finset.single_le_sum (fun j _ => hα j) (Finset.mem_univ i)⟩

/-- The tripod point of class `i`: distance `α i` on leg `i`. -/
noncomputable def tripodPt (α : Fin 3 → ℝ) (hα : ∀ i, 0 ≤ α i) (i : Fin 3) :
    metricStar 3 (∑ j, α j) :=
  starPt i (α i) (tripod_mem α hα i)

theorem dist_tripodPt (α : Fin 3 → ℝ) (hα : ∀ i, 0 ≤ α i) (i j : Fin 3) :
    dist (tripodPt α hα i) (tripodPt α hα j) = tD α i j := by
  unfold tripodPt tD
  rw [dist_starPt']
  split_ifs with h
  · rw [h, sub_self, abs_zero]
  · rfl

omit [Fintype V] [DecidableEq V] in
theorem isPseudometric_tD (π : V → Fin 3) (α : Fin 3 → ℝ) (hα : ∀ i, 0 ≤ α i) :
    IsPseudometric (fun u v => tD α (π u) (π v)) := by
  have e : (fun u v => tD α (π u) (π v)) =
      fun u v => dist (tripodPt α hα (π u)) (tripodPt α hα (π v)) := by
    funext u v; rw [dist_tripodPt]
  rw [e]
  exact ⟨fun _ => dist_self _, fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩

omit [DecidableEq V] in
theorem edgeSum_tD (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → Fin 3) (α : Fin 3 → ℝ) :
    edgeSum G (fun u v => tD α (π u) (π v)) = crossWeight G π 0 1 * (α 0 + α 1) +
      crossWeight G π 0 2 * (α 0 + α 2) + crossWeight G π 1 2 * (α 1 + α 2) := by
  rw [edgeSum_classes G π (tD α) (fun i => by simp [tD]) (fun i j => by
    unfold tD
    by_cases h : i = j
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; ring)]
  simp [tD]

/-- Degenerate case: one class at distance `1` from the others; `C(d) = 1`. -/
theorem Cq_single (π : V → Fin 3) (i : Fin 3) {u v : V} (hu : π u = i) (hv : π v ≠ i) :
    Cq (fun a b => tD (fun j => if j = i then 1 else 0) (π a) (π b)) = 1 := by
  have hα : ∀ j, (0 : ℝ) ≤ (fun j => if j = i then (1 : ℝ) else 0) j := fun j => by
    simp only; split_ifs <;> norm_num
  have : Nonempty V := ⟨u⟩
  apply le_antisymm
  · refine Cq_le_of_forall fun w hw => ?_
    rw [two_sum_tD]
    have hT : mass π w 0 + mass π w 1 + mass π w 2 = 1 := by rw [sum_mass]; exact hw.2
    have h0 := mass_nonneg π hw.1 0
    have h1 := mass_nonneg π hw.1 1
    have h2 := mass_nonneg π hw.1 2
    fin_cases i <;> simp <;>
      nlinarith [sq_nonneg (2 * mass π w 0 - 1), sq_nonneg (2 * mass π w 1 - 1),
        sq_nonneg (2 * mass π w 2 - 1)]
  · have h := dist_le_Cq (isPseudometric_tD π _ hα) u v
    have e : tD (fun j => if j = i then (1 : ℝ) else 0) (π u) (π v) = 1 := by
      unfold tD
      rw [hu]
      simp [hv, Ne.symm hv]
    rw [e] at h
    exact h

theorem generic_sorted {A B C : ℝ} (hC : 0 ≤ C) (hCB : C ≤ B) (hBA : B ≤ A)
    (h : (A + B) * C > A * B) :
    0 < C ∧ 0 < A * B + A * C - B * C ∧ 0 < A * B + B * C - A * C ∧ 0 < A * C + B * C - A * B := by
  have hC' : 0 < C := by
    by_contra hc
    push Not at hc
    have : C = 0 := le_antisymm hc hC
    subst this
    nlinarith [mul_nonneg (hCB.trans hBA) hCB]
  have hB : 0 < B := lt_of_lt_of_le hC' hCB
  have hA : 0 < A := lt_of_lt_of_le hB hBA
  refine ⟨hC', ?_, ?_, by linarith⟩
  · nlinarith [mul_pos hA hB, mul_nonneg hC (sub_nonneg.2 hBA)]
  · nlinarith [mul_pos hA hB, mul_nonneg (sub_nonneg.2 hCB) hA.le, mul_pos hC' hC']

/-- Positivity facts in the generic case of Definition 8.1. -/
theorem omega_generic_facts {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : (max x (max y z) + (x + y + z - max x (max y z) - min x (min y z))) * min x (min y z) >
      max x (max y z) * (x + y + z - max x (max y z) - min x (min y z))) :
    0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < y * z + z * x - x * y ∧ 0 < x * y + y * z - z * x ∧
      0 < x * y + z * x - y * z := by
  rcases le_total x y with hxy | hxy <;> rcases le_total y z with hyz | hyz <;>
    rcases le_total x z with hxz | hxz <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, hxy, hyz, hxz] at h <;>
    · obtain ⟨hC, h1, h2, h3⟩ := generic_sorted (by linarith) (by linarith) (by linarith) h
      first
        | exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
        | (have hyx : y = x := by linarith
           have hzx : z = x := by linarith
           subst hyx hzx
           exact ⟨by linarith, by linarith, by linarith, by nlinarith, by nlinarith, by nlinarith⟩)

/-- **Lemma 8.5** (tripod configurations). -/
theorem lemma_8_5 : Lemma_8_5 := by
  intro V _ _ G _ hE π hπ
  have hL1 : 1 ≤ L G := one_le_L G hE
  -- it suffices to find legs `α` (the configuration factors through `π`)
  suffices H : ∃ (α : Fin 3 → ℝ) (hα : ∀ i, 0 ≤ α i),
      edgeSum G (fun u v => tD α (π u) (π v)) = L G * Cq (fun u v => tD α (π u) (π v)) ∧
      0 < L G * Cq (fun u v => tD α (π u) (π v)) by
    obtain ⟨α, hα, h1, h2⟩ := H
    have e : (fun u v => dist (tripodPt α hα (π u)) (tripodPt α hα (π v))) =
        fun u v => tD α (π u) (π v) := by
      funext u v; rw [dist_tripodPt]
    refine ⟨metricStar 3 (∑ j, α j), inferInstance, metricStar_isRTree _ _,
      fun v => tripodPt α hα (π v), fun u v huv => ?_, ?_, ?_⟩
    · show tripodPt α hα (π u) = tripodPt α hα (π v)
      rw [huv]
    · rw [e]; exact h1
    · rw [e]; exact h2
  set x : ℝ := (crossWeight G π 0 1 : ℝ) with hxdef
  set y : ℝ := (crossWeight G π 0 2 : ℝ) with hydef
  set z : ℝ := (crossWeight G π 1 2 : ℝ) with hzdef
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := Nat.cast_nonneg _
  have hz0 : 0 ≤ z := Nat.cast_nonneg _
  have hω := hπ
  simp only [ω] at hω
  split_ifs at hω with hcase
  · -- generic case
    obtain ⟨hx, hy, hz, hP0, hP1, hP2⟩ := omega_generic_facts hx0 hy0 hz0 hcase
    set s := x * y + y * z + z * x with hs
    have hs0 : 0 < s := by positivity
    set P0 := y * z + z * x - x * y with hP0def
    set P1 := x * y + y * z - z * x with hP1def
    set P2 := x * y + z * x - y * z with hP2def
    let α : Fin 3 → ℝ := ![1 / P0, 1 / P1, 1 / P2]
    let Λ : Fin 3 → ℝ := ![x * y / s, z * x / s, y * z / s]
    have hα : ∀ i, 0 ≤ α i := by
      intro i; fin_cases i <;> simp [α] <;> positivity
    have hR : ∀ i, 2 * α i * Λ i = α i - 1 / s := by
      intro i
      fin_cases i <;> simp only [α, Λ] <;> simp <;> field_simp <;> ring
    have hS : Λ 0 + Λ 1 + Λ 2 = 1 := by
      simp only [Λ]; simp; field_simp; ring
    -- class representatives
    obtain ⟨v0, v1, hv0, hv1⟩ := exists_of_crossWeight_pos G π (i := 0) (j := 1)
      (by have := hx; rw [hxdef] at this; exact_mod_cast this)
    obtain ⟨-, v2, -, hv2⟩ := exists_of_crossWeight_pos G π (i := 1) (j := 2)
      (by have := hz; rw [hzdef] at this; exact_mod_cast this)
    have : Nonempty V := ⟨v0⟩
    have hC : Cq (fun u v => tD α (π u) (π v)) = α 0 + α 1 + α 2 - 1 / s := by
      apply le_antisymm (Cq_tD_le π α Λ (1 / s) hα hR hS)
      let w : V → ℝ := fun u => (if u = v0 then Λ 0 else 0) + (if u = v1 then Λ 1 else 0) +
        (if u = v2 then Λ 2 else 0)
      have hΛ : ∀ i, 0 ≤ Λ i := by
        intro i; fin_cases i <;> simp [Λ] <;> positivity
      have hw : w ∈ probVec V := by
        refine ⟨fun u => ?_, ?_⟩
        · have := hΛ 0; have := hΛ 1; have := hΛ 2
          simp only [w]; split_ifs <;> linarith
        · simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          exact hS
      have hm : ∀ j, mass π w j = Λ j := by
        intro j
        simp only [mass, w, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter,
          Finset.mem_univ, true_and, hv0, hv1, hv2]
        fin_cases j <;> simp
      have h := le_Cq (fun u v => tD α (π u) (π v)) hw
      rw [two_sum_tD, hm, hm, hm] at h
      have key := tripod_quad α Λ Λ (1 / s) hR hS hS
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero] at key
      linarith
    refine ⟨α, hα, ?_, ?_⟩
    · rw [edgeSum_tD, hC, ← hω]
      simp only [α]
      simp
      field_simp
      ring
    · rw [← hω, hC]
      have h0 : 1 / s < 1 / P0 := one_div_lt_one_div_of_lt hP0 (by nlinarith [mul_pos hx hy])
      have : 0 < α 0 + α 1 + α 2 - 1 / s := by
        have h1 : 0 < 1 / P1 := one_div_pos.2 hP1
        have h2 : 0 < 1 / P2 := one_div_pos.2 hP2
        show 0 < 1 / P0 + 1 / P1 + 1 / P2 - 1 / s
        linarith
      have : 0 < (x * y + y * z + z * x) ^ 2 / (4 * x * y * z) := by positivity
      positivity
  · -- degenerate case: `L = x + y + z − min`, one class against the other two
    have hω' : x + y + z - min x (min y z) = L G := by rw [← hω]; ring
    have finish : ∀ i : Fin 3, ∀ u v : V, π u = i → π v ≠ i →
        edgeSum G (fun a b => tD (fun j => if j = i then (1 : ℝ) else 0) (π a) (π b)) = L G →
        ∃ (α : Fin 3 → ℝ) (_ : ∀ i, 0 ≤ α i),
          edgeSum G (fun u v => tD α (π u) (π v)) = L G * Cq (fun u v => tD α (π u) (π v)) ∧
          0 < L G * Cq (fun u v => tD α (π u) (π v)) := by
      intro i u v hu hv he
      refine ⟨fun j => if j = i then 1 else 0, fun j => by simp only; split_ifs <;> norm_num,
        ?_, ?_⟩
      · rw [Cq_single π i hu hv, mul_one]; exact he
      · rw [Cq_single π i hu hv, mul_one]; linarith
    have hxN : 0 < x → 0 < crossWeight G π 0 1 := fun h => by rw [hxdef] at h; exact_mod_cast h
    have hyN : 0 < y → 0 < crossWeight G π 0 2 := fun h => by rw [hydef] at h; exact_mod_cast h
    have hzN : 0 < z → 0 < crossWeight G π 1 2 := fun h => by rw [hzdef] at h; exact_mod_cast h
    have e0 : x + y = L G → edgeSum G (fun a b =>
        tD (fun j => if j = (0 : Fin 3) then (1 : ℝ) else 0) (π a) (π b)) = L G := fun h => by
      rw [edgeSum_tD]; simp only [Fin.reduceEq, ↓reduceIte]; linarith
    have e1 : x + z = L G → edgeSum G (fun a b =>
        tD (fun j => if j = (1 : Fin 3) then (1 : ℝ) else 0) (π a) (π b)) = L G := fun h => by
      rw [edgeSum_tD]; simp only [Fin.reduceEq, ↓reduceIte]; linarith
    have e2 : y + z = L G → edgeSum G (fun a b =>
        tD (fun j => if j = (2 : Fin 3) then (1 : ℝ) else 0) (π a) (π b)) = L G := fun h => by
      rw [edgeSum_tD]; simp only [Fin.reduceEq, ↓reduceIte]; linarith
    have case2 : y + z = L G → ∃ (α : Fin 3 → ℝ) (_ : ∀ i, 0 ≤ α i),
        edgeSum G (fun u v => tD α (π u) (π v)) = L G * Cq (fun u v => tD α (π u) (π v)) ∧
        0 < L G * Cq (fun u v => tD α (π u) (π v)) := fun h => by
      rcases lt_or_ge 0 y with hy | hy
      · obtain ⟨u', v', hu', hv'⟩ := exists_of_crossWeight_pos G π (hyN hy)
        exact finish 2 v' u' hv' (by rw [hu']; decide) (e2 h)
      · obtain ⟨u', v', hu', hv'⟩ := exists_of_crossWeight_pos G π (hzN (by linarith))
        exact finish 2 v' u' hv' (by rw [hu']; decide) (e2 h)
    rcases min_choice y z with hm1 | hm1 <;> rcases min_choice x (min y z) with hm2 | hm2
    · exact case2 (by rw [hm2] at hω'; linarith)
    · -- min = y: class 1
      rw [hm2, hm1] at hω'
      rcases lt_or_ge 0 x with hx | hx
      · obtain ⟨u', v', hu', hv'⟩ := exists_of_crossWeight_pos G π (hxN hx)
        exact finish 1 v' u' hv' (by rw [hu']; decide) (e1 (by linarith))
      · obtain ⟨u', v', hu', hv'⟩ := exists_of_crossWeight_pos G π (hzN (by linarith))
        exact finish 1 u' v' hu' (by rw [hv']; decide) (e1 (by linarith))
    · exact case2 (by rw [hm2] at hω'; linarith)
    · -- min = z: class 0
      rw [hm2, hm1] at hω'
      rcases lt_or_ge 0 x with hx | hx
      · obtain ⟨u', v', hu', hv'⟩ := exists_of_crossWeight_pos G π (hxN hx)
        exact finish 0 u' v' hu' (by rw [hv']; decide) (e0 (by linarith))
      · obtain ⟨u', v', hu', hv'⟩ := exists_of_crossWeight_pos G π (hyN (by linarith))
        exact finish 0 u' v' hu' (by rw [hv']; decide) (e0 (by linarith))

/-- **Theorem 8.12 (ii)**: `L(C̄_{2m+1}) = L_m` for `m = 3, 4, 5, 6, 7`. -/
theorem theorem_8_11_ii : Theorem_8_11_ii := by
  intro m hm
  have hm2 : 2 ≤ m := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
  apply le_antisymm
  · obtain ⟨π, -, hπ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun π : Fin (2 * m + 1) → Fin 3 => ω (crossWeight (cycleCompl (2 * m + 1)) π 0 1)
        (crossWeight (cycleCompl (2 * m + 1)) π 0 2) (crossWeight (cycleCompl (2 * m + 1)) π 1 2))
    have hE : (cycleCompl (2 * m + 1)).edgeFinset.Nonempty := by
      refine ⟨s(⟨0, by omega⟩, ⟨2, by omega⟩), ?_⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, cycleCompl_adj_iff]
      refine ⟨by simp, ?_, ?_⟩
      · show (0 + 1) % (2 * m + 1) ≠ 2
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · show (2 + 1) % (2 * m + 1) ≠ 0
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨Y, _, hT, x, -, hsum, hpos⟩ := lemma_8_5 _ _ hE π hπ.symm
    have hY : IsCAT0 Y := RTree_CAT0_proof Y hT
    have hb := theorem_8_11_i m hm (fun u v => dist (x u) (x v))
      ⟨fun _ => dist_self _, fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩
      (fun a b c e => cat0_Ptolemaic Y hY (x a) (x b) (x c) (x e))
    rw [hsum] at hb
    have hL1 := one_le_L _ hE
    have hC : 0 < Cq (fun u v => dist (x u) (x v)) := by
      by_contra hc
      push Not at hc
      nlinarith
    exact le_of_mul_le_mul_right hb hC
  · have h := lemma_8_9 m hm2
    rw [← h.2.2]
    exact h.2.1

end CapsetPaper.PartII

end
