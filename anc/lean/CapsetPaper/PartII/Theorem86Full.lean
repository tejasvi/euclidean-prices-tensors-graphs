module

public import CapsetPaper.PartII.Theorem86
public import CapsetPaper.PartII.Lemma89
public import CapsetPaper.PartII.Box.Data.C5.Graph
public import CapsetPaper.PartII.Box.Data.G5.Graph
public import CapsetPaper.PartII.Box.Data.net.Graph
public import CapsetPaper.PartII.Box.Data.C5pend.Graph
public import CapsetPaper.PartII.Box.Data.triP3.Graph
public import CapsetPaper.PartII.Box.Data.G5pend.Graph
public import CapsetPaper.PartII.Box.Data.K1K4epend.Graph
public import CapsetPaper.PartII.Box.Data.K5pend.Graph
public import CapsetPaper.PartII.Box.Data.bowtiepend.Graph
public import CapsetPaper.Metric.Proof.Ptolemy

/-!
# Theorem 8.6 (i)

* the second assertion (pseudometrics, graphs not in Table 5): `theorem_8_6_i_pseudometric`;
* the third assertion (Ptolemaic pseudometrics, the first nine graphs of Table 5): box certificates
  of `graphs/box6/`, `tab_ptolemaic`;
* the first assertion (CAT(0) configurations): from the other two (configurations in CAT(0) spaces
  are Ptolemaic,  `cat0_Ptolemaic`), except for `K₁ ∨ (K₃ ⊔ K₂)`, whose CAT(0) certificates
  are the hypothesis `K1K3K2_CAT0` of `theorem_8_6_i_of_K1K3K2` (checked last).
-/

@[expose] public section

namespace CapsetPaper.PartII

universe v

theorem L_ge_of_weights {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (π : Fin n → Fin 3)
    (a b c : ℕ) (ha : crossWeight G π 0 1 = a) (hb : crossWeight G π 0 2 = b)
    (hc : crossWeight G π 1 2 = c) : ((ωQ a b c : ℚ) : ℝ) ≤ L G := by
  have h := le_L G π
  rw [ha, hb, hc, ω_natCast] at h
  exact h

/-- A Ptolemaic bound with the true `L` transfers from a Table-5 graph to every isomorphic graph. -/
theorem tab_bound {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (c : ℚ)
    (hbox : ∀ d : Fin n → Fin n → ℝ, IsPseudometric d → IsPtolemaic d →
      edgeSum T d ≤ (c : ℝ) * Cq d) (hc : (c : ℝ) ≤ L T)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (φ : G ≃g T)
    (d : V → V → ℝ) (hd : IsPseudometric d) (hpt : IsPtolemaic d) :
    edgeSum G d ≤ L G * Cq d := by
  refine ineq_of_iso φ ?_
  have h := hbox (fun x y => d (φ.symm x) (φ.symm y)) (hd.comp _) (hpt.comp _)
  exact h.trans (mul_le_mul_of_nonneg_right hc (Cq_nonneg (hd.comp φ.symm).nonneg))

theorem w_tabC5 : ((49 / 12 : ℚ) : ℝ) ≤ L tabC5 := by
  have := L_ge_of_weights tabC5 ![0, 0, 1, 2, 1] 3 1 1
    (by rw [crossWeight_eq_sum]; decide) (by rw [crossWeight_eq_sum]; decide)
    (by rw [crossWeight_eq_sum]; decide)
  have hv : ωQ ((3 : ℕ) : ℚ) ((1 : ℕ) : ℚ) ((1 : ℕ) : ℚ) = 49 / 12 := by
    norm_num [ωQ]
  rwa [hv] at this

theorem w_tabG5 : ((49 / 12 : ℚ) : ℝ) ≤ L tabG5 := by
  have := L_ge_of_weights tabG5 ![0, 1, 0, 2, 1] 3 1 1
    (by rw [crossWeight_eq_sum]; decide) (by rw [crossWeight_eq_sum]; decide)
    (by rw [crossWeight_eq_sum]; decide)
  have hv : ωQ ((3 : ℕ) : ℚ) ((1 : ℕ) : ℚ) ((1 : ℕ) : ℚ) = 49 / 12 := by
    norm_num [ωQ]
  rwa [hv] at this

theorem w_tabNet : ((5 : ℚ) : ℝ) ≤ L tabNet := by
  have := L_ge_of_weights tabNet ![0, 0, 1, 0, 1, 1] 5 0 0
    (by rw [crossWeight_eq_sum]; decide) (by rw [crossWeight_eq_sum]; decide)
    (by rw [crossWeight_eq_sum]; decide)
  have hv : ωQ ((5 : ℕ) : ℚ) ((0 : ℕ) : ℚ) ((0 : ℕ) : ℚ) = 5 := by
    norm_num [ωQ]
  rwa [hv] at this

theorem w_tabC5pend : ((81 / 16 : ℚ) : ℝ) ≤ L tabC5pend := by
  have := L_ge_of_weights tabC5pend ![0, 0, 1, 2, 1, 1] 4 1 1
    (by rw [crossWeight_eq_sum]; decide) (by rw [crossWeight_eq_sum]; decide)
    (by rw [crossWeight_eq_sum]; decide)
  have hv : ωQ ((4 : ℕ) : ℚ) ((1 : ℕ) : ℚ) ((1 : ℕ) : ℚ) = 81 / 16 := by
    norm_num [ωQ]
  rwa [hv] at this

theorem w_tabTriP3 : ((81 / 16 : ℚ) : ℝ) ≤ L tabTriP3 := by
  have := L_ge_of_weights tabTriP3 ![0, 0, 1, 2, 1, 1] 4 1 1
    (by rw [crossWeight_eq_sum]; decide) (by rw [crossWeight_eq_sum]; decide)
    (by rw [crossWeight_eq_sum]; decide)
  have hv : ωQ ((4 : ℕ) : ℚ) ((1 : ℕ) : ℚ) ((1 : ℕ) : ℚ) = 81 / 16 := by
    norm_num [ωQ]
  rwa [hv] at this

theorem w_tabG5pend : ((81 / 16 : ℚ) : ℝ) ≤ L tabG5pend := by
  have := L_ge_of_weights tabG5pend ![0, 1, 0, 2, 1, 1] 4 1 1
    (by rw [crossWeight_eq_sum]; decide) (by rw [crossWeight_eq_sum]; decide)
    (by rw [crossWeight_eq_sum]; decide)
  have hv : ωQ ((4 : ℕ) : ℚ) ((1 : ℕ) : ℚ) ((1 : ℕ) : ℚ) = 81 / 16 := by
    norm_num [ωQ]
  rwa [hv] at this

theorem w_tabBowtiePend : ((16 / 3 : ℚ) : ℝ) ≤ L tabBowtiePend := by
  have := L_ge_of_weights tabBowtiePend ![0, 1, 0, 2, 2, 1] 3 2 2
    (by rw [crossWeight_eq_sum]; decide) (by rw [crossWeight_eq_sum]; decide)
    (by rw [crossWeight_eq_sum]; decide)
  have hv : ωQ ((3 : ℕ) : ℚ) ((2 : ℕ) : ℚ) ((2 : ℕ) : ℚ) = 16 / 3 := by
    norm_num [ωQ]
  rwa [hv] at this

theorem w_tabK1K4ePend : ((36 / 5 : ℚ) : ℝ) ≤ L tabK1K4ePend := by
  have := L_ge_of_weights tabK1K4ePend ![0, 0, 1, 2, 2, 2] 2 5 2
    (by rw [crossWeight_eq_sum]; decide) (by rw [crossWeight_eq_sum]; decide)
    (by rw [crossWeight_eq_sum]; decide)
  have hv : ωQ ((2 : ℕ) : ℚ) ((5 : ℕ) : ℚ) ((2 : ℕ) : ℚ) = 36 / 5 := by
    norm_num [ωQ]
  rwa [hv] at this

theorem w_tabK5pend : ((36 / 5 : ℚ) : ℝ) ≤ L tabK5pend := by
  have := L_ge_of_weights tabK5pend ![0, 0, 1, 1, 2, 1] 5 2 2
    (by rw [crossWeight_eq_sum]; decide) (by rw [crossWeight_eq_sum]; decide)
    (by rw [crossWeight_eq_sum]; decide)
  have hv : ωQ ((5 : ℕ) : ℚ) ((2 : ℕ) : ℚ) ((2 : ℕ) : ℚ) = 36 / 5 := by
    norm_num [ωQ]
  rwa [hv] at this

/-- **Theorem 8.6(i), third assertion**: the graphs of Table 5 other than `K₁ ∨ (K₃ ⊔ K₂)` satisfy
`∑_E d ≤ L(G) C(d)` for every Ptolemaic pseudometric. -/
theorem tab_ptolemaic {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hT : InTable5 G) (hK : IsEmpty (G ≃g tabK1K3K2)) (d : V → V → ℝ)
    (hd : IsPseudometric d) (hpt : IsPtolemaic d) : edgeSum G d ≤ L G * Cq d := by
  unfold InTable5 at hT
  rcases hT with h | h | h | h | h | h | h | h | h | h
  · obtain ⟨φ⟩ := h
    exact tab_bound tabC5 _ Box.Data.C5.ptolemaic_bound
      (by rw [show (Box.Data.C5.Lc : ℚ) = 49 / 12 by rfl]; exact w_tabC5) G φ d hd hpt
  · obtain ⟨φ⟩ := h
    exact tab_bound tabG5 _ Box.Data.G5.ptolemaic_bound
      (by rw [show (Box.Data.G5.Lc : ℚ) = 49 / 12 by rfl]; exact w_tabG5) G φ d hd hpt
  · obtain ⟨φ⟩ := h
    exact tab_bound tabNet _ Box.Data.net.ptolemaic_bound
      (by rw [show (Box.Data.net.Lc : ℚ) = 5 by rfl]; exact w_tabNet) G φ d hd hpt
  · obtain ⟨φ⟩ := h
    exact tab_bound tabC5pend _ Box.Data.C5pend.ptolemaic_bound
      (by rw [show (Box.Data.C5pend.Lc : ℚ) = 81 / 16 by rfl]; exact w_tabC5pend) G φ d hd hpt
  · obtain ⟨φ⟩ := h
    exact tab_bound tabTriP3 _ Box.Data.triP3.ptolemaic_bound
      (by rw [show (Box.Data.triP3.Lc : ℚ) = 81 / 16 by rfl]; exact w_tabTriP3) G φ d hd hpt
  · obtain ⟨φ⟩ := h
    exact tab_bound tabG5pend _ Box.Data.G5pend.ptolemaic_bound
      (by rw [show (Box.Data.G5pend.Lc : ℚ) = 81 / 16 by rfl]; exact w_tabG5pend) G φ d hd hpt
  · obtain ⟨φ⟩ := h
    exact tab_bound tabBowtiePend _ Box.Data.bowtiepend.ptolemaic_bound
      (by rw [show (Box.Data.bowtiepend.Lc : ℚ) = 16 / 3 by rfl]; exact w_tabBowtiePend) G φ d hd
        hpt
  · obtain ⟨φ⟩ := h
    exact tab_bound tabK1K4ePend _ Box.Data.K1K4epend.ptolemaic_bound
      (by rw [show (Box.Data.K1K4epend.Lc : ℚ) = 36 / 5 by rfl]; exact w_tabK1K4ePend) G φ d hd
        hpt
  · obtain ⟨φ⟩ := h
    exact tab_bound tabK5pend _ Box.Data.K5pend.ptolemaic_bound
      (by rw [show (Box.Data.K5pend.Lc : ℚ) = 36 / 5 by rfl]; exact w_tabK5pend) G φ d hd hpt
  · obtain ⟨φ⟩ := h
    exact (hK.false φ).elim

/-- The CAT(0) statement for `K₁ ∨ (K₃ ⊔ K₂)` (to be supplied by its CAT(0) certificates). -/
def K1K3K2_CAT0 : Prop :=
  ∀ (Y : Type v) [MetricSpace Y], Geom.IsCAT0 Y → ∀ x : Fin 6 → Y,
    edgeSum tabK1K3K2 (fun u v => dist (x u) (x v)) ≤
      L tabK1K3K2 * Cq (fun u v => dist (x u) (x v))

theorem dist_pseudometric {X Y : Type*} [MetricSpace Y] (x : X → Y) :
    IsPseudometric (fun u v => dist (x u) (x v)) :=
  ⟨fun _ => dist_self _, fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩

/-- **Theorem 8.6 (i)**, given the CAT(0) certificates of `K₁ ∨ (K₃ ⊔ K₂)`. -/
theorem theorem_8_6_i_of_K1K3K2 (hK : K1K3K2_CAT0.{v}) : Theorem_8_6_i.{v} := by
  intro V _ _ G _ hG hV
  refine ⟨?_, theorem_8_6_i_pseudometric V G hG hV, tab_ptolemaic G⟩
  intro Y _ hY x
  have hpm := dist_pseudometric x
  by_cases hT : InTable5 G
  · by_cases hKK : Nonempty (G ≃g tabK1K3K2)
    · obtain ⟨φ⟩ := hKK
      refine ineq_of_iso φ ?_
      exact hK Y hY (fun i => x (φ.symm i))
    · have hpt : IsPtolemaic (fun u v => dist (x u) (x v)) := fun a b c e =>
        Geom.cat0_Ptolemaic Y hY (x a) (x b) (x c) (x e)
      exact tab_ptolemaic G hT (not_nonempty_iff.1 hKK) _ hpm hpt
  · exact theorem_8_6_i_pseudometric V G hG hV hT _ hpm

end CapsetPaper.PartII

end
