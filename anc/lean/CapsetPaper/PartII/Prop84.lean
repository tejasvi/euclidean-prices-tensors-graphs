module

public import CapsetPaper.PartII.SpectralTau
public import CapsetPaper.Tensor.GraphLemmas

/-!
# Proposition 8.4 (upper bound `τ ≤ κ`, `τ ≤ κ_m`)

* `SpectralPoint.isPseudometric_d`: wire prices form a pseudometric (`E_ac ≤ E_ab ⊗ E_bc`).
* `log_graphTensor`, `exists_tau_eq`: `τ(G) = max_F ∑_E d_F` (Strassen's duality, 
  `strassenDuality`).
* `edgeSum_le_kappaOver`: `∑_E d ≤ κ C(d)` for every nonzero `d` of the class.
* `prop_8_4 : Proposition_8_4`.
-/

@[expose] public section

namespace CapsetPaper

open Tensor NNReal PartII

universe u

variable {K : Type u} [Field K]

namespace SpectralPoint

variable {J : Type} [Fintype J] [DecidableEq J]

theorem one_le_wire [Nonempty J] (F : SpectralPoint K J) (e : Sym2 J) :
    (1 : ℝ) ≤ (F (wire e 2) : ℝ) := by
  exact_mod_cast F.one_le_of_nonzero (wire_nonzero e)

theorem d_nonneg [Nonempty J] (F : SpectralPoint K J) (a b : J) : 0 ≤ F.d a b :=
  Real.logb_nonneg (by norm_num) (F.one_le_wire _)

theorem d_comm (F : SpectralPoint K J) (a b : J) : F.d a b = F.d b a := by
  unfold d; rw [Sym2.eq_swap]

theorem wire_self_le_unit (a : J) : (wire s(a, a) 2 : Tensor K J) ≤ unit 1 := by
  classical
  refine le_unit_of_hasDecomp ⟨fun _ _ _ => 1, fun (i : (j : J) → Fin (if j ∈ s(a, a) then 2 else 1)) =>
    ?_⟩
  show ∑ s : Fin 2, ∏ j, (if j ∈ s(a, a) then (if (i j).val = s.val then (1 : K) else 0) else 1) =
    ∑ _s : Fin 1, ∏ _j : J, (1 : K)
  have hmem : ∀ j, j ∈ s(a, a) ↔ j = a := fun j => by simp
  simp_rw [hmem]
  simp only [Fintype.prod_ite_eq', Finset.prod_const_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, one_smul]
  have hi : (i a).val < 2 := by have := (i a).2; simp at this; omega
  rw [Fin.sum_univ_two]
  interval_cases (i a).val <;> simp

theorem d_self [Nonempty J] (F : SpectralPoint K J) (a : J) : F.d a a = 0 := by
  have h : F (wire s(a, a) 2) = 1 := by
    rw [F.eq_of_restrEq ⟨wire_self_le_unit a, unit_one_le (wire_nonzero _)⟩, F.map_unit_one]
  unfold d price; rw [h]; simp

theorem d_triangle [Nonempty J] (F : SpectralPoint K J) (a b c : J) :
    F.d a c ≤ F.d a b + F.d b c := by
  by_cases hab : a = b
  · subst hab; rw [F.d_self]; simp
  by_cases hbc : b = c
  · subst hbc; rw [F.d_self]; simp
  by_cases hac : a = c
  · subst hac; rw [F.d_self]; exact add_nonneg (F.d_nonneg _ _) (F.d_nonneg _ _)
  have h := F.mono' _ _ (wire_le_tmul (K := K) hab hbc hac)
  rw [F.map_tmul'] at h
  have h' : (F (wire s(a, c) 2) : ℝ) ≤ (F (wire s(a, b) 2) : ℝ) * (F (wire s(b, c) 2) : ℝ) := by
    exact_mod_cast h
  have p1 := F.one_le_wire s(a, b)
  have p2 := F.one_le_wire s(b, c)
  have p3 := F.one_le_wire s(a, c)
  unfold d price
  rw [← Real.logb_mul (by positivity) (by positivity)]
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) h'

theorem isPseudometric_d [Nonempty J] (F : SpectralPoint K J) :
    IsPseudometric (fun u v => F.d u v) :=
  ⟨F.d_self, F.d_comm, F.d_triangle⟩

end SpectralPoint

variable {V : Type} [Fintype V] [DecidableEq V]

theorem edgeSum_d (F : SpectralPoint K V) (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeSum G (fun u v => F.d u v) = ∑ e ∈ G.edgeFinset, F.dSym e := by
  unfold edgeSum
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | h u v =>
    simp only [Sym2.lift_mk]
    rw [F.d_comm v u]
    unfold SpectralPoint.dSym SpectralPoint.d
    ring

omit [DecidableEq V] in
theorem sum_edgeSet_eq (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → ℝ) :
    ∑ e : G.edgeSet, f e.1 = ∑ e ∈ G.edgeFinset, f e := by
  rw [Finset.sum_subtype G.edgeFinset (p := (· ∈ G.edgeSet))
    (fun e => SimpleGraph.mem_edgeFinset) f]

/-- `log₂ F(T(G,2)) = ∑_E d_F`. -/
theorem log_graphTensor [Nonempty V] (F : SpectralPoint K V) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Real.logb 2 (F (graphTensor K G 2) : ℝ) = edgeSum G (fun u v => F.d u v) := by
  unfold graphTensor
  rw [F.map_bigTmul, NNReal.coe_prod,
    Real.logb_prod _ _ (fun e _ => ne_of_gt (lt_of_lt_of_le one_pos (F.one_le_wire e.1))),
    edgeSum_d]
  exact sum_edgeSet_eq G (fun e => F.dSym e)

/-- `τ(G) = max_F ∑_E d_F` (attained). -/
theorem exists_tau_eq (h2 : 2 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ F : SpectralPoint K V, tau K G = edgeSum G (fun u v => F.d u v) := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨⟨F, hF⟩, -⟩ := strassenDuality K V h2 (graphTensor K G 2)
  refine ⟨F, ?_⟩
  unfold tau
  rw [← hF, log_graphTensor]

/-- `∑_E d_F ≤ τ(G)` for every spectral point. -/
theorem edgeSum_d_le_tau (h2 : 2 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : SpectralPoint K V) : edgeSum G (fun u v => F.d u v) ≤ tau K G := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨-, hub⟩ := strassenDuality K V h2 (graphTensor K G 2)
  have h1 := hub ⟨F, rfl⟩
  rw [← log_graphTensor]
  unfold tau
  exact Real.logb_le_logb_of_le (by norm_num)
    (by exact_mod_cast lt_of_lt_of_le one_pos (F.one_le_of_nonzero (graphTensor_nonzero K G
      (show 1 ≤ 2 by norm_num)))) h1

/-- Graphs on at most one vertex have `τ ≤ 0`. -/
theorem tau_nonpos_of_card (h : Fintype.card V ≤ 1) (G : SimpleGraph V) [DecidableRel G.Adj] :
    tau K G ≤ 0 := by
  have hE : IsEmpty G.edgeSet := ⟨fun ⟨e, he⟩ => by
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := G.ne_of_adj he
      exact hab (Fintype.card_le_one_iff.1 h a b)⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · have h1 : (graphTensor K G 2).asymptoticRank = 1 :=
      Tensor.asymptoticRank_eq_one_of_isEmpty K _ (fun i => by
        show ∏ e : G.edgeSet, _ = 1
        exact Finset.prod_of_isEmpty _)
    simp [tau, h1]
  unfold tau
  set T := graphTensor K G 2
  have hdec : HasDecomp (T.tpow 1) 1 := ⟨fun _ _ _ => 1, fun i => by
    show (∏ k : Fin 1, T.coeff (fun j => i j k)) = ∑ _s : Fin 1, ∏ _j : V, (1 : K)
    simp only [Finset.prod_const_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      one_smul, Fin.prod_univ_one]
    show ∏ e : G.edgeSet, _ = 1
    exact Finset.prod_of_isEmpty _⟩
  have hR : T.asymptoticRank ≤ 1 := by
    have := Tensor.asymptoticRank_le_rpow T (m := 1) one_ne_zero
    have hr : ((T.tpow 1).rank : ℝ) ≤ 1 := by exact_mod_cast rank_le_of_hasDecomp hdec
    simp only [Nat.cast_one, inv_one, Real.rpow_one] at this
    linarith
  rcases (Tensor.asymptoticRank_nonneg T).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · have := Real.logb_le_logb_of_le (b := 2) (by norm_num) h0 hR
    simpa using this

/-- `κ` over a class of pseudometrics bounds `∑_E d / C(d)`. -/
theorem edgeSum_le_kappaOver (G : SimpleGraph V) [DecidableRel G.Adj]
    (cls : (V → V → ℝ) → Prop) (hcls : ∀ d, cls d → IsPseudometric d) {d : V → V → ℝ}
    (hd : cls d) : edgeSum G d ≤ kappaOver G cls * Cq d := by
  have hpm := hcls d hd
  have hC0 : 0 ≤ Cq d := Cq_nonneg hpm.nonneg
  have hE : edgeSum G d ≤ (G.edgeFinset.card : ℝ) * Cq d := by
    unfold edgeSum
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun e _ => ?_
    induction e using Sym2.ind with
    | h u v =>
      simp only [Sym2.lift_mk]
      rw [hpm.symm v u]
      linarith [dist_le_Cq hpm u v]
  have hbdd : BddAbove {r : ℝ | ∃ d : V → V → ℝ, cls d ∧ d ≠ 0 ∧ r = edgeSum G d / Cq d} := by
    refine ⟨G.edgeFinset.card, ?_⟩
    rintro _ ⟨d', hd', -, rfl⟩
    have hpm' := hcls d' hd'
    rcases (Cq_nonneg hpm'.nonneg).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]; positivity
    · rw [div_le_iff₀ h0]
      have := hE
      unfold edgeSum at this ⊢
      have hE' : edgeSum G d' ≤ (G.edgeFinset.card : ℝ) * Cq d' := by
        unfold edgeSum
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun e _ => ?_
        induction e using Sym2.ind with
        | h u v =>
          simp only [Sym2.lift_mk]
          rw [hpm'.symm v u]
          linarith [dist_le_Cq hpm' u v]
      exact hE'
  by_cases hd0 : d = 0
  · subst hd0
    have : edgeSum G (0 : V → V → ℝ) = 0 := by
      unfold edgeSum
      refine Finset.sum_eq_zero fun e _ => ?_
      induction e using Sym2.ind with
      | h u v => simp
    rw [this]
    have hk : 0 ≤ kappaOver G cls := by
      unfold kappaOver
      rcases Set.eq_empty_or_nonempty
          {r : ℝ | ∃ d : V → V → ℝ, cls d ∧ d ≠ 0 ∧ r = edgeSum G d / Cq d} with he | hne
      · rw [he, Real.sSup_empty]
      · obtain ⟨r, d', hd', hne', rfl⟩ := hne
        have hpm' := hcls d' hd'
        have hr : 0 ≤ edgeSum G d' / Cq d' := by
          apply div_nonneg _ (Cq_nonneg hpm'.nonneg)
          unfold edgeSum
          refine Finset.sum_nonneg fun e _ => ?_
          induction e using Sym2.ind with
          | h u v => simp only [Sym2.lift_mk]; linarith [hpm'.nonneg u v, hpm'.nonneg v u]
        exact le_trans hr (le_csSup hbdd ⟨d', hd', hne', rfl⟩)
    exact mul_nonneg hk hC0
  · have hCpos : 0 < Cq d := by
      obtain ⟨u, hu⟩ := Function.ne_iff.1 hd0
      obtain ⟨v, hv⟩ := Function.ne_iff.1 hu
      have h0 := hpm.nonneg u v
      have h1 := dist_le_Cq hpm u v
      simp only [Pi.zero_apply] at hv
      exact lt_of_lt_of_le (lt_of_le_of_ne h0 (Ne.symm hv)) h1
    have hle : edgeSum G d / Cq d ≤ kappaOver G cls := le_csSup hbdd ⟨d, hd, hd0, rfl⟩
    rwa [div_le_iff₀ hCpos] at hle

theorem kappaOver_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (cls : (V → V → ℝ) → Prop) (hcls : ∀ d, cls d → IsPseudometric d) :
    0 ≤ kappaOver G cls := by
  unfold kappaOver
  rcases Set.eq_empty_or_nonempty
      {r : ℝ | ∃ d : V → V → ℝ, cls d ∧ d ≠ 0 ∧ r = edgeSum G d / Cq d} with he | hne
  · rw [he, Real.sSup_empty]
  · obtain ⟨r, d', hd', hne', rfl⟩ := hne
    have hpm' := hcls d' hd'
    have hb := edgeSum_le_kappaOver G cls hcls hd'
    unfold kappaOver at hb
    by_contra hneg
    push Not at hneg
    have hE0 : 0 ≤ edgeSum G d' := by
      unfold edgeSum
      refine Finset.sum_nonneg fun e _ => ?_
      induction e using Sym2.ind with
      | h u v => simp only [Sym2.lift_mk]; linarith [hpm'.nonneg u v, hpm'.nonneg v u]
    have hCpos : 0 < Cq d' := by
      obtain ⟨u, hu⟩ := Function.ne_iff.1 hne'
      obtain ⟨v, hv⟩ := Function.ne_iff.1 hu
      have h0 := hpm'.nonneg u v
      have h1 := dist_le_Cq hpm' u v
      simp only [Pi.zero_apply] at hv
      exact lt_of_lt_of_le (lt_of_le_of_ne h0 (Ne.symm hv)) h1
    nlinarith

omit [Fintype V] [DecidableEq V] in
theorem isPseudometric_of_cat0Config {d : V → V → ℝ} (h : IsCAT0Config d) : IsPseudometric d := by
  obtain ⟨Y, _, -, x, hx⟩ := h
  have e : d = fun u v => dist (x u) (x v) := funext fun u => funext fun v => hx u v
  rw [e]
  exact ⟨fun _ => dist_self _, fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩

/-- (H1), (H5), (H6): `d_F` is induced by a configuration in a CAT(0) space. -/
theorem cat0Config_of_hyps (hcalc : H_calc K) (hgeod : H_geod K) (hcat : H_cat K)
    (F : SpectralPoint K V) : IsCAT0Config (fun u v => F.d u v) := by
  obtain ⟨Q, _, P, π, -, hπ, -⟩ := hcalc.2.2.2 V F
  obtain ⟨Z, _, P', e, hZc, hZu, he, -⟩ := hgeod.1 Q P
  have hZ : Geom.IsCAT0 Z := hcat Z ⟨P'⟩ hZc hZu.1
  refine ⟨Z, inferInstance, hZ, fun v => e (π v), fun u v => ?_⟩
  rw [he.dist_eq, hπ]

/-- **Proposition 8.4** (upper bound). -/
theorem prop_8_4 : PartII.Proposition_8_4.{u} := by
  refine ⟨?_, ?_⟩
  · intro K _ hcalc hgeod hcat hzhou V _ _ G _
    have hk := kappaOver_nonneg G IsCAT0Config (fun d hd => isPseudometric_of_cat0Config hd)
    by_cases h2 : 2 ≤ Fintype.card V
    · obtain ⟨F, hF⟩ := exists_tau_eq (K := K) h2 G
      rw [hF]
      have hb := edgeSum_le_kappaOver G IsCAT0Config
        (fun d hd => isPseudometric_of_cat0Config hd) (cat0Config_of_hyps hcalc hgeod hcat F)
      have hC := (hzhou V F).1
      unfold kappa
      nlinarith
    · push Not at h2
      exact le_trans (tau_nonpos_of_card (by omega) G) hk
  · intro K _ hzhou V _ _ G _
    have hk := kappaOver_nonneg G IsPseudometric (fun d hd => hd)
    by_cases h2 : 2 ≤ Fintype.card V
    · have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
      obtain ⟨F, hF⟩ := exists_tau_eq (K := K) h2 G
      rw [hF]
      have hb := edgeSum_le_kappaOver G IsPseudometric (fun d hd => hd) F.isPseudometric_d
      have hC := (hzhou V F).1
      unfold kappaM
      nlinarith
    · push Not at h2
      exact le_trans (tau_nonpos_of_card (by omega) G) hk

end CapsetPaper

end
