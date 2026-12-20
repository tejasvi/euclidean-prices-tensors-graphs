module

public import CapsetPaper.PartII.NegType.NegType
public import CapsetPaper.PartII.NegType.HRainbow
public import CapsetPaper.PartII.Colour.OmegaMono

/-!
# Remark 8.19 (Expanders) and immediate corollaries of Theorem 8.18

* `maxcut_le_SDP`, `L_le_SDP`: cut pseudometrics and 3-point tripod pseudometrics are of negative
  type, so Theorem 8.18 yields `maxcut(G) ≤ SDP(G)` and `L(G) ≤ SDP(G)` for every graph `G`.
* `half_edges_le_maxcut`: averaging over all cuts gives `|E(G)| / 2 ≤ maxcut(G)`.
* `maxcut_le_tau_direct`: `maxcut(G) ≤ τ(G)` over every field `K`, proved unconditionally via
  `proposition_8_20` applied to `H = K_2` and bipartite cut subgraphs.
* `kappaM_ge_two_thirds_of_triangleFree`: maximum-weighted-neighbourhood bound on triangle-free
  graphs gives `∑_{u∼v} w_u w_v ≤ 1/2`, so the `(2, 1)` metric certifies `(2/3) |E(G)| ≤ κ_m(G)`.
* `two_thirds_gt_ramanujan` and `remark_8_19`: spectral expander bound and strict separation
  `SDP(G) < κ_m(G)` on triangle-free `r`-regular Ramanujan graphs for `r ≥ 35`.
-/

@[expose] public section

namespace CapsetPaper.PartII.NegType

open Finset CapsetPaper CapsetPaper.Tensor CapsetPaper.PartII CapsetPaper.PartII.Colour

universe u

/-! ## `|E|/2 ≤ maxcut(G) ≤ SDP(G)` and `L(G) ≤ SDP(G)` -/

/-- Number of edges of `G` crossing the cut `(A, V \ A)`. -/
noncomputable def cutCard {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : ℕ := by
  classical
  exact (G.edgeFinset.filter (fun e => ∃ u ∈ A, ∃ v ∉ A, e = s(u, v))).card

theorem cutCard_le_maxcut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    cutCard G A ≤ maxcut G := by
  classical
  unfold maxcut cutCard
  exact Finset.le_sup (f := fun S : Finset V =>
    (G.edgeFinset.filter (fun e => ∃ u ∈ S, ∃ v ∉ S, e = s(u, v))).card) (Finset.mem_univ A)

theorem maxcut_le_iff {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℝ} (hr0 : 0 ≤ r) :
    (maxcut G : ℝ) ≤ r ↔ ∀ A : Finset V, (cutCard G A : ℝ) ≤ r := by
  classical
  constructor
  · intro h A
    exact le_trans (by exact_mod_cast cutCard_le_maxcut G A) h
  · intro h
    by_cases h0 : maxcut G = 0
    · rw [h0, Nat.cast_zero]; exact hr0
    · have hne : (Finset.univ : Finset (Finset V)).Nonempty := ⟨∅, Finset.mem_univ _⟩
      obtain ⟨A, -, hA⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset V)) hne
        (fun S : Finset V => (G.edgeFinset.filter (fun e => ∃ u ∈ S, ∃ v ∉ S, e = s(u, v))).card)
      have heq : maxcut G = cutCard G A := hA
      rw [heq]; exact h A

theorem SDP_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ SDP G := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · unfold SDP
    have he : {r : ℝ | ∃ y : V → V → ℝ, (∀ u, ∑ i : V, (y u i) ^ 2 = 1) ∧ r = sdpVal G y} = {0} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, _, rfl⟩; simp [sdpVal, Finset.eq_empty_of_isEmpty G.edgeFinset]
      · rintro rfl; exact ⟨fun u => isEmptyElim u, fun u => isEmptyElim u,
          by simp [sdpVal, Finset.eq_empty_of_isEmpty G.edgeFinset]⟩
    rw [he, csSup_singleton]
  · obtain ⟨v₀⟩ := hNE
    let y0 : V → V → ℝ := fun _ i => if i = v₀ then 1 else 0
    have hy0_unit : ∀ u : V, ∑ i : V, (y0 u i) ^ 2 = 1 := fun _ => by simp [y0]
    have h0 : sdpVal G y0 = 0 := by
      rw [sdpVal]
      refine Finset.sum_eq_zero fun e _ => ?_
      induction e using Sym2.ind with
      | h u v =>
        simp only [Sym2.lift_mk, y0]
        have hdot : ∑ i : V, (if i = v₀ then (1 : ℝ) else 0) * (if i = v₀ then 1 else 0) = 1 := by
          simp
        rw [hdot]; norm_num
    rw [← h0]
    exact le_csSup (sdp_bddAbove G) ⟨y0, hy0_unit, rfl⟩

theorem cutMetric_isNegType {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) :
    IsNegType (fun u v : V => if (u ∈ S ↔ v ∈ S) then (0 : ℝ) else 1) := by
  intro a ha
  have h1 : ∀ u v : V,
      a u * a v * (if (u ∈ S ↔ v ∈ S) then (0 : ℝ) else 1) =
      a u * a v * ((if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then (1 : ℝ) else 0)) ^ 2 := by
    intro u v; by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
  simp_rw [h1]
  have hexp : ∀ u v : V,
      a u * a v * ((if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then (1 : ℝ) else 0)) ^ 2 =
      (a u * (if u ∈ S then (1 : ℝ) else 0) ^ 2) * a v +
      a u * (a v * (if v ∈ S then (1 : ℝ) else 0) ^ 2) -
      2 * (a u * (if u ∈ S then (1 : ℝ) else 0)) * (a v * (if v ∈ S then (1 : ℝ) else 0)) :=
    fun _ _ => by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hA : ∑ u : V, ∑ v : V, (a u * (if u ∈ S then (1 : ℝ) else 0) ^ 2) * a v = 0 :=
    Finset.sum_eq_zero fun u _ => by rw [← Finset.mul_sum, ha, mul_zero]
  have hB : ∑ u : V, ∑ v : V, a u * (a v * (if v ∈ S then (1 : ℝ) else 0) ^ 2) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun v _ => by rw [← Finset.sum_mul, ha, zero_mul]
  have hC : 0 ≤ ∑ u : V, ∑ v : V,
      2 * (a u * (if u ∈ S then (1 : ℝ) else 0)) * (a v * (if v ∈ S then (1 : ℝ) else 0)) := by
    have heq : ∑ u : V, ∑ v : V,
        2 * (a u * (if u ∈ S then (1 : ℝ) else 0)) * (a v * (if v ∈ S then (1 : ℝ) else 0)) =
        2 * (∑ u : V, a u * (if u ∈ S then (1 : ℝ) else 0)) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    rw [heq]; positivity
  linarith

theorem cutMetric_isPseudometric {V : Type} [DecidableEq V] (S : Finset V) :
    IsPseudometric (fun u v : V => if (u ∈ S ↔ v ∈ S) then (0 : ℝ) else 1) where
  self_eq_zero u := by simp
  symm u v := by by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
  triangle u v w := by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;> simp [hu, hv, hw]

theorem cutMetric_Cq_le_one {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) :
    Cq (fun u v : V => if (u ∈ S ↔ v ∈ S) then (0 : ℝ) else 1) ≤ 1 := by
  refine Cq_le_of_quad_le (by norm_num) fun w hw => ?_
  set p : ℝ := ∑ u : V, if u ∈ S then w u else 0
  have h1p : ∑ u : V, (if u ∈ S then (0 : ℝ) else w u) = 1 - p := by
    have hadd : p + ∑ u : V, (if u ∈ S then (0 : ℝ) else w u) = ∑ u : V, w u := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    linarith [hw.2]
  have hcalc : ∑ u : V, ∑ v : V, w u * w v * (if (u ∈ S ↔ v ∈ S) then (0 : ℝ) else 1) =
      2 * p * (1 - p) := by
    have hterm : ∀ u v : V,
        w u * w v * (if (u ∈ S ↔ v ∈ S) then (0 : ℝ) else 1) =
        (if u ∈ S then w u else 0) * (if v ∈ S then 0 else w v) +
        (if u ∈ S then 0 else w u) * (if v ∈ S then w v else 0) := by
      intro u v; by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul_sum, h1p]
    ring
  rw [hcalc]
  nlinarith [sq_nonneg (1 - 2 * p)]

theorem cutCard_eq_edgeSum {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (cutCard G S : ℝ) = edgeSum G (fun u v => if (u ∈ S ↔ v ∈ S) then (0 : ℝ) else 1) := by
  classical
  unfold cutCard edgeSum
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | h u v =>
    simp only [Sym2.lift_mk]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · have hno : ¬ ∃ a ∈ S, ∃ b ∉ S, s(u, v) = s(a, b) := by
        rintro ⟨a, ha, b, hb, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hb hv
        · exact hb hu
      simp only [hu, hv, iff_self, ↓reduceIte, hno, Nat.cast_zero]; norm_num
    · have hyes : ∃ a ∈ S, ∃ b ∉ S, s(u, v) = s(a, b) := ⟨u, hu, v, hv, rfl⟩
      simp only [hu, hv, iff_false, not_true_eq_false, ↓reduceIte, hyes, Nat.cast_one]
      norm_num
    · have hyes : ∃ a ∈ S, ∃ b ∉ S, s(u, v) = s(a, b) := ⟨v, hv, u, hu, Sym2.eq_swap⟩
      simp only [hu, hv, false_iff, not_true_eq_false, ↓reduceIte, hyes, Nat.cast_one]
      norm_num
    · have hno : ¬ ∃ a ∈ S, ∃ b ∉ S, s(u, v) = s(a, b) := by
        rintro ⟨a, ha, b, hb, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hu ha
        · exact hv ha
      simp only [hu, hv, iff_self, ↓reduceIte, hno, Nat.cast_zero]; norm_num

theorem maxcut_le_SDP {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : (maxcut G : ℝ) ≤ SDP G := by
  have hSDP_nn := SDP_nonneg G
  rw [maxcut_le_iff G hSDP_nn]
  intro S
  rw [cutCard_eq_edgeSum G S]
  have hnt := negType_edgeSum_le_SDP G (cutMetric_isPseudometric S) (cutMetric_isNegType S)
  calc edgeSum G (fun u v => if (u ∈ S ↔ v ∈ S) then (0 : ℝ) else 1)
      ≤ SDP G * Cq (fun u v => if (u ∈ S ↔ v ∈ S) then (0 : ℝ) else 1) := hnt
    _ ≤ SDP G * 1 := mul_le_mul_of_nonneg_left (cutMetric_Cq_le_one S) hSDP_nn
    _ = SDP G := mul_one _

/-- Averaging over all cuts: every finite graph has `|E(G)| / 2 ≤ maxcut(G)`. -/
theorem half_edges_le_maxcut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.edgeFinset.card : ℝ) / 2 ≤ (maxcut G : ℝ) := by
  have havg : ∑ S ∈ (Finset.univ : Finset V).powerset, (cutCard G S : ℝ) =
      (2 ^ (Fintype.card V - 1) : ℝ) * (G.edgeFinset.card : ℝ) := by
    simp_rw [cutCard_eq_edgeSum, edgeSum]
    rw [Finset.sum_comm]
    have hedge : ∀ e ∈ G.edgeFinset,
        ∑ S ∈ (Finset.univ : Finset V).powerset,
          Sym2.lift ⟨fun u v =>
            ((if (u ∈ S ↔ v ∈ S) then (0 : ℝ) else 1) + (if (v ∈ S ↔ u ∈ S) then 0 else 1)) / 2,
            fun u v => by dsimp; ring⟩ e =
        (2 ^ (Fintype.card V - 1) : ℝ) := by
      intro e he
      induction e using Sym2.ind with
      | h u v =>
        have huv : u ≠ v := (SimpleGraph.mem_edgeFinset.mp he).ne
        simp only [Sym2.lift_mk]
        have hsimp : ∀ S : Finset V,
            ((if (u ∈ S ↔ v ∈ S) then (0 : ℝ) else 1) + (if (v ∈ S ↔ u ∈ S) then 0 else 1)) / 2 =
            if (u ∈ S ↔ v ∈ S) then 0 else 1 := fun S => by
          by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
        simp_rw [hsimp]
        let flip : Finset V → Finset V := fun S => if u ∈ S then S.erase u else insert u S
        have hflip_invol : ∀ S, flip (flip S) = S := fun S => by
          dsimp only [flip]
          by_cases hu : u ∈ S
          · simp [hu, Finset.insert_erase hu]
          · simp [hu, Finset.erase_insert hu]
        have hflip_pair : ∀ S : Finset V,
            (if (u ∈ S ↔ v ∈ S) then (0 : ℝ) else 1) +
            (if (u ∈ flip S ↔ v ∈ flip S) then (0 : ℝ) else 1) = 1 := fun S => by
          dsimp only [flip]
          by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv, huv.symm]
        have hdouble : 2 * ∑ S ∈ (Finset.univ : Finset V).powerset,
            (if (u ∈ S ↔ v ∈ S) then (0 : ℝ) else 1) =
            ((Finset.univ : Finset V).powerset.card : ℝ) := by
          have hbij : ∑ S ∈ (Finset.univ : Finset V).powerset,
              (if (u ∈ flip S ↔ v ∈ flip S) then (0 : ℝ) else 1) =
              ∑ S ∈ (Finset.univ : Finset V).powerset,
                (if (u ∈ S ↔ v ∈ S) then (0 : ℝ) else 1) := by
            refine Finset.sum_bij (fun S _ => flip S)
              (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
              (fun S₁ _ S₂ _ h => by have := congrArg flip h; rwa [hflip_invol, hflip_invol] at this)
              (fun S _ => ⟨flip S, Finset.mem_powerset.mpr (Finset.subset_univ _), hflip_invol S⟩)
              (fun _ _ => rfl)
          calc 2 * ∑ S ∈ (Finset.univ : Finset V).powerset,
                (if (u ∈ S ↔ v ∈ S) then (0 : ℝ) else 1)
              = (∑ S ∈ (Finset.univ : Finset V).powerset, (if (u ∈ S ↔ v ∈ S) then (0 : ℝ) else 1)) +
                (∑ S ∈ (Finset.univ : Finset V).powerset, (if (u ∈ flip S ↔ v ∈ flip S) then (0 : ℝ) else 1)) := by
                  rw [hbij]; ring
            _ = ∑ S ∈ (Finset.univ : Finset V).powerset, (1 : ℝ) := by
                  rw [← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun S _ => hflip_pair S
            _ = ((Finset.univ : Finset V).powerset.card : ℝ) := by simp
        have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
        have hcard : ((Finset.univ : Finset V).powerset.card : ℝ) =
            2 * (2 ^ (Fintype.card V - 1) : ℝ) := by
          rw [Finset.card_powerset, Finset.card_univ]
          have hnat : 2 ^ Fintype.card V = 2 * 2 ^ (Fintype.card V - 1) := by
            conv_lhs => rw [show Fintype.card V = (Fintype.card V - 1) + 1 by omega]
            rw [pow_succ, mul_comm]
          exact_mod_cast hnat
        linarith
    rw [Finset.sum_congr rfl hedge, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hle : ∑ S ∈ (Finset.univ : Finset V).powerset, (cutCard G S : ℝ) ≤
      ((Finset.univ : Finset V).powerset.card : ℝ) * (maxcut G : ℝ) := by
    calc ∑ S ∈ (Finset.univ : Finset V).powerset, (cutCard G S : ℝ)
        ≤ ∑ _S ∈ (Finset.univ : Finset V).powerset, (maxcut G : ℝ) :=
          Finset.sum_le_sum fun S _ => by exact_mod_cast cutCard_le_maxcut G S
      _ = ((Finset.univ : Finset V).powerset.card : ℝ) * (maxcut G : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hVpos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    have hE0 : G.edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
    rw [hE0]; simp
  · have hcard : ((Finset.univ : Finset V).powerset.card : ℝ) =
        2 * (2 ^ (Fintype.card V - 1) : ℝ) := by
      rw [Finset.card_powerset, Finset.card_univ]
      have hnat : 2 ^ Fintype.card V = 2 * 2 ^ (Fintype.card V - 1) := by
        conv_lhs => rw [show Fintype.card V = (Fintype.card V - 1) + 1 by omega]
        rw [pow_succ, mul_comm]
      exact_mod_cast hnat
    have hpow_pos : (0 : ℝ) < (2 ^ (Fintype.card V - 1) : ℝ) := by positivity
    rw [havg, hcard] at hle
    nlinarith

/-- Any 3-point tripod pullback `d(u, v) = tripodD α (π u) (π v)` (`α ≥ 0`) is of negative type. -/
theorem tripodD_pullback_isNegType {V : Type} [Fintype V] (π : V → Fin 3) (α : Fin 3 → ℝ)
    (hα : ∀ i, 0 ≤ α i) :
    IsNegType (fun u v : V => tripodD α (π u) (π v)) := by
  intro a ha
  let emb : V → Fin 3 → ℝ := fun u k => if π u = k then Real.sqrt (α k) else 0
  have hd : ∀ u v : V, tripodD α (π u) (π v) = ∑ k : Fin 3, (emb u k - emb v k) ^ 2 := by
    intro u v
    unfold tripodD
    by_cases huv : π u = π v
    · simp [huv, emb]
    · rw [ite_eq_right huv]
      have hterm : ∀ k : Fin 3, (emb u k - emb v k) ^ 2 =
          (if π u = k then α k else 0) + (if π v = k then α k else 0) := by
        intro k
        by_cases hu : π u = k
        · have hv : π v ≠ k := fun h => huv (hu.trans h.symm)
          simp [emb, hu, hv, Real.sq_sqrt (hα k)]
        · by_cases hv : π v = k
          · simp [emb, hu, hv, Real.sq_sqrt (hα k)]
          · simp [emb, hu, hv]
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
      simp
  simp_rw [hd]
  have hexp : ∀ u v : V, a u * a v * ∑ k : Fin 3, (emb u k - emb v k) ^ 2 =
      ∑ k : Fin 3, ((a u * (emb u k) ^ 2) * a v + a u * (a v * (emb v k) ^ 2) -
        2 * (a u * emb u k) * (a v * emb v k)) := fun u v => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hexp]
  trans ∑ k : Fin 3, ∑ u : V, ∑ v : V,
      ((a u * (emb u k) ^ 2) * a v + a u * (a v * (emb v k) ^ 2) -
        2 * (a u * emb u k) * (a v * emb v k))
  · exact le_of_eq (by
      trans ∑ u : V, ∑ k : Fin 3, ∑ v : V,
          ((a u * (emb u k) ^ 2) * a v + a u * (a v * (emb v k) ^ 2) -
            2 * (a u * emb u k) * (a v * emb v k))
      · exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
      · exact Finset.sum_comm)
  · refine Finset.sum_nonpos fun k _ => ?_
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA : ∑ u : V, ∑ v : V, (a u * (emb u k) ^ 2) * a v = 0 :=
      Finset.sum_eq_zero fun u _ => by rw [← Finset.mul_sum, ha, mul_zero]
    have hB : ∑ u : V, ∑ v : V, a u * (a v * (emb v k) ^ 2) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun v _ => by rw [← Finset.sum_mul, ha, zero_mul]
    have hC : 0 ≤ ∑ u : V, ∑ v : V, 2 * (a u * emb u k) * (a v * emb v k) := by
      have heq : ∑ u : V, ∑ v : V, 2 * (a u * emb u k) * (a v * emb v k) =
          2 * (∑ u : V, a u * emb u k) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      rw [heq]; positivity
    linarith

theorem cut_le_SDP {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → Fin 3) (i : Fin 3) :
    (if i = 0 then (crossWeight G π 0 1 : ℝ) + (crossWeight G π 0 2 : ℝ)
      else if i = 1 then (crossWeight G π 0 1 : ℝ) + (crossWeight G π 1 2 : ℝ)
      else (crossWeight G π 0 2 : ℝ) + (crossWeight G π 1 2 : ℝ)) ≤ SDP G := by
  have hSDP0 := SDP_nonneg G
  let α : Fin 3 → ℝ := fun k => if k = i then 1 else 0
  have hα : ∀ k, 0 ≤ α k := fun k => by dsimp only [α]; split_ifs <;> norm_num
  let d : V → V → ℝ := fun u v => tripodD α (π u) (π v)
  have hd0 : IsPseudometric (tripodD α) := tripodD_isPseudometric hα
  have hd : IsPseudometric d :=
    { self_eq_zero := fun u => hd0.self_eq_zero (π u)
      symm := fun u v => hd0.symm (π u) (π v)
      triangle := fun u v w => hd0.triangle (π u) (π v) (π w) }
  have hnt : IsNegType d := tripodD_pullback_isNegType π α hα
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
  have hle := negType_edgeSum_le_SDP G hd hnt
  have hes : edgeSum G d =
      (if i = 0 then (crossWeight G π 0 1 : ℝ) + (crossWeight G π 0 2 : ℝ)
        else if i = 1 then (crossWeight G π 0 1 : ℝ) + (crossWeight G π 1 2 : ℝ)
        else (crossWeight G π 0 2 : ℝ) + (crossWeight G π 1 2 : ℝ)) := by
    rw [edgeSum_pullback_fin3 G π hd0]
    rcases hcases with rfl | rfl | rfl <;> simp [tripodD, α]
  rw [hes] at hle
  exact le_trans hle (mul_le_of_le_one_right hSDP0 hCq)

theorem generic_le_SDP {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → Fin 3)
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
      SDP G := by
  set x : ℝ := (crossWeight G π 0 1 : ℝ)
  set y : ℝ := (crossWeight G π 0 2 : ℝ)
  set z : ℝ := (crossWeight G π 1 2 : ℝ)
  have hSDP0 := SDP_nonneg G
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
  have hnt : IsNegType d := tripodD_pullback_isNegType π α hα
  let M : ℝ := 1 / d0 + 1 / d1 + 1 / d2 - 1 / s
  set E : ℝ := x * (1 / d0 + 1 / d1) + y * (1 / d0 + 1 / d2) + z * (1 / d1 + 1 / d2)
  have hM_eq : M = 4 * x * y * z * E / s ^ 2 := by
    dsimp only [M, E]
    field_simp [hd0p.ne', hd1p.ne', hd2p.ne', hspos.ne']
    dsimp only [s, d0, d1, d2]; ring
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
      rw [Fin.sum_univ_three] at h1; rw [h1, hw.2]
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
      rw [← hdsum]; ring
    have hnn : 0 ≤ 1 / d0 * ((1 - 2 * W0) - d0 / s) ^ 2 +
        1 / d1 * ((1 - 2 * W1) - d1 / s) ^ 2 +
        1 / d2 * ((1 - 2 * W2) - d2 / s) ^ 2 := by positivity
    linarith
  have hle := negType_edgeSum_le_SDP G hd_pm hnt
  have hes : edgeSum G d = E := by
    rw [edgeSum_pullback_fin3 G π hd_pm0]; simp [tripodD, α, E]; rfl
  have hprod_le : E ≤ SDP G * M := by
    rw [← hes]; exact le_trans hle (mul_le_mul_of_nonneg_left hCq hSDP0)
  have hes_pos : 0 < E := by positivity
  rw [hM_eq] at hprod_le
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * x * y * z)]
  have h1 : E * s ^ 2 ≤ SDP G * (4 * x * y * z) * E := by
    have hm := mul_le_mul_of_nonneg_right hprod_le (by positivity : (0 : ℝ) ≤ s ^ 2)
    have hmul : SDP G * (4 * x * y * z * E / s ^ 2) * s ^ 2 =
        SDP G * (4 * x * y * z) * E := by field_simp [hspos.ne']
    linarith
  rw [mul_comm E (s ^ 2)] at h1
  exact le_of_mul_le_mul_right h1 hes_pos

theorem L_le_SDP {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : L G ≤ SDP G := by
  unfold L
  refine Finset.sup'_le _ _ fun π _ => ?_
  set x : ℝ := (crossWeight G π 0 1 : ℝ)
  set y : ℝ := (crossWeight G π 0 2 : ℝ)
  set z : ℝ := (crossWeight G π 1 2 : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hy : 0 ≤ y := Nat.cast_nonneg _
  have hz : 0 ≤ z := Nat.cast_nonneg _
  have hcut0 : x + y ≤ SDP G := by simpa using cut_le_SDP G π 0
  have hcut1 : x + z ≤ SDP G := by simpa using cut_le_SDP G π 1
  have hcut2 : y + z ≤ SDP G := by simpa using cut_le_SDP G π 2
  unfold ω
  dsimp only
  set a := max x (max y z)
  set c := min x (min y z)
  set b := x + y + z - a - c
  have hab : a + b = x + y + z - c := by dsimp only [b]; ring
  have hc_le : c ≤ x ∧ c ≤ y ∧ c ≤ z :=
    ⟨min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  have hcase_c : c = x ∨ c = y ∨ c = z := by
    dsimp only [c]
    rcases min_cases x (min y z) with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · rcases min_cases y z with ⟨h', _⟩ | ⟨h', _⟩
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (h.trans h'))
  split_ifs with hcond
  · have hsymm2 : a * b + b * c + c * a = x * y + y * z + z * x := by
      have ha_case : a = x ∨ a = y ∨ a = z := by
        dsimp only [a]
        rcases max_cases x (max y z) with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · rcases max_cases y z with ⟨h', _⟩ | ⟨h', _⟩
          · exact Or.inr (Or.inl (h.trans h'))
          · exact Or.inr (Or.inr (h.trans h'))
      have hge : x ≤ a ∧ y ≤ a ∧ z ≤ a :=
        ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
          le_trans (le_max_right _ _) (le_max_right _ _)⟩
      rcases ha_case with ha | ha | ha <;> rcases hcase_c with hc | hc | hc
      · have hxy : x = y := le_antisymm (hc ▸ hc_le.2.1) (ha ▸ hge.2.1)
        have hxz : x = z := le_antisymm (hc ▸ hc_le.2.2) (ha ▸ hge.2.2)
        dsimp only [b]; rw [ha, hc, ← hxy, ← hxz]; ring
      · dsimp only [b]; rw [ha, hc]; ring
      · dsimp only [b]; rw [ha, hc]; ring
      · dsimp only [b]; rw [ha, hc]; ring
      · have hyx : y = x := le_antisymm (hc ▸ hc_le.1) (ha ▸ hge.1)
        have hyz : y = z := le_antisymm (hc ▸ hc_le.2.2) (ha ▸ hge.2.2)
        dsimp only [b]; rw [ha, hc, ← hyx, ← hyz]; ring
      · dsimp only [b]; rw [ha, hc]; ring
      · dsimp only [b]; rw [ha, hc]; ring
      · dsimp only [b]; rw [ha, hc]; ring
      · have hzx : z = x := le_antisymm (hc ▸ hc_le.1) (ha ▸ hge.1)
        have hzy : z = y := le_antisymm (hc ▸ hc_le.2.1) (ha ▸ hge.2.1)
        dsimp only [b]; rw [ha, hc, ← hzx, ← hzy]; ring
    have hkey : x * y + y * z + z * x < 2 * c * (x + y + z - c) := by
      have : a * b = x * y + y * z + z * x - c * (a + b) := by linarith
      rw [hab] at this hcond
      linarith
    have hc_pos : 0 < c := by
      by_contra hle; push Not at hle
      have hc0 : c = 0 := le_antisymm hle (by rcases hcase_c with h | h | h <;> linarith)
      rw [hc0] at hkey
      nlinarith
    have hxpos : 0 < x := lt_of_lt_of_le hc_pos hc_le.1
    have hypos : 0 < y := lt_of_lt_of_le hc_pos hc_le.2.1
    have hzpos : 0 < z := lt_of_lt_of_le hc_pos hc_le.2.2
    have hd0p : 0 < x * z + y * z - x * y := by
      rcases hcase_c with hc | hc | hc
      · nlinarith [hc_le.2.1, hc_le.2.2]
      · nlinarith [hc_le.1, hc_le.2.2]
      · rw [hc] at hkey; linarith
    have hd1p : 0 < x * y + y * z - x * z := by
      rcases hcase_c with hc | hc | hc
      · nlinarith [hc_le.2.1, hc_le.2.2]
      · rw [hc] at hkey; linarith
      · nlinarith [hc_le.1, hc_le.2.1]
    have hd2p : 0 < x * y + x * z - y * z := by
      rcases hcase_c with hc | hc | hc
      · rw [hc] at hkey; linarith
      · nlinarith [hc_le.1, hc_le.2.2]
      · nlinarith [hc_le.1, hc_le.2.1]
    exact generic_le_SDP G π hxpos hypos hzpos hd0p hd1p hd2p
  · rw [hab]
    rcases hcase_c with hc | hc | hc <;> rw [hc] <;> linarith

/-! ## Unconditional `maxcut(G) ≤ τ(G)` via `proposition_8_20` on `H = K_2` -/

theorem one_le_tau_K2 (K : Type u) [Field K] :
    1 ≤ tau K (⊤ : SimpleGraph (Fin 2)) := by
  let K2 : SimpleGraph (Fin 2) := ⊤
  have he01 : s((0 : Fin 2), (1 : Fin 2)) ∈ K2.edgeSet := by simp [K2]
  have hrank : ∀ m : ℕ, 2 ^ m ≤ ((graphTensor K K2 2).tpow m).rank := by
    intro m
    classical
    obtain ⟨v, hv⟩ := exists_decomp_rank ((graphTensor K K2 2).tpow m)
    let idxOf : Fin (2 ^ m) → (j : Fin 2) → Fin m → (e : K2.edgeSet) →
        Fin (if j ∈ e.1 then 2 else 1) :=
      fun α j k e =>
        if hj : j ∈ e.1 then
          ⟨((finFunctionFinEquiv.symm α k : Fin 2) : ℕ), by
            rw [ite_eq_left hj]; exact (finFunctionFinEquiv.symm α k).isLt⟩
        else ⟨0, by rw [ite_eq_right hj]; exact Nat.one_pos⟩
    let U : Matrix (Fin (2 ^ m)) (Fin ((graphTensor K K2 2).tpow m).rank) K :=
      fun α s => v s 0 (idxOf α 0)
    let W : Matrix (Fin ((graphTensor K K2 2).tpow m).rank) (Fin (2 ^ m)) K :=
      fun s β => v s 1 (idxOf β 1)
    have hUW : (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K) = U * W := by
      ext α β
      rw [Matrix.one_apply, Matrix.mul_apply]
      let pairIdx : (j : Fin 2) → ((graphTensor K K2 2).tpow m).idx j :=
        fun j => idxOf (if j = 0 then α else β) j
      have hcoeff := hv pairIdx
      have hsum : ∑ s, U α s * W s β = ∑ s, ∏ j : Fin 2, v s j (pairIdx j) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Fin.prod_univ_two]; simp [U, W, pairIdx]
      rw [hsum, ← hcoeff]
      show (if α = β then (1 : K) else 0) =
        ∏ k : Fin m, (graphTensor K K2 2).coeff (fun j => pairIdx j k)
      have hk : ∀ k : Fin m,
          (graphTensor K K2 2).coeff (fun j => pairIdx j k) =
          if finFunctionFinEquiv.symm α k = finFunctionFinEquiv.symm β k then (1 : K) else 0 := by
        intro k
        rw [graphTensor_coeff K K2 2 (fun j => pairIdx j k)]
        have huniv : (Finset.univ : Finset K2.edgeSet) = {⟨s(0, 1), he01⟩} := by
          ext ⟨e, he⟩
          simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
          induction e using Sym2.ind with
          | h a b =>
            have hab : a ≠ b := by simpa [K2] using he
            have ha : a = 0 ∨ a = 1 := by omega
            have hb : b = 0 ∨ b = 1 := by omega
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hab
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hab
        rw [huniv, Finset.prod_singleton]
        by_cases h : finFunctionFinEquiv.symm α k = finFunctionFinEquiv.symm β k
        · rw [ite_eq_left h, ite_eq_left]
          intro a b _ _
          have ha' : a = 0 ∨ a = 1 := by omega
          have hb' : b = 0 ∨ b = 1 := by omega
          rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
            simp only [pairIdx, idxOf, Sym2.mem_iff, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
              true_or, or_true, ↓reduceDIte, h]
        · rw [ite_eq_right h, ite_eq_right]
          intro hall
          have h01 := hall 0 1 (by simp) (by simp)
          simp only [pairIdx, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, idxOf,
            Sym2.mem_iff, true_or, or_true, ↓reduceDIte] at h01
          exact h (Fin.ext h01)
      simp_rw [hk]
      by_cases hab : α = β
      · subst hab; simp
      · rw [ite_eq_right hab]
        have hne_fun : finFunctionFinEquiv.symm α ≠ finFunctionFinEquiv.symm β :=
          fun h => hab (finFunctionFinEquiv.symm.injective h)
        obtain ⟨k, hk_ne⟩ := Function.ne_iff.mp hne_fun
        exact (Finset.prod_eq_zero (Finset.mem_univ k) (by rw [ite_eq_right hk_ne])).symm
    have h1 := Matrix.rank_one (R := K) (n := Fin (2 ^ m))
    rw [Fintype.card_fin, hUW] at h1
    calc 2 ^ m = (U * W).rank := h1.symm
      _ ≤ U.rank := Matrix.rank_mul_le_left U W
      _ ≤ ((graphTensor K K2 2).tpow m).rank := Matrix.rank_le_width U
  have hR : (2 : ℝ) ≤ (graphTensor K K2 2).asymptoticRank := by
    refine le_csInf ⟨_, 1, Set.mem_Ici.2 le_rfl, rfl⟩ ?_
    rintro _ ⟨m, hm, rfl⟩
    have hm1 : 1 ≤ m := hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hpow : (2 : ℝ) ^ m ≤ (((graphTensor K K2 2).tpow m).rank : ℝ) := by
      exact_mod_cast hrank m
    calc (2 : ℝ) = ((2 : ℝ) ^ m) ^ ((m : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hm0, Real.rpow_one]
      _ ≤ (((graphTensor K K2 2).tpow m).rank : ℝ) ^ ((m : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hpow (by positivity)
  rw [tau]
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 (graphTensor K K2 2).asymptoticRank :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) hR

theorem graphTensor_le_of_le {K : Type u} [Field K] {V : Type} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) (n : ℕ)
    (hn : 1 ≤ n) : graphTensor K G₁ n ≤ graphTensor K G₂ n := by
  classical
  refine le_of_maps (X := graphTensor K G₁ n) (Y := graphTensor K G₂ n)
    (fun v (x : (e : G₁.edgeSet) → Fin (if v ∈ e.1 then n else 1)) e₂ =>
      if he : e₂.1 ∈ G₁.edgeSet then x ⟨e₂.1, he⟩
      else ⟨0, by split_ifs <;> omega⟩)
    (fun (c : (v : V) → (e : G₁.edgeSet) → Fin (if v ∈ e.1 then n else 1)) => ?_)
  let c₂ : (v : V) → (e₂ : G₂.edgeSet) → Fin (if v ∈ e₂.1 then n else 1) :=
    fun v e₂ => if he : e₂.1 ∈ G₁.edgeSet then c v ⟨e₂.1, he⟩ else ⟨0, by split_ifs <;> omega⟩
  change (graphTensor K G₁ n).coeff c = (graphTensor K G₂ n).coeff c₂
  rw [graphTensor_coeff K G₁ n c, graphTensor_coeff K G₂ n c₂]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e₂ : G₂.edgeSet => e₂.1 ∈ G₁.edgeSet)]
  have hout : ∏ e₂ ∈ Finset.univ.filter (fun e₂ : G₂.edgeSet => e₂.1 ∉ G₁.edgeSet),
      (if ∀ v w, v ∈ e₂.1 → w ∈ e₂.1 → ((c₂ v e₂ : ℕ) = (c₂ w e₂ : ℕ)) then (1 : K) else 0) = 1 :=
    Finset.prod_eq_one fun e₂ he₂ => by
      have hnot : e₂.1 ∉ G₁.edgeSet := (Finset.mem_filter.mp he₂).2
      simp [c₂, dite_eq_right hnot]
  rw [hout, mul_one]
  refine Finset.prod_bij (fun (e₁ : G₁.edgeSet) _ => (⟨e₁.1, SimpleGraph.edgeSet_mono h e₁.2⟩ : G₂.edgeSet))
    (fun e₁ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₁.2⟩)
    (fun a _ b _ hab => Subtype.ext (congrArg (Subtype.val : G₂.edgeSet → Sym2 V) hab))
    (fun e₂ he₂ => ⟨⟨e₂.1, (Finset.mem_filter.mp he₂).2⟩, Finset.mem_univ _, rfl⟩)
    (fun e₁ _ => by simp only [c₂, dite_eq_left e₁.2])

theorem maxcut_le_tau_direct (K : Type u) [Field K] {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : (maxcut G : ℝ) ≤ tau K G := by
  classical
  have htau0 : 0 ≤ tau K G := by
    rcases isEmpty_or_nonempty V with hE | hNE
    · have hEG : IsEmpty G.edgeSet := ⟨fun ⟨e, _⟩ => by
        induction e using Sym2.ind with | h a _ => exact isEmptyElim a⟩
      rw [tau_eq_zero_of_isEmpty_edgeSet G hEG]
    · rw [tau]
      have h1 := one_le_asymptoticRank (graphTensor_nonzero K G (n := 2) (by norm_num))
      exact Real.logb_nonneg (by norm_num) h1
  rw [maxcut_le_iff G htau0]
  intro S
  let GS : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ ¬ (u ∈ S ↔ v ∈ S)
      symm := ⟨fun u v ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 h.symm⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩ }
  have hGS_le : GS ≤ G := fun _ _ h => h.1
  let K2 : SimpleGraph (Fin 2) := ⊤
  let φ : GS →g K2 :=
    { toFun := fun u => if u ∈ S then 0 else 1
      map_rel' := fun {u v} ⟨_, hcross⟩ => by
        change (if u ∈ S then (0 : Fin 2) else 1) ≠ (if v ∈ S then 0 else 1)
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp_all }
  have hex_end : ∀ e : GS.edgeSet, ∃ u ∈ S, ∃ v ∉ S, e.1 = s(u, v) := fun ⟨e, he⟩ => by
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨_, hcross⟩ := he
      by_cases ha : a ∈ S
      · have hb : b ∉ S := fun hb => hcross ⟨fun _ => hb, fun _ => ha⟩
        exact ⟨a, ha, b, hb, rfl⟩
      · have hb : b ∈ S := by_contra fun hb => hcross ⟨fun h => absurd h ha, fun h => absurd h hb⟩
        exact ⟨b, hb, a, ha, Sym2.eq_swap⟩
  choose uEnd huS vEnd hvS hEnd using hex_end
  let emb : GS.edgeSet → (K2 →g GS) := fun e =>
    { toFun := fun k => if k = 0 then uEnd e else vEnd e
      map_rel' := fun {a b} hab => by
        have hadj : GS.Adj (uEnd e) (vEnd e) := by
          have := e.2; rwa [hEnd e] at this
        have ha : a = 0 ∨ a = 1 := by omega
        have hb : b = 0 ∨ b = 1 := by omega
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · simpa using hadj
        · simpa using hadj.symm
        · exact absurd rfl hab }
  have hD : IsHRainbowDecomp GS K2 emb φ :=
    { emb_inj := fun e a b h => by
        have hne : uEnd e ≠ vEnd e := fun heq => hvS e (heq ▸ huS e)
        have ha : a = 0 ∨ a = 1 := by omega
        have hb : b = 0 ∨ b = 1 := by omega
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · exact absurd h hne
        · exact absurd h.symm hne
        · rfl
      edge_partition := fun u v huv => by
        refine ⟨(⟨s(u, v), huv⟩, s(0, 1)), ⟨by simp [K2], ?_⟩, ?_⟩
        · have hmap' : s(uEnd ⟨s(u, v), huv⟩, vEnd ⟨s(u, v), huv⟩) = s(u, v) := (hEnd ⟨s(u, v), huv⟩).symm
          simpa [emb] using hmap'
        · rintro ⟨e, eK⟩ ⟨heK, hmap⟩
          have heK_eq : eK = s(0, 1) := by
            induction eK using Sym2.ind with
            | h a b =>
              have hab : a ≠ b := by simpa [K2] using heK
              have ha : a = 0 ∨ a = 1 := by omega
              have hb : b = 0 ∨ b = 1 := by omega
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact absurd rfl hab
              · rfl
              · exact Sym2.eq_swap
              · exact absurd rfl hab
          subst heK_eq
          have hmap' : s(uEnd e, vEnd e) = s(u, v) := by
            simpa [emb] using hmap
          have he_eq : e = ⟨s(u, v), huv⟩ := Subtype.ext ((hEnd e).trans hmap')
          subst he_eq; rfl
      phi_iso := fun e => ⟨SimpleGraph.Iso.refl, fun k => by
        have hk : k = 0 ∨ k = 1 := by omega
        rcases hk with rfl | rfl <;> simp [φ, emb, huS e, hvS e]⟩ }
  have htau_GS : tau K GS = (Fintype.card GS.edgeSet : ℝ) * tau K K2 :=
    proposition_8_20 K V (Fin 2) GS.edgeSet GS K2 emb φ hD
  have hcard_eq : (cutCard G S : ℝ) = (Fintype.card GS.edgeSet : ℝ) := by
    rw [cutCard_eq_edgeSum G S, edgeSum]
    have h1 : (Fintype.card GS.edgeSet : ℝ) = (GS.edgeFinset.card : ℝ) := by
      congr 1; exact (Set.toFinset_card GS.edgeSet).symm
    rw [h1]
    have hfilt : GS.edgeFinset = G.edgeFinset.filter (fun e =>
        Sym2.lift ⟨fun u v => ¬ (u ∈ S ↔ v ∈ S),
          fun u v => propext ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩⟩ e) := by
      ext e; induction e using Sym2.ind with
      | h u v => simp [GS]
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | h u v =>
      simp only [Sym2.lift_mk]
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
  have htau_mono : tau K GS ≤ tau K G := by
    rcases isEmpty_or_nonempty V with hV | hV
    · have hE1 : IsEmpty GS.edgeSet := ⟨fun ⟨e, _⟩ => by
        induction e using Sym2.ind with | h a _ => exact isEmptyElim a⟩
      have hE2 : IsEmpty G.edgeSet := ⟨fun ⟨e, _⟩ => by
        induction e using Sym2.ind with | h a _ => exact isEmptyElim a⟩
      rw [tau_eq_zero_of_isEmpty_edgeSet GS hE1, tau_eq_zero_of_isEmpty_edgeSet G hE2]
    · rw [tau, tau]
      have hR1 := one_le_asymptoticRank (graphTensor_nonzero K GS (n := 2) (by norm_num))
      exact Real.logb_le_logb_of_le (by norm_num) (by linarith)
        (asymptoticRank_mono (graphTensor_le_of_le hGS_le 2 (by norm_num)))
  have hK2 := one_le_tau_K2 K
  calc (cutCard G S : ℝ) = (Fintype.card GS.edgeSet : ℝ) * 1 := by rw [hcard_eq, mul_one]
    _ ≤ (Fintype.card GS.edgeSet : ℝ) * tau K K2 :=
        mul_le_mul_of_nonneg_left hK2 (Nat.cast_nonneg _)
    _ = tau K GS := htau_GS.symm
    _ ≤ tau K G := htau_mono

/-! ## Triangle-free graphs: `(2/3) |E(G)| ≤ κ_m(G)` -/

/-- Weighted Mantel's theorem on triangle-free graphs: for every probability vector `w`,
`∑_{u ∼ v} w u * w v ≤ 1 / 2`. -/
theorem triangleFree_adj_quad_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    {w : V → ℝ} (hw : w ∈ probVec V) :
    (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v else 0) ≤ 1 / 2 := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp
  · let f : V → ℝ := fun u => ∑ v ∈ G.neighborFinset u, w v
    obtain ⟨u₀, -, hu₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    set N : Finset V := G.neighborFinset u₀
    set s : ℝ := ∑ v ∈ N, w v
    have hs_nn : 0 ≤ s := Finset.sum_nonneg fun v _ => hw.1 v
    have hcomp : ∑ v ∈ Finset.univ \ N, w v = 1 - s := by
      have hadd := Finset.sum_sdiff (Finset.subset_univ N) (f := w)
      linarith [hw.2]
    have hN_indep : ∀ u ∈ N, ∀ v ∈ G.neighborFinset u, v ∈ Finset.univ \ N := by
      intro u hu v hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvN => ?_⟩
      have hu' : G.Adj u₀ u := (SimpleGraph.mem_neighborFinset G u₀ u).mp hu
      have hv' : G.Adj u₀ v := (SimpleGraph.mem_neighborFinset G u₀ v).mp hvN
      have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G u v).mp hv
      have hcl : G.IsNClique 3 {u₀, u, v} := by
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            first | exact absurd rfl hab | exact hu' | exact hu'.symm | exact hv' | exact hv'.symm |
              exact huv | exact huv.symm
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [huv.ne]
          · simp [hu'.ne, hv'.ne]
      exact htf {u₀, u, v} hcl
    have hrow : ∀ u : V, ∑ v : V, (if G.Adj u v then w u * w v else 0) = w u * f u := by
      intro u
      have hfilt : (∑ v : V, if G.Adj u v then w u * w v else 0) =
          ∑ v ∈ G.neighborFinset u, w u * w v := by
        rw [← Finset.sum_filter]
        congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
      rw [hfilt, ← Finset.mul_sum]
    simp_rw [hrow]
    rw [← Finset.sum_sdiff (Finset.subset_univ N) (f := fun u => w u * f u)]
    have h1 : ∑ u ∈ N, w u * f u ≤ s * (1 - s) := by
      calc ∑ u ∈ N, w u * f u
          ≤ ∑ u ∈ N, w u * (1 - s) := by
            refine Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (hw.1 u)
            calc f u ≤ ∑ v ∈ Finset.univ \ N, w v :=
                  Finset.sum_le_sum_of_subset_of_nonneg (hN_indep u hu) (fun v _ _ => hw.1 v)
              _ = 1 - s := hcomp
        _ = s * (1 - s) := by rw [← Finset.sum_mul]
    have h2 : ∑ u ∈ Finset.univ \ N, w u * f u ≤ (1 - s) * s := by
      calc ∑ u ∈ Finset.univ \ N, w u * f u
          ≤ ∑ u ∈ Finset.univ \ N, w u * s :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hu₀ u (Finset.mem_univ u)) (hw.1 u)
        _ = (1 - s) * s := by rw [← Finset.sum_mul, hcomp]
    nlinarith [sq_nonneg (1 - 2 * s)]

theorem kappaM_ge_two_thirds_of_triangleFree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (htf : G.CliqueFree 3) :
    (2 / 3 : ℝ) * (G.edgeFinset.card : ℝ) ≤ kappaM G := by
  let d : V → V → ℝ := fun u v => if u = v then 0 else if G.Adj u v then 2 else 1
  have hd : IsPseudometric d :=
    { self_eq_zero := fun u => by simp [d]
      symm := fun u v => by
        dsimp only [d]
        by_cases h : u = v
        · subst h; simp
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
          by_cases ha : G.Adj u v
          · simp [ha, ha.symm]
          · have hna : ¬ G.Adj v u := fun h' => ha h'.symm
            simp [ha, hna]
      triangle := fun u v w => by
        dsimp only [d]
        by_cases huw : u = w
        · subst huw; simp only [↓reduceIte]; split_ifs <;> norm_num
        · by_cases huv : u = v
          · subst huv; simp [huw]
          · by_cases hvw : v = w
            · subst hvw; simp [huw]
            · simp only [huw, huv, hvw, ↓reduceIte]; split_ifs <;> norm_num }
  have hCq : Cq d ≤ 3 := by
    refine Cq_le_of_quad_le (by norm_num) fun w hw => ?_
    have hterm : ∀ u v : V, w u * w v * d u v ≤
        w u * w v + if G.Adj u v then w u * w v else 0 := by
      intro u v
      have hnn : 0 ≤ w u * w v := mul_nonneg (hw.1 u) (hw.1 v)
      dsimp only [d]
      by_cases huv : u = v
      · subst huv; simp; linarith
      · rw [ite_eq_right huv]; by_cases ha : G.Adj u v
        · simp [ha]; linarith
        · simp [ha]
    have hsum : ∑ u : V, ∑ v : V, w u * w v * d u v ≤
        (∑ u : V, ∑ v : V, w u * w v) + ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => hterm u v
    have h1 : ∑ u : V, ∑ v : V, w u * w v = 1 := by
      rw [← Finset.sum_mul_sum, hw.2, mul_one]
    have h2 := triangleFree_adj_quad_le G htf hw
    linarith
  have hes : edgeSum G d = 2 * (G.edgeFinset.card : ℝ) := by
    rw [edgeSum]
    have hterm : ∀ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v => (d u v + d v u) / 2, fun u v => by dsimp; ring⟩ e = 2 := by
      intro e he
      induction e using Sym2.ind with
      | h u v =>
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        simp only [Sym2.lift_mk, d, ite_eq_right huv.ne, ite_eq_right huv.ne.symm,
          ite_eq_left huv, ite_eq_left huv.symm]
        norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hle := edgeSum_le_kappaOver_of G IsPseudometric (fun _ h => h) hd
  have hκ0 := kappaOver_nonneg_of G IsPseudometric (fun _ h => h)
  rw [hes] at hle
  have h3 : 2 * (G.edgeFinset.card : ℝ) ≤ kappaM G * 3 :=
    le_trans hle (mul_le_mul_of_nonneg_left hCq hκ0)
  linarith

theorem two_thirds_gt_ramanujan {r : ℕ} (hr : 35 ≤ r) :
    (1 / 2 : ℝ) * (1 + 2 * Real.sqrt ((r : ℝ) - 1) / (r : ℝ)) < 2 / 3 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have h35 : (35 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsq : Real.sqrt ((r : ℝ) - 1) < (r : ℝ) / 6 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have hdiv : 2 * Real.sqrt ((r : ℝ) - 1) / (r : ℝ) < 1 / 3 := by
    rw [div_lt_iff₀ hrpos]; linarith
  linarith

theorem adjMinEig_ge_neg_of_regular {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (heig : ∀ k : V, (G.isHermitian_adjMatrix ℝ).eigenvalues k = (r : ℝ) ∨
      |(G.isHermitian_adjMatrix ℝ).eigenvalues k| ≤ σ) :
    -σ ≤ adjMinEig G := by
  unfold adjMinEig
  split_ifs with hne
  · rw [Finset.le_inf'_iff]
    intro k _
    rcases heig k with h | h
    · rw [h]; have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith
    · exact (abs_le.mp h).1
  · linarith

end CapsetPaper.PartII.NegType

namespace CapsetPaper.PartII

open NegType

universe u

/-- **Remark 8.19** (Expanders, together with `|E|/2 ≤ maxcut(G) ≤ SDP(G)` and `L(G) ≤ SDP(G)`). -/
theorem remark_8_19 : Remark_8_19.{u} := by
  refine ⟨fun V _ _ G _ => ⟨half_edges_le_maxcut G, maxcut_le_SDP G, L_le_SDP G⟩,
    fun K _ V _ _ G _ => ⟨maxcut_le_tau_direct K G, fun r σ hr hσ hreg heig htau => ?_⟩,
    fun V _ _ G _ htf => kappaM_ge_two_thirds_of_triangleFree G htf,
    fun r hr => two_thirds_gt_ramanujan hr,
    fun V _ _ hNE G _ r hr hreg htf heig => ?_⟩
  · have hhalf : (1 / 2 : ℝ) * (G.edgeFinset.card : ℝ) ≤ tau K G := by
      have h1 := half_edges_le_maxcut G
      have h2 := maxcut_le_tau_direct K G
      linarith
    have hSDP_le := (theorem_8_18 V G).2.1
    have hreg_eq := (theorem_8_18 V G).2.2 r hr hreg
    have hmin := adjMinEig_ge_neg_of_regular G hσ heig
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hdiv : -adjMinEig G / (r : ℝ) ≤ σ / (r : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hrpos.le
    have hE_nn : (0 : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.cast_nonneg _
    have hup : SDP G ≤ (1 / 2 : ℝ) * (1 + σ / (r : ℝ)) * (G.edgeFinset.card : ℝ) := by
      have h1 : (G.edgeFinset.card : ℝ) / 2 * (1 - adjMinEig G / (r : ℝ)) ≤
          (G.edgeFinset.card : ℝ) / 2 * (1 + σ / (r : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have : -adjMinEig G / (r : ℝ) = -(adjMinEig G / (r : ℝ)) := neg_div _ _
        linarith
      linarith
    exact ⟨hhalf, le_trans htau hup⟩
  · have hσ : 0 ≤ 2 * Real.sqrt ((r : ℝ) - 1) := by positivity
    have hr1 : 1 ≤ r := by omega
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hEpos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by
      have hhand := G.sum_degrees_eq_twice_card_edges
      have hdeg : ∑ v : V, G.degree v = Fintype.card V * r := by simp [hreg.degree_eq]
      have hVpos : 0 < Fintype.card V := Fintype.card_pos
      have h2E : 0 < 2 * G.edgeFinset.card := by rw [← hhand, hdeg]; positivity
      exact_mod_cast (by omega : 0 < G.edgeFinset.card)
    have hSDP_le := (theorem_8_18 V G).2.1
    have hreg_eq := (theorem_8_18 V G).2.2 r hr1 hreg
    have hmin := adjMinEig_ge_neg_of_regular G hσ heig
    have hdiv : -adjMinEig G / (r : ℝ) ≤ 2 * Real.sqrt ((r : ℝ) - 1) / (r : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hrpos.le
    have hSDP_up : SDP G ≤ (1 / 2 : ℝ) * (1 + 2 * Real.sqrt ((r : ℝ) - 1) / (r : ℝ)) *
        (G.edgeFinset.card : ℝ) := by
      have h1 : (G.edgeFinset.card : ℝ) / 2 * (1 - adjMinEig G / (r : ℝ)) ≤
          (G.edgeFinset.card : ℝ) / 2 * (1 + 2 * Real.sqrt ((r : ℝ) - 1) / (r : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have : -adjMinEig G / (r : ℝ) = -(adjMinEig G / (r : ℝ)) := neg_div _ _
        linarith
      linarith
    have hgap := two_thirds_gt_ramanujan hr
    have hkm := kappaM_ge_two_thirds_of_triangleFree G htf
    have hlt : SDP G < kappaM G := by nlinarith
    refine ⟨hlt, ?_⟩
    by_contra hall
    push Not at hall
    have hkm_le : kappaM G ≤ SDP G := by
      unfold kappaM kappaOver
      rcases Set.eq_empty_or_nonempty
          {x : ℝ | ∃ d : V → V → ℝ, IsPseudometric d ∧ d ≠ 0 ∧ x = edgeSum G d / Cq d} with he | hne
      · rw [he, Real.sSup_empty]; exact SDP_nonneg G
      · refine csSup_le hne ?_
        rintro _ ⟨d, hd, hne0, rfl⟩
        have hCpos : 0 < Cq d := by
          obtain ⟨u, hu⟩ := Function.ne_iff.1 hne0
          obtain ⟨v, hv⟩ := Function.ne_iff.1 hu
          simp only [Pi.zero_apply] at hv
          exact lt_of_lt_of_le (lt_of_le_of_ne (hd.nonneg u v) (Ne.symm hv)) (dist_le_Cq hd u v)
        rw [div_le_iff₀ hCpos]
        exact hall d hd
    linarith

end CapsetPaper.PartII
