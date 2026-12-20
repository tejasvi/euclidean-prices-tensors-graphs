module

public import CapsetPaper.PartII.Clique.Defs
public import CapsetPaper.PartII.StarCAT0

/-!
# Lemma 8.16 and Corollary 8.21: proofs

* `lemma_8_16`: fractional clique cover bound on `edgeSum G d` and `kappaM G`.
* `L_le_kappa_direct`: `L(G) ≤ κ(G)` via `metricStar_CAT0 3 ℓ` (`StarCAT0.lean`), without pulling
  in `Lemma85` / `Box`.
* `SDP_le_cliquePartition` and `SDP_ge_balanced`: `SDP(G) = t s² / 4` for a balanced-profile
  `s`-clique partition (exhibiting explicit unit vectors in `ℝ² ⊆ ℝ^V` with `k₀ y₀ + k₁ y₁ + k₂ y₂ = 0`).
* `corollary_8_21` and `corollary_8_21_tau_of`.
-/

@[expose] public section

namespace CapsetPaper.PartII.Clique

open Finset CapsetPaper CapsetPaper.PartII CapsetPaper.PartII.Colour

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Lemma 8.16: fractional clique covers -/

/-- For any set `K` of vertices and any pseudometric `d`,
`∑_{e ⊆ K} d(e) ≤ (|K|² / 4) C(d)`. -/
theorem clique_edgeSum_le {d : V → V → ℝ} (hd : IsPseudometric d) (K : Finset V) :
    ∑ e ∈ triEdges K, dE d e ≤ (K.card : ℝ) ^ 2 / 4 * Cq d := by
  by_cases hK : K.Nonempty
  · have hKpos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hK
    let w : V → ℝ := fun v => if v ∈ K then 1 / (K.card : ℝ) else 0
    have hw : w ∈ probVec V := by
      refine ⟨fun v => by dsimp only [w]; split_ifs <;> positivity, ?_⟩
      simp only [w, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      field_simp [hKpos.ne']
    have hCq := le_Cq d hw
    -- `∑ u, ∑ v, w u * w v * d u v = (1 / |K|²) * ∑_{u ∈ K} ∑_{v ∈ K} d u v`
    have hquad : ∑ u : V, ∑ v : V, w u * w v * d u v =
        (1 / (K.card : ℝ) ^ 2) * ∑ u ∈ K, ∑ v ∈ K, d u v := by
      have h1 : ∀ u : V, ∑ v : V, w u * w v * d u v =
          w u * ((1 / (K.card : ℝ)) * ∑ v ∈ K, d u v) := by
        intro u
        simp only [w]
        calc ∑ v : V, (if u ∈ K then 1 / (K.card : ℝ) else 0) *
                (if v ∈ K then 1 / (K.card : ℝ) else 0) * d u v
            = (if u ∈ K then 1 / (K.card : ℝ) else 0) *
                ∑ v : V, (if v ∈ K then 1 / (K.card : ℝ) * d u v else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => ?_
              split_ifs <;> ring
          _ = (if u ∈ K then 1 / (K.card : ℝ) else 0) *
                (1 / (K.card : ℝ) * ∑ v ∈ K, d u v) := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                ← Finset.mul_sum]
      simp_rw [h1]
      simp only [w]
      calc ∑ u : V, (if u ∈ K then 1 / (K.card : ℝ) else 0) *
              (1 / (K.card : ℝ) * ∑ v ∈ K, d u v)
          = ∑ u : V, if u ∈ K then (1 / (K.card : ℝ) ^ 2) * ∑ v ∈ K, d u v else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            split_ifs <;> ring
        _ = (1 / (K.card : ℝ) ^ 2) * ∑ u ∈ K, ∑ v ∈ K, d u v := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              ← Finset.mul_sum]
    -- `∑_{u ∈ K} ∑_{v ∈ K} d u v = 2 * ∑_{e ∈ triEdges K} dE d e`
    have hpair : ∑ u ∈ K, ∑ v ∈ K, d u v = 2 * ∑ e ∈ triEdges K, dE d e := by
      have hfib : ∑ u ∈ K, ∑ v ∈ K, d u v = ∑ p ∈ K.offDiag, d p.1 p.2 := by
        rw [← Finset.sum_product']
        have hpart := Finset.sum_filter_add_sum_filter_not (K ×ˢ K) (fun p : V × V => p.1 = p.2)
          (fun p => d p.1 p.2)
        have hdiag : ∑ p ∈ (K ×ˢ K).filter (fun p : V × V => p.1 = p.2), d p.1 p.2 = 0 :=
          Finset.sum_eq_zero fun p hp => by rw [(Finset.mem_filter.mp hp).2, hd.self_eq_zero]
        have hoff : (K ×ˢ K).filter (fun p : V × V => ¬ p.1 = p.2) = K.offDiag := by
          ext ⟨u, v⟩; simp [Finset.mem_offDiag, and_assoc]
        rw [hdiag, zero_add, hoff] at hpart
        exact hpart.symm
      rw [hfib]
      have hmaps : ∀ p ∈ K.offDiag, s(p.1, p.2) ∈ triEdges K := fun p hp => by
        rw [Finset.mem_offDiag] at hp
        exact mem_triEdges.mpr ⟨hp.1, hp.2.1, hp.2.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      induction e using Sym2.ind with
      | h a b =>
        obtain ⟨ha, hb, hab⟩ := mem_triEdges.mp he
        have hfilt : K.offDiag.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_offDiag, Sym2.eq_iff, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨ha, hb, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨hb, ha, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [hfilt, Finset.sum_pair (by intro h; exact hab (Prod.mk.inj h).1), dE_mk hd,
          hd.symm b a]
        ring
    rw [hquad, hpair] at hCq
    have hmul := mul_le_mul_of_nonneg_left hCq (by positivity : (0 : ℝ) ≤ (K.card : ℝ) ^ 2 / 4)
    have hlhs : (K.card : ℝ) ^ 2 / 4 * (2 * (1 / (K.card : ℝ) ^ 2 * (2 * ∑ e ∈ triEdges K, dE d e))) =
        ∑ e ∈ triEdges K, dE d e := by
      field_simp [hKpos.ne']; ring
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hK
    subst hK
    simp [triEdges]

/-- **Lemma 8.16** (edge-sum form). -/
theorem edgeSum_le_fracCliqueCover {G : SimpleGraph V} [DecidableRel G.Adj] {w : Finset V → ℝ}
    (hw : IsFracCliqueCover G w) {d : V → V → ℝ} (hd : IsPseudometric d) :
    edgeSum G d ≤ (∑ K : Finset V, w K * (K.card : ℝ) ^ 2 / 4) * Cq d := by
  have hdE0 : ∀ e : Sym2 V, 0 ≤ dE d e := fun e => by
    induction e using Sym2.ind with
    | h u v => rw [dE_mk hd]; exact hd.nonneg u v
  have hcover : ∀ e ∈ G.edgeFinset,
      1 ≤ ∑ K ∈ (Finset.univ : Finset (Finset V)).filter (fun K => e ∈ triEdges K), w K := by
    intro e he
    induction e using Sym2.ind with
    | h u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have heq : (Finset.univ : Finset (Finset V)).filter (fun K => s(u, v) ∈ triEdges K) =
          (Finset.univ : Finset (Finset V)).filter (fun K => u ∈ K ∧ v ∈ K) := by
        ext K
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_triEdges]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, huv.ne⟩⟩
      rw [heq]
      exact hw.2.2 u v huv
  have hstep1 : edgeSum G d ≤ ∑ K : Finset V, w K * ∑ e ∈ triEdges K, dE d e := by
    calc edgeSum G d = ∑ e ∈ G.edgeFinset, 1 * dE d e := by
            rw [edgeSum]; refine Finset.sum_congr rfl fun e _ => by simp only [dE, one_mul]
      _ ≤ ∑ e ∈ G.edgeFinset,
            (∑ K ∈ (Finset.univ : Finset (Finset V)).filter (fun K => e ∈ triEdges K), w K) * dE d e :=
          Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right (hcover e he) (hdE0 e)
      _ = ∑ e ∈ G.edgeFinset, ∑ K : Finset V, if e ∈ triEdges K then w K * dE d e else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_mul, Finset.sum_filter]
      _ = ∑ K : Finset V, ∑ e ∈ G.edgeFinset, if e ∈ triEdges K then w K * dE d e else 0 :=
          Finset.sum_comm
      _ ≤ ∑ K : Finset V, w K * ∑ e ∈ triEdges K, dE d e := by
          refine Finset.sum_le_sum fun K _ => ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
          have hsub : G.edgeFinset.filter (fun e => e ∈ triEdges K) ⊆ triEdges K :=
            fun e he => (Finset.mem_filter.mp he).2
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ =>
            mul_nonneg (hw.1 K) (hdE0 e)
  calc edgeSum G d ≤ ∑ K : Finset V, w K * ∑ e ∈ triEdges K, dE d e := hstep1
    _ ≤ ∑ K : Finset V, w K * ((K.card : ℝ) ^ 2 / 4 * Cq d) :=
        Finset.sum_le_sum fun K _ => mul_le_mul_of_nonneg_left (clique_edgeSum_le hd K) (hw.1 K)
    _ = (∑ K : Finset V, w K * (K.card : ℝ) ^ 2 / 4) * Cq d := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun K _ => by ring

/-! ## Direct `L(G) ≤ κ(G)` via `StarCAT0.metricStar_CAT0` -/

omit [Fintype V] [DecidableEq V] in
/-- Any pullback of `tripodD α` (`α ≥ 0`) along `π : V → Fin 3` is a `CAT(0)` configuration
(in `metricStar 3 ℓ`, where `ℓ = max α₀ (max α₁ α₂)`). -/
theorem isCAT0Config_pullback_tripod (π : V → Fin 3) {α : Fin 3 → ℝ} (hα : ∀ i, 0 ≤ α i) :
    IsCAT0Config (fun u v => tripodD α (π u) (π v)) := by
  let ℓ : ℝ := max (α 0) (max (α 1) (α 2))
  have hmem : ∀ i : Fin 3, α i ∈ Set.Icc (0 : ℝ) ℓ := fun i => by
    refine ⟨hα i, ?_⟩
    fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨metricStar 3 ℓ, inferInstance, metricStar_CAT0 3 ℓ,
    fun u => starPt (π u) (α (π u)) (hmem (π u)), fun u v => ?_⟩
  dsimp only
  rw [dist_starPt']
  unfold tripodD
  by_cases h : π u = π v
  · rw [ite_eq_left h, ite_eq_left h, h, sub_self, abs_zero]
  · rw [ite_eq_right h, ite_eq_right h]

/-- `L(G) ≤ κ(G)` directly via `metricStar_CAT0`. -/
theorem L_le_kappa_direct (G : SimpleGraph V) [DecidableRel G.Adj] : L G ≤ kappa G := by
  have hκ0 : 0 ≤ kappa G := kappaOver_nonneg_of G IsCAT0Config fun d ⟨Y, _, _, x, hx⟩ =>
    { self_eq_zero := fun u => by rw [hx, dist_self]
      symm := fun u v => by rw [hx, hx, dist_comm]
      triangle := fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _ }
  have hcat_pm : ∀ d : V → V → ℝ, IsCAT0Config d → IsPseudometric d := fun d ⟨Y, _, _, x, hx⟩ =>
    { self_eq_zero := fun u => by rw [hx, dist_self]
      symm := fun u v => by rw [hx, hx, dist_comm]
      triangle := fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _ }
  -- Helper: any tripod `α ≥ 0` with `Cq ≤ M` gives `edgeSum ≤ kappa G * M`
  have htrip : ∀ (π : V → Fin 3) (α : Fin 3 → ℝ) (hα : ∀ k, 0 ≤ α k) (M : ℝ),
      Cq (fun u v => tripodD α (π u) (π v)) ≤ M →
      edgeSum G (fun u v => tripodD α (π u) (π v)) ≤ kappa G * M := fun π α hα M hCq =>
    le_trans (edgeSum_le_kappaOver_of G IsCAT0Config hcat_pm (isCAT0Config_pullback_tripod π hα))
      (mul_le_mul_of_nonneg_left hCq hκ0)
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
    obtain ⟨hxpos, hypos, hzpos, hd0p, hd1p, hd2p⟩ := htri
    set s : ℝ := x * y + y * z + z * x
    set d0 : ℝ := x * z + y * z - x * y
    set d1 : ℝ := x * y + y * z - x * z
    set d2 : ℝ := x * y + x * z - y * z
    have hspos : 0 < s := by positivity
    let α : Fin 3 → ℝ := ![1 / d0, 1 / d1, 1 / d2]
    have hα : ∀ k, 0 ≤ α k := fun k => by fin_cases k <;> simp [α] <;> positivity
    let M : ℝ := 1 / d0 + 1 / d1 + 1 / d2 - 1 / s
    set E : ℝ := x * (1 / d0 + 1 / d1) + y * (1 / d0 + 1 / d2) + z * (1 / d1 + 1 / d2)
    have hM_eq : M = 4 * x * y * z * E / s ^ 2 := by
      dsimp only [M, E]; field_simp [hd0p.ne', hd1p.ne', hd2p.ne', hspos.ne']
      dsimp only [s, d0, d1, d2]; ring
    have hMpos : 0 < M := by rw [hM_eq]; positivity
    have hCq : Cq (fun u v => tripodD α (π u) (π v)) ≤ M := by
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
        field_simp [hd0p.ne', hd1p.ne', hd2p.ne', hspos.ne']; rw [← hdsum]; ring
      have hnn : 0 ≤ 1 / d0 * ((1 - 2 * W0) - d0 / s) ^ 2 +
          1 / d1 * ((1 - 2 * W1) - d1 / s) ^ 2 +
          1 / d2 * ((1 - 2 * W2) - d2 / s) ^ 2 := by positivity
      linarith
    have hprod_le := htrip π α hα M hCq
    have hes : edgeSum G (fun u v => tripodD α (π u) (π v)) = E := by
      rw [edgeSum_pullback_fin3 G π (tripodD_isPseudometric hα)]
      simp [tripodD, α, E]; rfl
    rw [hes, hM_eq] at hprod_le
    have hes_pos : 0 < E := by positivity
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * x * y * z)]
    have h1 : E * s ^ 2 ≤ kappa G * (4 * x * y * z) * E := by
      have hm := mul_le_mul_of_nonneg_right hprod_le (by positivity : (0 : ℝ) ≤ s ^ 2)
      have hmul : kappa G * (4 * x * y * z * E / s ^ 2) * s ^ 2 =
          kappa G * (4 * x * y * z) * E := by field_simp [hspos.ne']
      linarith
    rw [mul_comm E (s ^ 2)] at h1
    exact le_of_mul_le_mul_right h1 hes_pos
  · have hcut : ∀ i : Fin 3,
        (if i = 0 then x + y else if i = 1 then x + z else y + z) ≤ kappa G := by
      intro i
      let α : Fin 3 → ℝ := fun k => if k = i then 1 else 0
      have hα : ∀ k, 0 ≤ α k := fun k => by dsimp only [α]; split_ifs <;> norm_num
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have hCq : Cq (fun u v => tripodD α (π u) (π v)) ≤ 1 := by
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
      have hle := htrip π α hα 1 hCq
      have hes : edgeSum G (fun u v => tripodD α (π u) (π v)) =
          (if i = 0 then x + y else if i = 1 then x + z else y + z) := by
        rw [edgeSum_pullback_fin3 G π (tripodD_isPseudometric hα)]
        rcases hcases with rfl | rfl | rfl <;> simp [tripodD, α] <;> rfl
      rw [hes, mul_one] at hle
      exact hle
    have h0 := hcut 0; have h1 := hcut 1; have h2 := hcut 2
    simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide] at h0 h1 h2
    have hab : a + b = x + y ∨ a + b = x + z ∨ a + b = y + z := by
      rcases min_choice x (min y z) with h | h
      · exact Or.inr (Or.inr (by linarith))
      · rcases min_choice y z with hyz | hyz
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inl (by linarith)
    rcases hab with h | h | h <;> linarith

theorem kappaP_le_kappaM_direct (G : SimpleGraph V) [DecidableRel G.Adj] :
    kappaP G ≤ kappaM G :=
  kappaOver_le_of G (fun d => IsPseudometric d ∧ IsPtolemaic d) (fun _ h => h.1)
    (kappaOver_nonneg_of G IsPseudometric fun _ h => h)
    fun _ hd => edgeSum_le_kappaOver_of G IsPseudometric (fun _ h => h) hd.1

/-! ## Edge sum over a clique partition -/

theorem edgeFinset_eq_biUnion_clique {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset (Finset V)} {s : ℕ} (hT : IsCliquePartition G T s) :
    G.edgeFinset = T.biUnion triEdges := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_biUnion,
      mem_triEdges]
    constructor
    · intro huv
      obtain ⟨Q, ⟨hQT, huQ, hvQ⟩, -⟩ := hT.existsUnique u v huv
      exact ⟨Q, hQT, huQ, hvQ, huv.ne⟩
    · rintro ⟨Q, hQT, huQ, hvQ, huv⟩
      exact hT.isClique Q hQT huQ hvQ huv

omit [Fintype V] in
theorem triEdges_disjoint_clique {G : SimpleGraph V} {T : Finset (Finset V)} {s : ℕ}
    (hT : IsCliquePartition G T s) : (T : Set (Finset V)).PairwiseDisjoint triEdges := by
  intro Q hQ Q' hQ' hne
  rw [Function.onFun, Finset.disjoint_left]
  intro e he he'
  induction e using Sym2.ind with
  | h u v =>
    obtain ⟨hu, hv, huv⟩ := mem_triEdges.mp he
    obtain ⟨hu', hv', _⟩ := mem_triEdges.mp he'
    have hadj : G.Adj u v := hT.isClique Q hQ hu hv huv
    obtain ⟨Q₀, -, huniq⟩ := hT.existsUnique u v hadj
    exact hne ((huniq Q ⟨hQ, hu, hv⟩).trans (huniq Q' ⟨hQ', hu', hv'⟩).symm)

theorem sum_edgeFinset_clique {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}
    {s : ℕ} (hT : IsCliquePartition G T s) {M : Type*} [AddCommMonoid M] (f : Sym2 V → M) :
    ∑ e ∈ G.edgeFinset, f e = ∑ Q ∈ T, ∑ e ∈ triEdges Q, f e := by
  rw [edgeFinset_eq_biUnion_clique hT, Finset.sum_biUnion (triEdges_disjoint_clique hT)]

theorem kappaM_le_cliquePartition {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}
    {s : ℕ} (hT : IsCliquePartition G T s) : kappaM G ≤ (T.card : ℝ) * (s : ℝ) ^ 2 / 4 := by
  let w : Finset V → ℝ := fun K => if K ∈ T then 1 else 0
  have hw : IsFracCliqueCover G w := by
    refine ⟨fun K => by dsimp only [w]; split_ifs <;> norm_num, fun K hK => ?_, fun u v huv => ?_⟩
    · dsimp only [w] at hK
      by_cases hKT : K ∈ T
      · exact hT.isClique K hKT
      · simp [hKT] at hK
    · obtain ⟨Q, ⟨hQT, huQ, hvQ⟩, -⟩ := hT.existsUnique u v huv
      have hQmem : Q ∈ (Finset.univ : Finset (Finset V)).filter (fun K => u ∈ K ∧ v ∈ K) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ Q, huQ, hvQ⟩
      calc (1 : ℝ) = w Q := by simp [w, hQT]
        _ ≤ ∑ K ∈ (Finset.univ : Finset (Finset V)).filter (fun K => u ∈ K ∧ v ∈ K), w K :=
            Finset.single_le_sum (fun K _ => by dsimp only [w]; split_ifs <;> norm_num) hQmem
  have hsum : ∑ K : Finset V, w K * (K.card : ℝ) ^ 2 / 4 = (T.card : ℝ) * (s : ℝ) ^ 2 / 4 := by
    simp only [w, ite_mul, one_mul, zero_mul, ite_div, zero_div, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    trans ∑ _Q ∈ T, (s : ℝ) ^ 2 / 4
    · exact Finset.sum_congr rfl fun Q hQ => by rw [hT.card_eq Q hQ]
    · rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hle := kappaOver_le_of G IsPseudometric (fun _ h => h) (by positivity)
    fun d hd => hsum ▸ edgeSum_le_fracCliqueCover hw hd
  exact hle

/-! ## `SDP(G)` bounds for a balanced-profile clique partition -/

theorem sdp_clique_le (Q : Finset V) (y : V → V → ℝ) (hy : ∀ u, ∑ i : V, (y u i) ^ 2 = 1) :
    ∑ e ∈ triEdges Q,
      Sym2.lift ⟨fun u v => (1 - ∑ i : V, y u i * y v i) / 2,
        fun u v => by
          dsimp only
          have : ∑ i : V, y u i * y v i = ∑ i : V, y v i * y u i :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
          rw [this]⟩ e =
      ((Q.card : ℝ) ^ 2 - ∑ i : V, (∑ u ∈ Q, y u i) ^ 2) / 4 := by
  let f : V → V → ℝ := fun u v => 1 - ∑ i : V, y u i * y v i
  have hf_symm : ∀ u v, f u v = f v u := fun u v => by
    dsimp only [f]; congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hf_diag : ∀ u, f u u = 0 := fun u => by
    dsimp only [f]
    have h1 : ∑ i : V, y u i * y u i = 1 := by simpa only [sq] using hy u
    linarith
  have hdouble : ∑ u ∈ Q, ∑ v ∈ Q, f u v =
      4 * ∑ e ∈ triEdges Q,
        Sym2.lift ⟨fun u v => f u v / 2, fun u v => by dsimp only; rw [hf_symm]⟩ e := by
    have hfib : ∑ u ∈ Q, ∑ v ∈ Q, f u v = ∑ p ∈ Q.offDiag, f p.1 p.2 := by
      rw [← Finset.sum_product']
      have hpart := Finset.sum_filter_add_sum_filter_not (Q ×ˢ Q) (fun p : V × V => p.1 = p.2)
        (fun p => f p.1 p.2)
      have hdiag : ∑ p ∈ (Q ×ˢ Q).filter (fun p : V × V => p.1 = p.2), f p.1 p.2 = 0 :=
        Finset.sum_eq_zero fun p hp => by rw [(Finset.mem_filter.mp hp).2, hf_diag]
      have hoff : (Q ×ˢ Q).filter (fun p : V × V => ¬ p.1 = p.2) = Q.offDiag := by
        ext ⟨u, v⟩; simp [Finset.mem_offDiag, and_assoc]
      rw [hdiag, zero_add, hoff] at hpart
      exact hpart.symm
    rw [hfib]
    have hmaps : ∀ p ∈ Q.offDiag, s(p.1, p.2) ∈ triEdges Q := fun p hp => by
      rw [Finset.mem_offDiag] at hp; exact mem_triEdges.mpr ⟨hp.1, hp.2.1, hp.2.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨ha, hb, hab⟩ := mem_triEdges.mp he
      have hfilt : Q.offDiag.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Sym2.eq_iff, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨ha, hb, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hb, ha, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hfilt, Finset.sum_pair (by intro h; exact hab (Prod.mk.inj h).1), Sym2.lift_mk,
        hf_symm b a]
      ring
  have hcalc : ∑ u ∈ Q, ∑ v ∈ Q, f u v = (Q.card : ℝ) ^ 2 - ∑ i : V, (∑ u ∈ Q, y u i) ^ 2 := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsq : ∑ u ∈ Q, ∑ v ∈ Q, ∑ i : V, y u i * y v i = ∑ i : V, (∑ u ∈ Q, y u i) ^ 2 := by
      have h1 : ∀ u ∈ Q, ∑ v ∈ Q, ∑ i : V, y u i * y v i = ∑ i : V, ∑ v ∈ Q, y u i * y v i :=
        fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sq, Finset.sum_mul_sum]
    rw [hsq]
    ring
  have hgoal : 4 * (∑ e ∈ triEdges Q,
        Sym2.lift ⟨fun u v => (1 - ∑ i : V, y u i * y v i) / 2,
          fun u v => by
            dsimp only
            have : ∑ i : V, y u i * y v i = ∑ i : V, y v i * y u i :=
              Finset.sum_congr rfl fun i _ => mul_comm _ _
            rw [this]⟩ e) =
      (Q.card : ℝ) ^ 2 - ∑ i : V, (∑ u ∈ Q, y u i) ^ 2 := by
    rw [← hcalc]; exact hdouble.symm
  linarith

theorem SDP_le_cliquePartition {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}
    {s : ℕ} (hT : IsCliquePartition G T s) : SDP G ≤ (T.card : ℝ) * (s : ℝ) ^ 2 / 4 := by
  unfold SDP
  rcases Set.eq_empty_or_nonempty
      {r : ℝ | ∃ y : V → V → ℝ, (∀ u, ∑ i : V, (y u i) ^ 2 = 1) ∧ r = sdpVal G y} with he | hne
  · rw [he, Real.sSup_empty]; positivity
  · refine csSup_le hne ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [sdpVal, sum_edgeFinset_clique hT]
    calc ∑ Q ∈ T, ∑ e ∈ triEdges Q, _
        = ∑ Q ∈ T, ((Q.card : ℝ) ^ 2 - ∑ i : V, (∑ u ∈ Q, y u i) ^ 2) / 4 :=
          Finset.sum_congr rfl fun Q _ => sdp_clique_le Q y hy
      _ ≤ ∑ Q ∈ T, (s : ℝ) ^ 2 / 4 := by
          refine Finset.sum_le_sum fun Q hQ => ?_
          rw [hT.card_eq Q hQ]
          have hnn : 0 ≤ ∑ i : V, (∑ u ∈ Q, y u i) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith
      _ = (T.card : ℝ) * (s : ℝ) ^ 2 / 4 := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Three unit vectors in `ℝ²` satisfying `k₀ v₀ + k₁ v₁ + k₂ v₂ = 0` for any balanced profile `k`. -/
theorem exists_balanced_unit_vecs2 {s : ℕ} {k : Fin 3 → ℕ}
    (hk : IsBalancedProfile s k) :
    ∃ v : Fin 3 → Fin 2 → ℝ,
      (∀ c : Fin 3, (v c 0) ^ 2 + (v c 1) ^ 2 = 1) ∧
      (∀ j : Fin 2, (k 0 : ℝ) * v 0 j + (k 1 : ℝ) * v 1 j + (k 2 : ℝ) * v 2 j = 0) := by
  obtain ⟨hsum, hbal⟩ := hk
  split_ifs at hbal with hodd
  · have ha : 0 < (k 0 : ℝ) := by have := hbal 1; have := hbal 2; exact_mod_cast (by omega : 0 < k 0)
    have hb : 0 < (k 1 : ℝ) := by have := hbal 0; have := hbal 2; exact_mod_cast (by omega : 0 < k 1)
    have hc : 0 < (k 2 : ℝ) := by have := hbal 0; have := hbal 1; exact_mod_cast (by omega : 0 < k 2)
    set a : ℝ := (k 0 : ℝ); set b : ℝ := (k 1 : ℝ); set c : ℝ := (k 2 : ℝ)
    let c1 : ℝ := (c ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b)
    let c2 : ℝ := (b ^ 2 - a ^ 2 - c ^ 2) / (2 * a * c)
    have htri : 0 ≤ 1 - c1 ^ 2 := by
      have h1 : 0 < a + b - c := by
        have := hbal 2; have hlt : (k 2 : ℝ) < (k 0 : ℝ) + (k 1 : ℝ) := by exact_mod_cast (by omega : k 2 < k 0 + k 1)
        linarith
      have h2 : 0 < a + c - b := by
        have := hbal 1; have hlt : (k 1 : ℝ) < (k 0 : ℝ) + (k 2 : ℝ) := by exact_mod_cast (by omega : k 1 < k 0 + k 2)
        linarith
      have h3 : 0 < b + c - a := by
        have := hbal 0; have hlt : (k 0 : ℝ) < (k 1 : ℝ) + (k 2 : ℝ) := by exact_mod_cast (by omega : k 0 < k 1 + k 2)
        linarith
      have h4 : 0 < a + b + c := by positivity
      have hid : 1 - c1 ^ 2 = (a + b + c) * (a + b - c) * (a + c - b) * (b + c - a) /
          (4 * a ^ 2 * b ^ 2) := by
        dsimp only [c1]; field_simp [ha.ne', hb.ne']; ring
      rw [hid]; positivity
    let s1 : ℝ := Real.sqrt (1 - c1 ^ 2)
    let s2 : ℝ := -(b / c) * s1
    let vec : Fin 3 → Fin 2 → ℝ
      | 0, 0 => 1 | 0, 1 => 0
      | 1, 0 => c1 | 1, 1 => s1
      | 2, 0 => c2 | 2, 1 => s2
    refine ⟨vec, fun r => ?_, fun j => ?_⟩
    · have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simp [vec]
      · simp only [vec]; have hs1 : s1 ^ 2 = 1 - c1 ^ 2 := Real.sq_sqrt htri; linarith
      · simp only [vec]
        have hs1 : s1 ^ 2 = 1 - c1 ^ 2 := Real.sq_sqrt htri
        have hsq : c2 ^ 2 + s2 ^ 2 = 1 := by
          dsimp only [s2]
          rw [show (-(b / c) * s1) ^ 2 = (b / c) ^ 2 * s1 ^ 2 by ring, hs1]
          dsimp only [c1, c2]; field_simp [ha.ne', hb.ne', hc.ne']; ring
        exact hsq
    · have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · simp only [vec]; dsimp only [c1, c2]; field_simp [ha.ne', hb.ne', hc.ne']; ring
      · simp only [vec]; dsimp only [s2]; field_simp [hc.ne']; ring
  · obtain ⟨i, hi0, hother⟩ := hbal
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · let vec : Fin 3 → Fin 2 → ℝ := fun r j => if j = 1 then 0 else if r = 2 then -1 else 1
      refine ⟨vec, fun r => ?_, fun j => ?_⟩
      · have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [vec]
      have h12 : (k 1 : ℝ) = (k 2 : ℝ) := by
        have a1 := hother 1 (by decide); have a2 := hother 2 (by decide)
        exact_mod_cast (by omega : k 1 = k 2)
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> simp [vec, hi0, h12]
    · let vec : Fin 3 → Fin 2 → ℝ := fun r j => if j = 1 then 0 else if r = 2 then -1 else 1
      refine ⟨vec, fun r => ?_, fun j => ?_⟩
      · have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [vec]
      have h02 : (k 0 : ℝ) = (k 2 : ℝ) := by
        have a0 := hother 0 (by decide); have a2 := hother 2 (by decide)
        exact_mod_cast (by omega : k 0 = k 2)
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> simp [vec, hi0, h02]
    · let vec : Fin 3 → Fin 2 → ℝ := fun r j => if j = 1 then 0 else if r = 1 then -1 else 1
      refine ⟨vec, fun r => ?_, fun j => ?_⟩
      · have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [vec]
      have h01 : (k 0 : ℝ) = (k 1 : ℝ) := by
        have a0 := hother 0 (by decide); have a1 := hother 1 (by decide)
        exact_mod_cast (by omega : k 0 = k 1)
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> simp [vec, hi0, h01]

theorem SDP_ge_balanced {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}
    {s : ℕ} (hs : 2 ≤ s) (hT1 : 1 ≤ T.card) (hT : IsCliquePartition G T s)
    (π : V → Fin 3) {k : Fin 3 → ℕ} (hk : IsBalancedProfile s k)
    (hprof : ∀ Q ∈ T, ∀ i : Fin 3, profileOf π Q i = k i) :
    (T.card : ℝ) * (s : ℝ) ^ 2 / 4 ≤ SDP G := by
  obtain ⟨Q₀, hQ₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have h2leV : 2 ≤ Q₀.card := by rw [hT.card_eq Q₀ hQ₀]; exact hs
  obtain ⟨v₀, hv₀, v₁, hv₁, hv01⟩ := Finset.one_lt_card.mp (by omega : 1 < Q₀.card)
  obtain ⟨vec, hunit, hbal⟩ := exists_balanced_unit_vecs2 hk
  let y : V → V → ℝ := fun u i =>
    if i = v₀ then vec (π u) 0 else if i = v₁ then vec (π u) 1 else 0
  have hy_unit : ∀ u, ∑ i : V, (y u i) ^ 2 = 1 := by
    intro u
    have hsplit : ∑ i : V, (y u i) ^ 2 = (y u v₀) ^ 2 + (y u v₁) ^ 2 := by
      rw [← Finset.sum_subset (s₁ := {v₀, v₁}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hv01]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [y, hi.1, hi.2]
    rw [hsplit]
    simp only [y, ↓reduceIte, hv01.symm]
    exact hunit (π u)
  have hy_zero : ∀ Q ∈ T, ∀ i : V, ∑ u ∈ Q, y u i = 0 := by
    intro Q hQ i
    have hfib : ∑ u ∈ Q, y u i = ∑ r : Fin 3, ∑ u ∈ Q with π u = r, y u i :=
      (Finset.sum_fiberwise_of_maps_to (fun u _ => Finset.mem_univ (π u)) _).symm
    rw [hfib, Fin.sum_univ_three]
    have hconst : ∀ r : Fin 3, ∑ u ∈ Q with π u = r, y u i =
        (k r : ℝ) * (if i = v₀ then vec r 0 else if i = v₁ then vec r 1 else 0) := by
      intro r
      trans ∑ _u ∈ Q.filter (fun u => π u = r),
          (if i = v₀ then vec r 0 else if i = v₁ then vec r 1 else 0)
      · refine Finset.sum_congr rfl fun u hu => ?_
        dsimp only [y]; rw [(Finset.mem_filter.mp hu).2]
      · rw [Finset.sum_const, nsmul_eq_mul]
        congr 1
        exact_mod_cast hprof Q hQ r
    rw [hconst 0, hconst 1, hconst 2]
    by_cases hi0 : i = v₀
    · simp only [hi0, ↓reduceIte]; exact hbal 0
    · by_cases hi1 : i = v₁
      · simp only [hi1, hv01.symm, ↓reduceIte]; exact hbal 1
      · simp only [hi0, hi1, ↓reduceIte]; ring
  have hsdp : sdpVal G y = (T.card : ℝ) * (s : ℝ) ^ 2 / 4 := by
    rw [sdpVal, sum_edgeFinset_clique hT]
    trans ∑ Q ∈ T, (s : ℝ) ^ 2 / 4
    · refine Finset.sum_congr rfl fun Q hQ => ?_
      rw [sdp_clique_le Q y hy_unit, hT.card_eq Q hQ]
      have hz : ∑ i : V, (∑ u ∈ Q, y u i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hy_zero Q hQ i]; ring
      rw [hz, sub_zero]
    · rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hbdd : BddAbove {r : ℝ | ∃ y : V → V → ℝ, (∀ u, ∑ i : V, (y u i) ^ 2 = 1) ∧ r = sdpVal G y} := by
    refine ⟨(T.card : ℝ) * (s : ℝ) ^ 2 / 4, ?_⟩
    rintro _ ⟨y', hy', rfl⟩
    rw [sdpVal, sum_edgeFinset_clique hT]
    calc ∑ Q ∈ T, ∑ e ∈ triEdges Q, _
        = ∑ Q ∈ T, ((Q.card : ℝ) ^ 2 - ∑ i : V, (∑ u ∈ Q, y' u i) ^ 2) / 4 :=
          Finset.sum_congr rfl fun Q _ => sdp_clique_le Q y' hy'
      _ ≤ ∑ Q ∈ T, (s : ℝ) ^ 2 / 4 := Finset.sum_le_sum fun Q hQ => by
          rw [hT.card_eq Q hQ]
          have hnn : 0 ≤ ∑ i : V, (∑ u ∈ Q, y' u i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith
      _ = (T.card : ℝ) * (s : ℝ) ^ 2 / 4 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [← hsdp]
  exact le_csSup hbdd ⟨y, hy_unit, rfl⟩

/-! ## `L(G) ≥ t s² / 4` (and `maxcut(G) ≥ t s² / 4` for even `s`) -/

omit [Fintype V] in
theorem clique_cross_count (π : V → Fin 3) (Q : Finset V) {i j : Fin 3} (hij : i ≠ j) :
    (∑ e ∈ triEdges Q, if e.map π = s(i, j) then (1 : ℕ) else 0) =
      profileOf π Q i * profileOf π Q j := by
  let A := Q.filter (fun u => π u = i)
  let B := Q.filter (fun u => π u = j)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro u hu hv
    exact hij ((Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hv).2)
  have hcard : ((triEdges Q).filter (fun e => e.map π = s(i, j))).card = A.card * B.card := by
    have heq : (triEdges Q).filter (fun e => e.map π = s(i, j)) =
        (A ×ˢ B).image (fun p => s(p.1, p.2)) := by
      ext e
      induction e using Sym2.ind with
      | h u v =>
        simp only [Finset.mem_filter, mem_triEdges, Sym2.map_mk, Sym2.eq_iff, Finset.mem_image,
          Finset.mem_product, Prod.exists, A, B]
        constructor
        · rintro ⟨⟨hu, hv, _⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact ⟨u, v, ⟨⟨hu, h1⟩, ⟨hv, h2⟩⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨v, u, ⟨⟨hv, h2⟩, ⟨hu, h1⟩⟩, Or.inr ⟨rfl, rfl⟩⟩
        · rintro ⟨a, b, ⟨⟨ha, hai⟩, ⟨hb, hbj⟩⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨⟨ha, hb, fun h => hij (hai.symm.trans (h ▸ hbj))⟩, Or.inl ⟨hai, hbj⟩⟩
          · exact ⟨⟨hb, ha, fun h => hij (hai.symm.trans (h ▸ hbj))⟩, Or.inr ⟨hbj, hai⟩⟩
    rw [heq, Finset.card_image_of_injOn, Finset.card_product]
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' hEq
    rw [Finset.mem_coe, Finset.mem_product] at hab hab'
    simp only [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd ((Finset.mem_filter.mp hab.1).2.symm.trans (Finset.mem_filter.mp hab'.2).2) hij
  rw [← Finset.card_filter, hcard]
  rfl

theorem crossWeight_cliquePartition {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset (Finset V)} {s : ℕ} (hT : IsCliquePartition G T s) (π : V → Fin 3)
    {k : Fin 3 → ℕ} (hprof : ∀ Q ∈ T, ∀ i : Fin 3, profileOf π Q i = k i)
    {i j : Fin 3} (hij : i ≠ j) :
    crossWeight G π i j = T.card * (k i * k j) := by
  rw [crossWeight, Finset.card_filter, sum_edgeFinset_clique hT]
  trans ∑ _Q ∈ T, k i * k j
  · refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [clique_cross_count π Q hij, hprof Q hQ i, hprof Q hQ j]
  · rw [Finset.sum_const, smul_eq_mul]

theorem omega_balanced_profile {s : ℕ} (hs : 2 ≤ s) {k : Fin 3 → ℕ} (hk : IsBalancedProfile s k) :
    ω ((k 0 * k 1 : ℕ) : ℝ) ((k 0 * k 2 : ℕ) : ℝ) ((k 1 * k 2 : ℕ) : ℝ) = (s : ℝ) ^ 2 / 4 := by
  obtain ⟨hsum, hbal⟩ := hk
  split_ifs at hbal with hodd
  · -- Odd `s`: all `k_i > 0`, generic branch
    have hk0 : 0 < (k 0 : ℝ) := by
      have := hbal 1; have := hbal 2; exact_mod_cast (by omega : 0 < k 0)
    have hk1 : 0 < (k 1 : ℝ) := by
      have := hbal 0; have := hbal 2; exact_mod_cast (by omega : 0 < k 1)
    have hk2 : 0 < (k 2 : ℝ) := by
      have := hbal 0; have := hbal 1; exact_mod_cast (by omega : 0 < k 2)
    have hsumR : (k 0 : ℝ) + (k 1 : ℝ) + (k 2 : ℝ) = (s : ℝ) := by exact_mod_cast hsum
    have hlt0 : 2 * (k 0 : ℝ) < (s : ℝ) := by exact_mod_cast hbal 0
    have hlt1 : 2 * (k 1 : ℝ) < (s : ℝ) := by exact_mod_cast hbal 1
    have hlt2 : 2 * (k 2 : ℝ) < (s : ℝ) := by exact_mod_cast hbal 2
    push_cast
    set x : ℝ := (k 0 : ℝ) * (k 1 : ℝ)
    set y : ℝ := (k 0 : ℝ) * (k 2 : ℝ)
    set z : ℝ := (k 1 : ℝ) * (k 2 : ℝ)
    unfold ω
    dsimp only
    set a := max x (max y z)
    set c := min x (min y z)
    set b := x + y + z - a - c
    have hcond : (a + b) * c > a * b := by
      have hprod : 0 < (k 0 : ℝ) * (k 1 : ℝ) * (k 2 : ℝ) := by positivity
      have h1 : x * y < x * z + y * z := by
        dsimp only [x, y, z]
        have hlt : (k 0 : ℝ) < (k 1 : ℝ) + (k 2 : ℝ) := by linarith
        have hm := mul_lt_mul_of_pos_left hlt hprod
        linarith [show (k 0 : ℝ) * (k 1 : ℝ) * (k 2 : ℝ) * (k 0 : ℝ) =
            (k 0 : ℝ) * (k 1 : ℝ) * ((k 0 : ℝ) * (k 2 : ℝ)) by ring,
          show (k 0 : ℝ) * (k 1 : ℝ) * (k 2 : ℝ) * ((k 1 : ℝ) + (k 2 : ℝ)) =
            (k 0 : ℝ) * (k 1 : ℝ) * ((k 1 : ℝ) * (k 2 : ℝ)) +
            (k 0 : ℝ) * (k 2 : ℝ) * ((k 1 : ℝ) * (k 2 : ℝ)) by ring]
      have h2 : x * z < x * y + y * z := by
        dsimp only [x, y, z]
        have hlt : (k 1 : ℝ) < (k 0 : ℝ) + (k 2 : ℝ) := by linarith
        have hm := mul_lt_mul_of_pos_left hlt hprod
        linarith [show (k 0 : ℝ) * (k 1 : ℝ) * (k 2 : ℝ) * (k 1 : ℝ) =
            (k 0 : ℝ) * (k 1 : ℝ) * ((k 1 : ℝ) * (k 2 : ℝ)) by ring,
          show (k 0 : ℝ) * (k 1 : ℝ) * (k 2 : ℝ) * ((k 0 : ℝ) + (k 2 : ℝ)) =
            (k 0 : ℝ) * (k 1 : ℝ) * ((k 0 : ℝ) * (k 2 : ℝ)) +
            (k 0 : ℝ) * (k 2 : ℝ) * ((k 1 : ℝ) * (k 2 : ℝ)) by ring]
      have h3 : y * z < x * y + x * z := by
        dsimp only [x, y, z]
        have hlt : (k 2 : ℝ) < (k 0 : ℝ) + (k 1 : ℝ) := by linarith
        have hm := mul_lt_mul_of_pos_left hlt hprod
        linarith [show (k 0 : ℝ) * (k 1 : ℝ) * (k 2 : ℝ) * (k 2 : ℝ) =
            (k 0 : ℝ) * (k 2 : ℝ) * ((k 1 : ℝ) * (k 2 : ℝ)) by ring,
          show (k 0 : ℝ) * (k 1 : ℝ) * (k 2 : ℝ) * ((k 0 : ℝ) + (k 1 : ℝ)) =
            (k 0 : ℝ) * (k 1 : ℝ) * ((k 0 : ℝ) * (k 2 : ℝ)) +
            (k 0 : ℝ) * (k 1 : ℝ) * ((k 1 : ℝ) * (k 2 : ℝ)) by ring]
      rcases le_total x y with hxy | hxy <;> rcases le_total y z with hyz | hyz <;>
        rcases le_total x z with hxz | hxz
      all_goals
        have ha : a = max x (max y z) := rfl
        have hc : c = min x (min y z) := rfl
        have hb : b = x + y + z - a - c := rfl
        simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, hxy, hyz, hxz] at ha hc
        rw [ha, hc] at hb ⊢
        rw [hb]
        nlinarith
    rw [ite_eq_left hcond]
    have hne : (k 0 : ℝ) * (k 1 : ℝ) * (k 2 : ℝ) ≠ 0 := by positivity
    dsimp only [x, y, z]
    field_simp [hk0.ne', hk1.ne', hk2.ne']
    rw [← hsumR]
    ring
  · -- Even `s`: one `k_i = 0`, the other two are `s / 2`
    obtain ⟨i, hi0, hother⟩ := hbal
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have h2 : ∀ j : Fin 3, j ≠ i → (k j : ℝ) = (s : ℝ) / 2 := fun j hj => by
      have : (2 * k j : ℝ) = (s : ℝ) := by exact_mod_cast hother j hj
      linarith
    push_cast
    rcases hcases with rfl | rfl | rfl
    · rw [hi0, Nat.cast_zero, h2 1 (by decide), h2 2 (by decide)]
      simp only [zero_mul]
      unfold ω; dsimp only
      have hs0 : (0 : ℝ) ≤ (s : ℝ) / 2 * ((s : ℝ) / 2) := by positivity
      simp only [max_eq_right hs0, min_eq_left hs0, min_self, mul_zero]
      rw [ite_eq_right (by nlinarith : ¬ (0 : ℝ) > _)]
      ring
    · rw [hi0, Nat.cast_zero, h2 0 (by decide), h2 2 (by decide)]
      simp only [mul_zero, zero_mul]
      unfold ω; dsimp only
      have hs0 : (0 : ℝ) ≤ (s : ℝ) / 2 * ((s : ℝ) / 2) := by positivity
      simp only [max_eq_left hs0, max_eq_right hs0, min_eq_right hs0, min_self, mul_zero]
      rw [ite_eq_right (by nlinarith : ¬ (0 : ℝ) > _)]
      ring
    · rw [hi0, Nat.cast_zero, h2 0 (by decide), h2 1 (by decide)]
      simp only [mul_zero]
      unfold ω; dsimp only
      have hs0 : (0 : ℝ) ≤ (s : ℝ) / 2 * ((s : ℝ) / 2) := by positivity
      simp only [max_eq_left hs0, min_eq_right hs0, max_self, min_self, mul_zero]
      rw [ite_eq_right (by nlinarith : ¬ (0 : ℝ) > _)]
      ring

theorem L_ge_balanced {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)} {s : ℕ}
    (hs : 2 ≤ s) (hT1 : 1 ≤ T.card) (hT : IsCliquePartition G T s) (π : V → Fin 3)
    {k : Fin 3 → ℕ} (hk : IsBalancedProfile s k)
    (hprof : ∀ Q ∈ T, ∀ i : Fin 3, profileOf π Q i = k i) :
    (T.card : ℝ) * (s : ℝ) ^ 2 / 4 ≤ L G := by
  have hL := le_L G π
  rw [crossWeight_cliquePartition hT π hprof (by decide : (0 : Fin 3) ≠ 1),
    crossWeight_cliquePartition hT π hprof (by decide : (0 : Fin 3) ≠ 2),
    crossWeight_cliquePartition hT π hprof (by decide : (1 : Fin 3) ≠ 2)] at hL
  have htpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT1
  simp only [Nat.cast_mul] at hL
  have hsmul := ω_smul (T.card : ℝ) ((k 0 * k 1 : ℕ) : ℝ) ((k 0 * k 2 : ℕ) : ℝ)
    ((k 1 * k 2 : ℕ) : ℝ) htpos
  simp only [Nat.cast_mul] at hsmul
  rw [hsmul] at hL
  have hbal := omega_balanced_profile hs hk
  simp only [Nat.cast_mul] at hbal
  rw [hbal] at hL
  linarith

/-- For even `s`, a balanced-profile clique partition gives `maxcut(G) ≥ t s² / 4` (so `L = maxcut`). -/
theorem maxcut_ge_even_balanced {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}
    {s : ℕ} (heven : ¬ Odd s) (hT : IsCliquePartition G T s) (π : V → Fin 3) {k : Fin 3 → ℕ}
    (hk : IsBalancedProfile s k) (hprof : ∀ Q ∈ T, ∀ i : Fin 3, profileOf π Q i = k i) :
    (T.card : ℝ) * (s : ℝ) ^ 2 / 4 ≤ (maxcut G : ℝ) := by
  classical
  have hbal := hk.2
  rw [ite_eq_right heven] at hbal
  obtain ⟨i₀, hi0, hother⟩ := hbal
  obtain ⟨i₁, hi10⟩ : ∃ i₁ : Fin 3, i₁ ≠ i₀ := by
    by_cases h : i₀ = 0
    · exact ⟨1, by rw [h]; decide⟩
    · exact ⟨0, Ne.symm h⟩
  have hthird : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨i₂, hi20, hi21⟩ := hthird i₀ i₁ hi10.symm
  let A : Finset V := Finset.univ.filter (fun v => π v = i₁)
  have hcut_le : (G.edgeFinset.filter (fun e => ∃ u ∈ A, ∃ v ∉ A, e = s(u, v))).card ≤ maxcut G := by
    unfold maxcut
    exact Finset.le_sup (f := fun A : Finset V =>
      (G.edgeFinset.filter (fun e => ∃ u ∈ A, ∃ v ∉ A, e = s(u, v))).card) (Finset.mem_univ A)
  have hsub : G.edgeFinset.filter (fun e => e.map π = s(i₁, i₂)) ⊆
      G.edgeFinset.filter (fun e => ∃ u ∈ A, ∃ v ∉ A, e = s(u, v)) := by
    intro e he
    rw [Finset.mem_filter] at he ⊢
    refine ⟨he.1, ?_⟩
    induction e using Sym2.ind with
    | h u v =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at he
      rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, v, ?_, rfl⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hv]; exact hi21
      · refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, u, ?_, Sym2.eq_swap⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hu]; exact hi21
  have hcw_le : crossWeight G π i₁ i₂ ≤ maxcut G :=
    le_trans (Finset.card_le_card hsub) hcut_le
  rw [crossWeight_cliquePartition hT π hprof hi21.symm] at hcw_le
  have h1 : (2 * k i₁ : ℝ) = (s : ℝ) := by exact_mod_cast hother i₁ hi10
  have h2 : (2 * k i₂ : ℝ) = (s : ℝ) := by exact_mod_cast hother i₂ hi20
  have hR : (T.card : ℝ) * ((k i₁ : ℝ) * (k i₂ : ℝ)) ≤ (maxcut G : ℝ) := by exact_mod_cast hcw_le
  have hmul : (k i₁ : ℝ) * (k i₂ : ℝ) = (s : ℝ) ^ 2 / 4 := by nlinarith
  rw [hmul] at hR; linarith

omit [Fintype V] [DecidableEq V] in
/-- Any `K_s`-rainbow decomposition (`s ≥ 2`) admits a balanced-profile `π : V → Fin 3`. -/
theorem exists_balanced_of_rainbow {G : SimpleGraph V} {T : Finset (Finset V)} {s : ℕ}
    (hs : 2 ≤ s) (hrb : IsKsRainbow G T s) :
    ∃ (π : V → Fin 3) (k : Fin 3 → ℕ), IsBalancedProfile s k ∧
      ∀ Q ∈ T, ∀ i : Fin 3, profileOf π Q i = k i := by
  obtain ⟨hT, χ, hχ⟩ := hrb
  -- Colouring `g : Fin s → Fin 3` with balanced fibres
  let g : Fin s → Fin 3 := fun c =>
    if Odd s then
      if c.1 < s / 2 then 0 else if c.1 < 2 * (s / 2) then 1 else 2
    else
      if c.1 < s / 2 then 0 else 1
  let k : Fin 3 → ℕ := fun i => ((Finset.univ : Finset (Fin s)).filter (fun c => g c = i)).card
  have hk_sum : k 0 + k 1 + k 2 = s := by
    have h1 := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin s))) (t := (Finset.univ : Finset (Fin 3)))
      (fun c _ => Finset.mem_univ (g c)) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      Fin.sum_univ_three] at h1
    exact h1
  have hcard_lt : ∀ m ≤ s, ((Finset.univ : Finset (Fin s)).filter (fun c => c.1 < m)).card = m := by
    intro m hm
    have e : {c : Fin s // c.1 < m} ≃ Fin m :=
      { toFun := fun ⟨c, hc⟩ => ⟨c.1, hc⟩
        invFun := fun i => ⟨⟨i.1, lt_of_lt_of_le i.2 hm⟩, i.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe, show Fintype.card ↥((Finset.univ : Finset (Fin s)).filter (fun c => c.1 < m)) =
      Fintype.card {c : Fin s // c.1 < m} from Fintype.card_congr
        { toFun := fun ⟨c, hc⟩ => ⟨c, (Finset.mem_filter.mp hc).2⟩
          invFun := fun ⟨c, hc⟩ => ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }, Fintype.card_congr e, Fintype.card_fin]
  have hk_bal : IsBalancedProfile s k := by
    refine ⟨hk_sum, ?_⟩
    split_ifs with hodd
    · have hk0 : k 0 = s / 2 := by
        have hf : (Finset.univ : Finset (Fin s)).filter (fun c => g c = 0) =
            (Finset.univ : Finset (Fin s)).filter (fun c => c.1 < s / 2) := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, ite_eq_left hodd]
          split_ifs with h1 h2 <;> simp [h1]
        dsimp only [k]; rw [hf]; exact hcard_lt (s / 2) (Nat.div_le_self s 2)
      have hsodd : s = 2 * (s / 2) + 1 := by obtain ⟨m, rfl⟩ := hodd; omega
      have hk2 : k 2 = 1 := by
        have hf : (Finset.univ : Finset (Fin s)).filter (fun c => g c = 2) =
            {⟨2 * (s / 2), by omega⟩} := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, g, ite_eq_left hodd]
          split_ifs with h1 h2
          · simp; omega
          · simp; omega
          · simp; omega
        dsimp only [k]; rw [hf, Finset.card_singleton]
      have hk1 : k 1 = s / 2 := by omega
      intro i
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    · have hsev : s = 2 * (s / 2) := by
        rw [Nat.not_odd_iff_even] at hodd; obtain ⟨m, rfl⟩ := hodd; omega
      have hk0 : k 0 = s / 2 := by
        have hf : (Finset.univ : Finset (Fin s)).filter (fun c => g c = 0) =
            (Finset.univ : Finset (Fin s)).filter (fun c => c.1 < s / 2) := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, ite_eq_right hodd]
          split_ifs with h1 <;> simp [h1]
        dsimp only [k]; rw [hf]; exact hcard_lt (s / 2) (Nat.div_le_self s 2)
      have hk2 : k 2 = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c _
        dsimp only [g]; rw [ite_eq_right hodd]; split_ifs <;> decide
      have hk1 : k 1 = s / 2 := by omega
      refine ⟨2, hk2, fun j hj => ?_⟩
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl
      · omega
      · omega
      · exact absurd rfl hj
  refine ⟨fun v => g (χ v), k, hk_bal, fun Q hQ i => ?_⟩
  have himg : Q.image χ = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn (hχ Q hQ), hT.card_eq Q hQ, Fintype.card_fin]
  have hfeq : (Q.filter (fun v => g (χ v) = i)).image χ =
      (Finset.univ : Finset (Fin s)).filter (fun c => g c = i) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
    · intro hc
      have hcm : c ∈ Q.image χ := by rw [himg]; exact Finset.mem_univ c
      obtain ⟨v, hvQ, rfl⟩ := Finset.mem_image.mp hcm
      exact ⟨v, ⟨hvQ, hc⟩, rfl⟩
  unfold profileOf
  rw [← Finset.card_image_of_injOn ((hχ Q hQ).mono (by exact_mod_cast Finset.filter_subset _ Q)),
    hfeq]

end CapsetPaper.PartII.Clique

namespace CapsetPaper.PartII

open Clique Colour

universe u

/-- **Lemma 8.16**. -/
theorem lemma_8_16 : Lemma_8_16 := by
  intro V _ _ G _ w hw
  refine ⟨fun d hd => edgeSum_le_fracCliqueCover hw hd, ?_⟩
  have hnn : 0 ≤ ∑ K : Finset V, w K * (K.card : ℝ) ^ 2 / 4 :=
    Finset.sum_nonneg fun K _ => by have := hw.1 K; positivity
  exact kappaOver_le_of G IsPseudometric (fun _ h => h) hnn
    fun d hd => edgeSum_le_fracCliqueCover hw hd

/-- **Corollary 8.21** (metric/SDP equality and rainbow specialization). -/
theorem corollary_8_21 : Corollary_8_21 := by
  refine ⟨fun V _ _ G _ T s hs hrb => exists_balanced_of_rainbow hs hrb,
    fun V _ _ G _ T s hs hT π k hk hprof => ?_⟩
  rcases Nat.eq_zero_or_pos T.card with hT0 | hTpos
  · have hTempty : T = ∅ := Finset.card_eq_zero.mp hT0
    have hE0 : G.edgeFinset = ∅ := by
      rw [edgeFinset_eq_biUnion_clique hT, hTempty, Finset.biUnion_empty]
    have hL0 : 0 ≤ L G := by
      have h := le_L G (fun _ => 0)
      have hz : ∀ i j : Fin 3, crossWeight G (fun _ => 0) i j = 0 := fun i j => by
        simp [crossWeight, hE0]
      rw [hz 0 1, hz 0 2, hz 1 2] at h
      have hω0 : ω ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) = 0 := by norm_num [ω]
      linarith
    have hLk := L_le_kappa_direct G
    have hkkP := kappa_le_kappaP_direct G
    have hkPkM := kappaP_le_kappaM_direct G
    have hkM := kappaM_le_cliquePartition hT
    have hSDPhi := SDP_le_cliquePartition hT
    have hSDP0 : SDP G = 0 := by
      unfold SDP
      have hval : ∀ y : V → V → ℝ, sdpVal G y = 0 := fun y => by simp [sdpVal, hE0]
      rcases Set.eq_empty_or_nonempty
          {r : ℝ | ∃ y : V → V → ℝ, (∀ u, ∑ i : V, (y u i) ^ 2 = 1) ∧ r = sdpVal G y} with he | hne
      · rw [he, Real.sSup_empty]
      · refine le_antisymm (csSup_le hne fun _ ⟨y, _, heq⟩ => by rw [heq, hval]) ?_
        obtain ⟨_, y, hy, _⟩ := hne
        exact le_csSup ⟨0, fun _ ⟨y', _, heq'⟩ => by rw [heq', hval]⟩ ⟨y, hy, (hval y).symm⟩
    rw [hT0, Nat.cast_zero, zero_mul, zero_div] at hkM ⊢
    exact ⟨by linarith, by linarith, by linarith, by linarith, hSDP0⟩
  · have hL := L_ge_balanced hs hTpos hT π hk hprof
    have hLk := L_le_kappa_direct G
    have hkkP := kappa_le_kappaP_direct G
    have hkPkM := kappaP_le_kappaM_direct G
    have hkM := kappaM_le_cliquePartition hT
    have hSDPlo := SDP_ge_balanced hs hTpos hT π hk hprof
    have hSDPhi := SDP_le_cliquePartition hT
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Corollary 8.21** (`τ` equality, given `Proposition_8_2` and `Proposition_8_4`). -/
theorem corollary_8_21_tau_of (h82 : Proposition_8_2.{u}) (h84 : Proposition_8_4.{u}) :
    Corollary_8_21_tau.{u} := by
  intro K _ hzhou V _ _ G _ T s hs hT π k hk hprof hodd
  have heq := corollary_8_21.2 V G T s hs hT π k hk hprof
  have hup : tau K G ≤ kappaM G := h84.2 K hzhou V G
  have hlo : L G ≤ tau K G := by
    by_cases hsodd : Odd s
    · exact h82.1 K (hodd hsodd) V G
    · have hmc := maxcut_ge_even_balanced hsodd hT π hk hprof
      have hmc_le : (maxcut G : ℝ) ≤ L G := by
        -- Bound every cut by `κ_m(G) = t s² / 4` via its cut pseudometric.
        have h1 : (maxcut G : ℝ) ≤ (T.card : ℝ) * (s : ℝ) ^ 2 / 4 := by
          unfold maxcut
          have : ∀ A : Finset V, ((G.edgeFinset.filter (fun e => ∃ u ∈ A, ∃ v ∉ A, e = s(u, v))).card : ℝ) ≤
              (T.card : ℝ) * (s : ℝ) ^ 2 / 4 := by
            intro A
            let d : V → V → ℝ := fun u v => if (u ∈ A ↔ v ∈ A) then 0 else 1
            have hd : IsPseudometric d :=
              { self_eq_zero := fun u => by simp [d]
                symm := fun u v => by dsimp only [d]; split_ifs <;> tauto
                triangle := fun u v w => by dsimp only [d]; by_cases h1 : u ∈ A <;> by_cases h2 : v ∈ A <;> by_cases h3 : w ∈ A <;> simp [h1, h2, h3] }
            have hCq : Cq d ≤ 1 := by
              refine Cq_le_of_quad_le (by norm_num) fun w hw => ?_
              let WA := ∑ u ∈ A, w u
              have hWB : ∑ u ∈ Aᶜ, w u = 1 - WA := by
                have := Finset.sum_add_sum_compl A w
                rw [hw.2] at this; linarith
              have hsum : ∑ u : V, ∑ v : V, w u * w v * d u v = 2 * WA * (1 - WA) := by
                have hsplit : ∀ f : V → ℝ, ∑ u : V, f u = ∑ u ∈ A, f u + ∑ u ∈ Aᶜ, f u :=
                  fun f => (Finset.sum_add_sum_compl A f).symm
                rw [hsplit]
                simp_rw [fun u => hsplit (fun v => w u * w v * d u v), Finset.sum_add_distrib]
                have hAA : ∑ u ∈ A, ∑ v ∈ A, w u * w v * d u v = 0 :=
                  Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by simp [d, hu, hv]
                have hBB : ∑ u ∈ Aᶜ, ∑ v ∈ Aᶜ, w u * w v * d u v = 0 :=
                  Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
                    simp [d, Finset.mem_compl.mp hu, Finset.mem_compl.mp hv]
                have hAB : ∑ u ∈ A, ∑ v ∈ Aᶜ, w u * w v * d u v = WA * (1 - WA) := by
                  rw [← hWB, Finset.sum_mul_sum]
                  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
                  have hnv : v ∉ A := Finset.mem_compl.mp hv
                  simp [d, hu, hnv]
                have hBA : ∑ u ∈ Aᶜ, ∑ v ∈ A, w u * w v * d u v = (1 - WA) * WA := by
                  rw [← hWB, Finset.sum_mul_sum]
                  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
                  have hnu : u ∉ A := Finset.mem_compl.mp hu
                  simp [d, hnu, hv]
                rw [hAA, hBB, hAB, hBA]; ring
              rw [hsum]
              nlinarith [sq_nonneg (1 - 2 * WA)]
            have hes : edgeSum G d =
                ((G.edgeFinset.filter (fun e => ∃ u ∈ A, ∃ v ∉ A, e = s(u, v))).card : ℝ) := by
              rw [edgeSum, Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun e _ => ?_
              induction e using Sym2.ind with
              | h u v =>
                simp only [Sym2.lift_mk]
                by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
                · have h1 : d u v = 0 := by simp [d, hu, hv]
                  have h2 : d v u = 0 := by simp [d, hu, hv]
                  rw [h1, h2, ite_eq_right (by rintro ⟨a, ha, b, hb, h⟩; rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> contradiction)]
                  norm_num
                · have h1 : d u v = 1 := by simp [d, hu, hv]
                  have h2 : d v u = 1 := by simp [d, hu, hv]
                  rw [h1, h2, ite_eq_left ⟨u, hu, v, hv, rfl⟩]; norm_num
                · have h1 : d u v = 1 := by simp [d, hu, hv]
                  have h2 : d v u = 1 := by simp [d, hu, hv]
                  rw [h1, h2, ite_eq_left ⟨v, hv, u, hu, Sym2.eq_swap⟩]; norm_num
                · have h1 : d u v = 0 := by simp [d, hu, hv]
                  have h2 : d v u = 0 := by simp [d, hu, hv]
                  rw [h1, h2, ite_eq_right (by rintro ⟨a, ha, b, hb, h⟩; rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> contradiction)]
                  norm_num
            have hle := edgeSum_le_kappaOver_of G IsPseudometric (fun _ h => h) hd
            have hkM0 : 0 ≤ kappaM G := kappaOver_nonneg_of G IsPseudometric fun _ h => h
            rw [hes] at hle
            have h1 : ((G.edgeFinset.filter (fun e => ∃ u ∈ A, ∃ v ∉ A, e = s(u, v))).card : ℝ) ≤ kappaM G :=
              le_trans hle (mul_le_of_le_one_right hkM0 hCq)
            linarith [heq.2.2.2.1]
          have hne : (Finset.univ : Finset (Finset V)).Nonempty := Finset.univ_nonempty
          obtain ⟨A, -, hA⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset V)) hne
            (fun A : Finset V => (G.edgeFinset.filter (fun e => ∃ u ∈ A, ∃ v ∉ A, e = s(u, v))).card)
          rw [hA]
          exact this A
        linarith [heq.1]
      exact h82.2 K V G (le_antisymm (by linarith [heq.1]) hmc_le)
  linarith [heq.1, heq.2.2.2.1]

end CapsetPaper.PartII
