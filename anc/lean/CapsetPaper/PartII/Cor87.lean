module

public import CapsetPaper.PartII.Theorem86ii
public import CapsetPaper.PartII.Restrict
public import CapsetPaper.PartII.WCLG
public import CapsetPaper.PartII.Data.C87_6
public import CapsetPaper.PartII.Data.IdCertsUnion

/-!
# Corollary 8.7: `τ(G) = L(G)` on every graph with at most six vertices

* `K₃ ⊔ K₂`, `K₃ ⊔ P₃`, `paw ⊔ K₂` up to isolated vertices: (H15), via `wclg_tau`.
* otherwise: the CAT(0) inequality for the non-isolated part `G'` (classification census
  `Census87`: connected — Theorem 8.6 (i); bipartite — `bound_of_colouring`; `K₃ ⊔ K₃`,
  `diamond ⊔ K₂`, `K₄ ⊔ K₂` — summed identities), lifted to `G` (isolated vertices change neither
  `∑_E d` nor `L`, and `C` only grows), then Propositions 8.2 and 8.4.
-/

@[expose] public section

namespace CapsetPaper

open PartII

universe u

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `τ = L` from the CAT(0) inequality (Propositions 8.2, 8.4). -/
theorem tau_eq_of_cat0 {K : Type u} [Field K] (hcalc : H_calc K) (hgeod : H_geod K)
    (hcat : H_cat K) (hR : H_rect K) (hZ : H_zhou K) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : ∀ (Y : Type) [MetricSpace Y], Geom.IsCAT0 Y → ∀ x : V → Y,
      edgeSum G (fun u v => dist (x u) (x v)) ≤ L G * Cq (fun u v => dist (x u) (x v))) :
    tau K G = L G := by
  apply le_antisymm
  · refine (prop_8_4.1 K hcalc hgeod hcat hZ V G).trans ?_
    unfold kappa
    refine kappaOver_le _ IsCAT0Config (fun d hd => isPseudometric_of_cat0Config hd)
      (L_nonneg G) (fun d hd => ?_)
    obtain ⟨Y, _, hY, x, hx⟩ := hd
    have e : d = fun u v => dist (x u) (x v) := funext fun u => funext fun v => hx u v
    rw [e]
    exact hb Y hY x
  · exact prop_8_2.1 K hR V G

/-- The CAT(0) inequality for `G` from the one for its non-isolated part. -/
theorem cat0_of_G' (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ (Y : Type) [MetricSpace Y], Geom.IsCAT0 Y → ∀ x : nonIsolated G → Y,
      edgeSum (G' G) (fun u v => dist (x u) (x v)) ≤ L (G' G) * Cq (fun u v => dist (x u) (x v))) :
    ∀ (Y : Type) [MetricSpace Y], Geom.IsCAT0 Y → ∀ x : V → Y,
      edgeSum G (fun u v => dist (x u) (x v)) ≤ L G * Cq (fun u v => dist (x u) (x v)) := by
  intro Y _ hY x
  have h1 := h Y hY (fun v => x v.1)
  have e1 := edgeSum_G' G (fun u v => dist (x u) (x v))
  have hpm : IsPseudometric (fun u v => dist (x u) (x v)) :=
    ⟨fun _ => dist_self _, fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩
  have h2 := Cq_restrict_le (· ∈ nonIsolated G) hpm
  rw [e1, L_G'] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (L_nonneg G))

/-- Classification from the census codes. -/
theorem classify_of_codes {k : ℕ} {tm : List ℕ} (hP : Census.PairsOK k)
    (hcodes : ∀ m < 2 ^ (Census.pairsList k).length, ∃ code, Census87.entryOK k tm m code = true)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (hno : ∀ v, ∃ w, H.Adj v w) :
    H.Connected ∨ H.Colorable 2 ∨
      ∃ t < tm.length, Nonempty (H ≃g Census.maskGraph k (tm.getD t 0)) := by
  obtain ⟨code, hcode⟩ := hcodes _ (Census.maskOf_lt k H)
  have e := Census.eq_maskGraph_maskOf hP H
  rcases Census87.entryOK_sound hcode with ⟨v, hv⟩ | h | h | ⟨t, ht, ⟨φ⟩⟩
  · exfalso
    obtain ⟨w, hw⟩ := hno v
    rw [e] at hw
    exact hv w hw
  · left; rw [e]; exact h
  · right; left; rw [e]; exact h
  · right; right
    refine ⟨t, ht, ⟨?_⟩⟩
    rw [e]
    exact φ

/-- The bound for the non-isolated part, by classification. -/
theorem G'_bound (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V ≤ 6) {k : ℕ}
    (e : nonIsolated G ≃ Fin k) {tm : List ℕ} (hP : Census.PairsOK k)
    (hcodes : ∀ m < 2 ^ (Census.pairsList k).length, ∃ code, Census87.entryOK k tm m code = true)
    (htypes : ∀ t < tm.length, Nonempty (G' G ≃g Census.maskGraph k (tm.getD t 0)) →
      ∀ d : nonIsolated G → nonIsolated G → ℝ, IsPseudometric d →
        edgeSum (G' G) d ≤ L (G' G) * Cq d) :
    ∀ (Y : Type) [MetricSpace Y], Geom.IsCAT0 Y → ∀ x : nonIsolated G → Y,
      edgeSum (G' G) (fun u v => dist (x u) (x v)) ≤
        L (G' G) * Cq (fun u v => dist (x u) (x v)) := by
  classical
  intro Y _ hY x
  have hpm : IsPseudometric (fun u v : nonIsolated G => dist (x u) (x v)) :=
    ⟨fun _ => dist_self _, fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩
  let ψ := SimpleGraph.Iso.map e (G' G)
  have hno : ∀ a, ∃ b, ((G' G).map e.toEmbedding).Adj a b := by
    intro a
    obtain ⟨w, hw⟩ := (e.symm a).2
    have hw' : w ∈ nonIsolated G := ⟨_, hw.symm⟩
    refine ⟨e ⟨w, hw'⟩, ?_⟩
    have : (G' G).Adj (e.symm a) ⟨w, hw'⟩ := hw
    have h2 := ψ.map_rel_iff.2 this
    simpa [ψ] using h2
  rcases classify_of_codes hP hcodes ((G' G).map e.toEmbedding) hno with h | h | ⟨t, ht, ⟨φ⟩⟩
  · have hc : (G' G).Connected := (SimpleGraph.Iso.connected_iff ψ).2 h
    have hS : Fintype.card (nonIsolated G) ≤ 6 := (Fintype.card_subtype_le _).trans hcard
    exact (theorem_8_6_i.{0} (nonIsolated G) (G' G) hc hS).1 Y hY x
  · obtain ⟨C⟩ := h
    exact bound_of_colouring (fun v => C (ψ v)) (fun u v huv => C.valid (ψ.map_rel_iff.2 huv)) hpm
  · exact htypes t ht ⟨ψ.trans φ⟩ _ hpm

/-! ### The type graphs -/

theorem tm5_0 : Census.maskGraph 5 (Census87.tm5.getD 0 0) = graphK3K2 := by
  ext u v; revert u v; decide

theorem tm6_0 : Census.maskGraph 6 (Census87.tm6.getD 0 0) = ofEdges 6 Data.idcert_K3K3.edges := by
  ext u v; revert u v; decide

theorem tm6_1 : Census.maskGraph 6 (Census87.tm6.getD 1 0) = graphK3P3 := by
  ext u v; revert u v; decide

theorem tm6_2 : Census.maskGraph 6 (Census87.tm6.getD 2 0) = graphPawK2 := by
  ext u v; revert u v; decide

theorem tm6_3 :
    Census.maskGraph 6 (Census87.tm6.getD 3 0) = ofEdges 6 Data.idcert_diamondK2.edges := by
  ext u v; revert u v; decide

theorem tm6_4 : Census.maskGraph 6 (Census87.tm6.getD 4 0) = ofEdges 6 Data.idcert_K4K2.edges := by
  ext u v; revert u v; decide

/-- **Corollary 8.7**. -/
theorem corollary_8_7 : Corollary_8_7.{u} := by
  intro K _ hcalc hgeod hcat hR hZ V _ _ G _ hcard hW
  by_cases hWC : IsWCLGCase G
  · have hw := hW hWC
    rcases hWC with h | h | h
    · obtain ⟨φ⟩ := h
      exact wclg_tau hw graphK3K2 G φ (a := 0) (b := 1) (c := 2) (by decide) (by decide)
        (by decide) [([(3, 4)], ![0, 0, 0, 0, 1])] (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) 0 (by decide) (by decide)
    · obtain ⟨φ⟩ := h
      exact wclg_tau hw graphK3P3 G φ (a := 0) (b := 1) (c := 2) (by decide) (by decide)
        (by decide) [([(3, 4), (4, 5)], ![0, 0, 0, 0, 1, 0])] (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) 0 (by decide) (by decide)
    · obtain ⟨φ⟩ := h
      exact wclg_tau hw graphPawK2 G φ (a := 0) (b := 1) (c := 2) (by decide) (by decide)
        (by decide) [([(0, 3)], ![0, 0, 0, 1, 0, 0]), ([(4, 5)], ![0, 0, 0, 0, 0, 1])] (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) 1 (by decide) (by decide)
  · refine tau_eq_of_cat0 hcalc hgeod hcat hR hZ G (cat0_of_G' G ?_)
    classical
    have hS : Fintype.card (nonIsolated G) ≤ 6 := (Fintype.card_subtype_le _).trans hcard
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card (nonIsolated G) = k := ⟨_, rfl⟩
    have e : nonIsolated G ≃ Fin k := (Fintype.equivFin _).trans (finCongr hk)
    have hk6 : k ≤ 6 := hk ▸ hS
    have hnone : ∀ (tm : List ℕ), tm = [] → ∀ t < tm.length,
        Nonempty (G' G ≃g Census.maskGraph k (tm.getD t 0)) →
        ∀ d : nonIsolated G → nonIsolated G → ℝ, IsPseudometric d →
          edgeSum (G' G) d ≤ L (G' G) * Cq d := by
      rintro tm rfl t ht
      exact absurd ht (by simp)
    interval_cases k
    · intro Y _ hY x
      exact bound_of_colouring (fun v => (e v).elim0) (fun u _ _ => (e u).elim0)
        ⟨fun _ => dist_self _, fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩
    · exact G'_bound G hcard e Census.pairsOK1 Census87.codes1 (hnone _ rfl)
    · exact G'_bound G hcard e Census.pairsOK2 Census87.codes2 (hnone _ rfl)
    · exact G'_bound G hcard e Census.pairsOK3 Census87.codes3 (hnone _ rfl)
    · exact G'_bound G hcard e Census.pairsOK4 Census87.codes4 (hnone _ rfl)
    · refine G'_bound G hcard e Census.pairsOK5 Census87.codes5 (fun t ht hψ => ?_)
      obtain ⟨ψ⟩ := hψ
      have ht0 : t = 0 := by simp [Census87.tm5] at ht; omega
      subst ht0
      exact absurd (Or.inl ⟨tm5_0 ▸ ψ⟩) hWC
    · refine G'_bound G hcard e Census.pairsOK6 Census87.codes6 (fun t ht hψ d hd => ?_)
      obtain ⟨ψ⟩ := hψ
      have ht5 : t < 5 := by simpa [Census87.tm6] using ht
      interval_cases t
      · exact ineq_of_iso (tm6_0 ▸ ψ)
          (Data.idcert_K3K3.bound Data.idcert_K3K3_check (hd.comp _))
      · exact absurd (Or.inr (Or.inl ⟨tm6_1 ▸ ψ⟩)) hWC
      · exact absurd (Or.inr (Or.inr ⟨tm6_2 ▸ ψ⟩)) hWC
      · exact ineq_of_iso (tm6_3 ▸ ψ)
          (Data.idcert_diamondK2.bound Data.idcert_diamondK2_check (hd.comp _))
      · exact ineq_of_iso (tm6_4 ▸ ψ)
          (Data.idcert_K4K2.bound Data.idcert_K4K2_check (hd.comp _))

end CapsetPaper

end
