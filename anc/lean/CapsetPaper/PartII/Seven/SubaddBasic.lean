module

public import CapsetPaper.PartII.Seven.Subadd
public import CapsetPaper.PartII.Seven.WAssemble
public import CapsetPaper.PartII.Box.Data.net.Graph
public import CapsetPaper.PartII.Iso
public import CapsetPaper.PartII.OddCycle.Main

/-!
# Edge partitions: `τ(G) = L(G)` from bounds on the parts (Theorem 8.34 (iii))

* `edgeSum_map` — the edge sum of a copy `f(H)` of a graph `H` is the edge sum of `H` for the
  pulled-back distances.
* `net_bound` — every Ptolemaic pseudometric satisfies `∑_{E} d ≤ 5 C(d)` on a copy of the net
  (the box certificates of the package for the net, Theorem 8.6, and `C(d ∘ f) ≤ C(d)`).
* `pull`, `pullIso` — a graph on `Fin 7` pulled back to `V` along a bijection.
* `tau_eq_of_partition` — if `G ≃g G7.k`, the edges of `G7.k` are partitioned into `E₁`, `E₂`,
  every Ptolemaic pseudometric satisfies `∑_{E_i} d ≤ B_i C(d)` and `B₁ + B₂ ≤ L(G7.k)`, then
  `τ(G) = L(G)` (Propositions 8.2 and 8.4, `κ ≤ κ_P`, and `tau_le_add`).
-/

@[expose] public section

namespace CapsetPaper.PartII.Seven

open CapsetPaper.PartII SimpleGraph

universe u

/-- The edge sum of a copy of `H` along an embedding `f`. -/
theorem edgeSum_map {m n : ℕ} (f : Fin m ↪ Fin n) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : ∀ u v, G.Adj u v ↔ (H.map f).Adj u v)
    (d : Fin n → Fin n → ℝ) : edgeSum G d = edgeSum H (fun a b => d (f a) (f b)) := by
  have hE : G.edgeFinset = H.edgeFinset.map f.sym2Map := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, Finset.mem_map]
    induction e using Sym2.ind with
    | h u v =>
      rw [SimpleGraph.mem_edgeSet, hG u v, SimpleGraph.map_adj]
      constructor
      · rintro ⟨a, b, hab, rfl, rfl⟩
        exact ⟨s(a, b), by rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hab, rfl⟩
      · rintro ⟨e', he', hmap⟩
        induction e' using Sym2.ind with
        | h a b =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'
          have hab : s(f a, f b) = s(u, v) := hmap
          rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨a, b, he', rfl, rfl⟩
          · exact ⟨b, a, he'.symm, rfl, rfl⟩
  unfold edgeSum
  rw [hE, Finset.sum_map]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | h a b => rfl

/-- `∑_E d ≤ 5 C(d)` for every Ptolemaic pseudometric on a copy of the net. -/
theorem net_bound {n : ℕ} (f : Fin 6 ↪ Fin n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ∀ u v, G.Adj u v ↔ (tabNet.map f).Adj u v) {d : Fin n → Fin n → ℝ}
    (hd : IsPseudometric d) (hpt : IsPtolemaic d) : edgeSum G d ≤ 5 * Cq d := by
  rw [edgeSum_map f tabNet G hG d]
  have h1 := Box.Data.net.ptolemaic_bound _ (hd.comp f) (hpt.comp f)
  have h2 := WBox.Cq_comp_le f hd
  have hL : ((Box.Data.net.Lc : ℚ) : ℝ) = 5 := by norm_num [Box.Data.net.Lc]
  rw [hL] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))

/-- A bound with any constant transfers along an isomorphism. -/
theorem bound_of_iso {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H)
    {B : ℝ} {d : V → V → ℝ}
    (h : edgeSum H (fun x y => d (φ.symm x) (φ.symm y)) ≤ B * Cq (fun x y => d (φ.symm x) (φ.symm y))) :
    edgeSum G d ≤ B * Cq d := by
  have e1 := edgeSum_iso φ (fun x y => d (φ.symm x) (φ.symm y))
  have e2 := Cq_equiv φ.toEquiv (fun x y => d (φ.symm x) (φ.symm y))
  simp only [RelIso.coe_fn_toEquiv] at e2
  have hd : (fun a b => d (φ.symm (φ a)) (φ.symm (φ b))) = d := by
    ext a b; simp
  simp only [hd] at e1 e2
  rw [e1, e2]
  exact h

/-- The graph `H` pulled back along a bijection `φ`. -/
def pull {V W : Type} (φ : V ≃ W) (H : SimpleGraph W) : SimpleGraph V := H.comap φ

instance {V W : Type} (φ : V ≃ W) (H : SimpleGraph W) [DecidableRel H.Adj] :
    DecidableRel (pull φ H).Adj :=
  fun u v => inferInstanceAs (Decidable (H.Adj (φ u) (φ v)))

/-- `pull φ H ≃g H`. -/
def pullIso {V W : Type} (φ : V ≃ W) (H : SimpleGraph W) : pull φ H ≃g H := ⟨φ, Iff.rfl⟩

/-- `τ(G) = L(G)` from an edge partition of `G7.k` with bounds on the parts. -/
theorem tau_eq_of_partition (h82 : Proposition_8_2.{u}) (h84 : Proposition_8_4.{u})
    (hkP : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      kappa G ≤ kappaP G)
    {K : Type u} [Field K] (hcalc : H_calc K) (hgeod : H_geod K) (hcat : H_cat K) (hR : H_rect K)
    (hZ : H_zhou K) {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph (Fin 7)} [DecidableRel H.Adj] (φ : G ≃g H)
    (E₁ E₂ : List (Fin 7 × Fin 7)) (B₁ B₂ : ℝ)
    (hpart : ∀ u v, H.Adj u v ↔ (ofEdges 7 E₁).Adj u v ∨ (ofEdges 7 E₂).Adj u v)
    (hdisj : ∀ u v, (ofEdges 7 E₁).Adj u v → ¬ (ofEdges 7 E₂).Adj u v)
    (hb₁ : ∀ d : Fin 7 → Fin 7 → ℝ, IsPseudometric d → IsPtolemaic d →
      edgeSum (ofEdges 7 E₁) d ≤ B₁ * Cq d)
    (hb₂ : ∀ d : Fin 7 → Fin 7 → ℝ, IsPseudometric d → IsPtolemaic d →
      edgeSum (ofEdges 7 E₂) d ≤ B₂ * Cq d)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hL : B₁ + B₂ ≤ L H) : tau K G = L G := by
  have : Nonempty V := ⟨φ.symm 0⟩
  have hsup : ∀ u v, G.Adj u v ↔
      (pull φ.toEquiv (ofEdges 7 E₁)).Adj u v ∨ (pull φ.toEquiv (ofEdges 7 E₂)).Adj u v :=
    fun u v => (Iso.map_adj_iff φ).symm.trans (hpart (φ u) (φ v))
  have hdis : ∀ u v, (pull φ.toEquiv (ofEdges 7 E₁)).Adj u v →
      ¬ (pull φ.toEquiv (ofEdges 7 E₂)).Adj u v :=
    fun u v => hdisj (φ u) (φ v)
  have hpart_bound : ∀ (E : List (Fin 7 × Fin 7)) (B : ℝ), 0 ≤ B →
      (∀ d : Fin 7 → Fin 7 → ℝ, IsPseudometric d → IsPtolemaic d → edgeSum (ofEdges 7 E) d ≤ B * Cq d) →
      tau K (pull φ.toEquiv (ofEdges 7 E)) ≤ B := by
    intro E B hB hb
    refine (h84.1 K hcalc hgeod hcat hZ V (pull φ.toEquiv (ofEdges 7 E))).trans
      ((hkP V (pull φ.toEquiv (ofEdges 7 E))).trans ?_)
    refine OddCycle.kappaOver_le_of _ _ (fun _ hd => hd.1) hB (fun d hd => ?_)
    exact bound_of_iso (pullIso φ.toEquiv (ofEdges 7 E))
      (hb _ (hd.1.comp (pullIso φ.toEquiv (ofEdges 7 E)).symm)
        (hd.2.comp (pullIso φ.toEquiv (ofEdges 7 E)).symm))
  have hτ := tau_le_add K G (pull φ.toEquiv (ofEdges 7 E₁)) (pull φ.toEquiv (ofEdges 7 E₂)) hsup hdis
  have h1 := hpart_bound E₁ B₁ hB₁ hb₁
  have h2 := hpart_bound E₂ B₂ hB₂ hb₂
  refine le_antisymm ?_ (h82.1 K hR V G)
  rw [L_iso φ]
  linarith

end CapsetPaper.PartII.Seven

end
