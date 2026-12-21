module

public import CapsetPaper.PartII.Seven.PartI
public import CapsetPaper.PartII.Seven.PartIIU
public import CapsetPaper.PartII.Seven.PartIIW
public import CapsetPaper.PartII.Seven.PartIIC
public import CapsetPaper.PartII.Seven.CBar7
public import CapsetPaper.PartII.Seven.DegTwo
public import CapsetPaper.PartII.Iso

/-!
# Theorem 8.34: connected graphs on seven vertices

`G7.k` (`g7 k`) is graph `k` of the census `graphs/census7/` (`Census.lean`); "`G` is one of the graphs"
is read up to isomorphism, `Nonempty (G ≃g g7 k)`.

* `theorem_8_34_i : Theorem_8_34_i` — the 752 graphs of `metricIdx` (44 bipartite, 708 with an
  identity certificate): `∑_E d ≤ L(G) C(d)` for every pseudometric.
* `theorem_8_34_ii : Theorem_8_34_ii` — the 59 graphs of `boxIdx` (box certificates): the same for
  every Ptolemaic pseudometric, and for the four graphs of `boxCatIdx` for every configuration in a
  CAT(0) space.
* `theorem_8_34_iii_partial_of : … → Theorem_8_34_iii_partial` — `τ(G) = L(G)` over every field under
  (H1), (H5), (H6), (H13), (H14), for the graphs in (i) and (ii), for `G7.816 = C̄₇` and for the eleven
  graphs of `degTwoIdx`.  It takes Propositions 8.2 and 8.4 and the two facts `L ≤ κ` and `κ ≤ κ_P`
  (in the Paper II package: `prop_8_2`, `prop_8_4`, `L_le_kappa`, `kappa_le_kappaP`) as arguments,
  as `corollary_8_32_tau_of` does.

The three graphs `subaddIdx` (`G7.27`, `G7.225`, `G7.768`) of part (iii), whose proof uses
subadditivity of `τ` over edge partitions, are added in `Seven/Full.lean` (`Theorem_8_34_iii`).
-/

@[expose] public section

namespace CapsetPaper.PartII.Seven

open CapsetPaper.PartII SimpleGraph

universe u

/-- The four graphs of part (ii) proved for configurations in CAT(0) spaces:
`G7.30`, `G7.40`, `G7.145`, `G7.382`. -/
def boxCatIdx : List ℕ := [30, 40, 145, 382]

/-- **Theorem 8.34 (i)** (`gr:thm:seven`). -/
def Theorem_8_34_i : Prop :=
  ∀ k ∈ metricIdx, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Nonempty (G ≃g g7 k) → ∀ d : V → V → ℝ, IsPseudometric d → edgeSum G d ≤ L G * Cq d

/-- **Theorem 8.34 (ii)** (`gr:thm:seven`). -/
def Theorem_8_34_ii : Prop :=
  ∀ k ∈ boxIdx, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Nonempty (G ≃g g7 k) →
      (k ∉ boxCatIdx → ∀ d : V → V → ℝ, IsPseudometric d → IsPtolemaic d → edgeSum G d ≤ L G * Cq d) ∧
      (k ∈ boxCatIdx → ∀ d : V → V → ℝ, IsCAT0Config d → edgeSum G d ≤ L G * Cq d)

/-- Part of **Theorem 8.34 (iii)** (`gr:thm:seven`): the graphs of (i) and (ii), `G7.816` and the
eleven graphs of Corollary 8.32, i.e. without the three graphs of `subaddIdx`. The full statement is
`Theorem_8_34_iii` (`Seven/Full.lean`). -/
def Theorem_8_34_iii_partial : Prop :=
  ∀ (K : Type u) [Field K], H_calc K → H_geod K → H_cat K → H_rect K → H_zhou K →
    ∀ k ∈ metricIdx ++ boxIdx ++ cbar7Idx ++ degTwoIdx,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Nonempty (G ≃g g7 k) → tau K G = L G

/-! ### `L ≥ 0` and transfer along isomorphisms -/

theorem L_nonneg' {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ L G := by
  have h := le_L G (fun _ => 0)
  have hz : ∀ j : Fin 3, j ≠ 0 → crossWeight G (fun _ => (0 : Fin 3)) 0 j = 0 := by
    intro j hj
    unfold crossWeight
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _
    induction e using Sym2.ind with
    | h a b => simp [Sym2.map_mk, Ne.symm hj]
  have hz12 : crossWeight G (fun _ => (0 : Fin 3)) 1 2 = 0 := by
    unfold crossWeight
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _
    induction e using Sym2.ind with
    | h a b => simp [Sym2.map_mk]
  rw [hz 1 (by decide), hz 2 (by decide), hz12] at h
  simpa [ω_x_zero_zero] using h


theorem cat0Config_comp {V W : Type} {d : W → W → ℝ} (h : IsCAT0Config d) (f : V → W) :
    IsCAT0Config (fun a b => d (f a) (f b)) := by
  obtain ⟨Y, _, hY, x, hx⟩ := h
  exact ⟨Y, inferInstance, hY, x ∘ f, fun u v => hx (f u) (f v)⟩

theorem oddCycle_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (h : ∃ (u : W) (p : H.Walk u u), p.IsCycle ∧ Odd p.length) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ Odd p.length := by
  obtain ⟨u, p, hc, ho⟩ := h
  refine ⟨φ.symm u, p.map φ.symm.toHom, ?_, ?_⟩
  · exact (Walk.isCycle_map_iff_of_injective (RelIso.injective φ.symm)).mpr hc
  · rw [Walk.length_map]
    exact ho

theorem degTwo_of_iso {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H)
    (h : ∃ v : W, (H.neighborFinset v).card = 2 ∧ (H.induce {x : W | x ≠ v}).Colorable 2) :
    ∃ v : V, (G.neighborFinset v).card = 2 ∧ (G.induce {x : V | x ≠ v}).Colorable 2 := by
  obtain ⟨v, hdeg, ⟨col⟩⟩ := h
  have hne : ∀ x : V, x ≠ φ.symm v → φ x ≠ v := fun x hx e => hx (by rw [← e]; simp)
  refine ⟨φ.symm v, ?_, ⟨Coloring.mk (fun x => col ⟨φ x.1, hne x.1 x.2⟩) ?_⟩⟩
  · exact (Iso.degree_eq φ.symm v).trans hdeg
  · intro a b hab
    exact col.valid (show H.Adj (φ a.1) (φ b.1) from (Iso.map_adj_iff φ).mpr hab)

/-! ### Parts (i) and (ii) -/

/-- **Theorem 8.34 (i)**. -/
theorem theorem_8_34_i : Theorem_8_34_i := by
  intro k hk V _ _ G _ ⟨φ⟩ d hd
  exact ineq_of_iso φ (part_i hk (hd.comp φ.symm))

theorem boxCIdx_eq : boxCIdx = boxCatIdx := by decide +kernel

theorem box_cover : ∀ k ∈ boxIdx, k ∉ boxCatIdx → k ∈ boxUIdx ∨ k ∈ boxWIdx := by decide +kernel

/-- **Theorem 8.34 (ii)**. -/
theorem theorem_8_34_ii : Theorem_8_34_ii := by
  intro k hk V _ _ G _ ⟨φ⟩
  refine ⟨fun hnc d hd hpt => ineq_of_iso φ ?_, fun hc d hdc => ineq_of_iso φ ?_⟩
  · rcases box_cover k hk hnc with h | h
    · exact part_ii_unweighted h (hd.comp φ.symm) (hpt.comp φ.symm)
    · exact part_ii_weighted h (hd.comp φ.symm) (hpt.comp φ.symm)
  · rw [← boxCIdx_eq] at hc
    exact part_ii_cat hc (cat0Config_comp hdc φ.symm)

/-! ### Part (iii) -/

theorem cbar7_iso_bound {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G ≃g g7 816) {d : V → V → ℝ} (hd : IsPseudometric d) (hpt : IsPtolemaic d) :
    edgeSum G d ≤ L G * Cq d :=
  ineq_of_iso φ (cbar7_bound (hd.comp φ.symm) (hpt.comp φ.symm))

/-- `Theorem_8_34_iii_partial` from Propositions 8.2 and 8.4, `L ≤ κ` and `κ ≤ κ_P`. -/
theorem theorem_8_34_iii_partial_of (h82 : Proposition_8_2.{u}) (h84 : Proposition_8_4.{u})
    (hLk : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.Nonempty → L G ≤ kappa G)
    (hkP : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      kappa G ≤ kappaP G) :
    Theorem_8_34_iii_partial.{u} := by
  intro K _ hcalc hgeod hcat hR hZ k hk V _ _ G _ ⟨φ⟩
  simp only [List.mem_append] at hk
  rcases hk with ((hm | hb) | hc) | h2
  · -- (i): `τ ≤ κ_m ≤ L ≤ τ`
    refine le_antisymm ((h84.2 K hZ V G).trans ?_) (h82.1 K hR V G)
    exact OddCycle.kappaOver_le_of G _ (fun _ hd => hd) (L_nonneg' G)
      (fun d hd => theorem_8_34_i k hm V G ⟨φ⟩ d hd)
  · -- (ii): `τ ≤ κ ≤ L ≤ τ`
    refine le_antisymm ((h84.1 K hcalc hgeod hcat hZ V G).trans ?_) (h82.1 K hR V G)
    by_cases hcat0 : k ∈ boxCatIdx
    · exact OddCycle.kappaOver_le_of G _ (fun _ hd => WBox.isPseudometric_of_config hd) (L_nonneg' G)
        (fun d hd => (theorem_8_34_ii k hb V G ⟨φ⟩).2 hcat0 d hd)
    · refine (hkP V G).trans ?_
      exact OddCycle.kappaOver_le_of G _ (fun _ hd => hd.1) (L_nonneg' G)
        (fun d hd => (theorem_8_34_ii k hb V G ⟨φ⟩).1 hcat0 d hd.1 hd.2)
  · -- `C̄₇`: `τ ≤ κ ≤ κ_P ≤ L ≤ τ`
    simp only [cbar7Idx, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    refine le_antisymm ((h84.1 K hcalc hgeod hcat hZ V G).trans ((hkP V G).trans ?_)) (h82.1 K hR V G)
    exact OddCycle.kappaOver_le_of G _ (fun _ hd => hd.1) (L_nonneg' G)
      (fun d hd => cbar7_iso_bound φ hd.1 hd.2)
  · -- the eleven graphs of Corollary 8.32
    obtain ⟨hcyc, hdeg⟩ := degTwo_data h2
    exact ((corollary_8_32_tau_of h82 h84 hLk hkP K hcalc hgeod hcat hR hZ V G
      (oddCycle_of_iso φ hcyc)).2 (degTwo_of_iso φ hdeg)).1

end CapsetPaper.PartII.Seven

end
