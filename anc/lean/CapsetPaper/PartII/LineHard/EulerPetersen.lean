module

public import CapsetPaper.PartII.LineHard.Defs
public import CapsetPaper.PartII.Clique.CoverRainbow
public import Mathlib.Combinatorics.Hall.Basic

/-!
# Corollary 8.21(c) remaining families via Eulerian trails and Petersen's 2-factor theorem

* Closed trails `IsClosedTrail` on finite graphs `X : SimpleGraph W`:
  - `exists_nonempty_closed_trail`: any finite nonempty even-degree graph contains a nonempty closed
    trail of distinct undirected edges (by taking a trail of maximum length).
  - `exists_euler_partition`: deleting closed trails by strong induction on `|E(X)|` and splicing
    any two trails that share a vertex decomposes `E(X)` into pairwise vertex-disjoint closed trails
    (one per non-trivial connected component of `X`).
* Two corollaries of `exists_euler_partition`:
  - `exists_balanced_two_edge_col`: if every vertex has even degree and every component has an even
    number of edges (automatic when `4 ∣ r`), alternating colours `0, 1` along each circuit gives
    exact degree `deg(v)/2` of each colour at every vertex.
  - `exists_two_factor`: orienting each circuit and applying Hall's marriage theorem
    (`Finset.all_card_le_biUnion_card_iff_exists_injective`) yields a spanning `2`-factor in every
    `2 d`-regular graph (`d ≥ 1`, Petersen's 2-factor theorem).
* `example_line_evenEuler` / `_tau_of`, `example_line_mod4_1` / `_tau_of`,
  `example_line_mod4_3` / `_tau_of`, and `example_line_classTwo` / `_tau_of` (for every `r ≥ 4`).
-/

@[expose] public section

namespace CapsetPaper.PartII.LineHard

open Finset CapsetPaper CapsetPaper.PartII CapsetPaper.PartII.Clique

universe u

/-! ## Open and closed trails as lists of directed arcs -/

section Trails

variable {W : Type} [Fintype W] [DecidableEq W]

/-- A list `L : List (W × W)` is an open trail in `X`: every arc is an edge of `X`, consecutive
arcs chain, and the underlying undirected edges are pairwise distinct. -/
def IsTrail (X : SimpleGraph W) (L : List (W × W)) : Prop :=
  (∀ p ∈ L, X.Adj p.1 p.2) ∧
  (L.map fun p => s(p.1, p.2)).Nodup ∧
  ∀ (i : ℕ) (hi : i + 1 < L.length), (L[i]'(by omega)).2 = (L[i + 1]'hi).1

/-- A nonempty trail `L` is a closed trail if its last target equals its first source. -/
def IsClosedTrail (X : SimpleGraph W) (L : List (W × W)) : Prop :=
  IsTrail X L ∧ ∃ h : 0 < L.length, (L[L.length - 1]'(by omega)).2 = (L[0]'h).1

/-- The `Finset` of undirected edges traversed by `L`. -/
def trailEdges (L : List (W × W)) : Finset (Sym2 W) :=
  (L.map fun p => s(p.1, p.2)).toFinset

/-- The `Finset` of vertices visited as endpoints of arcs in `L`. -/
def trailVerts (L : List (W × W)) : Finset W :=
  (L.map Prod.fst).toFinset ∪ (L.map Prod.snd).toFinset

omit [Fintype W] in
theorem mem_trailEdges_iff {L : List (W × W)} {e : Sym2 W} :
    e ∈ trailEdges L ↔ ∃ p ∈ L, s(p.1, p.2) = e := by
  simp [trailEdges]

omit [Fintype W] in
theorem card_trailEdges {X : SimpleGraph W} {L : List (W × W)} (hL : IsTrail X L) :
    (trailEdges L).card = L.length := by
  unfold trailEdges
  rw [List.toFinset_card_of_nodup hL.2.1, List.length_map]

theorem trailEdges_subset_edgeFinset {X : SimpleGraph W} [DecidableRel X.Adj]
    {L : List (W × W)} (hL : IsTrail X L) : trailEdges L ⊆ X.edgeFinset := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := mem_trailEdges_iff.mp he
  exact SimpleGraph.mem_edgeFinset.mpr (hL.1 p hp)

omit [Fintype W] in
/-- Counting passes through `v` by direct list induction on chaining trails. -/
theorem list_chain_in_out : ∀ (L : List (W × W)),
    (∀ (i : ℕ) (hi : i + 1 < L.length), (L[i]'(by omega)).2 = (L[i + 1]'hi).1) →
    ∀ (hne : 0 < L.length) (v : W),
      (L.filter (fun p => decide (p.1 = v))).length + (if (L[L.length - 1]'(by omega)).2 = v then 1 else 0) =
      (L.filter (fun p => decide (p.2 = v))).length + (if (L[0]'hne).1 = v then 1 else 0)
  | [], _, hne, _ => by simp at hne
  | [p], _, _, v => by
    simp only [List.filter_cons, List.filter_nil, List.length_singleton, Nat.sub_self,
      List.getElem_cons_zero]
    by_cases h1 : p.1 = v <;> by_cases h2 : p.2 = v <;> simp [h1, h2]
  | p :: q :: tl, hch, _, v => by
    have hpq : p.2 = q.1 := hch 0 (by simp)
    have hch_tl : ∀ (i : ℕ) (hi : i + 1 < (q :: tl).length),
        ((q :: tl)[i]'(by omega)).2 = ((q :: tl)[i + 1]'hi).1 := fun i hi =>
      hch (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
    have ih := list_chain_in_out (q :: tl) hch_tl (by simp) v
    have hlast : ((p :: q :: tl)[(p :: q :: tl).length - 1]'(by simp)).2 =
        ((q :: tl)[(q :: tl).length - 1]'(by simp)).2 := by
      simp only [List.length_cons, Nat.add_sub_cancel]; rfl
    rw [hlast]
    simp only [List.filter_cons, List.getElem_cons_zero] at ih ⊢
    have hq_iff : (q.1 = v) ↔ (p.2 = v) := by rw [hpq]
    by_cases h1 : p.1 = v <;> by_cases h2 : p.2 = v
    · simp [h1, h2, hq_iff.mpr h2] at ih ⊢; omega
    · simp [h1, h2, mt hq_iff.mp h2] at ih ⊢; omega
    · simp [h1, h2, hq_iff.mpr h2] at ih ⊢; omega
    · simp [h1, h2, mt hq_iff.mp h2] at ih ⊢; omega

omit [Fintype W] in
theorem trail_in_out_count {X : SimpleGraph W} {L : List (W × W)} (hL : IsTrail X L)
    (hne : 0 < L.length) (v : W) :
    (L.filter (fun p => decide (p.1 = v))).length + (if (L[L.length - 1]'(by omega)).2 = v then 1 else 0) =
    (L.filter (fun p => decide (p.2 = v))).length + (if (L[0]'hne).1 = v then 1 else 0) :=
  list_chain_in_out L hL.2.2 hne v

omit [Fintype W] in
theorem filter_or_length_eq (v : W) : ∀ (L : List (W × W)),
    (∀ p ∈ L, ¬ (p.1 = v ∧ p.2 = v)) →
    (L.filter (fun p => decide (p.1 = v ∨ p.2 = v))).length =
      (L.filter (fun p => decide (p.1 = v))).length +
      (L.filter (fun p => decide (p.2 = v))).length
  | [], _ => by simp
  | p :: tl, hdisj => by
    have hp := hdisj p List.mem_cons_self
    have ih := filter_or_length_eq v tl (fun q hq => hdisj q (List.mem_cons_of_mem p hq))
    simp only [List.filter_cons]
    by_cases h1 : p.1 = v
    · have h2 : p.2 ≠ v := fun h2 => hp ⟨h1, h2⟩
      rw [decide_eq_true (Or.inl h1), decide_eq_true h1, decide_eq_false h2]
      simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
      omega
    · by_cases h2 : p.2 = v
      · rw [decide_eq_true (Or.inr h2), decide_eq_false h1, decide_eq_true h2]
        simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
        omega
      · have h12 : ¬ (p.1 = v ∨ p.2 = v) := fun h => h.elim h1 h2
        rw [decide_eq_false h12, decide_eq_false h1, decide_eq_false h2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih

omit [Fintype W] in
theorem card_trailEdges_inc {X : SimpleGraph W} {L : List (W × W)} (hL : IsTrail X L) (v : W) :
    ((trailEdges L).filter (fun e => v ∈ e)).card =
      (L.filter (fun p => decide (p.1 = v))).length +
      (L.filter (fun p => decide (p.2 = v))).length := by
  have hdisj : ∀ p ∈ L, ¬ (p.1 = v ∧ p.2 = v) := fun p hp ⟨h1, h2⟩ => by
    have hadj := hL.1 p hp; rw [h1, h2] at hadj; exact X.loopless.irrefl v hadj
  have h1 : (L.filter (fun p => decide (p.1 = v ∨ p.2 = v))).length =
      ((L.map fun p => s(p.1, p.2)).filter (fun e => decide (v ∈ e))).length := by
    clear hdisj hL
    induction L with
    | nil => simp
    | cons p tl ih =>
      simp only [List.map_cons, List.filter_cons]
      have hmem : (v ∈ s(p.1, p.2)) ↔ (p.1 = v ∨ p.2 = v) := by
        simp only [Sym2.mem_iff]; exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
      by_cases h : p.1 = v ∨ p.2 = v
      · rw [decide_eq_true h, decide_eq_true (hmem.mpr h)]
        simp only [↓reduceIte, List.length_cons, ih]
      · rw [decide_eq_false h, decide_eq_false (mt hmem.mp h)]
        simp only [Bool.false_eq_true, ↓reduceIte, ih]
  have h2 : ((trailEdges L).filter (fun e => v ∈ e)).card =
      ((L.map fun p => s(p.1, p.2)).filter (fun e => decide (v ∈ e))).length := by
    have hnodup : ((L.map fun p => s(p.1, p.2)).filter (fun e => decide (v ∈ e))).Nodup :=
      hL.2.1.filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext e; simp [trailEdges]
  rw [h2, ← h1, filter_or_length_eq v L hdisj]

omit [Fintype W] in
theorem even_card_trailEdges_inc {X : SimpleGraph W} {L : List (W × W)} (hL : IsClosedTrail X L)
    (v : W) : Even ((trailEdges L).filter (fun e => v ∈ e)).card := by
  obtain ⟨htr, hne, hcl⟩ := hL
  have hio := trail_in_out_count htr hne v
  rw [hcl] at hio
  rw [card_trailEdges_inc htr v]
  exact ⟨(L.filter (fun p => decide (p.2 = v))).length, by omega⟩

/-- Every finite nonempty even-degree graph contains a nonempty closed trail (take a trail of
maximum length). -/
theorem exists_nonempty_closed_trail {X : SimpleGraph W} [DecidableRel X.Adj]
    (hE : X.edgeFinset.Nonempty) (heven : ∀ v : W, Even (X.degree v)) :
    ∃ L : List (W × W), IsClosedTrail X L := by
  classical
  have hlen_le : ∀ L : List (W × W), IsTrail X L → L.length ≤ X.edgeFinset.card := fun L hL => by
    rw [← card_trailEdges hL]
    exact Finset.card_le_card (trailEdges_subset_edgeFinset hL)
  obtain ⟨e₀, he₀⟩ := hE
  have hex1 : ∃ L : List (W × W), IsTrail X L ∧ 0 < L.length := by
    induction e₀ using Sym2.ind with
    | h u v =>
      have huv : X.Adj u v := SimpleGraph.mem_edgeFinset.mp he₀
      exact ⟨[(u, v)], ⟨fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact huv,
        by simp, fun i hi => by simp at hi⟩, by simp⟩
  let S : Finset ℕ := (Finset.range (X.edgeFinset.card + 1)).filter
    (fun k => ∃ L : List (W × W), IsTrail X L ∧ 0 < L.length ∧ L.length = k)
  have hSne : S.Nonempty := by
    obtain ⟨L₀, hL₀, hpos⟩ := hex1
    exact ⟨L₀.length, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le L₀ hL₀)), L₀, hL₀, hpos, rfl⟩⟩
  let m := S.max' hSne
  have hm_mem : m ∈ S := Finset.max'_mem S hSne
  obtain ⟨L, hL, hpos, hLm⟩ := (Finset.mem_filter.mp hm_mem).2
  refine ⟨L, hL, hpos, ?_⟩
  by_contra hne_end
  set v := (L[L.length - 1]'(by omega)).2
  have hio := trail_in_out_count hL hpos v
  have hinc := card_trailEdges_inc hL v
  have hodd_L : Odd ((trailEdges L).filter (fun e => v ∈ e)).card := by
    have h0 : (L[0]'hpos).1 ≠ v := fun h => hne_end h.symm
    have hlast : (L[L.length - 1]'(by omega)).2 = v := rfl
    rw [ite_eq_left hlast, ite_eq_right h0] at hio
    rw [hinc]
    exact ⟨(L.filter (fun p => decide (p.1 = v))).length, by omega⟩
  have hdeg_eq : (X.edgeFinset.filter (fun e => v ∈ e)).card = X.degree v := by
    rw [← SimpleGraph.card_incidenceFinset_eq_degree]
    congr 1; ext e; simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
  have hsub : (trailEdges L).filter (fun e => v ∈ e) ⊆ X.edgeFinset.filter (fun e => v ∈ e) :=
    Finset.filter_subset_filter _ (trailEdges_subset_edgeFinset hL)
  have hne_sub : (trailEdges L).filter (fun e => v ∈ e) ≠ X.edgeFinset.filter (fun e => v ∈ e) := by
    intro heq
    have h1 := heven v
    rw [← hdeg_eq, ← heq] at h1
    exact (Nat.not_even_iff_odd.mpr hodd_L) h1
  have hssub : (trailEdges L).filter (fun e => v ∈ e) ⊂ X.edgeFinset.filter (fun e => v ∈ e) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_sub⟩
  obtain ⟨e_new, he_in, he_not⟩ := Finset.exists_of_ssubset hssub
  obtain ⟨he_X, hv_e⟩ := Finset.mem_filter.mp he_in
  have he_notL : e_new ∉ trailEdges L := fun h => he_not (Finset.mem_filter.mpr ⟨h, hv_e⟩)
  have hex_w : ∃ w : W, e_new = s(v, w) ∧ X.Adj v w := by
    induction e_new using Sym2.ind with
    | h a b =>
      have hadj : X.Adj a b := SimpleGraph.mem_edgeFinset.mp he_X
      simp only [Sym2.mem_iff] at hv_e
      rcases hv_e with rfl | rfl
      · exact ⟨b, rfl, hadj⟩
      · exact ⟨a, Sym2.eq_swap, hadj.symm⟩
  obtain ⟨w, hew, hvw⟩ := hex_w
  let L' := L ++ [(v, w)]
  have hL' : IsTrail X L' := by
    refine ⟨fun p hp => ?_, ?_, fun i hi => ?_⟩
    · simp only [L', List.mem_append, List.mem_singleton] at hp
      rcases hp with h | rfl
      · exact hL.1 p h
      · exact hvw
    · simp only [L', List.map_append, List.map_singleton]
      rw [List.nodup_append]
      refine ⟨hL.2.1, List.nodup_singleton _, fun e₁ he₁ e₂ he₂ heq => ?_⟩
      simp only [List.mem_singleton] at he₂
      subst he₂; subst heq
      exact he_notL (by rw [hew]; exact List.mem_toFinset.mpr he₁)
    · simp only [L', List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < L.length
      · simp only [L', List.getElem_append_left (by omega : i < L.length),
          List.getElem_append_left hlt]
        exact hL.2.2 i hlt
      · have hi_eq : i = L.length - 1 := by omega
        have hi1_eq : i + 1 - L.length = 0 := by omega
        simp only [L', List.getElem_append_left (by omega : i < L.length),
          List.getElem_append_right (by omega : L.length ≤ i + 1), hi1_eq, List.getElem_singleton]
        subst hi_eq; rfl
  have hL'_mem : L'.length ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le L' hL')), L', hL', by simp [L'], rfl⟩
  have hle_m := Finset.le_max' S L'.length hL'_mem
  simp only [L', List.length_append, List.length_singleton, hLm] at hle_m
  omega

omit [Fintype W] in
/-- Rotating a closed trail `L` by `k` steps (`L.drop k ++ L.take k` for `k < L.length`) yields a
closed trail on the same edges starting at `L[k]`. -/
theorem isClosedTrail_drop_append_take {X : SimpleGraph W} {L : List (W × W)}
    (hL : IsClosedTrail X L) {k : ℕ} (hk : k < L.length) :
    IsClosedTrail X (L.drop k ++ L.take k) ∧
      trailEdges (L.drop k ++ L.take k) = trailEdges L ∧
      ∃ h : 0 < (L.drop k ++ L.take k).length, ((L.drop k ++ L.take k)[0]'h).1 = (L[k]'hk).1 := by
  obtain ⟨htr, hpos, hcl⟩ := hL
  let R := L.drop k ++ L.take k
  have hperm : R.Perm L := by
    have h1 : (L.take k ++ L.drop k) = L := List.take_append_drop k L
    exact (List.perm_append_comm).trans (by rw [h1])
  have hlen : R.length = L.length := hperm.length_eq
  have hd_len : (L.drop k).length = L.length - k := List.length_drop
  have ht_len : (L.take k).length = k := List.length_take_of_le hk.le
  have hR_get : ∀ (i : ℕ) (hi : i < R.length),
      R[i]'hi = if h : i < L.length - k then L[k + i]'(by omega) else L[i - (L.length - k)]'(by omega) := by
    intro i hi
    dsimp only [R]
    by_cases h : i < L.length - k
    · rw [dite_eq_left h, List.getElem_append_left (by rw [hd_len]; exact h), List.getElem_drop]
    · rw [dite_eq_right h, List.getElem_append_right (by rw [hd_len]; omega), List.getElem_take]
      congr 1; omega
  have hR_pos : 0 < R.length := by rw [hlen]; exact hpos
  have hR_start : (R[0]'hR_pos).1 = (L[k]'hk).1 := by
    rw [hR_get 0 hR_pos, dite_eq_left (by omega : 0 < L.length - k)]
    simp
  refine ⟨⟨⟨fun p hp => htr.1 p (hperm.subset hp), (hperm.map _).nodup_iff.mpr htr.2.1,
    fun i hi => ?_⟩, hR_pos, ?_⟩, ?_, hR_pos, hR_start⟩
  · have hiL : i + 1 < L.length := hlen ▸ hi
    rw [hR_get i (by omega), hR_get (i + 1) hi]
    by_cases h1 : i + 1 < L.length - k
    · rw [dite_eq_left (by omega : i < L.length - k), dite_eq_left h1]
      have hidx : k + (i + 1) = (k + i) + 1 := by omega
      simp only [hidx]; exact htr.2.2 (k + i) (by omega)
    · by_cases h2 : i < L.length - k
      · rw [dite_eq_left h2, dite_eq_right h1]
        have hi1 : k + i = L.length - 1 := by omega
        have hi2 : i + 1 - (L.length - k) = 0 := by omega
        simp only [hi1, hi2]; exact hcl
      · rw [dite_eq_right h2, dite_eq_right h1]
        have hi2 : i + 1 - (L.length - k) = (i - (L.length - k)) + 1 := by omega
        simp only [hi2]; exact htr.2.2 (i - (L.length - k)) (by omega)
  · rw [hR_get (R.length - 1) (by omega), hR_get 0 hR_pos, dite_eq_left (by omega : 0 < L.length - k)]
    by_cases hk0 : k = 0
    · subst hk0
      rw [dite_eq_left (by omega : R.length - 1 < L.length - 0)]
      have hi1 : 0 + (R.length - 1) = L.length - 1 := by omega
      simp only [hi1, add_zero]; exact hcl
    · rw [dite_eq_right (by omega : ¬ R.length - 1 < L.length - k)]
      have hi1 : R.length - 1 - (L.length - k) = k - 1 := by omega
      simp only [hi1, add_zero]
      have h := htr.2.2 (k - 1) (by omega)
      have hk1 : k - 1 + 1 = k := by omega
      simpa only [hk1] using h
  · ext e; simp only [trailEdges, List.mem_toFinset, List.mem_map]
    exact ⟨fun ⟨p, hp, hpe⟩ => ⟨p, hperm.subset hp, hpe⟩,
           fun ⟨p, hp, hpe⟩ => ⟨p, hperm.symm.subset hp, hpe⟩⟩

omit [Fintype W] in
/-- Splicing two edge-disjoint closed trails `L₁, L₂` that share a vertex `v`. -/
theorem splice_closed_trails {X : SimpleGraph W} {L₁ L₂ : List (W × W)}
    (hL₁ : IsClosedTrail X L₁) (hL₂ : IsClosedTrail X L₂)
    (hdisj : Disjoint (trailEdges L₁) (trailEdges L₂))
    {v : W} (hv₁ : v ∈ trailVerts L₁) (hv₂ : v ∈ trailVerts L₂) :
    ∃ L : List (W × W), IsClosedTrail X L ∧ trailEdges L = trailEdges L₁ ∪ trailEdges L₂ := by
  have hex_fst : ∀ {L : List (W × W)}, IsClosedTrail X L → v ∈ trailVerts L →
      ∃ k : ℕ, ∃ hk : k < L.length, (L[k]'hk).1 = v := by
    intro L ⟨htr, hpos, hcl⟩ hv
    simp only [trailVerts, Finset.mem_union, List.mem_toFinset, List.mem_map] at hv
    rcases hv with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · obtain ⟨k, hk, hpk⟩ := List.getElem_of_mem hp
      exact ⟨k, hk, by rw [hpk]⟩
    · obtain ⟨k, hk, hpk⟩ := List.getElem_of_mem hp
      by_cases hlt : k + 1 < L.length
      · exact ⟨k + 1, hlt, by rw [← htr.2.2 k hlt, hpk]⟩
      · have hk_eq : k = L.length - 1 := by omega
        have hlast : (L[L.length - 1]'(by omega)).2 = p.2 := by
          have : L[L.length - 1]'(by omega) = L[k]'hk := by congr 1; omega
          rw [this, hpk]
        exact ⟨0, hpos, by rw [← hcl, hlast]⟩
  obtain ⟨k₁, hk₁, hv1⟩ := hex_fst hL₁ hv₁
  obtain ⟨k₂, hk₂, hv2⟩ := hex_fst hL₂ hv₂
  set R₁ := L₁.drop k₁ ++ L₁.take k₁
  set R₂ := L₂.drop k₂ ++ L₂.take k₂
  obtain ⟨hR₁, hE₁, hR₁_pos, hR₁_st⟩ := isClosedTrail_drop_append_take hL₁ hk₁
  obtain ⟨hR₂, hE₂, hR₂_pos, hR₂_st⟩ := isClosedTrail_drop_append_take hL₂ hk₂
  have hR₁_start : (R₁[0]'hR₁_pos).1 = v := hR₁_st.trans hv1
  have hR₂_start : (R₂[0]'hR₂_pos).1 = v := hR₂_st.trans hv2
  have hlen12 : (R₁ ++ R₂).length = R₁.length + R₂.length := List.length_append
  have hpos12 : 0 < (R₁ ++ R₂).length := by rw [hlen12]; exact Nat.add_pos_left hR₁_pos _
  refine ⟨R₁ ++ R₂, ⟨⟨fun p hp => ?_, ?_, fun i hi => ?_⟩, hpos12, ?_⟩, ?_⟩
  · rcases List.mem_append.mp hp with h | h
    · exact hR₁.1.1 p h
    · exact hR₂.1.1 p h
  · rw [List.map_append, List.nodup_append]
    refine ⟨hR₁.1.2.1, hR₂.1.2.1, fun e₁ he₁ e₂ he₂ heq => ?_⟩
    subst heq
    have hm1 : e₁ ∈ trailEdges L₁ := hE₁ ▸ List.mem_toFinset.mpr he₁
    have hm2 : e₁ ∈ trailEdges L₂ := hE₂ ▸ List.mem_toFinset.mpr he₂
    exact Finset.disjoint_left.mp hdisj hm1 hm2
  · have hi' : i + 1 < R₁.length + R₂.length := hlen12 ▸ hi
    by_cases h1 : i + 1 < R₁.length
    · rw [List.getElem_append_left (by omega : i < R₁.length), List.getElem_append_left h1]
      exact hR₁.1.2.2 i h1
    · by_cases h2 : i < R₁.length
      · have hi_eq : i = R₁.length - 1 := by omega
        have hi1_eq : i + 1 - R₁.length = 0 := by omega
        rw [List.getElem_append_left h2, List.getElem_append_right (by omega : R₁.length ≤ i + 1)]
        simp only [hi1_eq]
        have hlast1 : (R₁[i]'h2).2 = (R₁[R₁.length - 1]'(by omega)).2 := by
          exact congrArg Prod.snd (by congr 1)
        rw [hlast1]
        exact hR₁.2.2.trans (hR₁_start.trans hR₂_start.symm)
      · rw [List.getElem_append_right (by omega : R₁.length ≤ i),
          List.getElem_append_right (by omega : R₁.length ≤ i + 1)]
        have hidx : i + 1 - R₁.length = (i - R₁.length) + 1 := by omega
        simp only [hidx]
        have hlt2 : (i - R₁.length) + 1 < R₂.length := by omega
        exact hR₂.1.2.2 (i - R₁.length) hlt2
  · have hge : R₁.length ≤ (R₁ ++ R₂).length - 1 := by
      rw [hlen12]
      exact Nat.le_sub_one_of_lt (Nat.lt_add_of_pos_right hR₂_pos)
    rw [List.getElem_append_right hge, List.getElem_append_left hR₁_pos]
    have hidx : (R₁ ++ R₂).length - 1 - R₁.length = R₂.length - 1 := by
      rw [hlen12, Nat.add_sub_assoc hR₂_pos, Nat.add_sub_cancel_left]
    simp only [hidx]
    exact hR₂.2.2.trans (hR₂_start.trans hR₁_start.symm)
  · ext e
    simp only [trailEdges, List.map_append, List.toFinset_append, Finset.mem_union]
    change e ∈ trailEdges R₁ ∨ e ∈ trailEdges R₂ ↔ e ∈ trailEdges L₁ ∨ e ∈ trailEdges L₂
    rw [hE₁, hE₂]

/-- **Hierholzer's decomposition**: every finite even-degree graph `X` partitions its edge set into
pairwise vertex-disjoint closed trails `Ts` (so each trail is an entire non-trivial connected
component of `X`). -/
theorem exists_euler_partition {X : SimpleGraph W} [DecidableRel X.Adj]
    (heven : ∀ v : W, Even (X.degree v)) :
    ∃ Ts : List (List (W × W)),
      (∀ C ∈ Ts, IsClosedTrail X C) ∧
      Ts.Pairwise (fun C₁ C₂ => Disjoint (trailVerts C₁) (trailVerts C₂)) ∧
      (∀ e : Sym2 W, e ∈ X.edgeFinset ↔ ∃ C ∈ Ts, e ∈ trailEdges C) ∧
      Ts.Pairwise (fun C₁ C₂ => Disjoint (trailEdges C₁) (trailEdges C₂)) := by
  classical
  have hstep1 : ∀ (m : ℕ) (Y : SimpleGraph W) [DecidableRel Y.Adj],
      Y.edgeFinset.card ≤ m → (∀ v : W, Even (Y.degree v)) →
      ∃ Ts : List (List (W × W)),
        (∀ C ∈ Ts, IsClosedTrail Y C) ∧
        (∀ e : Sym2 W, e ∈ Y.edgeFinset ↔ ∃ C ∈ Ts, e ∈ trailEdges C) ∧
        Ts.Pairwise (fun C₁ C₂ => Disjoint (trailEdges C₁) (trailEdges C₂)) := by
    intro m
    induction m with
    | zero =>
      intro Y _ hcard _
      have hemp : Y.edgeFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      exact ⟨[], by simp, fun e => by simp [hemp], List.Pairwise.nil⟩
    | succ m ih =>
      intro Y _ hcard hev
      by_cases hE : Y.edgeFinset.Nonempty
      · obtain ⟨C, hC⟩ := exists_nonempty_closed_trail hE hev
        let Y' : SimpleGraph W := Y.deleteEdges (trailEdges C : Set (Sym2 W))
        have hY'_eq : Y'.edgeFinset = Y.edgeFinset \ trailEdges C := by
          ext e; induction e using Sym2.ind with
          | h a b => simp [Y']
        have hY'_card : Y'.edgeFinset.card ≤ m := by
          have hsub : trailEdges C ⊆ Y.edgeFinset := trailEdges_subset_edgeFinset hC.1
          rw [hY'_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_trailEdges hC.1]
          have hpos := hC.2.1; omega
        have hY'_ev : ∀ v : W, Even (Y'.degree v) := fun v => by
          have hdeg : ∀ (Z : SimpleGraph W) [DecidableRel Z.Adj],
              Z.degree v = (Z.edgeFinset.filter (fun e => v ∈ e)).card := fun Z _ => by
            rw [← SimpleGraph.card_incidenceFinset_eq_degree]
            congr 1; ext e; simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
          rw [hdeg Y']
          have hsub : (trailEdges C).filter (fun e => v ∈ e) ⊆ Y.edgeFinset.filter (fun e => v ∈ e) :=
            Finset.filter_subset_filter _ (trailEdges_subset_edgeFinset hC.1)
          have hfilt : Y'.edgeFinset.filter (fun e => v ∈ e) =
              Y.edgeFinset.filter (fun e => v ∈ e) \ (trailEdges C).filter (fun e => v ∈ e) := by
            rw [hY'_eq]; ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
          rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
          obtain ⟨a, ha⟩ := hev v
          obtain ⟨b, hb⟩ := even_card_trailEdges_inc hC v
          rw [hdeg Y] at ha
          have hle := Finset.card_le_card hsub
          exact ⟨a - b, by omega⟩
        obtain ⟨Ts, hTs_cl, hTs_cov, hTs_disj⟩ := ih Y' hY'_card hY'_ev
        have hY'_le : Y' ≤ Y := SimpleGraph.deleteEdges_le _
        have hcl_Y : ∀ C' ∈ Ts, IsClosedTrail Y C' := fun C' hC' =>
          ⟨⟨fun p hp => hY'_le ((hTs_cl C' hC').1.1 p hp), (hTs_cl C' hC').1.2.1,
            (hTs_cl C' hC').1.2.2⟩, (hTs_cl C' hC').2⟩
        refine ⟨C :: Ts, fun C' hC' => by rcases List.mem_cons.mp hC' with rfl | h; exact hC; exact hcl_Y C' h,
          fun e => ?_, List.pairwise_cons.mpr ⟨fun C' hC' => ?_, hTs_disj⟩⟩
        · constructor
          · intro heY
            by_cases heC : e ∈ trailEdges C
            · exact ⟨C, List.mem_cons_self, heC⟩
            · have heY' : e ∈ Y'.edgeFinset := by
                rw [hY'_eq]; exact Finset.mem_sdiff.mpr ⟨heY, heC⟩
              obtain ⟨C', hC', heC'⟩ := (hTs_cov e).mp heY'
              exact ⟨C', List.mem_cons_of_mem C hC', heC'⟩
          · rintro ⟨C', hC', heC'⟩
            rcases List.mem_cons.mp hC' with rfl | h
            · exact trailEdges_subset_edgeFinset hC.1 heC'
            · have heY' := (hTs_cov e).mpr ⟨C', h, heC'⟩
              rw [hY'_eq] at heY'; exact (Finset.mem_sdiff.mp heY').1
        · rw [Finset.disjoint_left]
          intro e heC heC'
          have heY' := (hTs_cov e).mpr ⟨C', hC', heC'⟩
          rw [hY'_eq] at heY'; exact (Finset.mem_sdiff.mp heY').2 heC
      · rw [Finset.not_nonempty_iff_eq_empty] at hE
        exact ⟨[], by simp, fun e => by simp [hE], List.Pairwise.nil⟩
  -- Step 2: splice any two trails sharing a vertex (induction on `Ts.length`)
  have hsplice : ∀ (k : ℕ) (Ts : List (List (W × W))), Ts.length ≤ k →
      (∀ C ∈ Ts, IsClosedTrail X C) →
      (∀ e : Sym2 W, e ∈ X.edgeFinset ↔ ∃ C ∈ Ts, e ∈ trailEdges C) →
      Ts.Pairwise (fun C₁ C₂ => Disjoint (trailEdges C₁) (trailEdges C₂)) →
      ∃ Ts' : List (List (W × W)),
        (∀ C ∈ Ts', IsClosedTrail X C) ∧
        Ts'.Pairwise (fun C₁ C₂ => Disjoint (trailVerts C₁) (trailVerts C₂)) ∧
        (∀ e : Sym2 W, e ∈ X.edgeFinset ↔ ∃ C ∈ Ts', e ∈ trailEdges C) ∧
        Ts'.Pairwise (fun C₁ C₂ => Disjoint (trailEdges C₁) (trailEdges C₂)) := by
    intro k
    induction k with
    | zero =>
      intro Ts hlen hcl hcov hdisj
      have hnil : Ts = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hnil
      exact ⟨[], hcl, List.Pairwise.nil, hcov, hdisj⟩
    | succ k ih =>
      intro Ts hlen hcl hcov hdisj
      by_cases hvdisj : Ts.Pairwise (fun C₁ C₂ => Disjoint (trailVerts C₁) (trailVerts C₂))
      · exact ⟨Ts, hcl, hvdisj, hcov, hdisj⟩
      · -- Split `Ts = pref ++ A :: mid ++ B :: suf` where `A` and `B` share a vertex!
        have hex_split : ∃ (pref mid suf : List (List (W × W))) (A B : List (W × W)),
            Ts = pref ++ A :: (mid ++ B :: suf) ∧ ¬ Disjoint (trailVerts A) (trailVerts B) := by
          clear ih hlen hcl hcov hdisj
          induction Ts with
          | nil => exact absurd List.Pairwise.nil hvdisj
          | cons hd tl ih_tl =>
            rw [List.pairwise_cons] at hvdisj
            by_cases h1 : ∀ C ∈ tl, Disjoint (trailVerts hd) (trailVerts C)
            · have htl : ¬ tl.Pairwise (fun C₁ C₂ => Disjoint (trailVerts C₁) (trailVerts C₂)) :=
                fun h => hvdisj ⟨h1, h⟩
              obtain ⟨pref, mid, suf, A, B, heq, hnd⟩ := ih_tl htl
              exact ⟨hd :: pref, mid, suf, A, B, by simp [heq], hnd⟩
            · push Not at h1
              obtain ⟨B, hB, hnd⟩ := h1
              obtain ⟨mid, suf, rfl⟩ := List.append_of_mem hB
              exact ⟨[], mid, suf, hd, B, rfl, hnd⟩
        obtain ⟨pref, mid, suf, A, B, rfl, hnotd⟩ := hex_split
        rw [Finset.not_disjoint_iff] at hnotd
        obtain ⟨v, hvA, hvB⟩ := hnotd
        have hA_mem : A ∈ pref ++ A :: (mid ++ B :: suf) := by simp
        have hB_mem : B ∈ pref ++ A :: (mid ++ B :: suf) := by simp
        have hA_cl := hcl A hA_mem
        have hB_cl := hcl B hB_mem
        have hdisj_AB : Disjoint (trailEdges A) (trailEdges B) := by
          have h1 := (List.pairwise_append.mp hdisj).2.1
          have h2 := (List.pairwise_cons.mp h1).1
          exact h2 B (by simp)
        obtain ⟨M, hM_cl, hM_edges⟩ := splice_closed_trails hA_cl hB_cl hdisj_AB hvA hvB
        let rest := pref ++ mid ++ suf
        have hlen_new : (M :: rest).length ≤ k := by
          dsimp only [rest]; simp only [List.length_cons, List.length_append] at hlen ⊢; omega
        have hrest_sub : ∀ C ∈ rest, C ∈ pref ++ A :: (mid ++ B :: suf) := fun C hC => by
          simp only [rest, List.mem_append, List.mem_cons] at hC ⊢
          rcases hC with (h | h) | h <;> tauto
        -- `rest` inherits pairwise edge-disjointness (it is a sublist of `Ts`!)
        have hsublist : rest.Sublist (pref ++ A :: (mid ++ B :: suf)) := by
          dsimp only [rest]
          rw [List.append_assoc]
          refine List.Sublist.append (List.Sublist.refl pref) ?_
          exact List.Sublist.cons A (List.Sublist.append (List.Sublist.refl mid)
            (List.Sublist.cons B (List.Sublist.refl suf)))
        have hrest_disj : rest.Pairwise (fun C₁ C₂ => Disjoint (trailEdges C₁) (trailEdges C₂)) :=
          hdisj.sublist hsublist
        have hM_disj_rest : ∀ C ∈ rest, Disjoint (trailEdges M) (trailEdges C) := by
          intro C hC
          rw [hM_edges, Finset.disjoint_union_left]
          have hP1 := List.pairwise_append.mp hdisj
          have hP2 := List.pairwise_cons.mp hP1.2.1
          have hP3 := List.pairwise_append.mp hP2.2
          have hP4 := List.pairwise_cons.mp hP3.2.1
          simp only [rest, List.mem_append] at hC
          rcases hC with (hCp | hCm) | hCs
          · exact ⟨(hP1.2.2 C hCp A (by simp)).symm, (hP1.2.2 C hCp B (by simp)).symm⟩
          · exact ⟨hP2.1 C (by simp [hCm]), (hP3.2.2 C hCm B (by simp)).symm⟩
          · exact ⟨hP2.1 C (by simp [hCs]), hP4.1 C hCs⟩
        have hnew_cov : ∀ e : Sym2 W, e ∈ X.edgeFinset ↔ ∃ C ∈ M :: rest, e ∈ trailEdges C := by
          intro e; rw [hcov e]
          constructor
          · rintro ⟨C, hC, heC⟩
            simp only [List.mem_append, List.mem_cons] at hC
            rcases hC with hCp | rfl | hCm | rfl | hCs
            · exact ⟨C, List.mem_cons_of_mem M (by simp [rest, hCp]), heC⟩
            · exact ⟨M, List.mem_cons_self, hM_edges ▸ Finset.mem_union_left _ heC⟩
            · exact ⟨C, List.mem_cons_of_mem M (by simp [rest, hCm]), heC⟩
            · exact ⟨M, List.mem_cons_self, hM_edges ▸ Finset.mem_union_right _ heC⟩
            · exact ⟨C, List.mem_cons_of_mem M (by simp [rest, hCs]), heC⟩
          · rintro ⟨C, hC, heC⟩
            rcases List.mem_cons.mp hC with rfl | hCr
            · rw [hM_edges, Finset.mem_union] at heC
              rcases heC with h1 | h2
              · exact ⟨A, hA_mem, h1⟩
              · exact ⟨B, hB_mem, h2⟩
            · exact ⟨C, hrest_sub C hCr, heC⟩
        exact ih (M :: rest) hlen_new
          (fun C hC => by rcases List.mem_cons.mp hC with rfl | h; exact hM_cl; exact hcl C (hrest_sub C h))
          hnew_cov
          (List.pairwise_cons.mpr ⟨hM_disj_rest, hrest_disj⟩)
  obtain ⟨Ts, hcl, hcov, hdisj⟩ := hstep1 X.edgeFinset.card X le_rfl heven
  exact hsplice Ts.length Ts le_rfl hcl hcov hdisj

/-! ## Corollary A: Balanced 2-edge-colouring for even-degree graphs with even-edge components -/

theorem everyComponentEvenEdges_of_four_dvd {X : SimpleGraph W} [DecidableRel X.Adj] {r : ℕ}
    (h4 : 4 ∣ r) (hreg : X.IsRegularOfDegree r) : EveryComponentEvenEdges X := by
  classical
  intro u
  let Comp : Finset W := Finset.univ.filter (fun v : W => X.Reachable u v)
  let EComp : Finset (Sym2 W) := X.edgeFinset.filter (fun e => ∃ v ∈ e, X.Reachable u v)
  -- Every edge in `EComp` has BOTH endpoints in `Comp`, so `2 * EComp.card = ∑ v ∈ Comp, X.degree v`
  have hdouble : 2 * EComp.card = ∑ v ∈ Comp, X.degree v := by
    have h1 : ∑ v ∈ Comp, X.degree v =
        ∑ v ∈ Comp, ∑ e ∈ EComp, if v ∈ e then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hrv : X.Reachable u v := (Finset.mem_filter.mp hv).2
      rw [← SimpleGraph.card_incidenceFinset_eq_degree, ← Finset.card_filter]
      congr 1; ext e
      simp only [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_ofPred_eq,
        Finset.mem_filter, EComp, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨he, hve⟩; exact ⟨⟨he, v, hve, hrv⟩, hve⟩
      · rintro ⟨⟨he, _⟩, hve⟩; exact ⟨he, hve⟩
    rw [h1, Finset.sum_comm]
    symm
    trans ∑ _e ∈ EComp, 2
    · refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨heX, w, hwe, hrw⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | h a b =>
        have hadj : X.Adj a b := SimpleGraph.mem_edgeFinset.mp heX
        have ha : a ∈ Comp := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [Sym2.mem_iff] at hwe
          rcases hwe with rfl | rfl
          · exact hrw
          · exact hrw.trans hadj.symm.reachable
        have hb : b ∈ Comp := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [Sym2.mem_iff] at hwe
          rcases hwe with rfl | rfl
          · exact hrw.trans hadj.reachable
          · exact hrw
        have hfilt : Comp.filter (fun v => v ∈ s(a, b)) = {a, b} := by
          ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
        rw [← Finset.card_filter, hfilt, Finset.card_pair hadj.ne]
    · rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_deg : ∑ v ∈ Comp, X.degree v = Comp.card * r := by
    trans ∑ _v ∈ Comp, r
    · exact Finset.sum_congr rfl fun v _ => hreg.degree_eq v
    · rw [Finset.sum_const, smul_eq_mul]
  rw [hsum_deg] at hdouble
  obtain ⟨q, rfl⟩ := h4
  have h2 : EComp.card = Comp.card * q + Comp.card * q := by linarith
  exact ⟨Comp.card * q, h2⟩

omit [Fintype W] in
theorem mem_trailVerts_reachable {X : SimpleGraph W} {C : List (W × W)} (hC : IsClosedTrail X C)
    {u v : W} (hu : u ∈ trailVerts C) (hv : v ∈ trailVerts C) : X.Reachable u v := by
  have hpos := hC.2.1
  have hreach_from0 : ∀ (k : ℕ) (hk : k < C.length), X.Reachable (C[0]'hpos).1 (C[k]'hk).1 := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hstep : X.Adj (C[k]'(by omega)).1 (C[k + 1]'hk).1 := by
        rw [← hC.1.2.2 k hk]
        exact hC.1.1 _ (List.getElem_mem (by omega))
      exact h1.trans hstep.reachable
  have hreach_vert : ∀ w ∈ trailVerts C, X.Reachable (C[0]'hpos).1 w := by
    intro w hw
    simp only [trailVerts, Finset.mem_union, List.mem_toFinset, List.mem_map] at hw
    rcases hw with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · obtain ⟨k, hk, hpk⟩ := List.getElem_of_mem hp
      rw [← hpk]; exact hreach_from0 k hk
    · obtain ⟨k, hk, hpk⟩ := List.getElem_of_mem hp
      have h1 := hreach_from0 k hk
      have hstep : X.Adj (C[k]'hk).1 p.2 := by rw [hpk]; exact hC.1.1 p hp
      exact h1.trans hstep.reachable
  exact (hreach_vert u hu).symm.trans (hreach_vert v hv)

/-- Alternating colours `0, 1` along each even-length closed trail gives every vertex `v` exact
degree `X.degree v / 2` in each colour. -/
theorem exists_balanced_two_edge_col {X : SimpleGraph W} [DecidableRel X.Adj]
    (heven : ∀ v : W, Even (X.degree v)) (hcomp : EveryComponentEvenEdges X) :
    ∃ col : X.edgeSet → Fin 2, ∀ (v : W) (c : Fin 2),
      (Finset.univ.filter (fun e : X.edgeSet => v ∈ e.1 ∧ col e = c)).card = X.degree v / 2 := by
  classical
  obtain ⟨Ts, hcl, hvdisj, hcov, hedisj⟩ := exists_euler_partition heven
  -- Every `C ∈ Ts` equals the edge set of its connected component, hence has even length
  have hC_even : ∀ C ∈ Ts, Even C.length := by
    intro C hC
    have hCcl := hcl C hC
    have hpos := hCcl.2.1
    let u₀ : W := (C[0]'hpos).1
    have hu₀ : u₀ ∈ trailVerts C :=
      Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨C[0]'hpos, List.getElem_mem hpos, rfl⟩))
    have hcomp_eq : trailEdges C = X.edgeFinset.filter (fun e => ∃ v ∈ e, X.Reachable u₀ v) := by
      ext e
      simp only [Finset.mem_filter]
      constructor
      · intro heC
        refine ⟨trailEdges_subset_edgeFinset hCcl.1 heC, ?_⟩
        obtain ⟨p, hp, rfl⟩ := mem_trailEdges_iff.mp heC
        have hp1 : p.1 ∈ trailVerts C :=
          Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
        exact ⟨p.1, by simp, mem_trailVerts_reachable hCcl hu₀ hp1⟩
      · rintro ⟨heX, v, hve, hreach⟩
        -- Show every vertex reachable from `u₀` lies in `trailVerts C`
        have hstep_stay : ∀ a b : W, a ∈ trailVerts C → X.Adj a b → b ∈ trailVerts C := by
          intro a b ha hab
          obtain ⟨C', hC', heC'⟩ := (hcov s(a, b)).mp (SimpleGraph.mem_edgeFinset.mpr hab)
          obtain ⟨p, hp, hpeq⟩ := mem_trailEdges_iff.mp heC'
          have hpin : a ∈ trailVerts C' ∧ b ∈ trailVerts C' := by
            rw [Sym2.eq_iff] at hpeq
            rcases hpeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, h1⟩)),
                Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, h2⟩))⟩
            · exact ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, h2⟩)),
                Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, h1⟩))⟩
          have hCC' : C' = C := by
            by_contra hne
            have hd : Disjoint (trailVerts C) (trailVerts C') := by
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC'
              have hij : i ≠ j := fun h => hne (by subst h; rfl)
              rcases lt_or_gt_of_ne hij with hlt | hgt
              · exact (List.pairwise_iff_getElem.mp hvdisj) i j hi hj hlt
              · exact ((List.pairwise_iff_getElem.mp hvdisj) j i hj hi hgt).symm
            exact Finset.disjoint_left.mp hd ha hpin.1
          exact hCC' ▸ hpin.2
        have hstay_walk : ∀ {a b : W}, X.Walk a b → a ∈ trailVerts C → b ∈ trailVerts C := by
          intro a b w
          induction w with
          | nil => exact id
          | @cons a b c hab _ ih => intro ha; exact ih (hstep_stay a b ha hab)
        have hvC : v ∈ trailVerts C := by
          obtain ⟨w⟩ := hreach
          exact hstay_walk w hu₀
        obtain ⟨C', hC', heC'⟩ := (hcov e).mp heX
        obtain ⟨p, hp, hpeq⟩ := mem_trailEdges_iff.mp heC'
        have hvC' : v ∈ trailVerts C' := by
          rw [← hpeq, Sym2.mem_iff] at hve
          rcases hve with rfl | rfl
          · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
        have hCC' : C' = C := by
          by_contra hne
          have hd : Disjoint (trailVerts C) (trailVerts C') := by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC'
            have hij : i ≠ j := fun h => hne (by subst h; rfl)
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · exact (List.pairwise_iff_getElem.mp hvdisj) i j hi hj hlt
            · exact ((List.pairwise_iff_getElem.mp hvdisj) j i hj hi hgt).symm
          exact Finset.disjoint_left.mp hd hvC hvC'
        exact hCC' ▸ heC'
    rw [← card_trailEdges hCcl.1, hcomp_eq]
    exact hcomp u₀
  -- Define `col` by assigning to each edge `e` the parity of its index in its unique circuit `C ∈ Ts`
  have hex_idx : ∀ e : X.edgeSet, ∃ (C : List (W × W)), C ∈ Ts ∧
      ∃ i : Fin C.length, s((C[i.1]'i.2).1, (C[i.1]'i.2).2) = e.1 := fun e => by
    obtain ⟨C, hC, heC⟩ := (hcov e.1).mp (SimpleGraph.mem_edgeFinset.mpr e.2)
    obtain ⟨p, hp, hpe⟩ := mem_trailEdges_iff.mp heC
    obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp
    exact ⟨C, hC, ⟨i, hi⟩, by rw [hpi]; exact hpe⟩
  let col : X.edgeSet → Fin 2 := fun e =>
    let C := (hex_idx e).choose
    let i := (hex_idx e).choose_spec.2.choose
    ⟨i.1 % 2, Nat.mod_lt _ (by norm_num)⟩
  -- For any `C ∈ Ts` and `i : Fin C.length`, `col` at edge `C[i]` is `⟨i.1 % 2, _⟩`
  have hcol_at : ∀ (C : List (W × W)) (hC : C ∈ Ts) (i : Fin C.length) (e : X.edgeSet),
      s((C[i.1]'i.2).1, (C[i.1]'i.2).2) = e.1 → col e = ⟨i.1 % 2, Nat.mod_lt _ (by norm_num)⟩ := by
    intro C hC i e he
    have huniq_idx : ∀ (C' : List (W × W)) (hC' : C' ∈ Ts) (j : Fin C'.length),
        s((C'[j.1]'j.2).1, (C'[j.1]'j.2).2) = e.1 → j.1 = i.1 := by
      intro C' hC' j hj
      have hCC' : C' = C := by
        by_contra hne
        have hd : Disjoint (trailEdges C) (trailEdges C') := by
          obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hC
          obtain ⟨b, hb, hCb⟩ := List.getElem_of_mem hC'
          have hab : a ≠ b := fun h => hne (hCb.symm.trans (by subst h; rfl))
          rw [← hCb]
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact (List.pairwise_iff_getElem.mp hedisj) a b ha hb hlt
          · exact ((List.pairwise_iff_getElem.mp hedisj) b a hb ha hgt).symm
        exact Finset.disjoint_left.mp hd
          (mem_trailEdges_iff.mpr ⟨_, List.getElem_mem i.2, he⟩)
          (mem_trailEdges_iff.mpr ⟨_, List.getElem_mem j.2, hj⟩)
      subst hCC'
      have hnodup : (C'.map fun p => s(p.1, p.2)).Nodup := (hcl C' hC').1.2.1
      have hget_eq : (C'.map fun p => s(p.1, p.2))[j.1]'(by rw [List.length_map]; exact j.2) =
          (C'.map fun p => s(p.1, p.2))[i.1]'(by rw [List.length_map]; exact i.2) := by
        simp only [List.getElem_map]
        exact hj.trans he.symm
      exact (List.Nodup.getElem_inj_iff hnodup).mp hget_eq
    have hji := huniq_idx (hex_idx e).choose (hex_idx e).choose_spec.1
      (hex_idx e).choose_spec.2.choose (hex_idx e).choose_spec.2.choose_spec
    dsimp only [col]
    simp [hji]
  refine ⟨col, fun v c => ?_⟩
  by_cases hv_ex : ∃ C ∈ Ts, v ∈ trailVerts C
  · obtain ⟨C, hC, hvC⟩ := hv_ex
    have hCcl := hcl C hC
    have hCev := hC_even C hC
    have hpos := hCcl.2.1
    -- Every edge of `X` incident to `v` lies in `trailEdges C`!
    have hv_in_C : ∀ e : X.edgeSet, v ∈ e.1 → e.1 ∈ trailEdges C := by
      intro e hve
      obtain ⟨C', hC', heC'⟩ := (hcov e.1).mp (SimpleGraph.mem_edgeFinset.mpr e.2)
      obtain ⟨p, hp, hpe⟩ := mem_trailEdges_iff.mp heC'
      have hvC' : v ∈ trailVerts C' := by
        rw [← hpe, Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
      have hCC' : C' = C := by
        by_contra hne
        have hd : Disjoint (trailVerts C) (trailVerts C') := by
          obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hC
          obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hC'
          have hab : a ≠ b := fun h => hne (by subst h; rfl)
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact (List.pairwise_iff_getElem.mp hvdisj) a b ha hb hlt
          · exact ((List.pairwise_iff_getElem.mp hvdisj) b a hb ha hgt).symm
        exact Finset.disjoint_left.mp hd hvC hvC'
      exact hCC' ▸ heC'
    -- Biject `{e : X.edgeSet | v ∈ e ∧ col e = c}` with `{i : Fin C.length | v ∈ s(C[i].1, C[i].2) ∧ i % 2 = c}`
    have hbij_c : ∀ c' : Fin 2,
        (Finset.univ.filter (fun e : X.edgeSet => v ∈ e.1 ∧ col e = c')).card =
        (Finset.univ.filter (fun i : Fin C.length =>
          ((C[i.1]'i.2).1 = v ∨ (C[i.1]'i.2).2 = v) ∧ i.1 % 2 = c'.1)).card := by
      intro c'
      symm
      refine Finset.card_bij
        (fun i _ => (⟨s((C[i.1]'i.2).1, (C[i.1]'i.2).2), hCcl.1.1 _ (List.getElem_mem i.2)⟩ : X.edgeSet))
        (fun i hi => by
          obtain ⟨_, hv_or, hmod⟩ := Finset.mem_filter.mp hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · simp only [Sym2.mem_iff]; exact hv_or.imp Eq.symm Eq.symm
          · rw [hcol_at C hC i _ rfl]; exact Fin.ext hmod)
        (fun i₁ _ i₂ _ heq => by
          have h1 : (C.map fun p => s(p.1, p.2))[i₁.1]'(by rw [List.length_map]; exact i₁.2) =
              (C.map fun p => s(p.1, p.2))[i₂.1]'(by rw [List.length_map]; exact i₂.2) := by
            simpa only [List.getElem_map] using congrArg Subtype.val heq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hCcl.1.2.1).mp h1))
        (fun e he => by
          obtain ⟨_, hve, hcol_e⟩ := Finset.mem_filter.mp he
          obtain ⟨p, hp, hpe⟩ := mem_trailEdges_iff.mp (hv_in_C e hve)
          obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp
          have he_eq : s((C[i]'hi).1, (C[i]'hi).2) = e.1 := by rw [hpi]; exact hpe
          refine ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Subtype.ext he_eq⟩
          · rw [hpi]; rw [← hpe, Sym2.mem_iff] at hve; exact hve.imp Eq.symm Eq.symm
          · have hc_eq := hcol_at C hC ⟨i, hi⟩ e he_eq
            rw [hcol_e] at hc_eq
            exact (congrArg Fin.val hc_eq).symm)
    have hshift : ∀ a : ℕ, a < 2 →
        (Finset.univ.filter (fun i : Fin C.length => (C[i.1]'i.2).2 = v ∧ i.1 % 2 = a)).card =
        (Finset.univ.filter (fun j : Fin C.length => (C[j.1]'j.2).1 = v ∧ j.1 % 2 = 1 - a)).card := by
      intro a ha
      obtain ⟨m, hm⟩ := hCev
      have hchain : ∀ i : Fin C.length,
          (C[i.1]'i.2).2 = (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hpos)).1 := fun i => by
        by_cases hlt : i.1 + 1 < C.length
        · simp only [Nat.mod_eq_of_lt hlt]; exact hCcl.1.2.2 i.1 hlt
        · have hi : i.1 = C.length - 1 := by omega
          have h1 : (C[i.1]'i.2).2 = (C[C.length - 1]'(by omega)).2 :=
            congrArg Prod.snd (by congr 1)
          have h2 : (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hpos)).1 = (C[0]'hpos).1 :=
            congrArg Prod.fst (by congr 1; rw [show i.1 + 1 = C.length by omega, Nat.mod_self])
          rw [h1, h2]; exact hCcl.2.2
      have hpar : ∀ i : Fin C.length, ((i.1 + 1) % C.length) % 2 = 1 - i.1 % 2 := fun i => by
        by_cases hlt : i.1 + 1 < C.length
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have hm0 : (i.1 + 1) % C.length = 0 := by rw [show i.1 + 1 = C.length by omega, Nat.mod_self]
          rw [hm0]; omega
      refine Finset.card_bij
        (fun i _ => (⟨(i.1 + 1) % C.length, Nat.mod_lt _ hpos⟩ : Fin C.length))
        (fun i hi => by
          obtain ⟨_, h2, hmod⟩ := Finset.mem_filter.mp hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [← hchain i]; exact h2
          · rw [hpar i, hmod])
        (fun i₁ _ i₂ _ heq => by
          have hv_eq := congrArg Fin.val heq
          dsimp only at hv_eq
          by_cases h1 : i₁.1 + 1 < C.length <;> by_cases h2 : i₂.1 + 1 < C.length
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv_eq; exact Fin.ext (by omega)
          · rw [Nat.mod_eq_of_lt h1, show i₂.1 + 1 = C.length by omega, Nat.mod_self] at hv_eq; omega
          · rw [Nat.mod_eq_of_lt h2, show i₁.1 + 1 = C.length by omega, Nat.mod_self] at hv_eq; omega
          · exact Fin.ext (by omega))
        (fun j hj => by
          obtain ⟨_, h1, hmod⟩ := Finset.mem_filter.mp hj
          let prev : Fin C.length := if h0 : j.1 = 0 then ⟨C.length - 1, by omega⟩ else ⟨j.1 - 1, by omega⟩
          have hprev_next : (prev.1 + 1) % C.length = j.1 := by
            dsimp only [prev]
            by_cases h0 : j.1 = 0
            · rw [dite_eq_left h0, show C.length - 1 + 1 = C.length by omega, Nat.mod_self, h0]
            · rw [dite_eq_right h0, show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.2]
          refine ⟨prev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Fin.ext hprev_next⟩
          · have hc := hchain prev
            have hget : (C[(prev.1 + 1) % C.length]'(Nat.mod_lt _ hpos)).1 = (C[j.1]'j.2).1 := by
              congr 2
            rw [hc, hget]; exact h1
          · have hp := hpar prev; rw [hprev_next] at hp; omega)
    have hsplit_c : ∀ c' : Fin 2,
        (Finset.univ.filter (fun i : Fin C.length =>
          ((C[i.1]'i.2).1 = v ∨ (C[i.1]'i.2).2 = v) ∧ i.1 % 2 = c'.1)).card =
        (Finset.univ.filter (fun i : Fin C.length => (C[i.1]'i.2).1 = v ∧ i.1 % 2 = c'.1)).card +
        (Finset.univ.filter (fun i : Fin C.length => (C[i.1]'i.2).2 = v ∧ i.1 % 2 = c'.1)).card := by
      intro c'
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; tauto
      · rw [Finset.disjoint_left]
        intro i h1 h2
        have hp1 := (Finset.mem_filter.mp h1).2.1
        have hp2 := (Finset.mem_filter.mp h2).2.1
        have hadj := hCcl.1.1 _ (List.getElem_mem i.2)
        rw [hp1, hp2] at hadj; exact X.loopless.irrefl v hadj
    have heq01 : (Finset.univ.filter (fun e : X.edgeSet => v ∈ e.1 ∧ col e = 0)).card =
        (Finset.univ.filter (fun e : X.edgeSet => v ∈ e.1 ∧ col e = 1)).card := by
      rw [hbij_c 0, hbij_c 1, hsplit_c 0, hsplit_c 1]
      have s0 := hshift 0 (by norm_num)
      have s1 := hshift 1 (by norm_num)
      simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self] at s0 s1 ⊢
      omega
    have htot : (Finset.univ.filter (fun e : X.edgeSet => v ∈ e.1 ∧ col e = 0)).card +
        (Finset.univ.filter (fun e : X.edgeSet => v ∈ e.1 ∧ col e = 1)).card = X.degree v := by
      rw [← Finset.card_union_of_disjoint]
      · have hun : (Finset.univ.filter (fun e : X.edgeSet => v ∈ e.1 ∧ col e = 0)) ∪
            (Finset.univ.filter (fun e : X.edgeSet => v ∈ e.1 ∧ col e = 1)) =
            Finset.univ.filter (fun e : X.edgeSet => v ∈ e.1) := by
          ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.elim And.left And.left, fun h => by
            have hc2 : col e = 0 ∨ col e = 1 := by omega
            exact hc2.imp (fun h0 => ⟨h, h0⟩) (fun h1 => ⟨h, h1⟩)⟩
        rw [hun, ← SimpleGraph.card_incidenceFinset_eq_degree]
        refine Finset.card_bij (fun e _ => e.1)
          (fun e he => SimpleGraph.mem_incidenceFinset.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
          (fun a _ b _ h => Subtype.ext h)
          (fun s hs => by
            obtain ⟨hsE, hvs⟩ := SimpleGraph.mem_incidenceFinset.mp hs
            exact ⟨⟨s, hsE⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvs⟩, rfl⟩)
      · rw [Finset.disjoint_left]
        intro e h0 h1
        have := (Finset.mem_filter.mp h0).2.2.symm.trans (Finset.mem_filter.mp h1).2.2
        exact absurd this (by decide)
    have hc2 : c = 0 ∨ c = 1 := by omega
    rcases hc2 with rfl | rfl <;> omega
  · -- `v` is isolated (`X.degree v = 0`)
    have hdeg0 : X.degree v = 0 := by
      rw [← SimpleGraph.card_incidenceFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨heX, hve⟩ := SimpleGraph.mem_incidenceFinset.mp he
      obtain ⟨C, hC, heC⟩ := (hcov e).mp (SimpleGraph.mem_edgeFinset.mpr heX)
      obtain ⟨p, hp, hpe⟩ := mem_trailEdges_iff.mp heC
      apply hv_ex; refine ⟨C, hC, ?_⟩
      rw [← hpe, Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
    have hemp : Finset.univ.filter (fun e : X.edgeSet => v ∈ e.1 ∧ col e = c) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have hve := (Finset.mem_filter.mp he).2.1
      have hmem : e.1 ∈ X.incidenceFinset v := SimpleGraph.mem_incidenceFinset.mpr ⟨e.2, hve⟩
      have hpos : 0 < X.degree v := by
        rw [← SimpleGraph.card_incidenceFinset_eq_degree]; exact Finset.card_pos.mpr ⟨e.1, hmem⟩
      omega
    rw [hemp, Finset.card_empty, hdeg0]

/-! ## Corollary B: Petersen's 2-factor theorem via Eulerian orientation + Hall's theorem -/

/-- **Petersen's 2-factor theorem** (single 2-factor extraction): every finite `2 d`-regular graph
(`d ≥ 1`) contains a spanning `2`-regular subgraph `F ≤ X`. -/
theorem exists_two_factor {X : SimpleGraph W} [DecidableRel X.Adj] {d : ℕ}
    (hd : 1 ≤ d) (hreg : X.IsRegularOfDegree (2 * d)) :
    ∃ (F : SimpleGraph W) (_ : DecidableRel F.Adj), IsDFactor X F 2 := by
  classical
  have hev : ∀ v : W, Even (X.degree v) := fun v => ⟨d, by rw [hreg.degree_eq]; omega⟩
  obtain ⟨Ts, hcl, hvdisj, hcov, hedisj⟩ := exists_euler_partition hev
  let dir : W → W → Prop := fun u v => ∃ C ∈ Ts, (u, v) ∈ C
  have hdir_adj : ∀ u v, dir u v → X.Adj u v := fun u v ⟨C, hC, huv⟩ => (hcl C hC).1.1 (u, v) huv
  have hdir_asym : ∀ u v, dir u v → ¬ dir v u := by
    rintro u v ⟨C₁, hC₁, h1⟩ ⟨C₂, hC₂, h2⟩
    have hCC : C₁ = C₂ := by
      by_contra hne
      have hd' : Disjoint (trailEdges C₁) (trailEdges C₂) := by
        obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hC₁
        obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hC₂
        have hab : a ≠ b := fun h => hne (by subst h; rfl)
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact (List.pairwise_iff_getElem.mp hedisj) a b ha hb hlt
        · exact ((List.pairwise_iff_getElem.mp hedisj) b a hb ha hgt).symm
      exact Finset.disjoint_left.mp hd'
        (mem_trailEdges_iff.mpr ⟨(u, v), h1, rfl⟩)
        (mem_trailEdges_iff.mpr ⟨(v, u), h2, Sym2.eq_swap⟩)
    subst hCC
    -- Inside a single trail `C₁`, `(u, v)` and `(v, u)` cannot both occur because `C₁.map s(·, ·)` is `Nodup`!
    obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem h1
    obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem h2
    have hmap_eq : (C₁.map fun p => s(p.1, p.2))[i]'(by rw [List.length_map]; exact hi) =
        (C₁.map fun p => s(p.1, p.2))[j]'(by rw [List.length_map]; exact hj) := by
      simp only [List.getElem_map, hpi, hpj, Sym2.eq_swap]
    have hij : i = j := (List.Nodup.getElem_inj_iff (hcl C₁ hC₁).1.2.1).mp hmap_eq
    subst hij
    have hvu : u = v := congrArg Prod.fst (hpi.symm.trans hpj)
    exact X.loopless.irrefl u (hvu ▸ hdir_adj u v ⟨C₁, hC₁, h1⟩)
  -- For every vertex `v`, `outdeg(v) = indeg(v) = d`!
  have hout_in : ∀ v : W,
      (Finset.univ.filter (fun w : W => dir v w)).card = d ∧
      (Finset.univ.filter (fun w : W => dir w v)).card = d := by
    intro v
    have hpos_deg : 0 < (X.incidenceFinset v).card := by
      rw [SimpleGraph.card_incidenceFinset_eq_degree, hreg.degree_eq]; omega
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hpos_deg
    obtain ⟨he₀X, hv₀⟩ := SimpleGraph.mem_incidenceFinset.mp he₀
    obtain ⟨C, hC, he₀C⟩ := (hcov e₀).mp (SimpleGraph.mem_edgeFinset.mpr he₀X)
    have hCcl := hcl C hC
    obtain ⟨p₀, hp₀, hp₀e⟩ := mem_trailEdges_iff.mp he₀C
    have hvC : v ∈ trailVerts C := by
      rw [← hp₀e, Sym2.mem_iff] at hv₀
      rcases hv₀ with rfl | rfl
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p₀, hp₀, rfl⟩))
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p₀, hp₀, rfl⟩))
    have huniqC : ∀ C' ∈ Ts, v ∈ trailVerts C' → C' = C := by
      intro C' hC' hvC'
      by_contra hne
      have hd' : Disjoint (trailVerts C) (trailVerts C') := by
        obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hC
        obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hC'
        have hab : a ≠ b := fun h => hne (by subst h; rfl)
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact (List.pairwise_iff_getElem.mp hvdisj) a b ha hb hlt
        · exact ((List.pairwise_iff_getElem.mp hvdisj) b a hb ha hgt).symm
      exact Finset.disjoint_left.mp hd' hvC hvC'
    have hC_nodup : C.Nodup := List.Nodup.of_map _ hCcl.1.2.1
    have hout_eq : (Finset.univ.filter (fun w : W => dir v w)).card =
        (C.filter (fun p => decide (p.1 = v))).length := by
      rw [← List.toFinset_card_of_nodup (hC_nodup.filter _)]
      refine Finset.card_bij (fun w _ => (v, w))
        (fun w hw => by
          obtain ⟨C', hC', hvw⟩ := (Finset.mem_filter.mp hw).2
          have hCC' := huniqC C' hC' (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v, w), hvw, rfl⟩)))
          subst hCC'; exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hvw, by simp⟩))
        (fun _ _ _ _ h => congrArg Prod.snd h)
        (fun p hp => by
          obtain ⟨hpC, hp1⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
          simp only [decide_eq_true_eq] at hp1
          refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C, hC, hp1 ▸ hpC⟩, by cases p; simp_all⟩)
    have hin_eq : (Finset.univ.filter (fun w : W => dir w v)).card =
        (C.filter (fun p => decide (p.2 = v))).length := by
      rw [← List.toFinset_card_of_nodup (hC_nodup.filter _)]
      refine Finset.card_bij (fun w _ => (w, v))
        (fun w hw => by
          obtain ⟨C', hC', hwv⟩ := (Finset.mem_filter.mp hw).2
          have hCC' := huniqC C' hC' (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(w, v), hwv, rfl⟩)))
          subst hCC'; exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hwv, by simp⟩))
        (fun _ _ _ _ h => congrArg Prod.fst h)
        (fun p hp => by
          obtain ⟨hpC, hp2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
          simp only [decide_eq_true_eq] at hp2
          refine ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C, hC, hp2 ▸ hpC⟩, by cases p; simp_all⟩)
    have hio := trail_in_out_count hCcl.1 hCcl.2.1 v
    rw [hCcl.2.2] at hio
    have hsum_deg : ((trailEdges C).filter (fun e => v ∈ e)).card = 2 * d := by
      have hdeg := hreg.degree_eq v
      rw [← hdeg, ← SimpleGraph.card_incidenceFinset_eq_degree]
      congr 1; ext e
      simp only [Finset.mem_filter, SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨heC, hve⟩; exact ⟨SimpleGraph.mem_edgeFinset.mp (trailEdges_subset_edgeFinset hCcl.1 heC), hve⟩
      · rintro ⟨heX, hve⟩
        obtain ⟨C', hC', heC'⟩ := (hcov e).mp (SimpleGraph.mem_edgeFinset.mpr heX)
        obtain ⟨p, hp, hpe⟩ := mem_trailEdges_iff.mp heC'
        have hvC' : v ∈ trailVerts C' := by
          rw [← hpe, Sym2.mem_iff] at hve
          rcases hve with rfl | rfl
          · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
        exact ⟨huniqC C' hC' hvC' ▸ heC', hve⟩
    have hinc := card_trailEdges_inc hCcl.1 v
    rw [hsum_deg] at hinc
    rw [hout_eq, hin_eq]; omega
  -- Apply Hall's marriage theorem to the `d`-regular bipartite out-neighbourhood `t u = {w | dir u w}`
  let t : W → Finset W := fun u => Finset.univ.filter (fun w => dir u w)
  have hhall : ∀ A : Finset W, A.card ≤ (A.biUnion t).card := by
    intro A
    have h1 : d * A.card = ∑ u ∈ A, (t u).card := by
      trans ∑ _u ∈ A, d
      · rw [Finset.sum_const, smul_eq_mul, mul_comm]
      · exact Finset.sum_congr rfl fun u _ => (hout_in u).1.symm
    have h2 : ∑ u ∈ A, (t u).card ≤ d * (A.biUnion t).card := by
      have hswap : ∑ u ∈ A, (t u).card =
          ∑ w ∈ A.biUnion t, (A.filter (fun u => w ∈ t u)).card := by
        have hL : ∀ u ∈ A, (t u).card = ∑ w ∈ A.biUnion t, if w ∈ t u then 1 else 0 := fun u hu => by
          rw [← Finset.card_filter]
          congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun hw => ⟨⟨u, hu, hw⟩, hw⟩, fun ⟨_, hw⟩ => hw⟩
        rw [Finset.sum_congr rfl hL, Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => (Finset.card_filter _ _).symm
      rw [hswap]
      calc ∑ w ∈ A.biUnion t, (A.filter (fun u => w ∈ t u)).card
          ≤ ∑ _w ∈ A.biUnion t, d := by
            refine Finset.sum_le_sum fun w _ => ?_
            calc (A.filter (fun u => w ∈ t u)).card
                ≤ (Finset.univ.filter (fun u : W => dir u w)).card :=
                  Finset.card_le_card fun u hu => by
                    have := (Finset.mem_filter.mp hu).2
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp this).2⟩
              _ = d := (hout_in w).2
        _ = d * (A.biUnion t).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h3 : d * A.card ≤ d * (A.biUnion t).card := h1.trans_le h2
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  let e : W ≃ W := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have he_dir : ∀ u : W, dir u (e u) := fun u => (Finset.mem_filter.mp (hfmem u)).2
  let F : SimpleGraph W :=
    { Adj := fun u v => e u = v ∨ e v = u
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => by
        have hu : e u = u := h.elim id id
        have hadj := hdir_adj u (e u) (he_dir u)
        rw [hu] at hadj
        exact X.loopless.irrefl u hadj⟩ }
  refine ⟨F, inferInstance, ⟨fun u v h => ?_, fun u => ?_⟩⟩
  · rcases h with rfl | rfl
    · exact hdir_adj u (e u) (he_dir u)
    · exact (hdir_adj v (e v) (he_dir v)).symm
  · have hN : F.neighborFinset u = {e u, e.symm u} := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, F, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.imp Eq.symm (fun h' => e.eq_symm_apply.mpr h'),
             fun h => h.imp Eq.symm (fun h' => by rw [h', Equiv.apply_symm_apply])⟩
    have hne : e u ≠ e.symm u := by
      intro h
      have h1 : dir u (e u) := he_dir u
      have h2 : dir (e u) u := by
        have := he_dir (e.symm u)
        rw [Equiv.apply_symm_apply, ← h] at this; exact this
      exact hdir_asym u (e u) h1 h2
    change (F.neighborFinset u).card = 2
    rw [hN, Finset.card_pair hne]

/-! ## Helper: applying `Corollary_8_21` to the star partition of an `r`-regular graph -/

theorem lineGraph_star_partition {W : Type} [Fintype W] [DecidableEq W]
    (X : SimpleGraph W) [DecidableRel X.Adj] [DecidableRel X.lineGraph.Adj] {r : ℕ}
    (hr : 2 ≤ r) (hreg : X.IsRegularOfDegree r) :
    let stars : Finset (Finset X.edgeSet) :=
      Finset.univ.image (fun v : W => (X.incidenceFinset v).subtype (· ∈ X.edgeSet))
    IsCliquePartition X.lineGraph stars r ∧ stars.card = Fintype.card W := by
  let st : W → Finset X.edgeSet := fun v => (X.incidenceFinset v).subtype (· ∈ X.edgeSet)
  have hmem_st : ∀ (v : W) (e : X.edgeSet), e ∈ st v ↔ v ∈ (e : Sym2 W) := fun v e => by
    simp [st, SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, e.2]
  have hcard_st : ∀ v : W, (st v).card = r := fun v => by
    change ((X.incidenceFinset v).subtype (· ∈ X.edgeSet)).card = r
    rw [Finset.card_subtype, Finset.filter_true_of_mem
      (fun e he => X.incidenceSet_subset v (SimpleGraph.mem_incidenceFinset.mp he)),
      SimpleGraph.card_incidenceFinset_eq_degree, hreg.degree_eq]
  have hst_inj : Function.Injective st := by
    intro u v h
    by_contra huv
    have h1 : (st u).card ≤ 1 := Finset.card_le_one.mpr fun e he f hf => Subtype.ext <|
      Sym2.eq_of_ne_mem huv ((hmem_st u e).mp he) ((hmem_st v e).mp (h ▸ he))
        ((hmem_st u f).mp hf) ((hmem_st v f).mp (h ▸ hf))
    rw [hcard_st u] at h1; omega
  refine ⟨⟨fun Q hQ => by obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hQ; exact hcard_st v,
    fun Q hQ => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hQ
      intro e he f hf hef
      rw [SimpleGraph.lineGraph_adj_iff_exists]
      exact ⟨hef, v, (hmem_st v e).mp he, (hmem_st v f).mp hf⟩,
    fun e f hef => by
      rw [SimpleGraph.lineGraph_adj_iff_exists] at hef
      obtain ⟨hne, v, hve, hvf⟩ := hef
      refine ⟨st v, ⟨Finset.mem_image_of_mem st (Finset.mem_univ v), (hmem_st v e).mpr hve,
        (hmem_st v f).mpr hvf⟩, ?_⟩
      rintro Q ⟨hQ, heQ, hfQ⟩
      obtain ⟨v', -, rfl⟩ := Finset.mem_image.mp hQ
      by_contra hvv
      have hvv' : v ≠ v' := fun h => hvv (by rw [h])
      exact hne (Subtype.ext (Sym2.eq_of_ne_mem hvv' hve ((hmem_st v' e).mp heQ)
        hvf ((hmem_st v' f).mp hfQ)))⟩,
    (Finset.card_image_of_injective Finset.univ hst_inj).trans Finset.card_univ⟩

end Trails

end CapsetPaper.PartII.LineHard

namespace CapsetPaper.PartII

open Finset LineHard Clique

universe u

theorem exists_balanced_line_evenEuler {W : Type} [Fintype W] [DecidableEq W]
    (X : SimpleGraph W) [DecidableRel X.Adj] [DecidableRel X.lineGraph.Adj] {r : ℕ}
    (hr : 2 ≤ r) (heven : Even r) (hreg : X.IsRegularOfDegree r)
    (hcomp : 4 ∣ r ∨ EveryComponentEvenEdges X) :
    let stars : Finset (Finset X.edgeSet) :=
      Finset.univ.image (fun v : W => (X.incidenceFinset v).subtype (· ∈ X.edgeSet))
    ∃ (π : X.edgeSet → Fin 3) (k : Fin 3 → ℕ),
      IsBalancedProfile r k ∧ ∀ Q ∈ stars, profileOf π Q = k := by
  have hcomp' : EveryComponentEvenEdges X :=
    hcomp.elim (fun h4 => everyComponentEvenEdges_of_four_dvd h4 hreg) id
  have hdeg_ev : ∀ v : W, Even (X.degree v) := fun v => by rw [hreg.degree_eq]; exact heven
  obtain ⟨col, hcol⟩ := exists_balanced_two_edge_col hdeg_ev hcomp'
  let π : X.edgeSet → Fin 3 := fun e => if col e = 0 then 0 else 1
  let k : Fin 3 → ℕ := ![r / 2, r / 2, 0]
  refine ⟨π, k, ?_, fun Q hQ => ?_⟩
  · refine ⟨by simp [k]; obtain ⟨m, rfl⟩ := heven; omega, ?_⟩
    rw [ite_eq_right (Nat.not_odd_iff_even.mpr heven)]
    refine ⟨2, rfl, fun j hj => ?_⟩
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl <;> simp [k] <;> obtain ⟨m, rfl⟩ := heven <;> omega
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hQ
    funext i
    have hmem : ∀ e : X.edgeSet, e ∈ (X.incidenceFinset v).subtype (· ∈ X.edgeSet) ↔ v ∈ e.1 := fun e => by
      simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, e.2]
    have h0 : profileOf π ((X.incidenceFinset v).subtype (· ∈ X.edgeSet)) 0 = r / 2 := by
      unfold profileOf
      have hf : ((X.incidenceFinset v).subtype (· ∈ X.edgeSet)).filter (fun e => π e = 0) =
          Finset.univ.filter (fun e : X.edgeSet => v ∈ e.1 ∧ col e = 0) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, π]
        constructor
        · rintro ⟨hv, hπ⟩; refine ⟨hv, ?_⟩; by_contra h; simp [h] at hπ
        · rintro ⟨hv, h0⟩; simp [hv, h0]
      rw [hf, hcol v 0, hreg.degree_eq]
    have h1 : profileOf π ((X.incidenceFinset v).subtype (· ∈ X.edgeSet)) 1 = r / 2 := by
      unfold profileOf
      have hf : ((X.incidenceFinset v).subtype (· ∈ X.edgeSet)).filter (fun e => π e = 1) =
          Finset.univ.filter (fun e : X.edgeSet => v ∈ e.1 ∧ col e = 1) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, π]
        constructor
        · rintro ⟨hv, hπ⟩; refine ⟨hv, ?_⟩
          have hc2 : col e = 0 ∨ col e = 1 := by omega
          rcases hc2 with h | h
          · simp [h] at hπ
          · exact h
        · rintro ⟨hv, h1⟩; simp [hv, h1]
      rw [hf, hcol v 1, hreg.degree_eq]
    have h2 : profileOf π ((X.incidenceFinset v).subtype (· ∈ X.edgeSet)) 2 = 0 := by
      unfold profileOf
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _; simp only [π]; split_ifs <;> decide
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2

/-- **Corollary 8.21(c) (even-degree Eulerian case)**. -/
theorem example_line_evenEuler : Example_Line_EvenEuler := by
  intro W _ _ X _ _ r hr hev hreg hcomp
  obtain ⟨hP, hcard⟩ := lineGraph_star_partition X hr hreg
  obtain ⟨π, k, hbal, hprof⟩ := exists_balanced_line_evenEuler X hr hev hreg hcomp
  have hC := corollary_8_21.2 X.edgeSet X.lineGraph _ r hr hP π k hbal (fun Q hQ i => congrFun (hprof Q hQ) i)
  rw [hcard] at hC
  exact hC

/-- **Corollary 8.21(c) (even-degree Eulerian case, `τ`)** from `Proposition_8_2` and `Proposition_8_4`. -/
theorem example_line_evenEuler_tau_of (h82 : Proposition_8_2.{u}) (h84 : Proposition_8_4.{u}) :
    Example_Line_EvenEuler_tau.{u} := by
  intro K _ hZ W _ _ X _ _ r hr hev hreg hcomp
  obtain ⟨hP, hcard⟩ := lineGraph_star_partition X hr hreg
  obtain ⟨π, k, hbal, hprof⟩ := exists_balanced_line_evenEuler X hr hev hreg hcomp
  have hC := corollary_8_21_tau_of h82 h84 K hZ X.edgeSet X.lineGraph _ r hr hP π k hbal
    (fun Q hQ i => congrFun (hprof Q hQ) i) (fun hodd => absurd hodd (Nat.not_odd_iff_even.mpr hev))
  rw [hcard] at hC
  exact hC

/-- Shared helper for odd `r` with a `d`-factor (`1 ≤ d`, `4 ∣ (r - d)`, `2 * d < r`). -/
theorem exists_balanced_of_dfactor {W : Type} [Fintype W] [DecidableEq W]
    (X : SimpleGraph W) [DecidableRel X.Adj] [DecidableRel X.lineGraph.Adj] {r d : ℕ}
    (hd : 1 ≤ d) (_hr : 2 ≤ r) (hodd : Odd r) (h2d : 2 * d < r) (h4 : 4 ∣ (r - d))
    (hreg : X.IsRegularOfDegree r) {F : SimpleGraph W} [DecidableRel F.Adj] (hF : IsDFactor X F d) :
    let stars : Finset (Finset X.edgeSet) :=
      Finset.univ.image (fun v : W => (X.incidenceFinset v).subtype (· ∈ X.edgeSet))
    ∃ (π : X.edgeSet → Fin 3) (k : Fin 3 → ℕ),
      IsBalancedProfile r k ∧ ∀ Q ∈ stars, profileOf π Q = k := by
  classical
  let Y : SimpleGraph W :=
    { Adj := fun u v => X.Adj u v ∧ ¬ F.Adj u v
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 h.symm⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ => X.loopless.irrefl u h⟩ }
  have hY_reg : Y.IsRegularOfDegree (r - d) := fun v => by
    have hsub : F.neighborFinset v ⊆ X.neighborFinset v := fun w hw =>
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (hF.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp hw))
    have hY_N : Y.neighborFinset v = X.neighborFinset v \ F.neighborFinset v := by
      ext w; simp [Y, SimpleGraph.mem_neighborFinset]
    change (Y.neighborFinset v).card = r - d
    rw [hY_N, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      hreg.degree_eq, hF.2.degree_eq]
  have hY_ev : ∀ v : W, Even (Y.degree v) := fun v => by
    rw [hY_reg.degree_eq]; obtain ⟨q, hq⟩ := h4; exact ⟨2 * q, by omega⟩
  have hY_comp : EveryComponentEvenEdges Y := everyComponentEvenEdges_of_four_dvd h4 hY_reg
  obtain ⟨colY, hcolY⟩ := exists_balanced_two_edge_col hY_ev hY_comp
  let π : X.edgeSet → Fin 3 := fun e =>
    if h : e.1 ∈ Y.edgeSet then (if colY ⟨e.1, h⟩ = 0 then 0 else 1) else 2
  let k : Fin 3 → ℕ := ![(r - d) / 2, (r - d) / 2, d]
  refine ⟨π, k, ?_, fun Q hQ => ?_⟩
  · refine ⟨by simp [k]; obtain ⟨q, hq⟩ := h4; omega, ?_⟩
    rw [ite_eq_left hodd]
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> simp [k] <;> omega
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hQ
    funext i
    have hmem : ∀ e : X.edgeSet, e ∈ (X.incidenceFinset v).subtype (· ∈ X.edgeSet) ↔ v ∈ e.1 := fun e => by
      simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, e.2]
    have hY_le : Y ≤ X := fun _ _ h => h.1
    have h01 : ∀ c : Fin 2,
        profileOf π ((X.incidenceFinset v).subtype (· ∈ X.edgeSet)) (if c = 0 then 0 else 1) = (r - d) / 2 := by
      intro c
      unfold profileOf
      have hbij : (((X.incidenceFinset v).subtype (· ∈ X.edgeSet)).filter
            (fun e => π e = if c = 0 then 0 else 1)).card =
          (Finset.univ.filter (fun e : Y.edgeSet => v ∈ e.1 ∧ colY e = c)).card := by
        symm
        refine Finset.card_bij
          (fun e _ => (⟨e.1, SimpleGraph.edgeSet_mono hY_le e.2⟩ : X.edgeSet))
          (fun e he => by
            obtain ⟨_, hve, hce⟩ := Finset.mem_filter.mp he
            refine Finset.mem_filter.mpr ⟨(hmem _).mpr hve, ?_⟩
            dsimp only [π]; rw [dite_eq_left e.2, hce])
          (fun a _ b _ h => Subtype.ext (congrArg (Subtype.val : X.edgeSet → Sym2 W) h))
          (fun e he => by
            obtain ⟨hve, hπ⟩ := Finset.mem_filter.mp he
            have heY : e.1 ∈ Y.edgeSet := by
              by_contra hn; dsimp only [π] at hπ; rw [dite_eq_right hn] at hπ
              split_ifs at hπ <;> exact absurd hπ (by decide)
            refine ⟨⟨e.1, heY⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem e).mp hve, ?_⟩, rfl⟩
            dsimp only [π] at hπ; rw [dite_eq_left heY] at hπ
            have hc1 : colY ⟨e.1, heY⟩ = 0 ∨ colY ⟨e.1, heY⟩ = 1 := by omega
            have hc2 : c = 0 ∨ c = 1 := by omega
            rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;> simp [h1, h2] at hπ ⊢)
      rw [hbij, hcolY v c, hY_reg.degree_eq]
    have h2 : profileOf π ((X.incidenceFinset v).subtype (· ∈ X.edgeSet)) 2 = d := by
      unfold profileOf
      rw [← hF.2.degree_eq v, ← SimpleGraph.card_incidenceFinset_eq_degree]
      refine Finset.card_bij (fun e _ => e.1)
        (fun e he => by
          obtain ⟨hve, hπ⟩ := Finset.mem_filter.mp he
          have hnotY : e.1 ∉ Y.edgeSet := by
            intro hY; dsimp only [π] at hπ; rw [dite_eq_left hY] at hπ
            split_ifs at hπ <;> exact absurd hπ (by decide)
          have heF : e.1 ∈ F.edgeSet := by
            obtain ⟨s, hs⟩ := e
            induction s using Sym2.ind with
            | h a b =>
              by_contra hnotF; exact hnotY ⟨hs, hnotF⟩
          exact SimpleGraph.mem_incidenceFinset.mpr ⟨heF, (hmem e).mp hve⟩)
        (fun a _ b _ h => Subtype.ext h)
        (fun s hs => by
          obtain ⟨hsF, hvs⟩ := SimpleGraph.mem_incidenceFinset.mp hs
          have hsX : s ∈ X.edgeSet := SimpleGraph.edgeSet_mono hF.1 hsF
          have hnotY : s ∉ Y.edgeSet := by
            induction s using Sym2.ind with | h a b => exact fun h => h.2 hsF
          refine ⟨⟨s, hsX⟩, Finset.mem_filter.mpr ⟨(hmem _).mpr hvs, ?_⟩, rfl⟩
          dsimp only [π]; rw [dite_eq_right hnotY])
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · simpa [k] using h01 0
    · simpa [k] using h01 1
    · exact h2

/-- **Corollary 8.21(c) (`r ≡ 1 mod 4` with a perfect matching)**. -/
theorem example_line_mod4_1 : Example_Line_Mod4_1 := by
  intro W _ _ X _ _ r hr5 hmod hreg ⟨M, _, hM⟩
  obtain ⟨hP, hcard⟩ := lineGraph_star_partition X (by omega) hreg
  obtain ⟨π, k, hbal, hprof⟩ :=
    exists_balanced_of_dfactor X (by omega) (by omega) ⟨r / 2, by omega⟩ (by omega) ⟨(r - 1) / 4, by omega⟩ hreg hM
  have hC := corollary_8_21.2 X.edgeSet X.lineGraph _ r (by omega) hP π k hbal
    (fun Q hQ i => congrFun (hprof Q hQ) i)
  rw [hcard] at hC
  exact hC

/-- **Corollary 8.21(c) (`r ≡ 1 mod 4` with a perfect matching, `τ`)**. -/
theorem example_line_mod4_1_tau_of (h82 : Proposition_8_2.{u}) (h84 : Proposition_8_4.{u}) :
    Example_Line_Mod4_1_tau.{u} := by
  intro K _ hZ h13 W _ _ X _ _ r hr5 hmod hreg ⟨M, _, hM⟩
  obtain ⟨hP, hcard⟩ := lineGraph_star_partition X (by omega) hreg
  obtain ⟨π, k, hbal, hprof⟩ :=
    exists_balanced_of_dfactor X (by omega) (by omega) ⟨r / 2, by omega⟩ (by omega) ⟨(r - 1) / 4, by omega⟩ hreg hM
  have hC := corollary_8_21_tau_of h82 h84 K hZ X.edgeSet X.lineGraph _ r (by omega) hP π k hbal
    (fun Q hQ i => congrFun (hprof Q hQ) i) (fun _ => h13)
  rw [hcard] at hC
  exact hC

/-- **Corollary 8.21(c) (`r ≡ 3 mod 4` with a `3`-factor)**. -/
theorem example_line_mod4_3 : Example_Line_Mod4_3 := by
  intro W _ _ X _ _ r hr7 hmod hreg ⟨F, _, hF⟩
  obtain ⟨hP, hcard⟩ := lineGraph_star_partition X (by omega) hreg
  obtain ⟨π, k, hbal, hprof⟩ :=
    exists_balanced_of_dfactor X (by omega) (by omega) ⟨r / 2, by omega⟩ (by omega) ⟨(r - 3) / 4, by omega⟩ hreg hF
  have hC := corollary_8_21.2 X.edgeSet X.lineGraph _ r (by omega) hP π k hbal
    (fun Q hQ i => congrFun (hprof Q hQ) i)
  rw [hcard] at hC
  exact hC

/-- **Corollary 8.21(c) (`r ≡ 3 mod 4` with a `3`-factor, `τ`)**. -/
theorem example_line_mod4_3_tau_of (h82 : Proposition_8_2.{u}) (h84 : Proposition_8_4.{u}) :
    Example_Line_Mod4_3_tau.{u} := by
  intro K _ hZ h13 W _ _ X _ _ r hr7 hmod hreg ⟨F, _, hF⟩
  obtain ⟨hP, hcard⟩ := lineGraph_star_partition X (by omega) hreg
  obtain ⟨π, k, hbal, hprof⟩ :=
    exists_balanced_of_dfactor X (by omega) (by omega) ⟨r / 2, by omega⟩ (by omega) ⟨(r - 3) / 4, by omega⟩ hreg hF
  have hC := corollary_8_21_tau_of h82 h84 K hZ X.edgeSet X.lineGraph _ r (by omega) hP π k hbal
    (fun Q hQ i => congrFun (hprof Q hQ) i) (fun _ => h13)
  rw [hcard] at hC
  exact hC

end CapsetPaper.PartII
