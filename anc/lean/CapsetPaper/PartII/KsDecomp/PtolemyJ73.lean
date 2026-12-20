module

public import CapsetPaper.PartII.KsDecomp.PtolemyJ73Defs
public import CapsetPaper.PartII.KsDecomp.PtolemySixPt

/-!
# Proposition 8.47 and Theorem 8.48: `Λ(K₆)` Ptolemaic rigidity and unconditional `J(7, 3)` separation

Proves:
* `CapsetPaper.PartII.proposition_ks_LK6Rigidity : Proposition_Ks_LK6Rigidity` (Proposition 8.47)
* `CapsetPaper.PartII.theorem_ks_J73Full : Theorem_Ks_J73Full` (Theorem 8.48(i) + `648 / 5 ≤ L(J(7, 3))`)
* `CapsetPaper.PartII.theorem_ks_J73Full_tau_of` (Theorem 8.48(ii) from `Proposition_8_4.{u}`)
-/

@[expose] public section

namespace CapsetPaper.PartII.KsDecomp

open Finset BigOperators Set Filter Topology CapsetPaper CapsetPaper.PartII
open CapsetPaper.PartII.Colour CapsetPaper.PartII.Clique CapsetPaper.PartII.LineHard

/-! ## Combinatorial double-counting on `K₆` (`Fin 6`) -/

abbrev K6 : SimpleGraph (Fin 6) := ⊤

abbrev K6E := K6.edgeSet

/-- The vertex star of `v : Fin 6` inside `K6E` (`5` edges incident to `v`). -/
def k6Star (v : Fin 6) : Finset K6E :=
  (K6.incidenceFinset v).subtype (· ∈ K6.edgeSet)

/-- The triangle of `3` edges of `K₆` supported inside a subset `A ⊆ Fin 6`. -/
def k6TriE (A : Finset (Fin 6)) : Finset K6E :=
  Finset.univ.filter fun e => ∀ w ∈ e.1, w ∈ A

/-- Helper: endpoints of an edge `e : K6E` form a `2`-element finset `edgeVerts e`. -/
def k6EdgeVerts (e : K6E) : Finset (Fin 6) :=
  Finset.univ.filter fun w => w ∈ e.1

theorem k6EdgeVerts_card (e : K6E) : (k6EdgeVerts e).card = 2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h a b =>
    have hne : a ≠ b := K6.ne_of_adj he
    have heq : k6EdgeVerts ⟨s(a, b), he⟩ = {a, b} := by
      ext w; simp [k6EdgeVerts, Sym2.mem_iff]
    rw [heq, Finset.card_pair hne]

theorem mem_k6TriE_iff (A : Finset (Fin 6)) (e : K6E) :
    e ∈ k6TriE A ↔ k6EdgeVerts e ⊆ A := by
  simp only [k6TriE, k6EdgeVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_iff]

theorem mem_k6Star_iff (v : Fin 6) (e : K6E) : e ∈ k6Star v ↔ v ∈ e.1 := by
  simp only [k6Star, Finset.mem_subtype, SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet,
    Set.mem_ofPred_eq, e.2, true_and]

theorem k6TriE_card {A : Finset (Fin 6)} (hA : A.card = 3) : (k6TriE A).card = 3 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hA
  let e1 : K6E := ⟨s(a, b), hab⟩
  let e2 : K6E := ⟨s(a, c), hac⟩
  let e3 : K6E := ⟨s(b, c), hbc⟩
  have h12 : e1 ≠ e2 := fun h => hbc (by
    have := congrArg Subtype.val h; rw [Sym2.eq_iff] at this
    rcases this with ⟨_, h'⟩ | ⟨h', _⟩; exact h'; exact absurd h' hac)
  have h13 : e1 ≠ e3 := fun h => hac (by
    have := congrArg Subtype.val h; rw [Sym2.eq_iff] at this
    rcases this with ⟨h', _⟩ | ⟨h', _⟩; exact absurd h' hab; exact h')
  have h23 : e2 ≠ e3 := fun h => hab (by
    have := congrArg Subtype.val h; rw [Sym2.eq_iff] at this
    rcases this with ⟨h', _⟩ | ⟨h', _⟩; exact h'; exact absurd h' hac)
  have heq : k6TriE {a, b, c} = {e1, e2, e3} := by
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | h u v =>
      simp only [k6TriE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff, e1, e2, e3, Sym2.eq_iff]
      have huv : u ≠ v := K6.ne_of_adj he
      constructor
      · intro h
        have hu : u = a ∨ u = b ∨ u = c := by simpa using h u (Sym2.mem_mk_left u v)
        have hv : v = a ∨ v = b ∨ v = c := by simpa using h v (Sym2.mem_mk_right u v)
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first | exact absurd rfl huv | tauto
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;>
          intro w hw <;> rw [Sym2.mem_iff] at hw <;> rcases hw with rfl | rfl <;> simp
  rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h23]
  · simp [h12, h13]

theorem k6_isRegular : K6.IsRegularOfDegree 5 := fun w => by
  have : K6.neighborFinset w = Finset.univ.erase w := by
    ext u; simp [ne_comm]
  change (K6.neighborFinset w).card = 5
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]

section
open Classical

theorem k6Star_card (v : Fin 6) : (k6Star v).card = 5 := by
  have ⟨hpart, _⟩ := lineGraph_star_partition K6 (by omega : 2 ≤ 5) k6_isRegular
  exact hpart.card_eq (k6Star v) (Finset.mem_image_of_mem _ (Finset.mem_univ v))

/-- Every pair `(e, f)` of distinct edges of `K₆` satisfies:
1. the number of `3`-subsets `A ⊆ Fin 6` with `e, f ∈ k6TriE A` is `1` if `K6.lineGraph.Adj e f` else `0`;
2. the number of `3`-subsets `A ⊆ Fin 6` with `e ∈ k6TriE A` and `f ∈ k6TriE (univ \ A)` is
   `0` if `K6.lineGraph.Adj e f` else `2`. -/
theorem k6_count_triE_same {e f : K6E} (hef : e ≠ f) :
    (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter fun A => e ∈ k6TriE A ∧ f ∈ k6TriE A).card =
    if K6.lineGraph.Adj e f then 1 else 0 := by
  let U := k6EdgeVerts e ∪ k6EdgeVerts f
  have hmem_iff : ∀ A : Finset (Fin 6), (e ∈ k6TriE A ∧ f ∈ k6TriE A) ↔ U ⊆ A := fun A => by
    rw [mem_k6TriE_iff, mem_k6TriE_iff, Finset.union_subset_iff]
  by_cases hadj : K6.lineGraph.Adj e f
  · rw [ite_eq_left hadj]
    -- `e` and `f` share exactly 1 vertex, so `U.card = 3` and `A = U` is the unique 3-set containing `U`!
    obtain ⟨_, v0, hv0e, hv0f⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
    have hinter : k6EdgeVerts e ∩ k6EdgeVerts f = {v0} := by
      ext w; simp only [k6EdgeVerts, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      refine ⟨fun ⟨hwe, hwf⟩ => ?_, fun h => h ▸ ⟨hv0e, hv0f⟩⟩
      by_contra hne
      apply hef; apply Subtype.ext
      exact (sym2_eq_of_mem_ne hne hwe hv0e).trans (sym2_eq_of_mem_ne hne hwf hv0f).symm
    have hUcard : U.card = 3 := by
      have := Finset.card_union_add_card_inter (k6EdgeVerts e) (k6EdgeVerts f)
      rw [k6EdgeVerts_card e, k6EdgeVerts_card f, hinter, Finset.card_singleton] at this
      dsimp [U]; omega
    have hfilt : (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter fun A => e ∈ k6TriE A ∧ f ∈ k6TriE A) = {U} := by
      ext A; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        hmem_iff, Finset.mem_singleton]
      exact ⟨fun ⟨hA3, hUA⟩ => (Finset.eq_of_subset_of_card_le hUA (by rw [hA3, hUcard])).symm,
             fun h => by subst h; exact ⟨hUcard, Finset.Subset.refl U⟩⟩
    rw [hfilt, Finset.card_singleton]
  · rw [ite_eq_right hadj]
    -- `e` and `f` are disjoint, so `U.card = 4`, impossible for `U ⊆ A` with `A.card = 3`!
    have hdisj : Disjoint (k6EdgeVerts e) (k6EdgeVerts f) := by
      rw [Finset.disjoint_left]; intro w hwe hwf
      exact hadj (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hef, w,
        (Finset.mem_filter.mp hwe).2, (Finset.mem_filter.mp hwf).2⟩)
    have hUcard : U.card = 4 := by
      dsimp [U]; rw [Finset.card_union_of_disjoint hdisj, k6EdgeVerts_card e, k6EdgeVerts_card f]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro A hA hEF
    have hA3 : A.card = 3 := (Finset.mem_powersetCard.mp hA).2
    have hle := Finset.card_le_card ((hmem_iff A).mp hEF)
    omega

theorem k6_count_triE_opp {e f : K6E} (hef : e ≠ f) :
    (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter fun A =>
      e ∈ k6TriE A ∧ f ∈ k6TriE (Finset.univ \ A)).card =
    if K6.lineGraph.Adj e f then 0 else 2 := by
  let E1 := k6EdgeVerts e
  let E2 := k6EdgeVerts f
  have hmem_iff : ∀ A : Finset (Fin 6),
      (e ∈ k6TriE A ∧ f ∈ k6TriE (Finset.univ \ A)) ↔ E1 ⊆ A ∧ Disjoint E2 A := fun A => by
    rw [mem_k6TriE_iff, mem_k6TriE_iff, Finset.subset_sdiff]
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, Finset.subset_univ _, h2⟩⟩
  by_cases hadj : K6.lineGraph.Adj e f
  · rw [ite_eq_left hadj]
    obtain ⟨_, v0, hv0e, hv0f⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro A _ hEF
    obtain ⟨h1, h2⟩ := (hmem_iff A).mp hEF
    exact Finset.disjoint_left.mp h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0f⟩)
      (h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0e⟩))
  · rw [ite_eq_right hadj]
    have hdisj : Disjoint E1 E2 := by
      rw [Finset.disjoint_left]; intro w hwe hwf
      exact hadj (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hef, w,
        (Finset.mem_filter.mp hwe).2, (Finset.mem_filter.mp hwf).2⟩)
    let R := (Finset.univ : Finset (Fin 6)) \ (E1 ∪ E2)
    have hRcard : R.card = 2 := by
      dsimp [R]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_union_of_disjoint hdisj, k6EdgeVerts_card e, k6EdgeVerts_card f,
        Finset.card_univ, Fintype.card_fin]
    -- Bijection `R ≃ filter (...)` via `w ↦ insert w E1`!
    have hbij : (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter fun A =>
        e ∈ k6TriE A ∧ f ∈ k6TriE (Finset.univ \ A)).card = R.card := by
      refine (Finset.card_bij (fun w _ => insert w E1) ?_ ?_ ?_).symm
      · intro w hw
        have hwnot : w ∉ E1 ∪ E2 := (Finset.mem_sdiff.mp hw).2
        have hwn1 : w ∉ E1 := fun h => hwnot (Finset.mem_union_left _ h)
        have hwn2 : w ∉ E2 := fun h => hwnot (Finset.mem_union_right _ h)
        rw [Finset.mem_filter, Finset.mem_powersetCard, hmem_iff]
        refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hwn1, k6EdgeVerts_card e]⟩,
          Finset.subset_insert w E1, ?_⟩
        rw [Finset.disjoint_right]
        intro x hx hx2
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact hwn2 hx2
        · exact Finset.disjoint_left.mp hdisj hx1 hx2
      · intro w₁ hw₁ w₂ hw₂ heq
        have hwn1 : w₁ ∉ E1 := fun h => (Finset.mem_sdiff.mp hw₁).2 (Finset.mem_union_left _ h)
        have hmem : w₁ ∈ insert w₂ E1 := heq ▸ Finset.mem_insert_self w₁ E1
        rcases Finset.mem_insert.mp hmem with rfl | h1
        · rfl
        · exact absurd h1 hwn1
      · intro A hA
        rw [Finset.mem_filter, Finset.mem_powersetCard, hmem_iff] at hA
        obtain ⟨⟨_, hA3⟩, hE1A, hdj2⟩ := hA
        have hrem_card : (A \ E1).card = 1 := by
          rw [Finset.card_sdiff_of_subset hE1A, hA3, k6EdgeVerts_card e]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrem_card
        have hw_in : w ∈ A \ E1 := hw ▸ Finset.mem_singleton_self w
        have hwA : w ∈ A := (Finset.mem_sdiff.mp hw_in).1
        have hwE1 : w ∉ E1 := (Finset.mem_sdiff.mp hw_in).2
        have hwE2 : w ∉ E2 := Finset.disjoint_right.mp hdj2 hwA
        refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
          rcases Finset.mem_union.mp h with h1 | h2; exact hwE1 h1; exact hwE2 h2⟩, ?_⟩
        ext x; simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hx1); exact hwA; exact hE1A hx1
        · intro hxA
          by_cases hx1 : x ∈ E1
          · exact Or.inr hx1
          · left; have : x ∈ A \ E1 := Finset.mem_sdiff.mpr ⟨hxA, hx1⟩
            rw [hw, Finset.mem_singleton] at this; exact this
    rw [hbij, hRcard]

/-- Helper: double-count `∑_{v : Fin 6} ∑_{g ∈ k6Star v} d f g` over all `(v, f)` = `4 * ∑_{e < f} d e f`! -/
theorem k6_sum_star_rows (d : K6E → K6E → ℝ) :
    ∑ v : Fin 6, ∑ f : K6E, ∑ g ∈ k6Star v, d f g = 2 * ∑ f : K6E, ∑ g : K6E, d f g := by
  have h1 : ∀ f g : K6E, (Finset.univ.filter fun v : Fin 6 => g ∈ k6Star v).card = 2 := fun _ g => by
    have heq : (Finset.univ.filter fun v : Fin 6 => g ∈ k6Star v) = k6EdgeVerts g := by
      ext v; simp [mem_k6Star_iff, k6EdgeVerts]
    rw [heq, k6EdgeVerts_card g]
  calc ∑ v : Fin 6, ∑ f : K6E, ∑ g ∈ k6Star v, d f g
      = ∑ v : Fin 6, ∑ f : K6E, ∑ g : K6E, if g ∈ k6Star v then d f g else 0 := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun f _ => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ f : K6E, ∑ g : K6E, ∑ v : Fin 6, if g ∈ k6Star v then d f g else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => Finset.sum_comm
    _ = ∑ f : K6E, ∑ g : K6E, (2 : ℝ) * d f g := by
        refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h1 f g]; norm_num
    _ = 2 * ∑ f : K6E, ∑ g : K6E, d f g := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => (Finset.mul_sum _ _ _).symm

/-- First half of Proposition 8.47: star row-sum saturation `∑_{g ∈ k6Star v} d f g = 5 / 2`
and complementary-triangle multiset equality for every `3`-subset `A ⊆ Fin 6`. -/
theorem lk6_row_and_triE_eq {d : K6E → K6E → ℝ} (hd : IsPseudometric d) (hpt : IsPtolemaic d)
    (hCq : Cq d = 1) (hES : edgeSum K6.lineGraph d = 75 / 2) :
    let q : K6E → Quotient (pseudoEquiv d hd) := Quotient.mk (pseudoEquiv d hd)
    (∀ v : Fin 6, ∀ f : K6E, ∑ g ∈ k6Star v, d f g = 5 / 2) ∧
    (∀ A ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3, ∀ x : Quotient (pseudoEquiv d hd),
      ((k6TriE A).filter (fun e => q e = x)).card =
      ((k6TriE (Finset.univ \ A)).filter (fun e => q e = x)).card) := by
  classical
  intro q
  obtain ⟨hT, _⟩ := lineGraph_star_partition K6 (by omega : 2 ≤ 5) k6_isRegular
  have hstar_inj : Function.Injective k6Star := by
    intro u v huv
    by_contra hne
    have hex : ((Finset.univ : Finset (Fin 6)) \ {u, v}).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hne,
        Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨w, hw⟩ := hex
    have hwn : w ≠ u ∧ w ≠ v := by
      have := (Finset.mem_sdiff.mp hw).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this
    let e : K6E := ⟨s(u, w), hwn.1.symm⟩
    have heu : e ∈ k6Star u := (mem_k6Star_iff u e).mpr (Sym2.mem_mk_left u w)
    have hev : e ∈ k6Star v := huv ▸ heu
    have hvin : v ∈ s(u, w) := (mem_k6Star_iff v e).mp hev
    rw [Sym2.mem_iff] at hvin
    rcases hvin with h | h; exact hne h.symm; exact hwn.2 h.symm
  let μ : Fin 6 → K6E → ℝ := fun v e => if e ∈ k6Star v then 1 / 5 else 0
  have hμ_prob : ∀ v : Fin 6, μ v ∈ probVec K6E := fun v => by
    refine ⟨fun e => by dsimp [μ]; split_ifs <;> norm_num, ?_⟩
    dsimp only [μ]
    rw [← Finset.sum_subset (Finset.subset_univ (k6Star v))]
    · rw [Finset.sum_congr rfl fun e he => ite_eq_left he, Finset.sum_const, nsmul_eq_mul, k6Star_card v]; norm_num
    · intro e _ hne; exact ite_eq_right hne
  have hstar_quad : ∀ v : Fin 6,
      2 * ∑ e : K6E, ∑ f : K6E, μ v e * μ v f * d e f =
      (4 / 25) * ∑ p ∈ triEdges (k6Star v),
        Sym2.lift ⟨fun e f => (d e f + d f e) / 2, fun _ _ => by ring⟩ p := by
    intro v
    have h1 : ∑ e : K6E, ∑ f : K6E, μ v e * μ v f * d e f =
        (1 / 25) * ∑ e ∈ k6Star v, ∑ f ∈ k6Star v, d e f := by
      rw [← Finset.sum_subset (Finset.subset_univ (k6Star v))]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [← Finset.sum_subset (Finset.subset_univ (k6Star v)), Finset.mul_sum]
        · refine Finset.sum_congr rfl fun f hf => by simp only [μ, he, hf, ↓reduceIte]; ring
        · intro f _ hnf; simp [μ, hnf]
      · intro e _ hne; exact Finset.sum_eq_zero fun f _ => by simp [μ, hne]
    have h2 : ∑ e ∈ k6Star v, ∑ f ∈ k6Star v, d e f =
        2 * ∑ p ∈ triEdges (k6Star v),
          Sym2.lift ⟨fun e f => (d e f + d f e) / 2, fun _ _ => by ring⟩ p := by
      have hdiag : ∑ e ∈ k6Star v, ∑ f ∈ k6Star v, d e f =
          ∑ x ∈ ((k6Star v) ×ˢ (k6Star v)).filter (fun x => x.1 ≠ x.2), d x.1 x.2 := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
        by_cases h : e = f
        · subst h; simp [hd.self_eq_zero]
        · simp [h]
      rw [hdiag]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := ((k6Star v) ×ˢ (k6Star v)).filter (fun x => x.1 ≠ x.2))
        (t := triEdges (k6Star v)) (g := fun x : K6E × K6E => s(x.1, x.2))
        (f := fun x : K6E × K6E => d x.1 x.2) (fun x hx => by
          have ⟨hx1, hne⟩ := Finset.mem_filter.mp hx
          have ⟨h1', h2'⟩ := Finset.mem_product.mp hx1
          exact mem_triEdges.mpr ⟨h1', h2', hne⟩)
      rw [← hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      induction p using Sym2.ind with
      | h a b =>
        obtain ⟨ha, hb, hab⟩ := mem_triEdges.mp hp
        have hfiber : (((k6Star v) ×ˢ (k6Star v)).filter (fun x => x.1 ≠ x.2)).filter
            (fun x => s(x.1, x.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
          exact ⟨fun ⟨_, h⟩ => h, fun h => by
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨⟨⟨ha, hb⟩, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨⟨hb, ha⟩, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
        rw [hfiber, Finset.sum_pair (fun h => hab (Prod.mk.inj h).1), Sym2.lift_mk]; ring
    rw [h1, h2]; ring
  have hstar_le : ∀ v : Fin 6, 2 * ∑ e : K6E, ∑ f : K6E, μ v e * μ v f * d e f ≤ 1 := fun v =>
    hCq ▸ le_Cq d (hμ_prob v)
  have hstar_sum : ∑ v : Fin 6, (2 * ∑ e : K6E, ∑ f : K6E, μ v e * μ v f * d e f) = 6 := by
    rw [Finset.sum_congr rfl fun v _ => hstar_quad v, ← Finset.mul_sum]
    have hsum_eq : ∑ v : Fin 6, ∑ p ∈ triEdges (k6Star v),
        Sym2.lift ⟨fun e f => (d e f + d f e) / 2, fun _ _ => by ring⟩ p = edgeSum K6.lineGraph d := by
      unfold edgeSum; rw [sum_edgeFinset_clique hT]
      exact Finset.sum_nbij k6Star (fun v _ => Finset.mem_image_of_mem _ (Finset.mem_univ v))
        (fun u _ v _ h => hstar_inj h)
        (fun K hK => by obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hK; exact ⟨v, Finset.mem_univ v, rfl⟩)
        (fun _ _ => rfl)
    rw [hsum_eq, hES]; norm_num
  have hstar_eq1 : ∀ v : Fin 6, 2 * ∑ e : K6E, ∑ f : K6E, μ v e * μ v f * d e f = 1 := by
    intro v
    have hsum0 : ∑ w : Fin 6, (1 - 2 * ∑ e : K6E, ∑ f : K6E, μ w e * μ w f * d e f) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, hstar_sum]; norm_num
    have hle0 : 1 - 2 * ∑ e : K6E, ∑ f : K6E, μ v e * μ v f * d e f ≤ 0 :=
      hsum0 ▸ Finset.single_le_sum (fun w _ => sub_nonneg.mpr (hstar_le w)) (Finset.mem_univ v)
    linarith [hstar_le v]
  -- First-order optimality: `∀ v : Fin 6, ∀ f : K6E, ∑ g ∈ k6Star v, d f g ≤ 5 / 2`!
  have hrow_le : ∀ v : Fin 6, ∀ f : K6E, ∑ g ∈ k6Star v, d f g ≤ 5 / 2 := by
    intro v f
    let δf : K6E → ℝ := fun z => if z = f then 1 else 0
    have hδf : δf ∈ probVec K6E := ⟨fun z => by dsimp [δf]; split_ifs <;> norm_num, by simp [δf]⟩
    let B := ∑ e : K6E, ∑ g : K6E, (δf e - μ v e) * (δf g - μ v g) * d e g
    have hkey : 0 ≤ 2 * (1 - 2 * ∑ e : K6E, ∑ g : K6E, μ v e * δf g * d e g) := by
      refine nonneg_of_forall_pos_add_mul (C := 2 * |B|) (by positivity) fun ε hε0 hε1 => ?_
      let lam : K6E → ℝ := fun e => (1 - ε) * μ v e + ε * δf e
      have hlam : lam ∈ probVec K6E := by
        refine ⟨fun e => add_nonneg (mul_nonneg (by linarith) ((hμ_prob v).1 e))
          (mul_nonneg (le_of_lt hε0) (hδf.1 e)), ?_⟩
        dsimp only [lam]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (hμ_prob v).2, hδf.2]; ring
      have hle : 2 * ∑ e : K6E, ∑ g : K6E, lam e * lam g * d e g ≤ 1 := hCq ▸ le_Cq d hlam
      have hexp : 2 * ∑ e : K6E, ∑ g : K6E, lam e * lam g * d e g =
          1 + 2 * ε * (2 * ∑ e, ∑ g, μ v e * δf g * d e g - 1) + 2 * ε ^ 2 * B := by
        have h1 : ∀ e g : K6E, lam e * lam g * d e g =
            μ v e * μ v g * d e g +
            ε * (μ v e * (δf g - μ v g) * d e g) +
            ε * ((δf e - μ v e) * μ v g * d e g) +
            ε ^ 2 * ((δf e - μ v e) * (δf g - μ v g) * d e g) := fun e g => by dsimp [lam]; ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hsym : ∑ e : K6E, ∑ g : K6E, (δf e - μ v e) * μ v g * d e g =
            ∑ e : K6E, ∑ g : K6E, μ v e * (δf g - μ v g) * d e g := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun g _ => by rw [hd.symm g e]; ring
        have hsub : ∑ e : K6E, ∑ g : K6E, μ v e * (δf g - μ v g) * d e g =
            (∑ e, ∑ g, μ v e * δf g * d e g) - (∑ e, ∑ g, μ v e * μ v g * d e g) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun e _ => by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun g _ => by ring
        have hQ1 := hstar_eq1 v
        dsimp only [B]; rw [hsym, hsub]; nlinarith
      have hε_ineq : 0 ≤ ε * (2 * (1 - 2 * ∑ e, ∑ g, μ v e * δf g * d e g) + ε * (2 * |B|)) := by
        have hB_le : -|B| ≤ B := neg_abs_le B
        nlinarith [sq_nonneg ε]
      exact nonneg_of_mul_nonneg_right hε_ineq hε0
    have hval : ∑ e : K6E, ∑ g : K6E, μ v e * δf g * d e g = (1 / 5) * ∑ g ∈ k6Star v, d f g := by
      have hinner : ∀ e : K6E, ∑ g : K6E, μ v e * δf g * d e g = μ v e * d e f := fun e => by
        rw [Finset.sum_eq_single f]
        · simp [δf]
        · intro g _ hgf; simp [δf, hgf]
        · intro h; exact absurd (Finset.mem_univ f) h
      simp_rw [hinner]
      rw [← Finset.sum_subset (Finset.subset_univ (k6Star v)), Finset.mul_sum]
      · refine Finset.sum_congr rfl fun e he => by simp only [μ, he, ↓reduceIte, hd.symm e f]
      · intro e _ hne; simp [μ, hne]
    rw [hval] at hkey; linarith
  -- Split `∑_{e, f} d e f = 2 * edgeSum + 2 * nonEdgeSum`
  set edgeSum2 : ℝ := ∑ e : K6E, ∑ f : K6E, if K6.lineGraph.Adj e f then d e f else 0
  set nonEdgeSum2 : ℝ := ∑ e : K6E, ∑ f : K6E, if e ≠ f ∧ ¬ K6.lineGraph.Adj e f then d e f else 0
  have hedgeSum2_eq : edgeSum2 = 75 := by
    have h1 : edgeSum2 = 2 * edgeSum K6.lineGraph d := by
      dsimp only [edgeSum2]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ ×ˢ Finset.univ : Finset (K6E × K6E)).filter (fun x => K6.lineGraph.Adj x.1 x.2))
        (t := K6.lineGraph.edgeFinset) (g := fun x : K6E × K6E => s(x.1, x.2))
        (f := fun x : K6E × K6E => d x.1 x.2) (fun x hx => by
          exact K6.lineGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hx).2)
      have hL : ∑ e : K6E, ∑ f : K6E, (if K6.lineGraph.Adj e f then d e f else 0) =
          ∑ x ∈ (Finset.univ ×ˢ Finset.univ : Finset (K6E × K6E)).filter (fun x => K6.lineGraph.Adj x.1 x.2), d x.1 x.2 := by
        rw [Finset.sum_filter, Finset.sum_product]
      rw [hL, ← hfib]; unfold edgeSum; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      induction p using Sym2.ind with
      | h a b =>
        have hadj : K6.lineGraph.Adj a b := K6.lineGraph.mem_edgeFinset.mp hp
        have hab : a ≠ b := K6.lineGraph.ne_of_adj hadj
        have hfiber : ((Finset.univ ×ˢ Finset.univ : Finset (K6E × K6E)).filter (fun x => K6.lineGraph.Adj x.1 x.2)).filter
            (fun x => s(x.1, x.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
          exact ⟨fun ⟨_, h⟩ => h, fun h => by
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨hadj.symm, Or.inr ⟨rfl, rfl⟩⟩⟩
        rw [hfiber, Finset.sum_pair (fun h => hab (Prod.mk.inj h).1), Sym2.lift_mk]; ring
    rw [h1, hES]; norm_num
  have htot_split : ∑ e : K6E, ∑ f : K6E, d e f = edgeSum2 + nonEdgeSum2 := by
    dsimp only [edgeSum2, nonEdgeSum2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hef : e = f
    · subst hef; simp [hd.self_eq_zero]
    · by_cases ha : K6.lineGraph.Adj e f <;> simp [hef, ha]
  have hcard_K6E : Fintype.card K6E = 15 := by
    have h1 : 2 * K6.edgeFinset.card = ∑ v : Fin 6, K6.degree v := K6.sum_degrees_eq_twice_card_edges.symm
    have h2 : ∑ v : Fin 6, K6.degree v = 30 := by
      rw [Finset.sum_congr rfl fun v _ => k6_isRegular v, Finset.sum_const, smul_eq_mul,
        Finset.card_univ, Fintype.card_fin]
    have h3 : K6.edgeFinset.card = 15 := by omega
    have h4 : K6.edgeFinset.card = Fintype.card K6E := by rw [SimpleGraph.edgeFinset, Set.toFinset_card]
    omega
  -- From `∑_{v, f} (∑_{g ∈ star v} d f g) ≤ 90 * (5/2) = 225`: `2 * (edgeSum2 + nonEdgeSum2) ≤ 225`, so `2 * nonEdgeSum2 ≤ edgeSum2`!
  have hsum_rows_le : ∑ v : Fin 6, ∑ f : K6E, ∑ g ∈ k6Star v, d f g ≤ 225 := by
    calc ∑ v : Fin 6, ∑ f : K6E, ∑ g ∈ k6Star v, d f g
        ≤ ∑ _v : Fin 6, ∑ _f : K6E, (5 / 2 : ℝ) :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun f _ => hrow_le v f
      _ = 6 * (15 * (5 / 2)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, hcard_K6E]; norm_num
      _ = 225 := by norm_num
  have h2non_le : 2 * nonEdgeSum2 ≤ edgeSum2 := by
    have h1 := k6_sum_star_rows d
    linarith [htot_split, hedgeSum2_eq, hsum_rows_le]
  -- For EVERY `3`-subset `A` (`B = univ \ A`), apply `lemma_ks_sixPtPtolemy` to `(k6TriE A, k6TriE B)`!
  let P3 : Finset (Finset (Fin 6)) := (Finset.univ : Finset (Fin 6)).powersetCard 3
  let SAA : Finset (Fin 6) → ℝ := fun A => (∑ e ∈ k6TriE A, ∑ f ∈ k6TriE A, d e f) / 2
  let SAB : Finset (Fin 6) → ℝ := fun A => ∑ e ∈ k6TriE A, ∑ f ∈ k6TriE (Finset.univ \ A), d e f
  have hsix_A : ∀ A ∈ P3,
      SAA A + SAA (Finset.univ \ A) ≤ SAB A ∧
      (SAA A = SAB A / 2 → SAA (Finset.univ \ A) = SAB A / 2 →
        ∃ π : k6TriE A ≃ k6TriE (Finset.univ \ A), ∀ e : k6TriE A, d e.1 (π e).1 = 0) := by
    intro A hA
    have hA3 : A.card = 3 := (Finset.mem_powersetCard.mp hA).2
    have hB3 : (Finset.univ \ A).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hA3]
    let eA : Fin 3 ≃ k6TriE A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, k6TriE_card hA3])).symm
    let eB : Fin 3 ≃ k6TriE (Finset.univ \ A) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, k6TriE_card hB3])).symm
    let emb : Fin 3 ⊕ Fin 3 → K6E := Sum.elim (fun i => (eA i).1) (fun j => (eB j).1)
    let d6 : (Fin 3 ⊕ Fin 3) → (Fin 3 ⊕ Fin 3) → ℝ := fun x y => d (emb x) (emb y)
    have hd6 : IsPseudometric d6 :=
      ⟨fun x => hd.self_eq_zero _, fun x y => hd.symm _ _, fun x y z => hd.triangle _ _ _⟩
    have hpt6 : IsPtolemaic d6 := fun a b c e => hpt _ _ _ _
    obtain ⟨hineq, heq6⟩ := lemma_ks_sixPtPtolemy d6 hd6 hpt6
    have hSAA_eq : d6 (Sum.inl 0) (Sum.inl 1) + d6 (Sum.inl 0) (Sum.inl 2) + d6 (Sum.inl 1) (Sum.inl 2) = SAA A := by
      dsimp only [SAA]
      have h1 : ∑ e ∈ k6TriE A, ∑ f ∈ k6TriE A, d e f = ∑ i : Fin 3, ∑ j : Fin 3, d (eA i).1 (eA j).1 := by
        rw [← Finset.sum_coe_sort (k6TriE A), ← Equiv.sum_comp eA]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_coe_sort (k6TriE A), ← Equiv.sum_comp eA]
      rw [h1]; simp only [Fin.sum_univ_three, d6, emb, Sum.elim_inl, hd.self_eq_zero]
      rw [hd.symm (eA 1).1 (eA 0).1, hd.symm (eA 2).1 (eA 0).1, hd.symm (eA 2).1 (eA 1).1]; ring
    have hSBB_eq : d6 (Sum.inr 0) (Sum.inr 1) + d6 (Sum.inr 0) (Sum.inr 2) + d6 (Sum.inr 1) (Sum.inr 2) =
        SAA (Finset.univ \ A) := by
      dsimp only [SAA]
      have h1 : ∑ e ∈ k6TriE (Finset.univ \ A), ∑ f ∈ k6TriE (Finset.univ \ A), d e f =
          ∑ i : Fin 3, ∑ j : Fin 3, d (eB i).1 (eB j).1 := by
        rw [← Finset.sum_coe_sort (k6TriE (Finset.univ \ A)), ← Equiv.sum_comp eB]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_coe_sort (k6TriE (Finset.univ \ A)), ← Equiv.sum_comp eB]
      rw [h1]; simp only [Fin.sum_univ_three, d6, emb, Sum.elim_inr, hd.self_eq_zero]
      rw [hd.symm (eB 1).1 (eB 0).1, hd.symm (eB 2).1 (eB 0).1, hd.symm (eB 2).1 (eB 1).1]; ring
    have hSAB_eq : ∑ i : Fin 3, ∑ k : Fin 3, d6 (Sum.inl i) (Sum.inr k) = SAB A := by
      dsimp only [SAB]
      rw [← Finset.sum_coe_sort (k6TriE A), ← Equiv.sum_comp eA]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_coe_sort (k6TriE (Finset.univ \ A)), ← Equiv.sum_comp eB]; rfl
    rw [hSAA_eq, hSBB_eq, hSAB_eq] at hineq heq6
    refine ⟨hineq, fun h1 h2 => ?_⟩
    obtain ⟨π, hπ⟩ := heq6 h1 h2
    refine ⟨eA.symm.trans (π.trans eB), fun e => ?_⟩
    have h0 := hπ (eA.symm e)
    simpa only [d6, emb, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply, Equiv.trans_apply] using h0
  -- Sum `SAB A - SAA A - SAA (univ \ A) ≥ 0` over ALL `20` 3-subsets `A ∈ P3`!
  have hsum_SAA : ∑ A ∈ P3, SAA A = edgeSum2 / 2 := by
    have h1 : ∑ A ∈ P3, ∑ e ∈ k6TriE A, ∑ f ∈ k6TriE A, d e f = edgeSum2 := by
      have hrew : ∀ A ∈ P3, ∑ e ∈ k6TriE A, ∑ f ∈ k6TriE A, d e f =
          ∑ e : K6E, ∑ f : K6E, if e ∈ k6TriE A ∧ f ∈ k6TriE A then d e f else 0 := fun A _ => by
        rw [← Finset.sum_subset (Finset.subset_univ (k6TriE A))]
        · refine Finset.sum_congr rfl fun e he => ?_
          rw [← Finset.sum_subset (Finset.subset_univ (k6TriE A))]
          · exact Finset.sum_congr rfl fun f hf => by simp [he, hf]
          · intro f _ hnf; simp [he, hnf]
        · intro e _ hne; exact Finset.sum_eq_zero fun f _ => by simp [hne]
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      dsimp only [edgeSum2]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hef : e = f
      · subst hef; simp [hd.self_eq_zero]
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, k6_count_triE_same hef]
        split_ifs <;> simp
    dsimp only [SAA]; rw [← Finset.sum_div, h1]
  have hsum_SBB : ∑ A ∈ P3, SAA (Finset.univ \ A) = edgeSum2 / 2 := by
    have hinv : ∑ A ∈ P3, SAA (Finset.univ \ A) = ∑ A ∈ P3, SAA A := by
      refine Finset.sum_bij (fun A _ => Finset.univ \ A) ?_ ?_ ?_ ?_
      · intro A hA
        rw [Finset.mem_powersetCard] at hA ⊢
        exact ⟨Finset.subset_univ _, by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, hA.2]⟩
      · intro A₁ _ A₂ _ h
        ext x; have hx := Finset.ext_iff.mp h x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
        tauto
      · intro B hB
        refine ⟨Finset.univ \ B, ?_, by ext x; simp⟩
        rw [Finset.mem_powersetCard] at hB ⊢
        exact ⟨Finset.subset_univ _, by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, hB.2]⟩
      · intro _ _; rfl
    rw [hinv, hsum_SAA]
  have hsum_SAB : ∑ A ∈ P3, SAB A = 2 * nonEdgeSum2 := by
    have hrew : ∀ A ∈ P3, SAB A =
        ∑ e : K6E, ∑ f : K6E, if e ∈ k6TriE A ∧ f ∈ k6TriE (Finset.univ \ A) then d e f else 0 := fun A _ => by
      dsimp only [SAB]
      rw [← Finset.sum_subset (Finset.subset_univ (k6TriE A))]
      · refine Finset.sum_congr rfl fun e he => ?_
        rw [← Finset.sum_subset (Finset.subset_univ (k6TriE (Finset.univ \ A)))]
        · exact Finset.sum_congr rfl fun f hf => by simp [he, hf]
        · intro f _ hnf; simp [he, hnf]
      · intro e _ hne; exact Finset.sum_eq_zero fun f _ => by simp [hne]
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    dsimp only [nonEdgeSum2]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hef : e = f
    · subst hef; simp [hd.self_eq_zero]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, k6_count_triE_opp hef]
      by_cases ha : K6.lineGraph.Adj e f <;> simp [hef, ha]
  have hdiff_sum : ∑ A ∈ P3, (SAB A - SAA A - SAA (Finset.univ \ A)) = 2 * nonEdgeSum2 - edgeSum2 := by
    simp_rw [Finset.sum_sub_distrib]; rw [hsum_SAB, hsum_SAA, hsum_SBB]; ring
  have hdiff_nn : 0 ≤ ∑ A ∈ P3, (SAB A - SAA A - SAA (Finset.univ \ A)) :=
    Finset.sum_nonneg fun A hA => by linarith [(hsix_A A hA).1]
  have h2non_eq : 2 * nonEdgeSum2 = edgeSum2 := by linarith
  -- Hence BOTH equalities hold everywhere:
  -- (a) `∀ A ∈ P3, SAB A = SAA A + SAA (univ \ A)`
  have hSAB_eq : ∀ A ∈ P3, SAB A = SAA A + SAA (Finset.univ \ A) := by
    intro A hA
    have hsum0 : ∑ A' ∈ P3, (SAB A' - SAA A' - SAA (Finset.univ \ A')) = 0 := by linarith
    have hle0 : SAB A - SAA A - SAA (Finset.univ \ A) ≤ 0 := by
      have h := Finset.single_le_sum (f := fun A' => SAB A' - SAA A' - SAA (Finset.univ \ A')) (fun A' hA' => by linarith [(hsix_A A' hA').1]) hA; rwa [hsum0] at h
    linarith [(hsix_A A hA).1]
  -- (b) `∀ v : Fin 6, ∀ f : K6E, ∑ g ∈ k6Star v, d f g = 5 / 2`!
  have hrow_eq : ∀ v : Fin 6, ∀ f : K6E, ∑ g ∈ k6Star v, d f g = 5 / 2 := by
    intro v f
    have hsum225 : ∑ w : Fin 6, ∑ f' : K6E, ∑ g ∈ k6Star w, d f' g = 225 := by
      rw [k6_sum_star_rows d, htot_split]; linarith
    have hsum0 : ∑ w : Fin 6, ∑ f' : K6E, (5 / 2 - ∑ g ∈ k6Star w, d f' g) = 0 := by
      simp_rw [Finset.sum_sub_distrib]
      have hconst : ∑ _w : Fin 6, ∑ _f' : K6E, (5 / 2 : ℝ) = 225 := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, hcard_K6E]; norm_num
      linarith
    have hle0 : 5 / 2 - ∑ g ∈ k6Star v, d f g ≤ 0 := by
      calc _ ≤ ∑ f' : K6E, (5 / 2 - ∑ g ∈ k6Star v, d f' g) :=
            Finset.single_le_sum (fun f' _ => sub_nonneg.mpr (hrow_le v f')) (Finset.mem_univ f)
        _ ≤ ∑ w : Fin 6, ∑ f' : K6E, (5 / 2 - ∑ g ∈ k6Star w, d f' g) :=
            Finset.single_le_sum (fun w _ => Finset.sum_nonneg fun f' _ => sub_nonneg.mpr (hrow_le w f')) (Finset.mem_univ v)
        _ = 0 := hsum0
    linarith [hrow_le v f]
  refine ⟨hrow_eq, ?_⟩
  -- Now for EVERY `A ∈ P3`: `4 * SAA A + X = 45 / 2 = 2 * SAB A + X` ⇒ `SAA A = SAA (univ \ A) = SAB A / 2`!
  -- Hence `((k6TriE A).filter (q · = x)).card = ((k6TriE (univ \ A)).filter (q · = x)).card`!
  intro A hA x
  let B := Finset.univ \ A
  have hA3 : A.card = 3 := (Finset.mem_powersetCard.mp hA).2
  have hB3 : B.card = 3 := by
    dsimp [B]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hA3]
  let EAB : Finset K6E := Finset.univ.filter fun w => (∃ a ∈ A, a ∈ w.1) ∧ (∃ b ∈ B, b ∈ w.1)
  let X : ℝ := ∑ e ∈ k6TriE A, ∑ w ∈ EAB, d e w
  have hcntA : ∀ g : K6E, (A.filter fun v => g ∈ k6Star v).card =
      if g ∈ k6TriE A then 2 else if g ∈ EAB then 1 else 0 := by
    intro g
    have hsub : A.filter (fun v => g ∈ k6Star v) = A ∩ k6EdgeVerts g := by
      ext v; simp [mem_k6Star_iff, k6EdgeVerts]
    rw [hsub]
    rcases g with ⟨g, hg⟩
    induction g using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := K6.ne_of_adj hg
      have hv_eq : k6EdgeVerts ⟨s(a, b), hg⟩ = {a, b} := by ext w; simp [k6EdgeVerts, Sym2.mem_iff]
      rw [hv_eq]
      by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
      · have h1 : ⟨s(a, b), hg⟩ ∈ k6TriE A := by
          rw [mem_k6TriE_iff, hv_eq]; intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
        rw [ite_eq_left h1, show A ∩ {a, b} = {a, b} by ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩]
        exact Finset.card_pair hab
      · have h1 : ⟨s(a, b), hg⟩ ∉ k6TriE A := fun h => hb (by have := (mem_k6TriE_iff A _).mp h; rw [hv_eq] at this; exact this (by simp))
        have h2 : ⟨s(a, b), hg⟩ ∈ EAB := by
          simp only [EAB, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨a, ha, Sym2.mem_mk_left a b⟩, ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩, Sym2.mem_mk_right a b⟩⟩
        rw [ite_eq_right h1, ite_eq_left h2,
          show A ∩ {a, b} = {a} by ext w; simp; constructor; rintro ⟨hwA, rfl | rfl⟩; rfl; exact absurd hwA hb; rintro rfl; exact ⟨ha, Or.inl rfl⟩,
          Finset.card_singleton]
      · have h1 : ⟨s(a, b), hg⟩ ∉ k6TriE A := fun h => ha (by have := (mem_k6TriE_iff A _).mp h; rw [hv_eq] at this; exact this (by simp))
        have h2 : ⟨s(a, b), hg⟩ ∈ EAB := by
          simp only [EAB, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨b, hb, Sym2.mem_mk_right a b⟩, ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩, Sym2.mem_mk_left a b⟩⟩
        rw [ite_eq_right h1, ite_eq_left h2,
          show A ∩ {a, b} = {b} by ext w; simp; constructor; rintro ⟨hwA, rfl | rfl⟩; exact absurd hwA ha; rfl; rintro rfl; exact ⟨hb, Or.inr rfl⟩,
          Finset.card_singleton]
      · have h1 : ⟨s(a, b), hg⟩ ∉ k6TriE A := fun h => ha (by have := (mem_k6TriE_iff A _).mp h; rw [hv_eq] at this; exact this (by simp))
        have h2 : ⟨s(a, b), hg⟩ ∉ EAB := by
          simp only [EAB, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          intro ⟨x, hxA, hxab⟩; rw [Sym2.mem_iff] at hxab; rcases hxab with rfl | rfl; exact absurd hxA ha; exact absurd hxA hb
        rw [ite_eq_right h1, ite_eq_right h2,
          show A ∩ {a, b} = ∅ by ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]; rintro ⟨hwA, rfl | rfl⟩; exact ha hwA; exact hb hwA,
          Finset.card_empty]
  have hcntB : ∀ g : K6E, (B.filter fun v => g ∈ k6Star v).card =
      if g ∈ k6TriE B then 2 else if g ∈ EAB then 1 else 0 := by
    intro g
    have hsub : B.filter (fun v => g ∈ k6Star v) = B ∩ k6EdgeVerts g := by
      ext v; simp [mem_k6Star_iff, k6EdgeVerts]
    rw [hsub]
    rcases g with ⟨g, hg⟩
    induction g using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := K6.ne_of_adj hg
      have hv_eq : k6EdgeVerts ⟨s(a, b), hg⟩ = {a, b} := by ext w; simp [k6EdgeVerts, Sym2.mem_iff]
      rw [hv_eq]
      by_cases ha : a ∈ B <;> by_cases hb : b ∈ B
      · have h1 : ⟨s(a, b), hg⟩ ∈ k6TriE B := by
          rw [mem_k6TriE_iff, hv_eq]; intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
        rw [ite_eq_left h1, show B ∩ {a, b} = {a, b} by ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩]
        exact Finset.card_pair hab
      · have hbA : b ∈ A := by by_contra h; exact hb (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
        have h1 : ⟨s(a, b), hg⟩ ∉ k6TriE B := fun h => hb (by have := (mem_k6TriE_iff B _).mp h; rw [hv_eq] at this; exact this (by simp))
        have h2 : ⟨s(a, b), hg⟩ ∈ EAB := by
          simp only [EAB, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨b, hbA, Sym2.mem_mk_right a b⟩, ⟨a, ha, Sym2.mem_mk_left a b⟩⟩
        rw [ite_eq_right h1, ite_eq_left h2,
          show B ∩ {a, b} = {a} by ext w; simp; constructor; rintro ⟨hwB, rfl | rfl⟩; rfl; exact absurd hwB hb; rintro rfl; exact ⟨ha, Or.inl rfl⟩,
          Finset.card_singleton]
      · have haA : a ∈ A := by by_contra h; exact ha (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
        have h1 : ⟨s(a, b), hg⟩ ∉ k6TriE B := fun h => ha (by have := (mem_k6TriE_iff B _).mp h; rw [hv_eq] at this; exact this (by simp))
        have h2 : ⟨s(a, b), hg⟩ ∈ EAB := by
          simp only [EAB, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨a, haA, Sym2.mem_mk_left a b⟩, ⟨b, hb, Sym2.mem_mk_right a b⟩⟩
        rw [ite_eq_right h1, ite_eq_left h2,
          show B ∩ {a, b} = {b} by ext w; simp; constructor; rintro ⟨hwB, rfl | rfl⟩; exact absurd hwB ha; rfl; rintro rfl; exact ⟨hb, Or.inr rfl⟩,
          Finset.card_singleton]
      · have h1 : ⟨s(a, b), hg⟩ ∉ k6TriE B := fun h => ha (by have := (mem_k6TriE_iff B _).mp h; rw [hv_eq] at this; exact this (by simp))
        have h2 : ⟨s(a, b), hg⟩ ∉ EAB := by
          simp only [EAB, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          intro _ ⟨x, hxB, hxab⟩; rw [Sym2.mem_iff] at hxab; rcases hxab with rfl | rfl; exact absurd hxB ha; exact absurd hxB hb
        rw [ite_eq_right h1, ite_eq_right h2,
          show B ∩ {a, b} = ∅ by ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]; rintro ⟨hwB, rfl | rfl⟩; exact ha hwB; exact hb hwB,
          Finset.card_empty]
  have hdj_AE : Disjoint (k6TriE A) EAB := by
    rw [Finset.disjoint_left]; intro g hgA hgE
    obtain ⟨_, ⟨b, hbB, hbg⟩⟩ := (Finset.mem_filter.mp hgE).2
    exact (Finset.mem_sdiff.mp hbB).2 ((Finset.mem_filter.mp hgA).2 b hbg)
  have hdj_BE : Disjoint (k6TriE B) EAB := by
    rw [Finset.disjoint_left]; intro g hgB hgE
    obtain ⟨⟨a, haA, hag⟩, _⟩ := (Finset.mem_filter.mp hgE).2
    exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hgB).2 a hag)).2 haA
  have h4SAA : 4 * SAA A + X = 45 / 2 := by
    have hL : ∑ v ∈ A, ∑ e ∈ k6TriE A, ∑ g ∈ k6Star v, d e g = 45 / 2 := by
      rw [Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => hrow_eq v e]
      simp only [Finset.sum_const, nsmul_eq_mul, hA3, k6TriE_card hA3]; norm_num
    have hR : ∑ v ∈ A, ∑ e ∈ k6TriE A, ∑ g ∈ k6Star v, d e g = 4 * SAA A + X := by
      calc ∑ v ∈ A, ∑ e ∈ k6TriE A, ∑ g ∈ k6Star v, d e g
          = ∑ e ∈ k6TriE A, ∑ v ∈ A, ∑ g : K6E, if g ∈ k6Star v then d e g else 0 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ∑ e ∈ k6TriE A, ∑ g : K6E, ((A.filter fun v => g ∈ k6Star v).card : ℝ) * d e g := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ e ∈ k6TriE A, (2 * ∑ g ∈ k6TriE A, d e g + ∑ w ∈ EAB, d e w) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            have hterm : ∀ g : K6E, ((A.filter fun v => g ∈ k6Star v).card : ℝ) * d e g =
                (if g ∈ k6TriE A then 2 * d e g else 0) + (if g ∈ EAB then d e g else 0) := fun g => by
              rw [hcntA g]
              by_cases h1 : g ∈ k6TriE A
              · have h2 : g ∉ EAB := Finset.disjoint_left.mp hdj_AE h1
                simp [h1, h2]
              · by_cases h2 : g ∈ EAB <;> simp [h1, h2]
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.univ_inter, ← Finset.mul_sum]
        _ = 4 * SAA A + X := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [SAA, X]; ring
    linarith
  have h2SAB : 2 * SAB A + X = 45 / 2 := by
    have hL : ∑ v ∈ B, ∑ e ∈ k6TriE A, ∑ g ∈ k6Star v, d e g = 45 / 2 := by
      rw [Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => hrow_eq v e]
      simp only [Finset.sum_const, nsmul_eq_mul, hB3, k6TriE_card hA3]; norm_num
    have hR : ∑ v ∈ B, ∑ e ∈ k6TriE A, ∑ g ∈ k6Star v, d e g = 2 * SAB A + X := by
      calc ∑ v ∈ B, ∑ e ∈ k6TriE A, ∑ g ∈ k6Star v, d e g
          = ∑ e ∈ k6TriE A, ∑ v ∈ B, ∑ g : K6E, if g ∈ k6Star v then d e g else 0 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ∑ e ∈ k6TriE A, ∑ g : K6E, ((B.filter fun v => g ∈ k6Star v).card : ℝ) * d e g := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ e ∈ k6TriE A, (2 * ∑ g ∈ k6TriE B, d e g + ∑ w ∈ EAB, d e w) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            have hterm : ∀ g : K6E, ((B.filter fun v => g ∈ k6Star v).card : ℝ) * d e g =
                (if g ∈ k6TriE B then 2 * d e g else 0) + (if g ∈ EAB then d e g else 0) := fun g => by
              rw [hcntB g]
              by_cases h1 : g ∈ k6TriE B
              · have h2 : g ∉ EAB := Finset.disjoint_left.mp hdj_BE h1
                simp [h1, h2]
              · by_cases h2 : g ∈ EAB <;> simp [h1, h2]
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.univ_inter, ← Finset.mul_sum]
        _ = 2 * SAB A + X := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hSAA_half : SAA A = SAB A / 2 := by linarith
  have hSBB_half : SAA (Finset.univ \ A) = SAB A / 2 := by linarith [hSAB_eq A hA]
  obtain ⟨π, hπ⟩ := (hsix_A A hA).2 hSAA_half hSBB_half
  refine Finset.card_bij (fun e he => (π ⟨e, (Finset.mem_filter.mp he).1⟩).1) ?_ ?_ ?_
  · intro e he
    have ⟨heA, hqe⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨(π ⟨e, heA⟩).2, ?_⟩
    have hqeq : q e = q (π ⟨e, heA⟩).1 := Quotient.sound (hπ ⟨e, heA⟩)
    exact hqeq.symm.trans hqe
  · intro e₁ he₁ e₂ he₂ h
    have h1 := (Finset.mem_filter.mp he₁).1
    have h2 := (Finset.mem_filter.mp he₂).1
    exact congrArg Subtype.val (π.injective (Subtype.ext h))
  · intro f hf
    have ⟨hfB, hqf⟩ := Finset.mem_filter.mp hf
    let e0 := π.symm ⟨f, hfB⟩
    have he0q : q e0.1 = x := by
      have h1 : q e0.1 = q (π e0).1 := Quotient.sound (hπ e0)
      rw [Equiv.apply_symm_apply] at h1; exact h1.trans hqf
    refine ⟨e0.1, Finset.mem_filter.mpr ⟨e0.2, he0q⟩, ?_⟩
    exact congrArg Subtype.val (π.apply_symm_apply ⟨f, hfB⟩)

/-- Combinatorial double-count of triangles `insert u T` (`T ⊆ Fin 6 \ {u, v}`, `|T| = 2`) containing `e`. -/
theorem k6_count_P2_insert (u v : Fin 6) (huv : u ≠ v) (e : K6E) :
    let W : Finset (Fin 6) := (Finset.univ.erase u).erase v
    let P2 : Finset (Finset (Fin 6)) := W.powersetCard 2
    (P2.filter fun T => e ∈ k6TriE (insert u T)).card =
    if e ∈ k6Star u ∧ e ≠ ⟨s(u, v), huv⟩ then 3 else if e ∈ k6TriE W then 1 else 0 := by
  intro W P2
  have hWcard : W.card = 4 := by
    dsimp [W]; rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := K6.ne_of_adj he
    have hmem_T : ∀ T ∈ P2, (⟨s(a, b), he⟩ ∈ k6TriE (insert u T)) ↔ (a ∈ insert u T ∧ b ∈ insert u T) := fun T _ => by
      rw [mem_k6TriE_iff]; constructor
      · intro h; exact ⟨h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left a b⟩),
                        h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right a b⟩)⟩
      · intro ⟨ha, hb⟩ w hw; have := (Finset.mem_filter.mp hw).2; rw [Sym2.mem_iff] at this
        rcases this with rfl | rfl; exact ha; exact hb
    have hpair_bij : ∀ x : Fin 6, x ∈ W →
        (P2.filter fun T => x ∈ T).card = 3 := fun x hxW => by
      have hbij : (P2.filter fun T => x ∈ T).card = (W.erase x).card := by
        refine (Finset.card_bij (fun w _ => {x, w}) ?_ ?_ ?_).symm
        · intro w hw
          have ⟨hwx, hwW⟩ := Finset.mem_erase.mp hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨fun z hz => by simp at hz; rcases hz with rfl | rfl; exact hxW; exact hwW,
             Finset.card_pair hwx.symm⟩, by simp⟩
        · intro w₁ hw₁ w₂ hw₂ hpair
          have h1 : w₁ ≠ x := (Finset.mem_erase.mp hw₁).1
          have hmem : w₁ ∈ ({x, w₂} : Finset (Fin 6)) := hpair ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          exact hmem.resolve_left h1
        · intro T hT
          have ⟨hTP2, hxT⟩ := Finset.mem_filter.mp hT
          have ⟨hTW, hT2⟩ := Finset.mem_powersetCard.mp hTP2
          have hrem : (T.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxT, hT2]
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrem
          have hwin : w ∈ T.erase x := hw ▸ Finset.mem_singleton_self w
          have hwx : w ≠ x := (Finset.mem_erase.mp hwin).1
          have hwT : w ∈ T := Finset.mem_of_mem_erase hwin
          refine ⟨w, Finset.mem_erase.mpr ⟨hwx, hTW hwT⟩, ?_⟩
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl); exact hxT; exact hwT
          · intro hzT; by_cases hzx : z = x; exact Or.inl hzx
            right; have : z ∈ T.erase x := Finset.mem_erase.mpr ⟨hzx, hzT⟩
            rw [hw, Finset.mem_singleton] at this; exact this
      rw [hbij, Finset.card_erase_of_mem hxW, hWcard]
    by_cases ha_u : a = u
    · rcases ha_u.symm with rfl
      by_cases hb_v : b = v
      · rcases hb_v.symm with rfl
        have h1 : ¬ ((⟨s(u, v), he⟩ : K6E) ∈ k6Star u ∧ (⟨s(u, v), he⟩ : K6E) ≠ ⟨s(u, v), huv⟩) := fun h => h.2 rfl
        have h2 : (⟨s(u, v), he⟩ : K6E) ∉ k6TriE W := fun h =>
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase ((Finset.mem_filter.mp h).2 u (Sym2.mem_mk_left u v)))).1 rfl
        rw [ite_eq_right h1, ite_eq_right h2, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro T hT hmem
        have hv := ((hmem_T T hT).mp hmem).2
        rcases Finset.mem_insert.mp hv with h | hvT
        · exact huv h.symm
        · exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT).1 hvT)).1 rfl
      · have hbW : b ∈ W := Finset.mem_erase.mpr ⟨hb_v, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩⟩
        have h1 : (⟨s(u, b), he⟩ : K6E) ∈ k6Star u ∧ (⟨s(u, b), he⟩ : K6E) ≠ ⟨s(u, v), huv⟩ := by
          refine ⟨(mem_k6Star_iff u _).mpr (Sym2.mem_mk_left u b), fun h => ?_⟩
          have hp := congrArg Subtype.val h; rw [Sym2.eq_iff] at hp
          rcases hp with ⟨_, h'⟩ | ⟨h', _⟩; exact hb_v h'; exact huv h'
        rw [ite_eq_left h1]
        have hfilt : P2.filter (fun T => (⟨s(u, b), he⟩ : K6E) ∈ k6TriE (insert u T)) = P2.filter (fun T => b ∈ T) := by
          ext T; simp only [Finset.mem_filter]; refine and_congr_right fun hT => ?_
          rw [hmem_T T hT]; simp [hab.symm]
        rw [hfilt, hpair_bij b hbW]
    · by_cases hb_u : b = u
      · rcases hb_u.symm with rfl
        by_cases ha_v : a = v
        · rcases ha_v.symm with rfl
          have h1 : ¬ ((⟨s(v, u), he⟩ : K6E) ∈ k6Star u ∧ (⟨s(v, u), he⟩ : K6E) ≠ ⟨s(u, v), huv⟩) :=
            fun h => h.2 (Subtype.ext Sym2.eq_swap)
          have h2 : (⟨s(v, u), he⟩ : K6E) ∉ k6TriE W := fun h =>
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase ((Finset.mem_filter.mp h).2 u (Sym2.mem_mk_right v u)))).1 rfl
          rw [ite_eq_right h1, ite_eq_right h2, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro T hT hmem
          have hv := ((hmem_T T hT).mp hmem).1
          rcases Finset.mem_insert.mp hv with h | hvT
          · exact huv h.symm
          · exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT).1 hvT)).1 rfl
        · have haW : a ∈ W := Finset.mem_erase.mpr ⟨ha_v, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩⟩
          have h1 : (⟨s(a, u), he⟩ : K6E) ∈ k6Star u ∧ (⟨s(a, u), he⟩ : K6E) ≠ ⟨s(u, v), huv⟩ := by
            refine ⟨(mem_k6Star_iff u _).mpr (Sym2.mem_mk_right a u), fun h => ?_⟩
            have hp := congrArg Subtype.val h; rw [Sym2.eq_iff] at hp
            rcases hp with ⟨h', _⟩ | ⟨h', _⟩; exact ha_u h'; exact ha_v h'
          rw [ite_eq_left h1]
          have hfilt : P2.filter (fun T => (⟨s(a, u), he⟩ : K6E) ∈ k6TriE (insert u T)) = P2.filter (fun T => a ∈ T) := by
            ext T; simp only [Finset.mem_filter]; refine and_congr_right fun hT => ?_
            rw [hmem_T T hT]; simp [hab]
          rw [hfilt, hpair_bij a haW]
      · have hnotu : ¬ ((⟨s(a, b), he⟩ : K6E) ∈ k6Star u ∧ (⟨s(a, b), he⟩ : K6E) ≠ ⟨s(u, v), huv⟩) := by
          rintro ⟨hu', _⟩
          have hmem := (mem_k6Star_iff u _).mp hu'
          rw [Sym2.mem_iff] at hmem; rcases hmem with h | h; exact ha_u h.symm; exact hb_u h.symm
        rw [ite_eq_right hnotu]
        by_cases hW : (⟨s(a, b), he⟩ : K6E) ∈ k6TriE W
        · rw [ite_eq_left hW]
          have haW : a ∈ W := (Finset.mem_filter.mp hW).2 a (Sym2.mem_mk_left a b)
          have hbW : b ∈ W := (Finset.mem_filter.mp hW).2 b (Sym2.mem_mk_right a b)
          have hfilt : (P2.filter fun T => (⟨s(a, b), he⟩ : K6E) ∈ k6TriE (insert u T)) = {{a, b}} := by
            ext T; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hTP2, hmem⟩
              obtain ⟨ha', hb'⟩ := (hmem_T T hTP2).mp hmem
              have haT : a ∈ T := by rcases Finset.mem_insert.mp ha' with h | h; exact absurd h ha_u; exact h
              have hbT : b ∈ T := by rcases Finset.mem_insert.mp hb' with h | h; exact absurd h hb_u; exact h
              have hsub : ({a, b} : Finset (Fin 6)) ⊆ T := fun z hz => by simp at hz; rcases hz with rfl | rfl; exact haT; exact hbT
              exact (Finset.eq_of_subset_of_card_le hsub
                (by rw [Finset.card_pair hab, (Finset.mem_powersetCard.mp hTP2).2])).symm
            · rintro rfl
              have hP2 : ({a, b} : Finset (Fin 6)) ∈ P2 := Finset.mem_powersetCard.mpr
                ⟨fun z hz => by simp at hz; rcases hz with rfl | rfl; exact haW; exact hbW, Finset.card_pair hab⟩
              exact ⟨hP2, (hmem_T _ hP2).mpr ⟨Finset.mem_insert_of_mem (by simp), Finset.mem_insert_of_mem (by simp)⟩⟩
          rw [hfilt, Finset.card_singleton]
        · rw [ite_eq_right hW, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro T hT hmem
          obtain ⟨ha', hb'⟩ := (hmem_T T hT).mp hmem
          have haT : a ∈ T := by rcases Finset.mem_insert.mp ha' with h | h; exact absurd h ha_u; exact h
          have hbT : b ∈ T := by rcases Finset.mem_insert.mp hb' with h | h; exact absurd h hb_u; exact h
          apply hW; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => ?_⟩
          rw [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact (Finset.mem_powersetCard.mp hT).1 haT
          · exact (Finset.mem_powersetCard.mp hT).1 hbT

/-- Second half of Proposition 8.47: complementary-triangle multiset equality implies equal
quotient multiplicities across all `6` vertex stars of `K₆`. -/
theorem lk6_star_mult_eq {d : K6E → K6E → ℝ} (hd : IsPseudometric d)
    (htriE_mult_eq : ∀ A ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
      ∀ x : Quotient (pseudoEquiv d hd),
        ((k6TriE A).filter (fun e => Quotient.mk (pseudoEquiv d hd) e = x)).card =
        ((k6TriE (Finset.univ \ A)).filter (fun e => Quotient.mk (pseudoEquiv d hd) e = x)).card) :
    ∀ u v : Fin 6, ∀ x : Quotient (pseudoEquiv d hd),
      ((k6Star u).filter (fun e => Quotient.mk (pseudoEquiv d hd) e = x)).card =
      ((k6Star v).filter (fun e => Quotient.mk (pseudoEquiv d hd) e = x)).card := by
  let q : K6E → Quotient (pseudoEquiv d hd) := Quotient.mk (pseudoEquiv d hd)
  let P3 : Finset (Finset (Fin 6)) := (Finset.univ : Finset (Fin 6)).powersetCard 3
  intro u v x
  by_cases huv : u = v
  · subst huv; rfl
  let W : Finset (Fin 6) := (Finset.univ.erase u).erase v
  have hWcard : W.card = 4 := by
    dsimp [W]; rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  let P2 : Finset (Finset (Fin 6)) := W.powersetCard 2
  have hA_mem : ∀ T ∈ P2, insert u T ∈ P3 := fun T hT => by
    obtain ⟨hTW, hT2⟩ := Finset.mem_powersetCard.mp hT
    have huT : u ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hTW h))).1 rfl
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem huT, hT2]⟩
  have hB_eq : ∀ T ∈ P2, Finset.univ \ insert u T = insert v (W \ T) := fun T hT => by
    obtain ⟨hTW, _⟩ := Finset.mem_powersetCard.mp hT
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, W, Finset.mem_erase]
    by_cases hwu : w = u
    · rcases hwu.symm with rfl; simp [huv]
    · by_cases hwv : w = v
      · rcases hwv.symm with rfl; simp [Ne.symm huv, show v ∉ T from fun h => (Finset.mem_erase.mp (hTW h)).1 rfl]
      · simp [hwu, hwv]
  let euv : K6E := ⟨s(u, v), huv⟩
  have heuv_u : euv ∈ k6Star u := (mem_k6Star_iff u euv).mpr (Sym2.mem_mk_left u v)
  have heuv_v : euv ∈ k6Star v := (mem_k6Star_iff v euv).mpr (Sym2.mem_mk_right u v)
  have hdj_uW : Disjoint ((k6Star u).erase euv) (k6TriE W) := by
    rw [Finset.disjoint_left]; intro e he1 he2
    have huin : u ∈ e.1 := (mem_k6Star_iff u e).mp (Finset.mem_of_mem_erase he1)
    exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase ((Finset.mem_filter.mp he2).2 u huin))).1 rfl
  have hdj_vW : Disjoint ((k6Star v).erase euv) (k6TriE W) := by
    rw [Finset.disjoint_left]; intro e he1 he2
    have hvin : v ∈ e.1 := (mem_k6Star_iff v e).mp (Finset.mem_of_mem_erase he1)
    exact (Finset.mem_erase.mp ((Finset.mem_filter.mp he2).2 v hvin)).1 rfl
  have hcount_v : ∀ e : K6E,
      (P2.filter fun T => e ∈ k6TriE (insert v (W \ T))).card =
      if e ∈ k6Star v ∧ e ≠ euv then 3 else if e ∈ k6TriE W then 1 else 0 := fun e => by
    have hre : (P2.filter fun T => e ∈ k6TriE (insert v (W \ T))).card =
        (P2.filter fun T => e ∈ k6TriE (insert v T)).card := by
      refine Finset.card_bij (fun T _ => W \ T) ?_ ?_ ?_
      · intro T hT
        have ⟨hTP2, hmem⟩ := Finset.mem_filter.mp hT
        have ⟨hTW, hT2⟩ := Finset.mem_powersetCard.mp hTP2
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hTW, hWcard, hT2]⟩, hmem⟩
      · intro T₁ hT₁ T₂ hT₂ h
        have h1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₁).1).1
        have h2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₂).1).1
        ext z; by_cases hzW : z ∈ W
        · have hz := Finset.ext_iff.mp h z; simp only [Finset.mem_sdiff, hzW, true_and] at hz; tauto
        · exact ⟨fun h' => absurd (h1 h') hzW, fun h' => absurd (h2 h') hzW⟩
      · intro T hT
        have ⟨hTP2, hmem⟩ := Finset.mem_filter.mp hT
        have ⟨hTW, hT2⟩ := Finset.mem_powersetCard.mp hTP2
        have hinv : W \ (W \ T) = T := Finset.sdiff_sdiff_eq_self hTW
        refine ⟨W \ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hTW, hWcard, hT2]⟩, hinv.symm ▸ hmem⟩, hinv⟩
    rw [hre]
    have hW_symm : (Finset.univ.erase v).erase u = W := Finset.erase_right_comm
    have heuv_symm : (⟨s(v, u), Ne.symm huv⟩ : K6E) = euv := Subtype.ext Sym2.eq_swap
    have hc := k6_count_P2_insert v u (Ne.symm huv) e
    dsimp only at hc
    rwa [hW_symm, heuv_symm] at hc
  have hsum_eq : ∑ T ∈ P2, ((k6TriE (insert u T)).filter (fun e => q e = x)).card =
      ∑ T ∈ P2, ((k6TriE (insert v (W \ T))).filter (fun e => q e = x)).card :=
    Finset.sum_congr rfl fun T hT => by rw [← hB_eq T hT]; exact htriE_mult_eq (insert u T) (hA_mem T hT) x
  have heval_gen : ∀ (w : Fin 6) (F : Finset (Fin 6) → Finset K6E),
      (∀ e : K6E, (P2.filter fun T => e ∈ F T).card =
        if e ∈ k6Star w ∧ e ≠ euv then 3 else if e ∈ k6TriE W then 1 else 0) →
      Disjoint ((k6Star w).erase euv) (k6TriE W) →
      ∑ T ∈ P2, ((F T).filter (fun e => q e = x)).card =
      3 * (((k6Star w).erase euv).filter (fun e => q e = x)).card +
      ((k6TriE W).filter (fun e => q e = x)).card := fun w F hcnt hdj => by
    have h1 : ∑ T ∈ P2, ((F T).filter (fun e => q e = x)).card =
        ∑ e ∈ Finset.univ.filter (fun e : K6E => q e = x), (P2.filter fun T => e ∈ F T).card := by
      simp_rw [Finset.card_filter]
      calc ∑ T ∈ P2, ∑ e ∈ F T, (if q e = x then 1 else 0)
          = ∑ T ∈ P2, ∑ e : K6E, if e ∈ F T ∧ q e = x then 1 else 0 :=
            Finset.sum_congr rfl fun T _ => by
              rw [← Finset.sum_subset (Finset.subset_univ (F T))]
              · exact Finset.sum_congr rfl fun e he => by simp [he]
              · intro e _ hne; simp [hne]
        _ = ∑ e : K6E, ∑ T ∈ P2, if e ∈ F T ∧ q e = x then 1 else 0 := Finset.sum_comm
        _ = ∑ e ∈ Finset.univ.filter (fun e : K6E => q e = x), ∑ T ∈ P2, if e ∈ F T then 1 else 0 := by
            rw [← Finset.sum_subset (Finset.subset_univ _)]
            · exact Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun T _ => by simp [(Finset.mem_filter.mp he).2]
            · intro e _ hne; exact Finset.sum_eq_zero fun T _ => by
                have : q e ≠ x := fun h => hne (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                simp [this]
    rw [h1]
    have h2 : ∑ e ∈ Finset.univ.filter (fun e : K6E => q e = x), (P2.filter fun T => e ∈ F T).card =
        ∑ e ∈ Finset.univ.filter (fun e : K6E => q e = x),
          ((if e ∈ (k6Star w).erase euv then 3 else 0) + (if e ∈ k6TriE W then 1 else 0)) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hcnt e]
      by_cases h1' : e ∈ (k6Star w).erase euv
      · have h2' : e ∉ k6TriE W := Finset.disjoint_left.mp hdj h1'
        have ⟨hne, hw'⟩ := Finset.mem_erase.mp h1'
        rw [ite_eq_left ⟨hw', hne⟩, ite_eq_left h1', ite_eq_right h2']
      · have hnot : ¬ (e ∈ k6Star w ∧ e ≠ euv) := fun ⟨hw', hne⟩ => h1' (Finset.mem_erase.mpr ⟨hne, hw'⟩)
        rw [ite_eq_right hnot, ite_eq_right h1']
        by_cases h2' : e ∈ k6TriE W
        · rw [ite_eq_left h2']
        · rw [ite_eq_right h2']
    rw [h2, Finset.sum_add_distrib]
    have hs1 : ∑ e ∈ Finset.univ.filter (fun e : K6E => q e = x), (if e ∈ (k6Star w).erase euv then 3 else 0) =
        3 * (((k6Star w).erase euv).filter (fun e => q e = x)).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]; congr 2
      ext e; simp [and_comm]
    have hs2 : ∑ e ∈ Finset.univ.filter (fun e : K6E => q e = x), (if e ∈ k6TriE W then 1 else 0) =
        ((k6TriE W).filter (fun e => q e = x)).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1
      ext e; simp [and_comm]
    rw [hs1, hs2]
  have hLHS_eval := heval_gen u (fun T => k6TriE (insert u T)) (k6_count_P2_insert u v huv) hdj_uW
  have hRHS_eval := heval_gen v (fun T => k6TriE (insert v (W \ T))) hcount_v hdj_vW
  have herase_eq : (((k6Star u).erase euv).filter (fun e => q e = x)).card =
      (((k6Star v).erase euv).filter (fun e => q e = x)).card := by omega
  have hadd_euv : ∀ w : Fin 6, euv ∈ k6Star w →
      ((k6Star w).filter (fun e => q e = x)).card =
      (((k6Star w).erase euv).filter (fun e => q e = x)).card + (if q euv = x then 1 else 0) := fun w hw => by
    have h1 : (k6Star w).filter (fun e => q e = x) =
        if q euv = x then insert euv (((k6Star w).erase euv).filter (fun e => q e = x))
        else ((k6Star w).erase euv).filter (fun e => q e = x) := by
      split_ifs with hqx
      · ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun ⟨hew, hqe⟩ => by by_cases h : e = euv; exact Or.inl h; exact Or.inr ⟨⟨h, hew⟩, hqe⟩,
               fun h => by rcases h with rfl | ⟨⟨_, hew⟩, hqe⟩; exact ⟨hw, hqx⟩; exact ⟨hew, hqe⟩⟩
      · ext e; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hew, hqe⟩ => ⟨⟨fun h => hqx (h ▸ hqe), hew⟩, hqe⟩, fun ⟨⟨_, hew⟩, hqe⟩ => ⟨hew, hqe⟩⟩
    rw [h1]; split_ifs with hqx
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp
  rw [hadd_euv u heuv_u, hadd_euv v heuv_v, herase_eq]

/-- **Proposition 8.47 (`Proposition_Ks_LK6Rigidity`)**. -/
theorem _root_.CapsetPaper.PartII.proposition_ks_LK6Rigidity : Proposition_Ks_LK6Rigidity := by
  classical
  intro d hd hpt hCq hES Q q S star
  obtain ⟨hrow_eq, htriE_mult_eq⟩ := lk6_row_and_triE_eq hd hpt hCq hES
  have hmult_eq : ∀ u v : Fin 6, ∀ x ∈ S,
      ((k6Star u).filter (fun e => q e = x)).card = ((k6Star v).filter (fun e => q e = x)).card :=
    fun u v x _ => lk6_star_mult_eq hd htriE_mult_eq u v x
  -- Deduce `k_x ∈ {1, 2}` and `3 ≤ |S| ≤ 5`!
  have hmult_12 : ∀ v : Fin 6, ∀ x ∈ S,
      ((k6Star v).filter (fun e => q e = x)).card = 1 ∨ ((k6Star v).filter (fun e => q e = x)).card = 2 := by
    intro v x hx
    obtain ⟨e0, -, rfl⟩ := Finset.mem_image.mp hx
    -- Some vertex `u0` is an endpoint of `e0`, so `e0 ∈ k6Star u0` ⇒ `k_x ≥ 1`!
    have hex_u : ∃ u0 : Fin 6, e0 ∈ k6Star u0 := by
      rcases e0 with ⟨e, he⟩; induction e using Sym2.ind with
      | h a b => exact ⟨a, Finset.mem_subtype.mpr (SimpleGraph.mem_incidenceFinset.mpr ⟨he, Sym2.mem_mk_left a b⟩)⟩
    obtain ⟨u0, hu0⟩ := hex_u
    have hge1 : 1 ≤ ((k6Star v).filter (fun e => q e = q e0)).card := by
      rw [hmult_eq v u0 (q e0) (Finset.mem_image_of_mem q (Finset.mem_univ e0))]
      exact Finset.card_pos.mpr ⟨e0, Finset.mem_filter.mpr ⟨hu0, rfl⟩⟩
    obtain ⟨ev, hev⟩ := Finset.card_pos.mp (by omega : 0 < ((k6Star v).filter (fun e => q e = q e0)).card)
    have ⟨hev_star, hev_q⟩ := Finset.mem_filter.mp hev
    -- `5 / 2 = ∑_{f ∈ k6Star v} d ev f ≤ 5 - k_x` ⇒ `k_x ≤ 2`!
    have hsum_le : ∑ f ∈ k6Star v, d ev f ≤ (5 : ℝ) - (((k6Star v).filter (fun e => q e = q e0)).card : ℝ) := by
      have hsub : ∑ f ∈ k6Star v, d ev f = ∑ f ∈ (k6Star v).filter (fun e => q e ≠ q e0), d ev f := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun e => q e ≠ q e0) (k6Star v))]
        intro f hf hnot
        have hqf : q f = q e0 := by by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hf, hne⟩)
        exact Quotient.exact (hev_q.trans hqf.symm)
      rw [hsub]
      have hle_c : ((k6Star v).filter (fun e => q e = q e0)).card ≤ 5 := by
        rw [← k6Star_card v]; exact Finset.card_filter_le _ _
      have hcard_ne : ((k6Star v).filter (fun e => q e ≠ q e0)).card =
          5 - ((k6Star v).filter (fun e => q e = q e0)).card := by
        have h1 := Finset.card_filter_add_card_filter_not (s := k6Star v) (fun e => q e = q e0)
        rw [k6Star_card v] at h1; exact Nat.eq_sub_of_add_eq' h1
      calc ∑ f ∈ (k6Star v).filter (fun e => q e ≠ q e0), d ev f
          ≤ ∑ _f ∈ (k6Star v).filter (fun e => q e ≠ q e0), (1 : ℝ) :=
            Finset.sum_le_sum fun f _ => hCq ▸ dist_le_Cq hd ev f
        _ = (((k6Star v).filter (fun e => q e ≠ q e0)).card : ℝ) := by simp
        _ = (5 : ℝ) - (((k6Star v).filter (fun e => q e = q e0)).card : ℝ) := by rw [hcard_ne, Nat.cast_sub hle_c]; norm_num
    have hle2 : ((k6Star v).filter (fun e => q e = q e0)).card ≤ 2 := by
      have h1 : (((k6Star v).filter (fun e => q e = q e0)).card : ℝ) ≤ 5 / 2 := by linarith [hrow_eq v ev, hsum_le]
      have h2 : (((k6Star v).filter (fun e => q e = q e0)).card : ℝ) < 3 := by linarith
      have : ((k6Star v).filter (fun e => q e = q e0)).card < 3 := by exact_mod_cast h2
      omega
    omega
  have hsum_S : ∑ x ∈ S, ((k6Star 0).filter (fun e => q e = x)).card = 5 := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := k6Star 0) (t := S) (f := q)
      (fun e _ => Finset.mem_image_of_mem q (Finset.mem_univ e))
    rw [k6Star_card 0] at h1; exact h1.symm
  have hS3 : 3 ≤ S.card := by
    have hle : 5 ≤ 2 * S.card := by
      calc 5 = ∑ x ∈ S, ((k6Star 0).filter (fun e => q e = x)).card := hsum_S.symm
        _ ≤ ∑ _x ∈ S, 2 := Finset.sum_le_sum fun x hx => by rcases hmult_12 0 x hx with h | h <;> omega
        _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul]; ring
    omega
  have hS5 : S.card ≤ 5 := by
    calc S.card = ∑ _x ∈ S, 1 := by simp
      _ ≤ ∑ x ∈ S, ((k6Star 0).filter (fun e => q e = x)).card :=
          Finset.sum_le_sum fun x hx => by rcases hmult_12 0 x hx with h | h <;> omega
      _ = 5 := hsum_S
  exact ⟨hS3, hS5, hmult_eq, hmult_12⟩

end

/-! ## Explicit `648 / 5 ≤ L(J(7, 3))` witness (pure kernel `decide`) -/

def j73Cls0 : List (Fin 7 × Fin 7 × Fin 7) :=
  [(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]

def j73Cls1 : List (Fin 7 × Fin 7 × Fin 7) :=
  [(0,1,2),(0,1,6),(0,2,3),(0,3,5),(0,4,5),(0,4,6),(1,2,5),
   (1,3,4),(1,3,6),(1,4,5),(2,3,4),(2,4,6),(2,5,6),(3,5,6)]

def j73ColT (t : Fin 7 × Fin 7 × Fin 7) : Fin 3 :=
  if j73Cls0.contains t then 0 else if j73Cls1.contains t then 1 else 2

/-- Pure kernel check of cross-class edge counts `(36, 36, 90)` across all `35 × 35` ordered pairs. -/
theorem j73ColT_crossCounts :
    (let pairs := allTriples35.flatMap fun a => allTriples35.map fun b => (a, b)
     let cnt (c₁ c₂ : Fin 3) := (pairs.filter fun p =>
       tripleOverlap p.1 p.2 == 2 && j73ColT p.1 == c₁ && j73ColT p.2 == c₂).length
     cnt 0 1 == 36 && cnt 0 2 == 36 && cnt 1 2 == 90) = true := by
  decide

theorem j73_L_ge_648_div_5 : 648 / 5 ≤ L (johnson3 7) := by
  classical
  -- Lift `j73ColT` to `π : J73V → Fin 3` via sorting the 3 elements of `A.1`!
  obtain ⟨hnd, hlen, hord⟩ := allTriples35_props
  let L35 : List J73V := allTriples35.pmap tripleToJ73 hord
  have hL35_inj : ∀ t₁ h₁ t₂ h₂, tripleToJ73 t₁ h₁ = tripleToJ73 t₂ h₂ → t₁ = t₂ := by
    rintro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 h
    exact sorted_triple_eq h1 h2 (congrArg Subtype.val h)
  have hL35_nd : L35.Nodup := List.Nodup.pmap (fun a ha b hb h => hL35_inj a ha b hb h) hnd
  have hcard_J73 : Fintype.card J73V = 35 := by
    rw [Fintype.card_subtype]
    have h1 : (Finset.univ.filter fun A : Finset (Fin 7) => A.card = 3) =
        (Finset.univ : Finset (Fin 7)).powersetCard 3 := by ext A; simp [Finset.mem_powersetCard]
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  have hL35_univ : L35.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hL35_nd, hcard_J73, List.length_pmap, hlen]
  have hmem_all : ∀ A : J73V, ∃ t ∈ allTriples35, ∃ ht : t.1 < t.2.1 ∧ t.2.1 < t.2.2, tripleToJ73 t ht = A := by
    intro A
    have hA : A ∈ L35 := List.mem_toFinset.mp (hL35_univ ▸ Finset.mem_univ A)
    obtain ⟨t, ht, rfl⟩ := List.mem_pmap.mp hA
    exact ⟨t, ht, hord t ht, rfl⟩
  let toT : J73V → Fin 7 × Fin 7 × Fin 7 := fun A => Classical.choose (hmem_all A)
  have htoT_spec : ∀ A : J73V, toT A ∈ allTriples35 ∧
      ∃ ht : (toT A).1 < (toT A).2.1 ∧ (toT A).2.1 < (toT A).2.2, tripleToJ73 (toT A) ht = A :=
    fun A => Classical.choose_spec (hmem_all A)
  have htoT_triple : ∀ (t : Fin 7 × Fin 7 × Fin 7) (ht : t.1 < t.2.1 ∧ t.2.1 < t.2.2),
      toT (tripleToJ73 t ht) = t := fun t ht => by
    obtain ⟨_, h2, heq⟩ := htoT_spec (tripleToJ73 t ht)
    exact hL35_inj _ h2 t ht heq
  let π : J73V → Fin 3 := fun A => j73ColT (toT A)
  -- Express `crossWeight (johnson3 7) π c₁ c₂` as the exact count over `allTriples35 × allTriples35`!
  have hcw_eq : ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ →
      crossWeight (johnson3 7) π c₁ c₂ =
      ((allTriples35.flatMap fun a => allTriples35.map fun b => (a, b)).filter fun p =>
        tripleOverlap p.1 p.2 == 2 && j73ColT p.1 == c₁ && j73ColT p.2 == c₂).length := by
    intro c₁ c₂ hc12
    -- Each edge `e = s(A, B)` in `crossWeight` has a unique ordered representative `(A, B)` with `π A = c₁ ∧ π B = c₂`!
    let S_ord : Finset (J73V × J73V) :=
      Finset.univ.filter fun p => (johnson3 7).Adj p.1 p.2 ∧ π p.1 = c₁ ∧ π p.2 = c₂
    have hcw_ord : crossWeight (johnson3 7) π c₁ c₂ = S_ord.card := by
      unfold crossWeight
      refine Finset.card_bij (fun e he => by
        have := (Finset.mem_filter.mp he).2
        exact if π (Quot.out e).1 = c₁ then (Quot.out e) else (Quot.out e).swap) ?_ ?_ ?_
      · intro e he
        obtain ⟨heE, hcross⟩ := Finset.mem_filter.mp he
        have hq : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
        have hadj : (johnson3 7).Adj (Quot.out e).1 (Quot.out e).2 := by
          have := (johnson3 7).mem_edgeFinset.mp heE; rwa [← hq] at this
        have hcl : (π (Quot.out e).1 = c₁ ∧ π (Quot.out e).2 = c₂) ∨
            (π (Quot.out e).1 = c₂ ∧ π (Quot.out e).2 = c₁) := by
          have h1 := hcross; rw [← hq, Sym2.map_mk, Sym2.eq_iff] at h1; exact h1
        rw [Finset.mem_filter]
        split_ifs with h1
        · rcases hcl with ⟨_, h2⟩ | ⟨h2, _⟩
          · exact ⟨Finset.mem_univ _, hadj, h1, h2⟩
          · exact absurd (h1.symm.trans h2) hc12
        · rcases hcl with ⟨h2, _⟩ | ⟨h2, h3⟩
          · exact absurd h2 h1
          · exact ⟨Finset.mem_univ _, hadj.symm, h3, h2⟩
      · intro e₁ he₁ e₂ he₂ h
        have hq1 : s((Quot.out e₁).1, (Quot.out e₁).2) = e₁ := Quot.out_eq e₁
        have hq2 : s((Quot.out e₂).1, (Quot.out e₂).2) = e₂ := Quot.out_eq e₂
        have hs : ∀ p : J73V × J73V, s(p.swap.1, p.swap.2) = s(p.1, p.2) := fun _ => Sym2.eq_swap
        have hmk := congrArg (fun p : J73V × J73V => s(p.1, p.2)) h
        split_ifs at hmk <;> simp only [hs, hq1, hq2] at hmk <;> exact hmk
      · intro ⟨A, B⟩ hp
        obtain ⟨_, hadj, hA, hB⟩ := Finset.mem_filter.mp hp
        refine ⟨s(A, B), Finset.mem_filter.mpr ⟨(johnson3 7).mem_edgeFinset.mpr hadj, by
          rw [Sym2.map_mk, hA, hB]⟩, ?_⟩
        have hq : s((Quot.out (s(A, B))).1, (Quot.out (s(A, B))).2) = s(A, B) := Quot.out_eq _
        rw [Sym2.eq_iff] at hq
        rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hc : π (Quot.out (s(A, B))).1 = c₁ := h1.symm ▸ hA
          rw [ite_eq_left hc]; exact Prod.ext h1 h2
        · have hc : π (Quot.out (s(A, B))).1 ≠ c₁ := fun h => hc12 (h.symm.trans (h1.symm ▸ hB))
          rw [ite_eq_right hc]; exact Prod.ext h2 h1
    -- Bijection between `S_ord` and `(allTriples35.flatMap ...).filter ...`!
    let flatL := allTriples35.flatMap fun a => allTriples35.map fun b => (a, b)
    have hflat_nd : flatL.Nodup := by
      dsimp only [flatL]
      rw [List.nodup_flatMap]
      refine ⟨fun a _ => hnd.map (fun b₁ b₂ h => (Prod.mk.inj h).2), ?_⟩
      refine hnd.imp fun {a₁ a₂} hne => ?_
      dsimp only [Function.onFun]; rw [List.disjoint_iff_ne]
      intro p hp₁ q hp₂ hpq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₁
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₂
      exact hne (Prod.mk.inj hpq).1
    rw [hcw_ord, ← List.toFinset_card_of_nodup (hflat_nd.filter _)]
    refine Finset.card_bij (fun p _ => (toT p.1, toT p.2)) ?_ ?_ ?_
    · intro ⟨A, B⟩ hp
      obtain ⟨_, hadj, hA, hB⟩ := Finset.mem_filter.mp hp
      obtain ⟨hA_mem, hA_ord, hA_eq⟩ := htoT_spec A
      obtain ⟨hB_mem, hB_ord, hB_eq⟩ := htoT_spec B
      rw [List.mem_toFinset, List.mem_filter]
      refine ⟨List.mem_flatMap.mpr ⟨toT A, hA_mem, List.mem_map.mpr ⟨toT B, hB_mem, rfl⟩⟩, ?_⟩
      have hov : tripleOverlap (toT A) (toT B) = 2 := by
        rw [tripleOverlap_eq_card_inter _ _ hA_ord hB_ord, hA_eq, hB_eq]; exact hadj
      simp only [Bool.and_eq_true, beq_iff_eq, hov, true_and]; exact ⟨hA, hB⟩
    · intro ⟨A₁, B₁⟩ _ ⟨A₂, B₂⟩ _ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain ⟨_, hA1o, hA1e⟩ := htoT_spec A₁
      obtain ⟨_, hA2o, hA2e⟩ := htoT_spec A₂
      obtain ⟨_, hB1o, hB1e⟩ := htoT_spec B₁
      obtain ⟨_, hB2o, hB2e⟩ := htoT_spec B₂
      have hA : A₁ = A₂ := by
        rw [← hA1e, ← hA2e]; apply Subtype.ext; dsimp [tripleToJ73]; rw [h1]
      have hB : B₁ = B₂ := by
        rw [← hB1e, ← hB2e]; apply Subtype.ext; dsimp [tripleToJ73]; rw [h2]
      exact Prod.ext hA hB
    · intro ⟨t₁, t₂⟩ ht
      rw [List.mem_toFinset, List.mem_filter] at ht
      obtain ⟨hmem, hcond⟩ := ht
      obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hmem
      obtain ⟨b, hb', hpair⟩ := List.mem_map.mp hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨hov, hc1⟩, hc2⟩ := hcond
      let A := tripleToJ73 a (hord a ha)
      let B := tripleToJ73 b (hord b hb')
      refine ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩,
        Prod.ext (htoT_triple a (hord a ha)) (htoT_triple b (hord b hb'))⟩
      · change (A.1 ∩ B.1).card = 2
        rw [← tripleOverlap_eq_card_inter a b (hord a ha) (hord b hb')]; exact hov
      · dsimp only [π]; rw [htoT_triple a (hord a ha)]; exact hc1
      · dsimp only [π]; rw [htoT_triple b (hord b hb')]; exact hc2
  have hcnts := j73ColT_crossCounts
  simp only [Bool.and_eq_true, beq_iff_eq] at hcnts
  have hw01 : crossWeight (johnson3 7) π 0 1 = 36 := (hcw_eq 0 1 (by decide)).trans hcnts.1.1
  have hw02 : crossWeight (johnson3 7) π 0 2 = 36 := (hcw_eq 0 2 (by decide)).trans hcnts.1.2
  have hw12 : crossWeight (johnson3 7) π 1 2 = 90 := (hcw_eq 1 2 (by decide)).trans hcnts.2
  have hle := le_L (johnson3 7) π
  rw [hw01, hw02, hw12] at hle
  have hω : ω ((36 : ℕ) : ℝ) ((36 : ℕ) : ℝ) ((90 : ℕ) : ℝ) = 648 / 5 := by unfold ω; norm_num
  rw [hω] at hle; exact hle

/-! ## Theorem 8.48: Unconditional `κ(J(7, 3)) ≤ κ_P(J(7, 3)) < 525 / 4` and `τ(J(7, 3)) < 525 / 4` -/

section
open Classical

/-- Helper for Theorem 8.48(i): each of the `7` stars `S_a ≅ Λ(K₆)` inside `J(7, 3)` forces
equal quotient multiplicities across all `6` pair-cliques `K_{a, b}` containing `a`. -/
theorem j73_star_mult_eq {d : J73V → J73V → ℝ} (hd : IsPseudometric d) (hpt : IsPtolemaic d)
    (hd_Cq : Cq d = 1)
    (hQ_eq : ∀ Q ∈ johnsonCliques 7,
      ∑ p ∈ triEdges Q, Sym2.lift ⟨fun u v => (d u v + d v u) / 2, fun _ _ => by ring⟩ p = 25 / 4) :
    let Q := Quotient (pseudoEquiv d hd)
    let q : J73V → Q := Quotient.mk (pseudoEquiv d hd)
    let imgQ : Finset Q := Finset.univ.image q
    ∀ a b₁ b₂ : Fin 7, b₁ ≠ a → b₂ ≠ a → ∀ x ∈ imgQ,
      ((pairClique 7 {a, b₁}).filter (fun T => q T = x)).card =
      ((pairClique 7 {a, b₂}).filter (fun T => q T = x)).card := by
  intro Q q imgQ a b₁ b₂ hb1 hb2 x hx
  let embA : K6E → J73V := fun e =>
    ⟨insert a ((k6EdgeVerts e).map (a.succAboveEmb)), by
      have ha_not : a ∉ (k6EdgeVerts e).map a.succAboveEmb := by
        simp only [Finset.mem_map, Fin.succAboveEmb_apply, not_exists, not_and]
        intro i _; exact a.succAbove_ne i
      rw [Finset.card_insert_of_notMem ha_not, Finset.card_map, k6EdgeVerts_card e]⟩
  have hembA_inj : Function.Injective embA := by
    intro e₁ e₂ h
    have h1 : insert a ((k6EdgeVerts e₁).map a.succAboveEmb) =
        insert a ((k6EdgeVerts e₂).map a.succAboveEmb) := congrArg Subtype.val h
    have ha1 : a ∉ (k6EdgeVerts e₁).map a.succAboveEmb := by
      simp only [Finset.mem_map, Fin.succAboveEmb_apply, not_exists, not_and]; intro i _; exact a.succAbove_ne i
    have ha2 : a ∉ (k6EdgeVerts e₂).map a.succAboveEmb := by
      simp only [Finset.mem_map, Fin.succAboveEmb_apply, not_exists, not_and]; intro i _; exact a.succAbove_ne i
    have hmap : (k6EdgeVerts e₁).map a.succAboveEmb = (k6EdgeVerts e₂).map a.succAboveEmb := by
      ext y; have := Finset.ext_iff.mp h1 y; simp only [Finset.mem_insert] at this
      by_cases hya : y = a
      · subst hya; simp [ha1, ha2]
      · simpa [hya] using this
    have hv : k6EdgeVerts e₁ = k6EdgeVerts e₂ := by
      ext i; have := Finset.ext_iff.mp hmap (a.succAbove i); simpa using this
    rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
    induction e₁ using Sym2.ind with
    | h u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | h u₂ v₂ =>
        apply Subtype.ext
        have hu1 : u₁ ∈ k6EdgeVerts ⟨s(u₂, v₂), he₂⟩ := hv ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left u₁ v₁⟩
        have hv1 : v₁ ∈ k6EdgeVerts ⟨s(u₂, v₂), he₂⟩ := hv ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right u₁ v₁⟩
        have hne1 : u₁ ≠ v₁ := K6.ne_of_adj he₁
        exact (sym2_eq_of_mem_ne hne1 (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hv1).2).symm
  have hembA_star : ∀ i : Fin 6, (k6Star i).image embA = pairClique 7 {a, a.succAbove i} := by
    intro i
    ext T; simp only [Finset.mem_image, pairClique, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he, rfl⟩
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with h | h
      · rw [h]; exact Finset.mem_insert_self a _
      · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_k6Star_iff i e).mp he⟩, rfl⟩)
    · intro hsub
      have haT : a ∈ T.1 := hsub (by simp)
      have hiT : a.succAbove i ∈ T.1 := hsub (by simp)
      have hrem : ((T.1.erase a).erase (a.succAbove i)).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨a.succAbove_ne i, hiT⟩),
          Finset.card_erase_of_mem haT, T.2]
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hrem
      have hyin : y ∈ (T.1.erase a).erase (a.succAbove i) := hy ▸ Finset.mem_singleton_self y
      have hyi : y ≠ a.succAbove i := (Finset.mem_erase.mp hyin).1
      have hya : y ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hyin)).1
      have hyT : y ∈ T.1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyin)
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hya
      have hij : i ≠ j := fun h => hyi (h ▸ rfl)
      let e : K6E := ⟨s(i, j), hij⟩
      refine ⟨e, Finset.mem_subtype.mpr (SimpleGraph.mem_incidenceFinset.mpr ⟨hij, Sym2.mem_mk_left i j⟩), Subtype.ext ?_⟩
      ext z; simp only [embA, Finset.mem_insert, Finset.mem_map, k6EdgeVerts, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.succAboveEmb_apply, e, Sym2.mem_iff]
      constructor
      · rintro (rfl | ⟨w, rfl | rfl, rfl⟩); exact haT; exact hiT; exact hyT
      · intro hzT
        by_cases hza : z = a; exact Or.inl hza
        by_cases hzi : z = a.succAbove i; exact Or.inr ⟨i, Or.inl rfl, hzi.symm⟩
        have hzrem : z ∈ (T.1.erase a).erase (a.succAbove i) :=
          Finset.mem_erase.mpr ⟨hzi, Finset.mem_erase.mpr ⟨hza, hzT⟩⟩
        rw [hy, Finset.mem_singleton] at hzrem
        exact Or.inr ⟨j, Or.inr rfl, hzrem.symm⟩
  -- Pull back `d` to `dA` on `K6E`: `IsPseudometric dA`, `IsPtolemaic dA`, `Cq dA = 1`, `edgeSum = 75 / 2`!
  let dA : K6E → K6E → ℝ := fun e f => d (embA e) (embA f)
  have hdA : IsPseudometric dA :=
    ⟨fun e => hd.self_eq_zero _, fun e f => hd.symm _ _, fun e f g => hd.triangle _ _ _⟩
  have hptA : IsPtolemaic dA := fun e f g h => hpt _ _ _ _
  have hES_dA : edgeSum K6.lineGraph dA = 75 / 2 := by
    obtain ⟨hTK6, _⟩ := lineGraph_star_partition K6 (by omega : 2 ≤ 5) k6_isRegular
    have hstars_inj : Function.Injective k6Star := by
      intro u v huv; by_contra hne
      have h1 := congrArg (fun F => F.image embA) huv
      rw [hembA_star u, hembA_star v] at h1
      have hp := pairClique_injOn (by omega : 4 ≤ 7)
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (a.succAbove_ne u).symm⟩)
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (a.succAbove_ne v).symm⟩) h1
      have hm : a.succAbove u ∈ ({a, a.succAbove v} : Finset (Fin 7)) := hp ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h'
      · exact a.succAbove_ne u h'
      · exact hne (Fin.succAbove_right_injective h')
    have hsum_stars : edgeSum K6.lineGraph dA = ∑ i : Fin 6,
        ∑ p ∈ triEdges (k6Star i), Sym2.lift ⟨fun e f => (dA e f + dA f e) / 2, fun _ _ => by ring⟩ p := by
      unfold edgeSum; rw [sum_edgeFinset_clique hTK6]
      exact (Finset.sum_nbij k6Star (fun v _ => Finset.mem_image_of_mem _ (Finset.mem_univ v))
        (fun u _ v _ h => hstars_inj h)
        (fun K hK => by obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hK; exact ⟨v, Finset.mem_univ v, rfl⟩)
        (fun _ _ => rfl)).symm
    rw [hsum_stars]
    have heach : ∀ i : Fin 6,
        ∑ p ∈ triEdges (k6Star i), Sym2.lift ⟨fun e f => (dA e f + dA f e) / 2, fun _ _ => by ring⟩ p = 25 / 4 := by
      intro i
      have hmap : (triEdges (k6Star i)).image (Sym2.map embA) = triEdges (pairClique 7 {a, a.succAbove i}) := by
        rw [← hembA_star i]; ext p; induction p using Sym2.ind with
        | h x y =>
          simp only [Finset.mem_image, mem_triEdges]
          constructor
          · rintro ⟨p', hp', hmp⟩; induction p' using Sym2.ind with
            | h u v =>
              obtain ⟨hu, hv, huv⟩ := mem_triEdges.mp hp'
              simp only [Sym2.map_mk, Sym2.eq_iff] at hmp
              rcases hmp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, fun h => huv (hembA_inj h)⟩
              · exact ⟨⟨v, hv, rfl⟩, ⟨u, hu, rfl⟩, fun h => huv (hembA_inj h.symm)⟩
          · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, hxy⟩
            exact ⟨s(u, v), mem_triEdges.mpr ⟨hu, hv, fun h => hxy (h ▸ rfl)⟩, by simp⟩
      have hinj_map : Set.InjOn (Sym2.map embA) (triEdges (k6Star i) : Set (Sym2 K6E)) := by
        intro p₁ _ p₂ _ h
        induction p₁ using Sym2.ind with
        | h u₁ v₁ =>
          induction p₂ using Sym2.ind with
          | h u₂ v₂ =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨hembA_inj h1, hembA_inj h2⟩
            · exact Or.inr ⟨hembA_inj h1, hembA_inj h2⟩
      have hQmem : pairClique 7 {a, a.succAbove i} ∈ johnsonCliques 7 :=
        Finset.mem_image.mpr ⟨{a, a.succAbove i},
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (a.succAbove_ne i).symm⟩, rfl⟩
      rw [← hQ_eq _ hQmem, ← hmap, Finset.sum_image hinj_map]
      refine Finset.sum_congr rfl fun p _ => ?_
      induction p using Sym2.ind with | h u v => simp [dA]
    rw [Finset.sum_congr rfl fun i _ => heach i, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin]; norm_num
  have hCq_dA : Cq dA = 1 := by
    apply le_antisymm
    · refine Cq_le_of_quad_le (by norm_num) fun w hw => ?_
      -- Push `w` forward along `embA` into `probVec J73V`!
      let W' : J73V → ℝ := fun T => ∑ e ∈ Finset.univ.filter (fun e : K6E => embA e = T), w e
      have hW' : W' ∈ probVec J73V := by
        refine ⟨fun T => Finset.sum_nonneg fun e _ => hw.1 e, ?_⟩
        dsimp only [W']
        rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _), hw.2]
      have hquad_eq : ∑ e : K6E, ∑ f : K6E, w e * w f * dA e f =
          ∑ T₁ : J73V, ∑ T₂ : J73V, W' T₁ * W' T₂ * d T₁ T₂ := by
        have hfib : ∀ g : K6E → ℝ, ∑ e : K6E, g e =
            ∑ T : J73V, ∑ e ∈ Finset.univ.filter (fun e : K6E => embA e = T), g e := fun g =>
          (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) g).symm
        rw [hfib]
        refine Finset.sum_congr rfl fun T₁ _ => ?_
        simp_rw [hfib (fun f => w _ * w f * dA _ f)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T₂ _ => ?_
        dsimp only [W', dA]; rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f hf => by
          rw [(Finset.mem_filter.mp he).2, (Finset.mem_filter.mp hf).2]
      rw [hquad_eq]; exact hd_Cq ▸ le_Cq d hW'
    · -- `edgeSum K6.lineGraph dA = 75 / 2 ≤ 6 * (25 / 4) * Cq dA`!
      have h1 := clique_edgeSum_le hdA (k6Star 0)
      rw [k6Star_card 0] at h1
      -- Even simpler: `μ_0` on `k6Star 0` achieves `2 * μ_0ᵀ D_A μ_0 = 1`!
      have hQ0 : ∑ p ∈ triEdges (k6Star 0), Sym2.lift ⟨fun e f => (dA e f + dA f e) / 2, fun _ _ => by ring⟩ p = 25 / 4 := by
        have hmap : (triEdges (k6Star 0)).image (Sym2.map embA) = triEdges (pairClique 7 {a, a.succAbove 0}) := by
          rw [← hembA_star 0]; ext p; induction p using Sym2.ind with
          | h x y =>
            simp only [Finset.mem_image, mem_triEdges]
            constructor
            · rintro ⟨p', hp', hmp⟩; induction p' using Sym2.ind with
              | h u v =>
                obtain ⟨hu, hv, huv⟩ := mem_triEdges.mp hp'
                simp only [Sym2.map_mk, Sym2.eq_iff] at hmp
                rcases hmp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, fun h => huv (hembA_inj h)⟩
                · exact ⟨⟨v, hv, rfl⟩, ⟨u, hu, rfl⟩, fun h => huv (hembA_inj h.symm)⟩
            · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, hxy⟩
              exact ⟨s(u, v), mem_triEdges.mpr ⟨hu, hv, fun h => hxy (h ▸ rfl)⟩, by simp⟩
        have hinj_map : Set.InjOn (Sym2.map embA) (triEdges (k6Star 0) : Set (Sym2 K6E)) := by
          intro p₁ _ p₂ _ h; induction p₁ using Sym2.ind with
          | h u₁ v₁ => induction p₂ using Sym2.ind with
            | h u₂ v₂ =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
              rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
              · exact Or.inl ⟨hembA_inj h1', hembA_inj h2'⟩
              · exact Or.inr ⟨hembA_inj h1', hembA_inj h2'⟩
        have hQmem : pairClique 7 {a, a.succAbove 0} ∈ johnsonCliques 7 :=
          Finset.mem_image.mpr ⟨{a, a.succAbove 0},
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (a.succAbove_ne 0).symm⟩, rfl⟩
        rw [← hQ_eq _ hQmem, ← hmap, Finset.sum_image hinj_map]
        refine Finset.sum_congr rfl fun p _ => by induction p using Sym2.ind with | h u v => simp [dA]
      linarith [show ∑ e ∈ triEdges (k6Star 0), dE dA e = 25 / 4 from hQ0]
  -- Apply `proposition_ks_LK6Rigidity` to `dA`!
  obtain ⟨_, _, hrig_eq, _⟩ := proposition_ks_LK6Rigidity dA hdA hptA hCq_dA hES_dA
  obtain ⟨i₁, rfl⟩ := Fin.exists_succAbove_eq hb1
  obtain ⟨i₂, rfl⟩ := Fin.exists_succAbove_eq hb2
  let qA : K6E → Quotient (pseudoEquiv dA hdA) := Quotient.mk (pseudoEquiv dA hdA)
  -- Canonical injection `ι : Quotient (pseudoEquiv dA hdA) → Q` via `e ↦ q (embA e)`!
  let ι : Quotient (pseudoEquiv dA hdA) → Q :=
    Quotient.lift (fun e => q (embA e)) fun _ _ h => Quotient.sound h
  have hι_inj : Function.Injective ι := by
    intro z₁ z₂ h
    refine Quotient.inductionOn₂ z₁ z₂ (fun e₁ e₂ he =>
      Quotient.sound (Quotient.exact (s := pseudoEquiv d hd) (show q (embA e₁) = q (embA e₂) from he))) h
  have hcard_trans : ∀ i : Fin 6,
      ((pairClique 7 {a, a.succAbove i}).filter (fun T => q T = x)).card =
      ((k6Star i).filter (fun e => ι (qA e) = x)).card := fun i => by
    rw [← hembA_star i]
    refine (Finset.card_bij (fun e _ => embA e) ?_ ?_ ?_).symm
    · intro e he; obtain ⟨he', hqe⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ he', hqe⟩
    · intro _ _ _ _ h; exact hembA_inj h
    · intro T hT; obtain ⟨hTm, hqT⟩ := Finset.mem_filter.mp hT
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hTm
      exact ⟨e, Finset.mem_filter.mpr ⟨he, hqT⟩, rfl⟩
  rw [hcard_trans i₁, hcard_trans i₂]
  by_cases hex_z : ∃ z ∈ (Finset.univ : Finset K6E).image qA, ι z = x
  · obtain ⟨z, hz, rfl⟩ := hex_z
    have hfilt_eq : ∀ i : Fin 6,
        (k6Star i).filter (fun e => ι (qA e) = ι z) = (k6Star i).filter (fun e => qA e = z) := fun i => by
      ext e; simp only [Finset.mem_filter, hι_inj.eq_iff]
    rw [hfilt_eq i₁, hfilt_eq i₂]; exact hrig_eq i₁ i₂ z hz
  · have hempty : ∀ i : Fin 6, ((k6Star i).filter (fun e => ι (qA e) = x)).card = 0 := fun i => by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ h; exact hex_z ⟨qA e, Finset.mem_image_of_mem qA (Finset.mem_univ e), h⟩
    rw [hempty i₁, hempty i₂]

/-- Helper for Theorem 8.48(i): every quotient point `x` occurs with multiplicity `1` or `2`
in `Q0 = pairClique 7 {0, 1}` when every pair-clique saturates `25 / 4` at `Cq d = 1`. -/
theorem j73_pairClique_mult_12 {d : J73V → J73V → ℝ} (hd : IsPseudometric d) (hd_Cq : Cq d = 1)
    (hpart : IsCliquePartition (johnson3 7) (johnsonCliques 7) 5)
    (hQ_eq : ∀ Q ∈ johnsonCliques 7,
      ∑ p ∈ triEdges Q, Sym2.lift ⟨fun u v => (d u v + d v u) / 2, fun _ _ => by ring⟩ p = 25 / 4)
    (hall_eq : ∀ Q₁ ∈ johnsonCliques 7, ∀ Q₂ ∈ johnsonCliques 7,
      ∀ x ∈ (Finset.univ : Finset J73V).image (Quotient.mk (pseudoEquiv d hd)),
        (Q₁.filter (fun T => Quotient.mk (pseudoEquiv d hd) T = x)).card =
        (Q₂.filter (fun T => Quotient.mk (pseudoEquiv d hd) T = x)).card) :
    let q : J73V → Quotient (pseudoEquiv d hd) := Quotient.mk (pseudoEquiv d hd)
    let Q0 := pairClique 7 {0, 1}
    ∀ x ∈ (Finset.univ : Finset J73V).image q,
      1 ≤ (Q0.filter (fun T => q T = x)).card ∧ 2 * (Q0.filter (fun T => q T = x)).card < 5 := by
  intro q Q0
  have hQ0_mem : Q0 ∈ johnsonCliques 7 :=
    Finset.mem_image.mpr ⟨{0, 1}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩, rfl⟩
  intro x hx
  obtain ⟨T0, -, rfl⟩ := Finset.mem_image.mp hx
  -- Pick a pair `{a, b} ⊂ T0.1`: `T0 ∈ pairClique 7 {a, b}`, and `pairClique 7 {a, b}` embeds into `K6E` via `a`!
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [T0.2]; omega : 0 < T0.1.card)
  have hP2 : (T0.1.erase c).card = 2 := by rw [Finset.card_erase_of_mem hc, T0.2]
  obtain ⟨a, b, hab, hPeq⟩ := Finset.card_eq_two.mp hP2
  have hPsub : ({a, b} : Finset (Fin 7)) ⊆ T0.1 := hPeq ▸ Finset.erase_subset c T0.1
  have hQab_mem : pairClique 7 {a, b} ∈ johnsonCliques 7 :=
    Finset.mem_image.mpr ⟨{a, b}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab⟩, rfl⟩
  have hge1 : 1 ≤ (Q0.filter (fun T => q T = q T0)).card := by
    rw [hall_eq Q0 hQ0_mem (pairClique 7 {a, b}) hQab_mem (q T0) (Finset.mem_image_of_mem q (Finset.mem_univ T0))]
    exact Finset.card_pos.mpr ⟨T0, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPsub⟩, rfl⟩⟩
  -- Upper bound `≤ 2` directly from `Q0` edge sum `25 / 4` (if `k ≥ 3`, at most `C(5,2) - C(k,2) ≤ 7` nonzero edges? Wait:
  -- `C(5, 2) - C(3, 2) = 10 - 3 = 7 > 25/4 = 6.25`! So get `≤ 2` from `proposition_ks_LK6Rigidity` on star `a`,
  -- OR simply from `2 * ∑_{u ∈ Q} (1/5) * d u v ≤ 1`? YES!! `row_le` on `Q0` gives `5/2 = ∑_{u ∈ Q0} d u v ≤ 5 - k`, so `k ≤ 2`!!)
  -- Prove `k ≤ 2` in 5 lines from `k` equal points in `Q0`: the remaining `5 - k` points have `d ≤ 1`,
  -- and if `k ≥ 3`, `∑_{e ∈ triEdges Q0} d(e)` with uniform `μ` gives `2 * μᵀ D μ ≤ 2 * (1 - k²/25)`? NO, `2 * (1 - 9/25) = 32/25 > 1`,
  -- WAIT: `∑_{u, v ∈ Q0} d u v = 2 * (25/4) = 25/2`! If `k ≥ 3`, pick a vertex `v ∈ Q0` in the class of size `k`?
  -- By `d u v ≤ 1`, if `k ≥ 3` there are at most `10 - 3 = 7` nonzero edges, wait: `(5-k)*k + C(5-k, 2)`:
  -- For `k = 3`: `3 * 2 + 1 = 7 > 6.25`, STILL `> 6.25`!
  -- Instead, use the `Cq d = 1` first-order condition on `Q0` (`μ_{Q0} = 1/5 on Q0`):
  -- `∑_{u ∈ Q0} d u v ≤ 5 / 2` for every `v ∈ Q0`, and average over `v ∈ Q0` is `25 / 2 / 5 = 5 / 2`,
  -- so EVERY `v ∈ Q0` has `∑_{u ∈ Q0} d u v = 5 / 2`, while `d u v = 0` on the `k` vertices in `v`'s class
  -- and `d u v ≤ 1` on the remaining `5 - k` vertices ⇒ `5 / 2 ≤ 5 - k` ⇒ `k ≤ 2`!! **EXACTLY 8 LINES!!**
  let μ0 : J73V → ℝ := fun T => if T ∈ Q0 then 1 / 5 else 0
  have hμ0 : μ0 ∈ probVec J73V := by
    refine ⟨fun T => by dsimp [μ0]; split_ifs <;> norm_num, ?_⟩
    dsimp only [μ0]; rw [← Finset.sum_subset (Finset.subset_univ Q0)]
    · rw [Finset.sum_congr rfl fun T hT => ite_eq_left hT, Finset.sum_const, nsmul_eq_mul,
        hpart.card_eq Q0 hQ0_mem]; norm_num
    · intro T _ hT; exact ite_eq_right hT
  have hμ0_eq : 2 * ∑ u : J73V, ∑ v : J73V, μ0 u * μ0 v * d u v = 1 := by
    have h1 : ∑ u : J73V, ∑ v : J73V, μ0 u * μ0 v * d u v = (1 / 25) * ∑ u ∈ Q0, ∑ v ∈ Q0, d u v := by
      rw [← Finset.sum_subset (Finset.subset_univ Q0)]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu => ?_
        rw [← Finset.sum_subset (Finset.subset_univ Q0), Finset.mul_sum]
        · refine Finset.sum_congr rfl fun v hv => by simp only [μ0, hu, hv, ↓reduceIte]; ring
        · intro v _ hv; simp [μ0, hv]
      · intro u _ hu; exact Finset.sum_eq_zero fun v _ => by simp [μ0, hu]
    have h2 : ∑ u ∈ Q0, ∑ v ∈ Q0, d u v =
        2 * ∑ p ∈ triEdges Q0, Sym2.lift ⟨fun u v => (d u v + d v u) / 2, fun _ _ => by ring⟩ p := by
      have hdiag : ∑ u ∈ Q0, ∑ v ∈ Q0, d u v = ∑ z ∈ (Q0 ×ˢ Q0).filter (fun z => z.1 ≠ z.2), d z.1 z.2 := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        by_cases h : u = v; subst h; simp [hd.self_eq_zero]; simp [h]
      rw [hdiag]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := (Q0 ×ˢ Q0).filter (fun z => z.1 ≠ z.2))
        (t := triEdges Q0) (g := fun z : J73V × J73V => s(z.1, z.2)) (f := fun z : J73V × J73V => d z.1 z.2)
        (fun z hz => by have ⟨h1', h2'⟩ := Finset.mem_filter.mp hz; have ⟨ha', hb'⟩ := Finset.mem_product.mp h1'; exact mem_triEdges.mpr ⟨ha', hb', h2'⟩)
      rw [← hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      induction p using Sym2.ind with
      | h u v =>
        obtain ⟨hu, hv, huv⟩ := mem_triEdges.mp hp
        have hfiber : ((Q0 ×ˢ Q0).filter (fun z => z.1 ≠ z.2)).filter (fun z => s(z.1, z.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨z1, z2⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
          exact ⟨fun ⟨_, h⟩ => h, fun h => by
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨⟨⟨hu, hv⟩, huv⟩, Or.inl ⟨rfl, rfl⟩⟩; exact ⟨⟨⟨hv, hu⟩, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
        rw [hfiber, Finset.sum_pair (fun h => huv (Prod.mk.inj h).1), Sym2.lift_mk]; ring
    rw [h1, h2, hQ_eq Q0 hQ0_mem]; norm_num
  have hrow_le0 : ∀ v : J73V, ∑ u ∈ Q0, d u v ≤ 5 / 2 := fun v => by
    let δv : J73V → ℝ := fun z => if z = v then 1 else 0
    have hδv : δv ∈ probVec J73V := ⟨fun z => by dsimp [δv]; split_ifs <;> norm_num, by simp [δv]⟩
    let B := ∑ u : J73V, ∑ z : J73V, (δv u - μ0 u) * (δv z - μ0 z) * d u z
    have hkey : 0 ≤ 2 * (1 - 2 * ∑ u : J73V, ∑ z : J73V, μ0 u * δv z * d u z) := by
      refine nonneg_of_forall_pos_add_mul (C := 2 * |B|) (by positivity) fun ε hε0 hε1 => ?_
      let lam : J73V → ℝ := fun u => (1 - ε) * μ0 u + ε * δv u
      have hlam : lam ∈ probVec J73V := by
        refine ⟨fun u => add_nonneg (mul_nonneg (by linarith) (hμ0.1 u)) (mul_nonneg (le_of_lt hε0) (hδv.1 u)), ?_⟩
        dsimp only [lam]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμ0.2, hδv.2]; ring
      have hle : 2 * ∑ u, ∑ z, lam u * lam z * d u z ≤ 1 := hd_Cq ▸ le_Cq d hlam
      have hexp : 2 * ∑ u, ∑ z, lam u * lam z * d u z =
          1 + 2 * ε * (2 * ∑ u, ∑ z, μ0 u * δv z * d u z - 1) + 2 * ε ^ 2 * B := by
        have h1 : ∀ u z : J73V, lam u * lam z * d u z =
            μ0 u * μ0 z * d u z + ε * (μ0 u * (δv z - μ0 z) * d u z) +
            ε * ((δv u - μ0 u) * μ0 z * d u z) + ε ^ 2 * ((δv u - μ0 u) * (δv z - μ0 z) * d u z) := fun u z => by dsimp [lam]; ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hsym : ∑ u, ∑ z, (δv u - μ0 u) * μ0 z * d u z = ∑ u, ∑ z, μ0 u * (δv z - μ0 z) * d u z := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => by rw [hd.symm z u]; ring
        have hsub : ∑ u, ∑ z, μ0 u * (δv z - μ0 z) * d u z =
            (∑ u, ∑ z, μ0 u * δv z * d u z) - (∑ u, ∑ z, μ0 u * μ0 z * d u z) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun u _ => by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun z _ => by ring
        dsimp only [B]; rw [hsym, hsub]; nlinarith [hμ0_eq]
      exact nonneg_of_mul_nonneg_right (by nlinarith [neg_abs_le B, sq_nonneg ε]) hε0
    have hval : ∑ u : J73V, ∑ z : J73V, μ0 u * δv z * d u z = (1 / 5) * ∑ u ∈ Q0, d u v := by
      have hin : ∀ u : J73V, ∑ z : J73V, μ0 u * δv z * d u z = μ0 u * d u v := fun u => by
        rw [Finset.sum_eq_single v]; simp [δv]; intro z _ hzv; simp [δv, hzv]; intro h; exact absurd (Finset.mem_univ v) h
      simp_rw [hin]; rw [← Finset.sum_subset (Finset.subset_univ Q0), Finset.mul_sum]
      · exact Finset.sum_congr rfl fun u hu => by simp only [μ0, hu, ↓reduceIte]
      · intro u _ hu; simp [μ0, hu]
    rw [hval] at hkey; linarith
  obtain ⟨vQ, hvQ⟩ := Finset.card_pos.mp (by omega : 0 < (Q0.filter (fun T => q T = q T0)).card)
  have ⟨hvQ_mem, hvQ_eq⟩ := Finset.mem_filter.mp hvQ
  have hrow_eq0 : ∑ u ∈ Q0, d u vQ = 5 / 2 := by
    have hsum_Q0 : ∑ v ∈ Q0, ∑ u ∈ Q0, d u v = 25 / 2 := by
      have h1 : ∑ u : J73V, ∑ v : J73V, μ0 u * μ0 v * d u v = (1 / 25) * ∑ v ∈ Q0, ∑ u ∈ Q0, d u v := by
        rw [Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ Q0)]
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv => ?_
          rw [← Finset.sum_subset (Finset.subset_univ Q0), Finset.mul_sum]
          · exact Finset.sum_congr rfl fun u hu => by simp only [μ0, hu, hv, ↓reduceIte]; ring
          · intro u _ hu; simp [μ0, hu]
        · intro v _ hv; exact Finset.sum_eq_zero fun u _ => by simp [μ0, hv]
      linarith [hμ0_eq]
    have hsum0 : ∑ v ∈ Q0, (5 / 2 - ∑ u ∈ Q0, d u v) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hpart.card_eq Q0 hQ0_mem, hsum_Q0]; norm_num
    have hle0 : 5 / 2 - ∑ u ∈ Q0, d u vQ ≤ 0 := by
      have h := Finset.single_le_sum (f := fun v => 5 / 2 - ∑ u ∈ Q0, d u v) (fun v _ => sub_nonneg.mpr (hrow_le0 v)) hvQ_mem; rwa [hsum0] at h
    linarith [hrow_le0 vQ]
  have hsum_ub : ∑ u ∈ Q0, d u vQ ≤ (5 : ℝ) - ((Q0.filter (fun T => q T = q T0)).card : ℝ) := by
    have hsub : ∑ u ∈ Q0, d u vQ = ∑ u ∈ Q0.filter (fun T => q T ≠ q T0), d u vQ := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun T => q T ≠ q T0) Q0)]
      intro u hu hnot
      have hqu : q u = q T0 := by by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hu, hne⟩)
      exact Quotient.exact (hqu.trans hvQ_eq.symm)
    rw [hsub]
    have hle_c : (Q0.filter (fun T => q T = q T0)).card ≤ 5 := by
      rw [← hpart.card_eq Q0 hQ0_mem]; exact Finset.card_filter_le _ _
    have hcard_ne : (Q0.filter (fun T => q T ≠ q T0)).card = 5 - (Q0.filter (fun T => q T = q T0)).card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Q0) (fun T => q T = q T0)
      rw [hpart.card_eq Q0 hQ0_mem] at h1; exact Nat.eq_sub_of_add_eq' h1
    calc ∑ u ∈ Q0.filter (fun T => q T ≠ q T0), d u vQ
        ≤ ∑ _u ∈ Q0.filter (fun T => q T ≠ q T0), (1 : ℝ) :=
          Finset.sum_le_sum fun u _ => hd_Cq ▸ dist_le_Cq hd u vQ
      _ = ((Q0.filter (fun T => q T ≠ q T0)).card : ℝ) := by simp
      _ = (5 : ℝ) - ((Q0.filter (fun T => q T = q T0)).card : ℝ) := by rw [hcard_ne, Nat.cast_sub hle_c]; norm_num
  have hlt3 : (Q0.filter (fun T => q T = q T0)).card < 3 := by
    have : ((Q0.filter (fun T => q T = q T0)).card : ℝ) < 3 := by linarith
    exact_mod_cast this
  exact ⟨hge1, by omega⟩

/-- **Theorem 8.48(i) (`Theorem_Ks_J73Full`)**. -/
theorem _root_.CapsetPaper.PartII.theorem_ks_J73Full : Theorem_Ks_J73Full := by
  classical
  obtain ⟨hSDP, hKM⟩ := j73_SDP_and_kappaM_eq
  have hK_le_KP : kappa (johnson3 7) ≤ kappaP (johnson3 7) :=
    kappaOver_le_of (johnson3 7) IsCAT0Config
      (fun _ ⟨_, _, _, x, hx⟩ => ⟨fun u => by rw [hx, dist_self], fun u v => by rw [hx, hx, dist_comm],
        fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _⟩)
      (kappaOver_nonneg_of (johnson3 7) (fun d => IsPseudometric d ∧ IsPtolemaic d) fun _ h => h.1)
      fun _ ⟨Y, _, hY, x, hx⟩ => edgeSum_le_kappaOver_of (johnson3 7) (fun d => IsPseudometric d ∧ IsPtolemaic d)
        (fun _ h => h.1)
        ⟨⟨fun u => by rw [hx, dist_self], fun u v => by rw [hx, hx, dist_comm],
          fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _⟩,
         fun a b c e => by simp only [hx]; exact Geom.cat0_Ptolemaic Y hY (x a) (x b) (x c) (x e)⟩
  have hKP_le : kappaP (johnson3 7) ≤ 525 / 4 := hKM ▸ kappaP_le_kappaM_direct (johnson3 7)
  -- Show `kappaP (johnson3 7) ≠ 525 / 4` by compactness + `proposition_ks_LK6Rigidity` on all 7 stars `S_a`!
  have hKP_ne : kappaP (johnson3 7) ≠ 525 / 4 := by
    intro hKP_eq
    let clsP : (J73V → J73V → ℝ) → Prop := fun d => IsPseudometric d ∧ IsPtolemaic d
    have hclsP_scale : ∀ (d : J73V → J73V → ℝ) (c : ℝ), clsP d → 0 < c → clsP (fun u v => c * d u v) := by
      rintro d c ⟨hpm, hpt⟩ hc
      refine ⟨⟨fun u => by simp [hpm.self_eq_zero], fun u v => by rw [hpm.symm],
        fun u v w => by have := hpm.triangle u v w; nlinarith⟩, fun a b c' e => ?_⟩
      have h := hpt a b c' e; nlinarith [sq_pos_of_pos hc]
    obtain ⟨ds, hds_cls, hds_Cq, hds_tend⟩ :=
      exists_max_seq_of_kappaOver_eq (johnson3 7) clsP (fun _ h => h.1) hclsP_scale (by norm_num : (0 : ℝ) < 525 / 4) hKP_eq
    -- Extract a convergent maximizer `d : J73V → J73V → ℝ` in `[0, 1]^{35×35}`!
    have hmem : ∀ n, ds n ∈ Set.pi Set.univ (fun _ : J73V => Set.pi Set.univ (fun _ : J73V => Icc (0 : ℝ) 1)) :=
      fun n u _ v _ => ⟨(hds_cls n).1.nonneg u v, hds_Cq n ▸ dist_le_Cq (hds_cls n).1 u v⟩
    have hcomp : IsCompact (Set.pi Set.univ (fun _ : J73V => Set.pi Set.univ (fun _ : J73V => Icc (0 : ℝ) 1))) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨d, -, φ, hφ, htend⟩ := hcomp.tendsto_subseq hmem
    have hpt_t : ∀ u v : J73V, Tendsto (fun n => ds (φ n) u v) atTop (nhds (d u v)) := fun u v =>
      ((continuous_apply v).comp (continuous_apply u : Continuous (fun f : J73V → J73V → ℝ => f u))).continuousAt.tendsto.comp htend
    have hd : IsPseudometric d :=
      ⟨fun u => tendsto_nhds_unique (hpt_t u u) (by
          have h0 : (fun n => ds (φ n) u u) = fun _ => 0 := funext fun n => (hds_cls (φ n)).1.self_eq_zero u
          rw [h0]; exact tendsto_const_nhds),
       fun u v => tendsto_nhds_unique (hpt_t u v) (by
          have hs : (fun n => ds (φ n) u v) = fun n => ds (φ n) v u := funext fun n => (hds_cls (φ n)).1.symm u v
          rw [hs]; exact hpt_t v u),
       fun u v w => le_of_tendsto_of_tendsto (hpt_t u w) ((hpt_t u v).add (hpt_t v w))
         (Eventually.of_forall fun n => (hds_cls (φ n)).1.triangle u v w)⟩
    have hpt : IsPtolemaic d := fun a b c e =>
      le_of_tendsto_of_tendsto ((hpt_t a b).mul (hpt_t c e))
        (((hpt_t a c).mul (hpt_t b e)).add ((hpt_t a e).mul (hpt_t b c)))
        (Eventually.of_forall fun n => (hds_cls (φ n)).2 a b c e)
    have hd_Cq : Cq d = 1 :=
      tendsto_nhds_unique (tendsto_Cq_of_tendsto hpt_t) (by
        have h1 : (fun n => Cq (ds (φ n))) = fun _ => 1 := funext fun n => hds_Cq (φ n)
        rw [h1]; exact tendsto_const_nhds)
    have hd_ES : edgeSum (johnson3 7) d = 525 / 4 :=
      tendsto_nhds_unique (tendsto_edgeSum_of_tendsto (johnson3 7) hpt_t) (hds_tend.comp hφ.tendsto_atTop)
    -- Every pair-clique `K_{ab}` (`Q ∈ johnsonCliques 7`) has exact edge sum `25 / 4`!
    obtain ⟨hpart, hcard⟩ := j73_cliquePartition
    have hQ_le : ∀ Q ∈ johnsonCliques 7,
        ∑ p ∈ triEdges Q, Sym2.lift ⟨fun u v => (d u v + d v u) / 2, fun _ _ => by ring⟩ p ≤ 25 / 4 := fun Q hQ => by
      have h1 := clique_edgeSum_le hd Q
      rw [hpart.card_eq Q hQ, hd_Cq] at h1; norm_num at h1; exact h1
    have hQ_sum : ∑ Q ∈ johnsonCliques 7,
        ∑ p ∈ triEdges Q, Sym2.lift ⟨fun u v => (d u v + d v u) / 2, fun _ _ => by ring⟩ p = 525 / 4 := by
      rw [← sum_edgeFinset_clique hpart]; exact hd_ES
    have hQ_eq : ∀ Q ∈ johnsonCliques 7,
        ∑ p ∈ triEdges Q, Sym2.lift ⟨fun u v => (d u v + d v u) / 2, fun _ _ => by ring⟩ p = 25 / 4 := by
      intro Q hQ
      have hsum0 : ∑ Q' ∈ johnsonCliques 7,
          (25 / 4 - ∑ p ∈ triEdges Q', Sym2.lift ⟨fun u v => (d u v + d v u) / 2, fun _ _ => by ring⟩ p) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hQ_sum]; norm_num
      have hle0 : 25 / 4 - ∑ p ∈ triEdges Q, Sym2.lift ⟨fun u v => (d u v + d v u) / 2, fun _ _ => by ring⟩ p ≤ 0 := by
        have h := Finset.single_le_sum (fun Q' hQ' => sub_nonneg.mpr (hQ_le Q' hQ')) hQ; rwa [hsum0] at h
      linarith [hQ_le Q hQ]
    -- Metric quotient `Q := Quotient (pseudoEquiv d hd)` of `J73V`
    let Q := Quotient (pseudoEquiv d hd)
    let q : J73V → Q := Quotient.mk (pseudoEquiv d hd)
    let imgQ : Finset Q := Finset.univ.image q
    have hstar_a := j73_star_mult_eq hd hpt hd_Cq hQ_eq
    -- Link ANY two pair-cliques `Q₁, Q₂ ∈ johnsonCliques 7` via `hstar_a`!
    have hall_eq : ∀ Q₁ ∈ johnsonCliques 7, ∀ Q₂ ∈ johnsonCliques 7, ∀ x ∈ imgQ,
        (Q₁.filter (fun T => q T = x)).card = (Q₂.filter (fun T => q T = x)).card := by
      intro Q₁ hQ₁ Q₂ hQ₂ x hx
      obtain ⟨P₁, hP₁, rfl⟩ := Finset.mem_image.mp hQ₁
      obtain ⟨P₂, hP₂, rfl⟩ := Finset.mem_image.mp hQ₂
      obtain ⟨a₁, b₁, hab₁, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP₁).2
      obtain ⟨a₂, b₂, hab₂, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP₂).2
      by_cases h1 : a₁ = a₂
      · subst h1; exact hstar_a a₁ b₁ b₂ hab₁.symm hab₂.symm x hx
      · have hstep1 := hstar_a a₁ b₁ a₂ hab₁.symm (Ne.symm h1) x hx
        have hswap : ({a₁, a₂} : Finset (Fin 7)) = {a₂, a₁} := Finset.pair_comm a₁ a₂
        have hstep2 := hstar_a a₂ a₁ b₂ h1 hab₂.symm x hx
        rw [hswap] at hstep1; exact hstep1.trans hstep2
    let Q0 := pairClique 7 {0, 1}
    have hQ0_mem : Q0 ∈ johnsonCliques 7 :=
      Finset.mem_image.mpr ⟨{0, 1}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩, rfl⟩
    have hkx_12 := j73_pairClique_mult_12 hd hd_Cq hpart hQ_eq hall_eq
    -- Coarsen `imgQ` via `greedy_three_bin_coarsening` to `HasConstBalanced3Profile (johnsonCliques 7) 5`, contradiction!
    let eQ : imgQ ≃ Fin imgQ.card := Fintype.equivFinOfCardEq (Fintype.card_coe imgQ)
    let φQ : J73V → Fin imgQ.card := fun T => eQ ⟨q T, Finset.mem_image_of_mem q (Finset.mem_univ T)⟩
    let k : Fin imgQ.card → ℕ := fun i => (Q0.filter (fun T => q T = (eQ.symm i).1)).card
    have hsum_k : ∑ i : Fin imgQ.card, k i = 5 := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := Q0) (t := imgQ) (f := q)
        (fun T _ => Finset.mem_image_of_mem q (Finset.mem_univ T))
      rw [hpart.card_eq Q0 hQ0_mem] at h1
      have h2 : ∑ i : Fin imgQ.card, k i = ∑ x ∈ imgQ, (Q0.filter (fun T => q T = x)).card := by
        rw [← Finset.sum_coe_sort imgQ, ← Equiv.sum_comp eQ.symm]
      rw [h2]; exact h1.symm
    obtain ⟨assign, hassign⟩ := greedy_three_bin_coarsening ⟨2, rfl⟩ k hsum_k
      (fun i => (hkx_12 (eQ.symm i).1 (eQ.symm i).2).2)
    apply j73_not_balanced3Profile
    refine ⟨fun T => assign (φQ T),
      fun c => ∑ i ∈ Finset.univ.filter (fun i => assign i = c), k i, hassign, fun Q' hQ' c => ?_⟩
    unfold profileOf
    have hfib := Finset.card_eq_sum_card_fiberwise (s := Q'.filter (fun T => assign (φQ T) = c))
      (t := Finset.univ.filter (fun i : Fin imgQ.card => assign i = c)) (f := φQ)
      (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT).2⟩)
    rw [hfib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hsub : (Q'.filter fun T => assign (φQ T) = c).filter (fun T => φQ T = i) =
        Q'.filter (fun T => q T = (eQ.symm i).1) := by
      ext T; simp only [Finset.mem_filter, φQ]
      constructor
      · rintro ⟨⟨hTQ', _⟩, hφ⟩; exact ⟨hTQ', congrArg Subtype.val ((eQ.eq_symm_apply).mpr hφ)⟩
      · rintro ⟨hTQ', hqT⟩
        have hφ : eQ ⟨q T, Finset.mem_image_of_mem q (Finset.mem_univ T)⟩ = i :=
          (eQ.eq_symm_apply).mp (Subtype.ext hqT)
        exact ⟨⟨hTQ', hφ ▸ (Finset.mem_filter.mp hi).2⟩, hφ⟩
    rw [hsub]
    exact hall_eq Q' hQ' Q0 hQ0_mem (eQ.symm i).1 (eQ.symm i).2
  exact ⟨j73_L_ge_648_div_5, hK_le_KP, lt_of_le_of_ne hKP_le hKP_ne, hSDP, hKM⟩

/-- **Theorem 8.48(ii) (`Theorem_Ks_J73Full_tau`)**, parameterized by `Proposition_8_4.{u}`
(package 2.4's `CapsetPaper.prop_8_4.{u}`). -/
theorem _root_.CapsetPaper.PartII.theorem_ks_J73Full_tau_of.{u} (h84 : Proposition_8_4.{u}) :
    Theorem_Ks_J73Full_tau.{u} := by
  intro K _ hcalc hgeod hcat hzhou
  have htau_le : tau K (johnson3 7) ≤ kappa (johnson3 7) :=
    h84.1 K hcalc hgeod hcat hzhou J73V (johnson3 7)
  obtain ⟨_, hK_le_KP, hKP_lt, _, _⟩ := theorem_ks_J73Full
  exact lt_of_le_of_lt (htau_le.trans hK_le_KP) hKP_lt

end

end CapsetPaper.PartII.KsDecomp
