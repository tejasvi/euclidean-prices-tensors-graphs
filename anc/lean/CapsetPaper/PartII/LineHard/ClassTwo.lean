module

public import CapsetPaper.PartII.LineHard.EulerPetersen

/-!
# Corollary 8.21(c): class-two `r`-regular graphs for every `r ≥ 4`

Constructs, for every `r ≥ 4`, an explicit finite nonempty `r`-regular graph `X` of class two
(`¬ X.lineGraph.Colorable r`) whose line graph still attains
`L = κ = κ_P = κ_m = SDP = τ = |V(X)| r² / 4`:
* `not_colorable_of_odd_cut`: unified parity obstruction — if `X` is `r`-regular and `A ⊆ V(X)`
  has odd cardinality with fewer than `r` edges crossing `(A, Aᶜ)`, then `¬ X.lineGraph.Colorable r`.
* `r % 4 = 0`: `K_{r+1}` (`A = univ`, `0` crossing edges).
* `r % 4 = 2` (`r ≥ 6`): two copies of `K_{r+1} - e` joined by `2` edges (`A` = one half, `2 < r`
  crossing edges; connected with `r (r + 1)` even edges).
* `Odd r` (`r ≥ 5`): two copies of `K_{r+2}` minus path `0 - 1 - 2` and `(r - 1)/2` disjoint edges,
  joined by `1` bridge edge (`A` = one half of odd size `r + 2`, `1 < r` crossing edges), with an
  explicit perfect matching `M` (giving `r % 4 = 1` directly, and for `r % 4 = 3` combined with a
  `2`-factor of `X - M` from `exists_two_factor` to form a `3`-factor).
-/

@[expose] public section

namespace CapsetPaper.PartII.LineHard

open Finset CapsetPaper CapsetPaper.PartII CapsetPaper.PartII.Clique

universe u

/-! ## Unified odd-cut obstruction to `r`-edge-colourability -/

/-- If `X` is `r`-regular and `A : Finset W` has odd cardinality with strictly fewer than `r` edges
crossing `(A, Aᶜ)`, then `X` is of class two (`¬ X.lineGraph.Colorable r`). -/
theorem not_colorable_of_odd_cut {W : Type} [Fintype W] [DecidableEq W]
    (X : SimpleGraph W) [DecidableRel X.Adj] {r : ℕ} (hreg : X.IsRegularOfDegree r)
    (A : Finset W) (hodd : Odd A.card)
    (hcut : (Finset.univ.filter (fun e : X.edgeSet => ∃ u ∈ A, ∃ v ∉ A, e.1 = s(u, v))).card < r) :
    ¬ X.lineGraph.Colorable r := by
  classical
  rintro ⟨c⟩
  -- For every colour `k : Fin r`, `E_k` is a matching covering every vertex of `W`
  have hcover_one : ∀ (k : Fin r) (v : W),
      (Finset.univ.filter (fun e : X.edgeSet => v ∈ e.1 ∧ c e = k)).card = 1 := by
    intro k v
    let sv : Finset X.edgeSet := (X.incidenceFinset v).subtype (· ∈ X.edgeSet)
    have hmem_sv : ∀ e : X.edgeSet, e ∈ sv ↔ v ∈ e.1 := fun e => by
      simp [sv, SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, e.2]
    have hcard_sv : sv.card = r := by
      change ((X.incidenceFinset v).subtype (· ∈ X.edgeSet)).card = r
      rw [Finset.card_subtype, Finset.filter_true_of_mem
        (fun e he => X.incidenceSet_subset v (SimpleGraph.mem_incidenceFinset.mp he)),
        SimpleGraph.card_incidenceFinset_eq_degree, hreg.degree_eq]
    have hinj : Set.InjOn c (sv : Set X.edgeSet) := by
      intro e₁ he₁ e₂ he₂ heq
      by_contra hne
      have hadj : X.lineGraph.Adj e₁ e₂ :=
        SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, v, (hmem_sv e₁).mp he₁, (hmem_sv e₂).mp he₂⟩
      exact c.valid hadj heq
    have hsurj : sv.image c = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, hcard_sv, Fintype.card_fin])
    obtain ⟨e₀, he₀, hce₀⟩ := Finset.mem_image.mp (hsurj ▸ Finset.mem_univ k)
    have hfilt : Finset.univ.filter (fun e : X.edgeSet => v ∈ e.1 ∧ c e = k) = {e₀} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hv, hc⟩ => hinj ((hmem_sv e).mpr hv) he₀ (hc.trans hce₀.symm),
             fun h => h ▸ ⟨(hmem_sv e₀).mp he₀, hce₀⟩⟩
    rw [hfilt, Finset.card_singleton]
  -- For every colour `k : Fin r`, at least one edge of colour `k` crosses `(A, Aᶜ)`
  have hcross_pos : ∀ k : Fin r,
      1 ≤ (Finset.univ.filter (fun e : X.edgeSet =>
        c e = k ∧ ∃ u ∈ A, ∃ v ∉ A, e.1 = s(u, v))).card := by
    intro k
    let Ek : Finset X.edgeSet := Finset.univ.filter (fun e : X.edgeSet => c e = k)
    have hsumA : A.card = ∑ e ∈ Ek, (A.filter (fun v => v ∈ e.1)).card := by
      have h1 : A.card = ∑ v ∈ A, (Ek.filter (fun e => v ∈ e.1)).card := by
        trans ∑ _v ∈ A, 1
        · simp
        · refine Finset.sum_congr rfl fun v _ => ?_
          rw [← hcover_one k v]
          congr 1; ext e; simp [Ek, and_comm]
      rw [h1]
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    -- Split `Ek` into edges with 1 endpoint in `A` (crossing) vs 0 or 2 endpoints in `A` (even)
    have hdeg_e : ∀ e ∈ Ek,
        (A.filter (fun v => v ∈ e.1)).card =
          if (∃ u ∈ A, ∃ v ∉ A, e.1 = s(u, v)) then 1
          else if (∀ v ∈ e.1, v ∈ A) then 2 else 0 := by
      intro e _
      obtain ⟨s, hs⟩ := e
      induction s using Sym2.ind with
      | h a b =>
        have hab : a ≠ b := hs.ne
        by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
        · have hno : ¬ ∃ u ∈ A, ∃ v ∉ A, s(a, b) = s(u, v) := by
            rintro ⟨u, _, v, hv, heq⟩; rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hv ‹_›
          have hall : ∀ v ∈ s(a, b), v ∈ A := fun v hv => by
            simp only [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption
          have hf : A.filter (fun v => v ∈ s(a, b)) = {a, b} := by
            ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
          rw [ite_eq_right hno, ite_eq_left hall, hf, Finset.card_pair hab]
        · have hyes : ∃ u ∈ A, ∃ v ∉ A, s(a, b) = s(u, v) := ⟨a, ha, b, hb, rfl⟩
          have hf : A.filter (fun v => v ∈ s(a, b)) = {a} := by
            ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
            exact ⟨fun ⟨hv, h⟩ => h.elim id (fun h' => absurd (h' ▸ hv) hb), fun h => by subst h; exact ⟨ha, Or.inl rfl⟩⟩
          rw [ite_eq_left hyes, hf, Finset.card_singleton]
        · have hyes : ∃ u ∈ A, ∃ v ∉ A, s(a, b) = s(u, v) := ⟨b, hb, a, ha, Sym2.eq_swap⟩
          have hf : A.filter (fun v => v ∈ s(a, b)) = {b} := by
            ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
            exact ⟨fun ⟨hv, h⟩ => h.elim (fun h' => absurd (h' ▸ hv) ha) id, fun h => by subst h; exact ⟨hb, Or.inr rfl⟩⟩
          rw [ite_eq_left hyes, hf, Finset.card_singleton]
        · have hno : ¬ ∃ u ∈ A, ∃ v ∉ A, s(a, b) = s(u, v) := by
            rintro ⟨u, hu, _, _, heq⟩; rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ha hu; exact hb hu]
          have hno2 : ¬ ∀ v ∈ s(a, b), v ∈ A := fun hall => ha (hall a (by simp))
          have hf : A.filter (fun v => v ∈ s(a, b)) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
            obtain ⟨hvA, hvs⟩ := Finset.mem_filter.mp hv
            simp only [Sym2.mem_iff] at hvs; rcases hvs with rfl | rfl <;> contradiction
          rw [ite_eq_right hno, ite_eq_right hno2, hf, Finset.card_empty]
    by_contra h0
    have hnone : ∀ e ∈ Ek, ¬ (∃ u ∈ A, ∃ v ∉ A, e.1 = s(u, v)) := fun e he hcr => by
      have hm : e ∈ Finset.univ.filter (fun e : X.edgeSet => c e = k ∧ ∃ u ∈ A, ∃ v ∉ A, e.1 = s(u, v)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2, hcr⟩
      have hpos := Finset.card_pos.mpr ⟨e, hm⟩
      omega
    have hevA : Even A.card := by
      rw [hsumA]
      have h2 : ∑ e ∈ Ek, (A.filter (fun v => v ∈ e.1)).card =
          2 * (Ek.filter (fun e => ∀ v ∈ e.1, v ∈ A)).card := by
        rw [Finset.card_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [hdeg_e e he, ite_eq_right (hnone e he)]
        split_ifs <;> ring
      rw [h2]; exact even_two_mul _
    exact (Nat.not_even_iff_odd.mpr hodd) hevA
  -- Summing `hcross_pos` over `k : Fin r` contradicts `hcut`
  have hge : r ≤ (Finset.univ.filter (fun e : X.edgeSet => ∃ u ∈ A, ∃ v ∉ A, e.1 = s(u, v))).card := by
    have hpart : (Finset.univ.filter (fun e : X.edgeSet => ∃ u ∈ A, ∃ v ∉ A, e.1 = s(u, v))).card =
        ∑ k : Fin r, (Finset.univ.filter (fun e : X.edgeSet =>
          c e = k ∧ ∃ u ∈ A, ∃ v ∉ A, e.1 = s(u, v))).card := by
      rw [Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) (fun _ => 1)]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; ext e; simp [and_comm]
    rw [hpart]
    calc r = ∑ _k : Fin r, 1 := by simp
      _ ≤ ∑ k : Fin r, _ := Finset.sum_le_sum fun k _ => hcross_pos k
  omega

/-! ## Transporting regularity, non-colourability, and `IsDFactor` / `EveryComponentEvenEdges` across `W ≃ Fin n` -/

theorem transport_iso_line {W : Type} [Fintype W] [DecidableEq W]
    (X : SimpleGraph W) [DecidableRel X.Adj] (r : ℕ) (hreg : X.IsRegularOfDegree r)
    (hnc : ¬ X.lineGraph.Colorable r) :
    ∃ (n : ℕ) (Y : SimpleGraph (Fin n)) (_ : DecidableRel Y.Adj) (_ : DecidableRel Y.lineGraph.Adj),
      n = Fintype.card W ∧ Nonempty (X ≃g Y) ∧ Y.IsRegularOfDegree r ∧ ¬ Y.lineGraph.Colorable r := by
  classical
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let Y : SimpleGraph (Fin (Fintype.card W)) := X.map e.toEmbedding
  have hiso : X ≃g Y := SimpleGraph.Iso.map e X
  have hY_reg : Y.IsRegularOfDegree r := fun v => by
    have h1 := hiso.degree_eq (hiso.symm v)
    rw [hiso.apply_symm_apply, hreg.degree_eq] at h1
    exact h1
  have hY_nc : ¬ Y.lineGraph.Colorable r := by
    rintro ⟨c⟩
    have hLiso : X.lineGraph ≃g Y.lineGraph := SimpleGraph.Iso.lineGraph hiso
    exact hnc ⟨c.comp hLiso.toHom⟩
  exact ⟨Fintype.card W, Y, inferInstance, inferInstance, rfl, ⟨hiso⟩, hY_reg, hY_nc⟩

/-! ## Construction 1: `r % 4 = 2` (`r ≥ 6`) — two copies of `K_{r+1} - e` joined by 2 edges -/

/-- Two copies of `K_{r+1}` minus `{0, 1}` joined by `(false, 0) ∼ (true, 0)` and
`(false, 1) ∼ (true, 1)` on `Bool × Fin (r + 1)`. -/
def classTwoMod2 (r : ℕ) (_hr : 2 ≤ r) : SimpleGraph (Bool × Fin (r + 1)) where
  Adj a b :=
    (a.1 = b.1 ∧ a.2 ≠ b.2 ∧ ¬ (a.2.1 = 0 ∧ b.2.1 = 1) ∧ ¬ (a.2.1 = 1 ∧ b.2.1 = 0)) ∨
    (a.1 ≠ b.1 ∧ a.2 = b.2 ∧ (a.2.1 = 0 ∨ a.2.1 = 1))
  symm := ⟨fun a b h => by
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm, fun ⟨ha, hb⟩ => h4 ⟨hb, ha⟩, fun ⟨ha, hb⟩ => h3 ⟨hb, ha⟩⟩
    · exact Or.inr ⟨h1.symm, h2.symm, h2 ▸ h3⟩⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨_, hne, _⟩ | ⟨hne, _⟩ <;> exact hne rfl⟩

instance (r : ℕ) (hr : 2 ≤ r) : DecidableRel (classTwoMod2 r hr).Adj := by
  intro a b; unfold classTwoMod2; dsimp only; infer_instance

theorem classTwoMod2_regular {r : ℕ} (hr : 2 ≤ r) :
    (classTwoMod2 r hr).IsRegularOfDegree r := by
  intro ⟨s, i⟩
  change ((classTwoMod2 r hr).neighborFinset (s, i)).card = r
  by_cases hi0 : i.1 = 0
  · let j1 : Fin (r + 1) := ⟨1, by omega⟩
    have hN : (classTwoMod2 r hr).neighborFinset (s, i) =
        insert (!s, i) (((Finset.univ.erase i).erase j1).image (fun j => (s, j))) := by
      ext ⟨t, j⟩
      rw [SimpleGraph.mem_neighborFinset]
      simp only [classTwoMod2, Finset.mem_insert, Finset.mem_image,
        Finset.mem_erase, Finset.mem_univ, and_true, Prod.mk.injEq]
      constructor
      · rintro (⟨hst, hij, h01, _⟩ | ⟨hst, hij, _⟩)
        · refine Or.inr ⟨j, ⟨?_, hij.symm⟩, hst, rfl⟩
          intro hj1; exact h01 ⟨hi0, by rw [hj1]⟩
        · exact Or.inl ⟨by cases s <;> cases t <;> simp_all, hij.symm⟩
      · rintro (⟨rfl, rfl⟩ | ⟨j', ⟨hj1, hji⟩, rfl, rfl⟩)
        · exact Or.inr ⟨by cases s <;> decide, rfl, Or.inl hi0⟩
        · exact Or.inl ⟨rfl, hji.symm, fun ⟨_, hj1'⟩ => hj1 (Fin.ext hj1'), fun ⟨h1, _⟩ => by omega⟩
    have hnot : (!s, i) ∉ (((Finset.univ.erase i).erase j1).image (fun j => (s, j))) := by
      simp only [Finset.mem_image, Prod.mk.injEq]; rintro ⟨_, _, hs, _⟩; cases s <;> simp at hs
    have hj1_mem : j1 ∈ (Finset.univ : Finset (Fin (r + 1))).erase i :=
      Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp [j1] at this; omega, Finset.mem_univ _⟩
    rw [hN, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_erase_of_mem hj1_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  · by_cases hi1 : i.1 = 1
    · let j0 : Fin (r + 1) := ⟨0, by omega⟩
      have hN : (classTwoMod2 r hr).neighborFinset (s, i) =
          insert (!s, i) (((Finset.univ.erase i).erase j0).image (fun j => (s, j))) := by
        ext ⟨t, j⟩
        rw [SimpleGraph.mem_neighborFinset]
        simp only [classTwoMod2, Finset.mem_insert, Finset.mem_image,
          Finset.mem_erase, Finset.mem_univ, and_true, Prod.mk.injEq]
        constructor
        · rintro (⟨hst, hij, _, h10⟩ | ⟨hst, hij, _⟩)
          · refine Or.inr ⟨j, ⟨?_, hij.symm⟩, hst, rfl⟩
            intro hj0; exact h10 ⟨hi1, by rw [hj0]⟩
          · exact Or.inl ⟨by cases s <;> cases t <;> simp_all, hij.symm⟩
        · rintro (⟨rfl, rfl⟩ | ⟨j', ⟨hj0, hji⟩, rfl, rfl⟩)
          · exact Or.inr ⟨by cases s <;> decide, rfl, Or.inr hi1⟩
          · exact Or.inl ⟨rfl, hji.symm, fun ⟨h0, _⟩ => by omega, fun ⟨_, hj0'⟩ => hj0 (Fin.ext hj0')⟩
      have hnot : (!s, i) ∉ (((Finset.univ.erase i).erase j0).image (fun j => (s, j))) := by
        simp only [Finset.mem_image, Prod.mk.injEq]; rintro ⟨_, _, hs, _⟩; cases s <;> simp at hs
      have hj0_mem : j0 ∈ (Finset.univ : Finset (Fin (r + 1))).erase i :=
        Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp [j0] at this; omega, Finset.mem_univ _⟩
      rw [hN, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_erase_of_mem hj0_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    · have hN : (classTwoMod2 r hr).neighborFinset (s, i) =
          (Finset.univ.erase i).image (fun j => (s, j)) := by
        ext ⟨t, j⟩
        rw [SimpleGraph.mem_neighborFinset]
        simp only [classTwoMod2, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, and_true, Prod.mk.injEq]
        constructor
        · rintro (⟨hst, hij, _⟩ | ⟨_, _, h01⟩)
          · exact ⟨j, hij.symm, hst, rfl⟩
          · exact absurd h01 (by rintro (h | h) <;> contradiction)
        · rintro ⟨j', hji, rfl, rfl⟩
          exact Or.inl ⟨rfl, hji.symm, fun ⟨h, _⟩ => hi0 h, fun ⟨h, _⟩ => hi1 h⟩
      rw [hN, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega

theorem classTwoMod2_evenEdges {r : ℕ} (hr : 6 ≤ r) (heven : Even r) :
    EveryComponentEvenEdges (classTwoMod2 r (by omega)) := by
  classical
  have hconn : ∀ a b : Bool × Fin (r + 1), (classTwoMod2 r (by omega)).Reachable a b := by
    let z0 : Fin (r + 1) := ⟨0, by omega⟩
    let z2 : Fin (r + 1) := ⟨2, by omega⟩
    have hto0 : ∀ (s : Bool) (i : Fin (r + 1)), (classTwoMod2 r (by omega)).Reachable (s, i) (s, z0) := by
      intro s i
      by_cases hi0 : i = z0
      · subst hi0; exact SimpleGraph.Reachable.refl _
      · by_cases hi1 : i.1 = 1
        · have h12 : (classTwoMod2 r (by omega)).Adj (s, i) (s, z2) :=
            Or.inl ⟨rfl, fun h => by have := congrArg Fin.val h; simp [z2] at this; omega,
              by simp [z2], by simp [z2]⟩
          have h20 : (classTwoMod2 r (by omega)).Adj (s, z2) (s, z0) :=
            Or.inl ⟨rfl, fun h => by have := congrArg Fin.val h; simp [z0, z2] at this,
              by simp [z2], by simp [z2]⟩
          exact h12.reachable.trans h20.reachable
        · have hadj : (classTwoMod2 r (by omega)).Adj (s, i) (s, z0) :=
            Or.inl ⟨rfl, hi0, fun ⟨h, _⟩ => hi0 (Fin.ext h), fun ⟨h, _⟩ => hi1 h⟩
          exact hadj.reachable
    intro ⟨s, i⟩ ⟨t, j⟩
    have h1 := hto0 s i
    have h2 := (hto0 t j).symm
    by_cases hst : s = t
    · subst hst; exact h1.trans h2
    · have hbr : (classTwoMod2 r (by omega)).Adj (s, z0) (t, z0) :=
        Or.inr ⟨hst, rfl, Or.inl rfl⟩
      exact h1.trans (hbr.reachable.trans h2)
  intro u
  have hall : (classTwoMod2 r (by omega)).edgeFinset.filter
      (fun e => ∃ v ∈ e, (classTwoMod2 r (by omega)).Reachable u v) =
      (classTwoMod2 r (by omega)).edgeFinset := by
    refine Finset.filter_true_of_mem fun e _ => ?_
    induction e using Sym2.ind with | h a _ => exact ⟨a, by simp, hconn u a⟩
  rw [hall]
  have hhand := (classTwoMod2 r (by omega)).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Bool × Fin (r + 1), (classTwoMod2 r (by omega)).degree v = 2 * (r + 1) * r := by
    trans ∑ _v : Bool × Fin (r + 1), r
    · exact Finset.sum_congr rfl fun v _ => (classTwoMod2_regular (by omega)).degree_eq v
    · simp [Finset.sum_const, smul_eq_mul]
  have h2E : 2 * (classTwoMod2 r (by omega)).edgeFinset.card = 2 * (r + 1) * r := hhand.symm.trans hdeg
  obtain ⟨m, rfl⟩ := heven
  have hcard : (classTwoMod2 (m + m) (by omega)).edgeFinset.card = (m + m + 1) * m + (m + m + 1) * m := by
    linarith
  exact ⟨(m + m + 1) * m, hcard⟩

theorem classTwoMod2_not_colorable {r : ℕ} (hr : 6 ≤ r) (heven : Even r) :
    ¬ (classTwoMod2 r (by omega)).lineGraph.Colorable r := by
  let A : Finset (Bool × Fin (r + 1)) := Finset.univ.filter (fun p => p.1 = false)
  have hAcard : A.card = r + 1 := by
    have hbij : A = Finset.univ.image (fun i : Fin (r + 1) => (false, i)) := by
      ext ⟨s, i⟩; cases s <;> simp [A]
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_univ, Fintype.card_fin]
  have hAodd : Odd A.card := by rw [hAcard]; obtain ⟨m, rfl⟩ := heven; exact ⟨m, by omega⟩
  have hcut : (Finset.univ.filter (fun e : (classTwoMod2 r (by omega)).edgeSet =>
      ∃ u ∈ A, ∃ v ∉ A, e.1 = s(u, v))).card < r := by
    let z0 : Fin (r + 1) := ⟨0, by omega⟩
    let z1 : Fin (r + 1) := ⟨1, by omega⟩
    have hsub : (Finset.univ.filter (fun e : (classTwoMod2 r (by omega)).edgeSet =>
        ∃ u ∈ A, ∃ v ∉ A, e.1 = s(u, v))).image Subtype.val ⊆
        {s((false, z0), (true, z0)), s((false, z1), (true, z1))} := by
      intro s hs
      obtain ⟨⟨e, he⟩, hmem, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨u, huA, v, hvA, heuv⟩ := (Finset.mem_filter.mp hmem).2
      have hu : u.1 = false := (Finset.mem_filter.mp huA).2
      have hv : v.1 = true := by
        have h : u.1 = false := hu
        have hv' : v.1 ≠ false := fun h' => hvA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
        cases h' : v.1 <;> simp_all
      have hadj : (classTwoMod2 r (by omega)).Adj u v := by
        dsimp only at heuv; rw [heuv] at he; exact he
      rcases hadj with ⟨hst, _⟩ | ⟨_, h2, h01⟩
      · rw [hu, hv] at hst; exact absurd hst (by decide)
      · rw [heuv]
        rcases h01 with h0 | h1
        · have hu_eq : u = (false, z0) := Prod.ext hu (Fin.ext h0)
          have hv_eq : v = (true, z0) := Prod.ext hv (Fin.ext (by rw [← h2]; exact h0))
          rw [hu_eq, hv_eq]; simp
        · have hu_eq : u = (false, z1) := Prod.ext hu (Fin.ext h1)
          have hv_eq : v = (true, z1) := Prod.ext hv (Fin.ext (by rw [← h2]; exact h1))
          rw [hu_eq, hv_eq]; simp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
    have hle2 : ({s((false, z0), (true, z0)), s((false, z1), (true, z1))} :
        Finset (Sym2 (Bool × Fin (r + 1)))).card ≤ 2 := Finset.card_le_two
    omega
  exact not_colorable_of_odd_cut (classTwoMod2 r (by omega)) (classTwoMod2_regular (by omega)) A hAodd hcut

/-! ## Construction 2: `Odd r` (`r ≥ 5`) — two copies of `K_{r+2}` minus path `0-1-2` and `(r-1)/2` edges, joined by 1 bridge -/

/-- The removed edges inside each copy of `K_{r+2}`: `{0, 1}`, `{1, 2}`, and `{2t+3, 2t+4}` for
`0 ≤ t < (r - 1)/2`. -/
def removedOddPair (a b : ℕ) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
  (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
  (3 ≤ a ∧ a % 2 = 1 ∧ b = a + 1) ∨ (3 ≤ b ∧ b % 2 = 1 ∧ a = b + 1)

instance (a b : ℕ) : Decidable (removedOddPair a b) := by
  unfold removedOddPair; infer_instance

/-- Two copies of `K_{r+2}` minus path `0 - 1 - 2` and `(r - 1)/2` disjoint edges, joined by the
single bridge edge `(false, 1) ∼ (true, 1)`. -/
def classTwoOdd (r : ℕ) : SimpleGraph (Bool × Fin (r + 2)) where
  Adj a b :=
    (a.1 = b.1 ∧ a.2 ≠ b.2 ∧ ¬ removedOddPair a.2.1 b.2.1) ∨
    (a.1 ≠ b.1 ∧ a.2.1 = 1 ∧ b.2.1 = 1)
  symm := ⟨fun a b h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine Or.inl ⟨h1.symm, h2.symm, fun hr => h3 ?_⟩
      unfold removedOddPair at hr ⊢; tauto
    · exact Or.inr ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨_, hne, _⟩ | ⟨hne, _⟩ <;> exact hne rfl⟩

instance (r : ℕ) : DecidableRel (classTwoOdd r).Adj := by
  intro a b; unfold classTwoOdd; dsimp only; infer_instance

theorem classTwoOdd_regular {r : ℕ} (hr : 5 ≤ r) (hodd : Odd r) :
    (classTwoOdd r).IsRegularOfDegree r := by
  intro ⟨s, i⟩
  change ((classTwoOdd r).neighborFinset (s, i)).card = r
  obtain ⟨m, rfl⟩ := hodd
  by_cases hi0 : i.1 = 0
  · let j1 : Fin (2 * m + 1 + 2) := ⟨1, by omega⟩
    have hN : (classTwoOdd (2 * m + 1)).neighborFinset (s, i) =
        ((Finset.univ.erase i).erase j1).image (fun j => (s, j)) := by
      ext ⟨t, j⟩
      rw [SimpleGraph.mem_neighborFinset]
      simp only [classTwoOdd, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true, Prod.mk.injEq]
      constructor
      · rintro (⟨hst, hij, hnr⟩ | ⟨_, h1, _⟩)
        · refine ⟨j, ⟨fun h => hnr ?_, hij.symm⟩, hst, rfl⟩
          left; exact ⟨hi0, by rw [h]⟩
        · omega
      · rintro ⟨j', ⟨hj1, hji⟩, rfl, rfl⟩
        refine Or.inl ⟨rfl, hji.symm, fun hr' => ?_⟩
        unfold removedOddPair at hr'
        rcases hr' with ⟨_, hb⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨_, _, ha⟩
        · exact hj1 (Fin.ext hb)
        all_goals omega
    have hj1_mem : j1 ∈ (Finset.univ : Finset (Fin (2 * m + 1 + 2))).erase i :=
      Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp [j1] at this; omega, Finset.mem_univ _⟩
    rw [hN, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_erase_of_mem hj1_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  · by_cases hi1 : i.1 = 1
    · let j0 : Fin (2 * m + 1 + 2) := ⟨0, by omega⟩
      let j2 : Fin (2 * m + 1 + 2) := ⟨2, by omega⟩
      have hN : (classTwoOdd (2 * m + 1)).neighborFinset (s, i) =
          insert (!s, i) ((((Finset.univ.erase i).erase j0).erase j2).image (fun j => (s, j))) := by
        ext ⟨t, j⟩
        rw [SimpleGraph.mem_neighborFinset]
        simp only [classTwoOdd, Finset.mem_insert, Finset.mem_image,
          Finset.mem_erase, Finset.mem_univ, and_true, Prod.mk.injEq]
        constructor
        · rintro (⟨hst, hij, hnr⟩ | ⟨hst, _, hj1⟩)
          · refine Or.inr ⟨j, ⟨fun h => hnr ?_, fun h => hnr ?_, hij.symm⟩, hst, rfl⟩
            · right; right; left; exact ⟨hi1, by rw [h]⟩
            · right; left; exact ⟨hi1, by rw [h]⟩
          · exact Or.inl ⟨by cases s <;> cases t <;> simp_all, Fin.ext (hj1.trans hi1.symm)⟩
        · rintro (⟨rfl, rfl⟩ | ⟨j', ⟨hj2, hj0, hji⟩, rfl, rfl⟩)
          · exact Or.inr ⟨by cases s <;> decide, hi1, hi1⟩
          · refine Or.inl ⟨rfl, hji.symm, fun hr' => ?_⟩
            unfold removedOddPair at hr'
            rcases hr' with ⟨ha, _⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨_, _, ha⟩
            · omega
            · exact hj0 (Fin.ext hb)
            · exact hj2 (Fin.ext hb)
            all_goals omega
      have hnot : (!s, i) ∉ ((((Finset.univ.erase i).erase j0).erase j2).image (fun j => (s, j))) := by
        simp only [Finset.mem_image, Prod.mk.injEq]; rintro ⟨_, _, hs, _⟩; cases s <;> simp at hs
      have hj0_mem : j0 ∈ (Finset.univ : Finset (Fin (2 * m + 1 + 2))).erase i :=
        Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp [j0] at this; omega, Finset.mem_univ _⟩
      have hj2_mem : j2 ∈ ((Finset.univ : Finset (Fin (2 * m + 1 + 2))).erase i).erase j0 :=
        Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp [j0, j2] at this,
          Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp [j2] at this; omega, Finset.mem_univ _⟩⟩
      rw [hN, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_erase_of_mem hj2_mem, Finset.card_erase_of_mem hj0_mem,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    · by_cases hi2 : i.1 = 2
      · let j1 : Fin (2 * m + 1 + 2) := ⟨1, by omega⟩
        have hN : (classTwoOdd (2 * m + 1)).neighborFinset (s, i) =
            ((Finset.univ.erase i).erase j1).image (fun j => (s, j)) := by
          ext ⟨t, j⟩
          rw [SimpleGraph.mem_neighborFinset]
          simp only [classTwoOdd, Finset.mem_image, Finset.mem_erase,
            Finset.mem_univ, and_true, Prod.mk.injEq]
          constructor
          · rintro (⟨hst, hij, hnr⟩ | ⟨_, h1, _⟩)
            · refine ⟨j, ⟨fun h => hnr ?_, hij.symm⟩, hst, rfl⟩
              right; right; right; left; exact ⟨hi2, by rw [h]⟩
            · omega
          · rintro ⟨j', ⟨hj1, hji⟩, rfl, rfl⟩
            refine Or.inl ⟨rfl, hji.symm, fun hr' => ?_⟩
            unfold removedOddPair at hr'
            rcases hr' with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨_, hb⟩ | ⟨ha, _⟩ | ⟨_, _, ha⟩
            · omega
            · omega
            · omega
            · exact hj1 (Fin.ext hb)
            all_goals omega
        have hj1_mem : j1 ∈ (Finset.univ : Finset (Fin (2 * m + 1 + 2))).erase i :=
          Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp [j1] at this; omega, Finset.mem_univ _⟩
        rw [hN, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_erase_of_mem hj1_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
      · have hi3 : 3 ≤ i.1 := by omega
        have hi_lt : i.1 < 2 * m + 1 + 2 := i.2
        let partner : Fin (2 * m + 1 + 2) :=
          if hpar : i.1 % 2 = 1 then ⟨i.1 + 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
        have hN : (classTwoOdd (2 * m + 1)).neighborFinset (s, i) =
            ((Finset.univ.erase i).erase partner).image (fun j => (s, j)) := by
          ext ⟨t, j⟩
          rw [SimpleGraph.mem_neighborFinset]
          simp only [classTwoOdd, Finset.mem_image, Finset.mem_erase,
            Finset.mem_univ, and_true, Prod.mk.injEq]
          constructor
          · rintro (⟨hst, hij, hnr⟩ | ⟨_, h1, _⟩)
            · refine ⟨j, ⟨fun h => hnr ?_, hij.symm⟩, hst, rfl⟩
              unfold removedOddPair
              by_cases hpar : i.1 % 2 = 1
              · right; right; right; right; left
                refine ⟨hi3, hpar, ?_⟩
                have := congrArg Fin.val h; simp [partner, hpar] at this; exact this
              · right; right; right; right; right
                have := congrArg Fin.val h; simp [partner, hpar] at this
                exact ⟨by omega, by omega, by omega⟩
            · omega
          · rintro ⟨j', ⟨hjp, hji⟩, rfl, rfl⟩
            refine Or.inl ⟨rfl, hji.symm, fun hr' => ?_⟩
            unfold removedOddPair at hr'
            rcases hr' with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨_, hpar, hb⟩ | ⟨hb3, hpar, ha⟩
            · omega
            · omega
            · omega
            · omega
            · exact hjp (Fin.ext (by simp [partner, hpar, hb]))
            · have hnot : ¬ i.1 % 2 = 1 := by omega
              exact hjp (Fin.ext (by simp [partner, hnot]; omega))
        have hp_mem : partner ∈ (Finset.univ : Finset (Fin (2 * m + 1 + 2))).erase i :=
          Finset.mem_erase.mpr ⟨fun h => by
            have := congrArg Fin.val h
            by_cases hpar : i.1 % 2 = 1
            · simp [partner, hpar] at this
            · simp [partner, hpar] at this; omega,
            Finset.mem_univ _⟩
        rw [hN, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_erase_of_mem hp_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega

/-- Index involution on `{0, ..., r + 1}` for the perfect matching of `classTwoOdd r` (`r ≥ 5` odd):
fixes `1` (paired across halves), swaps `0 ↔ 2`, `3 ↔ r + 1`, and `2t + 4 ↔ 2t + 5`. -/
def classTwoOddMatchVal (r n : ℕ) : ℕ :=
  if n = 1 then 1
  else if n = 0 then 2
  else if n = 2 then 0
  else if n = 3 then r + 1
  else if n = r + 1 then 3
  else if n % 2 = 0 then n + 1
  else n - 1

theorem classTwoOddMatchVal_lt {r n : ℕ} (hr : 5 ≤ r) (hodd : Odd r) (hn : n < r + 2) :
    classTwoOddMatchVal r n < r + 2 := by
  obtain ⟨m, rfl⟩ := hodd
  unfold classTwoOddMatchVal; split_ifs <;> omega

theorem classTwoOddMatchVal_eval_last {r : ℕ} (hr : 5 ≤ r) :
    classTwoOddMatchVal r (r + 1) = 3 := by
  unfold classTwoOddMatchVal
  simp only [show r + 1 ≠ 1 by omega, show r + 1 ≠ 0 by omega, show r + 1 ≠ 2 by omega,
    show r + 1 ≠ 3 by omega, ↓reduceIte]

theorem classTwoOddMatchVal_eval_even {r n : ℕ} (hn4 : 4 ≤ n) (hnlt : n < r + 1) (hev : n % 2 = 0) :
    classTwoOddMatchVal r n = n + 1 := by
  unfold classTwoOddMatchVal
  simp only [show n ≠ 1 by omega, show n ≠ 0 by omega, show n ≠ 2 by omega,
    show n ≠ 3 by omega, show n ≠ r + 1 by omega, hev, ↓reduceIte]

theorem classTwoOddMatchVal_eval_odd {r n : ℕ} (hn4 : 4 ≤ n) (hnlt : n < r + 1) (hodd : ¬ n % 2 = 0) :
    classTwoOddMatchVal r n = n - 1 := by
  unfold classTwoOddMatchVal
  simp only [show n ≠ 1 by omega, show n ≠ 0 by omega, show n ≠ 2 by omega,
    show n ≠ 3 by omega, show n ≠ r + 1 by omega, hodd, ↓reduceIte]

theorem classTwoOddMatchVal_invol {r n : ℕ} (hr : 5 ≤ r) (hodd : Odd r) (hn : n < r + 2) :
    classTwoOddMatchVal r (classTwoOddMatchVal r n) = n := by
  obtain ⟨m, rfl⟩ := hodd
  by_cases h1 : n = 1
  · subst h1; unfold classTwoOddMatchVal; simp
  · by_cases h0 : n = 0
    · subst h0; unfold classTwoOddMatchVal; simp
    · by_cases h2 : n = 2
      · subst h2; unfold classTwoOddMatchVal; simp
      · by_cases h3 : n = 3
        · subst h3
          have hv : classTwoOddMatchVal (2 * m + 1) 3 = 2 * m + 1 + 1 := by
            unfold classTwoOddMatchVal; simp
          rw [hv, classTwoOddMatchVal_eval_last hr]
        · by_cases hlast : n = 2 * m + 1 + 1
          · subst hlast
            rw [classTwoOddMatchVal_eval_last hr]
            unfold classTwoOddMatchVal; simp
          · by_cases hev : n % 2 = 0
            · rw [classTwoOddMatchVal_eval_even (by omega) (by omega) hev,
                classTwoOddMatchVal_eval_odd (by omega) (by omega) (by omega)]
              omega
            · rw [classTwoOddMatchVal_eval_odd (by omega) (by omega) hev,
                classTwoOddMatchVal_eval_even (by omega) (by omega) (by omega)]
              omega

theorem classTwoOddMatchVal_ne_and_ok {r n : ℕ} (hr : 5 ≤ r) (hodd : Odd r) (hn : n < r + 2)
    (h1 : n ≠ 1) :
    classTwoOddMatchVal r n ≠ n ∧ ¬ removedOddPair n (classTwoOddMatchVal r n) := by
  obtain ⟨m, rfl⟩ := hodd
  by_cases h0 : n = 0
  · subst h0; unfold classTwoOddMatchVal removedOddPair; simp
  · by_cases h2 : n = 2
    · subst h2; unfold classTwoOddMatchVal removedOddPair; simp
    · by_cases h3 : n = 3
      · subst h3
        have hv : classTwoOddMatchVal (2 * m + 1) 3 = 2 * m + 1 + 1 := by
          unfold classTwoOddMatchVal; simp
        rw [hv]; unfold removedOddPair; omega
      · by_cases hlast : n = 2 * m + 1 + 1
        · subst hlast
          rw [classTwoOddMatchVal_eval_last hr]; unfold removedOddPair; omega
        · by_cases hev : n % 2 = 0
          · rw [classTwoOddMatchVal_eval_even (by omega) (by omega) hev]
            unfold removedOddPair; omega
          · rw [classTwoOddMatchVal_eval_odd (by omega) (by omega) hev]
            unfold removedOddPair; omega

/-- Explicit perfect matching (`1`-factor) of `classTwoOdd r` (`r ≥ 5` odd). -/
def classTwoOddMatchMap (r : ℕ) (hr : 5 ≤ r) (hodd : Odd r) :
    Bool × Fin (r + 2) → Bool × Fin (r + 2)
  | (s, i) => (if i.1 = 1 then !s else s, ⟨classTwoOddMatchVal r i.1, classTwoOddMatchVal_lt hr hodd i.2⟩)

theorem classTwoOddMatchMap_invol {r : ℕ} (hr : 5 ≤ r) (hodd : Odd r) (x : Bool × Fin (r + 2)) :
    classTwoOddMatchMap r hr hodd (classTwoOddMatchMap r hr hodd x) = x := by
  rcases x with ⟨s, i⟩
  dsimp only [classTwoOddMatchMap]
  refine Prod.ext ?_ (Fin.ext (classTwoOddMatchVal_invol hr hodd i.2))
  change (if classTwoOddMatchVal r i.1 = 1 then !(if i.1 = 1 then !s else s)
    else (if i.1 = 1 then !s else s)) = s
  by_cases h1 : i.1 = 1
  · have hval : classTwoOddMatchVal r i.1 = 1 := by unfold classTwoOddMatchVal; simp [h1]
    rw [hval, h1]; simp
  · have hval : classTwoOddMatchVal r i.1 ≠ 1 := by
      obtain ⟨m, rfl⟩ := hodd; have := i.2; unfold classTwoOddMatchVal; split_ifs <;> omega
    simp only [hval, h1, ↓reduceIte]

theorem classTwoOddMatchMap_adj {r : ℕ} (hr : 5 ≤ r) (hodd : Odd r) (x : Bool × Fin (r + 2)) :
    (classTwoOdd r).Adj x (classTwoOddMatchMap r hr hodd x) := by
  rcases x with ⟨s, i⟩
  dsimp only [classTwoOddMatchMap]
  by_cases h1 : i.1 = 1
  · have hval : classTwoOddMatchVal r i.1 = 1 := by unfold classTwoOddMatchVal; simp [h1]
    exact Or.inr ⟨by simp [h1], h1, hval⟩
  · obtain ⟨hne, hok⟩ := classTwoOddMatchVal_ne_and_ok hr hodd i.2 h1
    refine Or.inl ⟨by simp [h1], fun h => hne (congrArg Fin.val h).symm, hok⟩

theorem classTwoOdd_has_matching {r : ℕ} (hr : 5 ≤ r) (hodd : Odd r) :
    ∃ (M : SimpleGraph (Bool × Fin (r + 2))) (_ : DecidableRel M.Adj),
      IsDFactor (classTwoOdd r) M 1 := by
  let f := classTwoOddMatchMap r hr hodd
  have hinvol := classTwoOddMatchMap_invol hr hodd
  have hadj := classTwoOddMatchMap_adj hr hodd
  let M : SimpleGraph (Bool × Fin (r + 2)) :=
    { Adj := fun x y => f x = y
      symm := ⟨fun x y h => by subst h; exact hinvol x⟩
      loopless := ⟨fun x h => by
        have ha := hadj x; rw [show classTwoOddMatchMap r hr hodd x = x from h] at ha
        exact (classTwoOdd r).loopless.irrefl x ha⟩ }
  refine ⟨M, inferInstance, ⟨fun x y h => h ▸ hadj x, fun x => ?_⟩⟩
  have hN : M.neighborFinset x = {f x} := by
    ext y; simp [SimpleGraph.mem_neighborFinset, M, eq_comm]
  change (M.neighborFinset x).card = 1
  rw [hN, Finset.card_singleton]

theorem classTwoOdd_not_colorable {r : ℕ} (hr : 5 ≤ r) (hodd : Odd r) :
    ¬ (classTwoOdd r).lineGraph.Colorable r := by
  let A : Finset (Bool × Fin (r + 2)) := Finset.univ.filter (fun p => p.1 = false)
  have hAcard : A.card = r + 2 := by
    have hbij : A = Finset.univ.image (fun i : Fin (r + 2) => (false, i)) := by
      ext ⟨s, i⟩; cases s <;> simp [A]
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_univ, Fintype.card_fin]
  have hAodd : Odd A.card := by rw [hAcard]; obtain ⟨m, rfl⟩ := hodd; exact ⟨m + 1, by omega⟩
  have hcut : (Finset.univ.filter (fun e : (classTwoOdd r).edgeSet =>
      ∃ u ∈ A, ∃ v ∉ A, e.1 = s(u, v))).card < r := by
    let z1 : Fin (r + 2) := ⟨1, by omega⟩
    have hsub : (Finset.univ.filter (fun e : (classTwoOdd r).edgeSet =>
        ∃ u ∈ A, ∃ v ∉ A, e.1 = s(u, v))).image Subtype.val ⊆
        {s((false, z1), (true, z1))} := by
      intro s hs
      obtain ⟨⟨e, he⟩, hmem, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨u, huA, v, hvA, heuv⟩ := (Finset.mem_filter.mp hmem).2
      have hu : u.1 = false := (Finset.mem_filter.mp huA).2
      have hv : v.1 = true := by
        have hv' : v.1 ≠ false := fun h' => hvA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
        cases h' : v.1 <;> simp_all
      have hadj : (classTwoOdd r).Adj u v := by dsimp only at heuv; rw [heuv] at he; exact he
      rcases hadj with ⟨hst, _⟩ | ⟨_, hu1, hv1⟩
      · rw [hu, hv] at hst; exact absurd hst (by decide)
      · have hu_eq : u = (false, z1) := Prod.ext hu (Fin.ext hu1)
        have hv_eq : v = (true, z1) := Prod.ext hv (Fin.ext hv1)
        rw [heuv, hu_eq, hv_eq]; simp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_singleton] at hle
    omega
  exact not_colorable_of_odd_cut (classTwoOdd r) (classTwoOdd_regular hr hodd) A hAodd hcut

/-- For `r ≡ 3 (mod 4)` (`r ≥ 7`), `classTwoOdd r` has a `3`-factor (its explicit `1`-factor `M`
plus a `2`-factor of `classTwoOdd r - M` obtained from Petersen's 2-factor theorem!). -/
theorem classTwoOdd_has_three_factor {r : ℕ} (hr : 7 ≤ r) (hodd : Odd r) :
    ∃ (F3 : SimpleGraph (Bool × Fin (r + 2))) (_ : DecidableRel F3.Adj),
      IsDFactor (classTwoOdd r) F3 3 := by
  classical
  obtain ⟨M, _, hM⟩ := classTwoOdd_has_matching (by omega) hodd
  let X := classTwoOdd r
  have hX_reg := classTwoOdd_regular (by omega) hodd
  let Y : SimpleGraph (Bool × Fin (r + 2)) :=
    { Adj := fun u v => X.Adj u v ∧ ¬ M.Adj u v
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 h.symm⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ => X.loopless.irrefl u h⟩ }
  obtain ⟨m, rfl⟩ := hodd
  have hY_reg : Y.IsRegularOfDegree (2 * m) := fun v => by
    have hsub : M.neighborFinset v ⊆ X.neighborFinset v := fun w hw =>
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (hM.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp hw))
    have hYN : Y.neighborFinset v = X.neighborFinset v \ M.neighborFinset v := by
      ext w; simp [Y, SimpleGraph.mem_neighborFinset]
    change (Y.neighborFinset v).card = 2 * m
    rw [hYN, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      hX_reg.degree_eq, hM.2.degree_eq]
    omega
  obtain ⟨F2, _, hF2⟩ := exists_two_factor (by omega : 1 ≤ m) hY_reg
  let F3 : SimpleGraph (Bool × Fin (2 * m + 1 + 2)) :=
    { Adj := fun u v => M.Adj u v ∨ F2.Adj u v
      symm := ⟨fun _ _ h => h.imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm⟩
      loopless := ⟨fun u h => h.elim (M.loopless.irrefl u) (F2.loopless.irrefl u)⟩ }
  refine ⟨F3, inferInstance, ⟨fun u v h => h.elim (fun h1 => hM.1 h1) (fun h2 => (hF2.1 h2).1), fun v => ?_⟩⟩
  have hdisj : Disjoint (M.neighborFinset v) (F2.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hwM hwF2
    exact (hF2.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp hwF2)).2 ((SimpleGraph.mem_neighborFinset _ _ _).mp hwM)
  have hN3 : F3.neighborFinset v = M.neighborFinset v ∪ F2.neighborFinset v := by
    ext w; simp [F3, SimpleGraph.mem_neighborFinset]
  change (F3.neighborFinset v).card = 3
  rw [hN3, Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.card_neighborFinset_eq_degree, hM.2.degree_eq, hF2.2.degree_eq]

end CapsetPaper.PartII.LineHard

namespace CapsetPaper.PartII

open Finset LineHard Clique

universe u

/-- Helper: transport `EveryComponentEvenEdges` and `IsDFactor` across a graph isomorphism. -/
theorem transport_evenEdges {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] {X : SimpleGraph W₁} [DecidableRel X.Adj]
    {Y : SimpleGraph W₂} [DecidableRel Y.Adj] (e : X ≃g Y)
    (h : EveryComponentEvenEdges X) : EveryComponentEvenEdges Y := by
  classical
  intro u
  have heq : (Y.edgeFinset.filter (fun s => ∃ v ∈ s, Y.Reachable u v)).card =
      (X.edgeFinset.filter (fun s => ∃ v ∈ s, X.Reachable (e.symm u) v)).card := by
    symm
    refine Finset.card_bij (fun s _ => s.map e)
      (fun s hs => by
        obtain ⟨hsX, v, hvs, hrv⟩ := Finset.mem_filter.mp hs
        refine Finset.mem_filter.mpr ⟨?_, e v, Sym2.mem_map.mpr ⟨v, hvs, rfl⟩, ?_⟩
        · induction s using Sym2.ind with | h a b => exact SimpleGraph.mem_edgeFinset.mpr (e.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp hsX))
        · have := hrv.map e.toHom; simpa using this)
      (fun s₁ _ s₂ _ hmap => by
        have := congrArg (Sym2.map e.symm) hmap
        simpa [Sym2.map_map] using this)
      (fun s hs => by
        obtain ⟨hsY, v, hvs, hrv⟩ := Finset.mem_filter.mp hs
        refine ⟨s.map e.symm, Finset.mem_filter.mpr ⟨?_, e.symm v, Sym2.mem_map.mpr ⟨v, hvs, rfl⟩, ?_⟩,
          by simp [Sym2.map_map]⟩
        · induction s using Sym2.ind with | h a b => exact SimpleGraph.mem_edgeFinset.mpr (e.symm.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp hsY))
        · exact hrv.map e.symm.toHom)
  rw [heq]; exact h (e.symm u)

theorem transport_dfactor {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] {X : SimpleGraph W₁} [DecidableRel X.Adj]
    {Y : SimpleGraph W₂} [DecidableRel Y.Adj] (e : X ≃g Y) {d : ℕ}
    (h : ∃ (F : SimpleGraph W₁) (_ : DecidableRel F.Adj), IsDFactor X F d) :
    ∃ (F' : SimpleGraph W₂) (_ : DecidableRel F'.Adj), IsDFactor Y F' d := by
  classical
  obtain ⟨F, _, hFle, hFreg⟩ := h
  let F' : SimpleGraph W₂ := F.map e.toEmbedding
  have hisoF : F ≃g F' := SimpleGraph.Iso.map e.toEquiv F
  refine ⟨F', inferInstance, ⟨fun u v huv => ?_, fun v => ?_⟩⟩
  · obtain ⟨_, a, b, hab, rfl, rfl⟩ := huv
    exact e.map_rel_iff.mpr (hFle hab)
  · have h1 := hisoF.degree_eq (hisoF.symm v)
    rw [hisoF.apply_symm_apply, hFreg.degree_eq] at h1
    exact h1

/-- **Corollary 8.21(c) (class-two graphs for every `r ≥ 4`)**. -/
theorem example_line_classTwo : Example_Line_ClassTwo := by
  classical
  intro r hr
  have hmod : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · let X : SimpleGraph (Fin (r + 1)) := ⊤
    have hreg : X.IsRegularOfDegree r := fun v => by
      have hN : X.neighborFinset v = Finset.univ.erase v := by
        ext w; rw [SimpleGraph.mem_neighborFinset]; simp [X, ne_comm]
      change (X.neighborFinset v).card = r
      rw [hN, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    have hnc : ¬ X.lineGraph.Colorable r :=
      not_colorable_of_odd_cut X hreg Finset.univ
        ⟨r / 2, by rw [Finset.card_univ, Fintype.card_fin]; omega⟩
        (by
          have hcard_lt : ∀ {p : X.edgeSet → Prop} {inst : DecidablePred p},
              (∀ e, ¬ p e) → (@Finset.filter _ p inst Finset.univ).card < r := fun {p} {inst} hp => by
            let _ := inst
            have hempty : Finset.univ.filter p = ∅ :=
              Finset.filter_eq_empty_iff.mpr fun e _ => hp e
            rw [hempty, Finset.card_empty]; omega
          exact hcard_lt fun _ ⟨_, _, v, hv, _⟩ => hv (Finset.mem_univ v))
    have hE := example_line_evenEuler (Fin (r + 1)) X r (by omega) ⟨r / 2, by omega⟩ hreg
      (Or.inl ⟨r / 4, by omega⟩)
    rw [Fintype.card_fin] at hE
    exact ⟨r + 1, X, inferInstance, inferInstance, by omega, hreg, hnc, hE⟩
  · -- `r % 4 = 1`, `r ≥ 5`: `classTwoOdd r`
    have hr5 : 5 ≤ r := by omega
    have hodd : Odd r := ⟨r / 2, by omega⟩
    obtain ⟨n, Y, _, _, hn, ⟨hiso⟩, hY_reg, hY_nc⟩ :=
      transport_iso_line (classTwoOdd r) r (classTwoOdd_regular hr5 hodd) (classTwoOdd_not_colorable hr5 hodd)
    have hY_M := transport_dfactor hiso (classTwoOdd_has_matching hr5 hodd)
    have hE := example_line_mod4_1 (Fin n) Y r hr5 h1 hY_reg hY_M
    rw [Fintype.card_fin] at hE
    have hn1 : 1 ≤ n := by rw [hn, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega
    exact ⟨n, Y, inferInstance, inferInstance, hn1, hY_reg, hY_nc, hE⟩
  · -- `r % 4 = 2`, `r ≥ 6`: `classTwoMod2 r`
    have hr6 : 6 ≤ r := by omega
    have hev : Even r := ⟨r / 2, by omega⟩
    obtain ⟨n, Y, _, _, hn, ⟨hiso⟩, hY_reg, hY_nc⟩ :=
      transport_iso_line (classTwoMod2 r (by omega)) r (classTwoMod2_regular (by omega))
        (classTwoMod2_not_colorable hr6 hev)
    have hY_ev := transport_evenEdges hiso (classTwoMod2_evenEdges hr6 hev)
    have hE := example_line_evenEuler (Fin n) Y r (by omega) hev hY_reg (Or.inr hY_ev)
    rw [Fintype.card_fin] at hE
    have hn1 : 1 ≤ n := by rw [hn, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega
    exact ⟨n, Y, inferInstance, inferInstance, hn1, hY_reg, hY_nc, hE⟩
  · -- `r % 4 = 3`, `r ≥ 7`: `classTwoOdd r` with 3-factor from Petersen's 2-factor theorem
    have hr7 : 7 ≤ r := by omega
    have hodd : Odd r := ⟨r / 2, by omega⟩
    obtain ⟨n, Y, _, _, hn, ⟨hiso⟩, hY_reg, hY_nc⟩ :=
      transport_iso_line (classTwoOdd r) r (classTwoOdd_regular (by omega) hodd)
        (classTwoOdd_not_colorable (by omega) hodd)
    have hY_F3 := transport_dfactor hiso (classTwoOdd_has_three_factor hr7 hodd)
    have hE := example_line_mod4_3 (Fin n) Y r hr7 h3 hY_reg hY_F3
    rw [Fintype.card_fin] at hE
    have hn1 : 1 ≤ n := by rw [hn, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega
    exact ⟨n, Y, inferInstance, inferInstance, hn1, hY_reg, hY_nc, hE⟩

/-- **Corollary 8.21(c) (class-two graphs for every `r ≥ 4`, `τ`)** from `Proposition_8_2` and
`Proposition_8_4`. -/
theorem example_line_classTwo_tau_of (h82 : Proposition_8_2.{u}) (h84 : Proposition_8_4.{u}) :
    Example_Line_ClassTwo_tau.{u} := by
  classical
  intro K _ hZ r hr hrect
  have hmod : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · let X : SimpleGraph (Fin (r + 1)) := ⊤
    have hreg : X.IsRegularOfDegree r := fun v => by
      have hN : X.neighborFinset v = Finset.univ.erase v := by
        ext w; rw [SimpleGraph.mem_neighborFinset]; simp [X, ne_comm]
      change (X.neighborFinset v).card = r
      rw [hN, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    have hnc : ¬ X.lineGraph.Colorable r :=
      not_colorable_of_odd_cut X hreg Finset.univ
        ⟨r / 2, by rw [Finset.card_univ, Fintype.card_fin]; omega⟩
        (by
          have hcard_lt : ∀ {p : X.edgeSet → Prop} {inst : DecidablePred p},
              (∀ e, ¬ p e) → (@Finset.filter _ p inst Finset.univ).card < r := fun {p} {inst} hp => by
            let _ := inst
            have hempty : Finset.univ.filter p = ∅ :=
              Finset.filter_eq_empty_iff.mpr fun e _ => hp e
            rw [hempty, Finset.card_empty]; omega
          exact hcard_lt fun _ ⟨_, _, v, hv, _⟩ => hv (Finset.mem_univ v))
    have hT := example_line_evenEuler_tau_of h82 h84 K hZ (Fin (r + 1)) X r (by omega)
      ⟨r / 2, by omega⟩ hreg (Or.inl ⟨r / 4, by omega⟩)
    rw [Fintype.card_fin] at hT
    exact ⟨r + 1, X, inferInstance, inferInstance, by omega, hreg, hnc, hT⟩
  · have hr5 : 5 ≤ r := by omega
    have hodd : Odd r := ⟨r / 2, by omega⟩
    obtain ⟨n, Y, _, _, hn, ⟨hiso⟩, hY_reg, hY_nc⟩ :=
      transport_iso_line (classTwoOdd r) r (classTwoOdd_regular hr5 hodd) (classTwoOdd_not_colorable hr5 hodd)
    have hY_M := transport_dfactor hiso (classTwoOdd_has_matching hr5 hodd)
    have hT := example_line_mod4_1_tau_of h82 h84 K hZ (hrect hodd) (Fin n) Y r hr5 h1 hY_reg hY_M
    rw [Fintype.card_fin] at hT
    have hn1 : 1 ≤ n := by rw [hn, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega
    exact ⟨n, Y, inferInstance, inferInstance, hn1, hY_reg, hY_nc, hT⟩
  · have hr6 : 6 ≤ r := by omega
    have hev : Even r := ⟨r / 2, by omega⟩
    obtain ⟨n, Y, _, _, hn, ⟨hiso⟩, hY_reg, hY_nc⟩ :=
      transport_iso_line (classTwoMod2 r (by omega)) r (classTwoMod2_regular (by omega))
        (classTwoMod2_not_colorable hr6 hev)
    have hY_ev := transport_evenEdges hiso (classTwoMod2_evenEdges hr6 hev)
    have hT := example_line_evenEuler_tau_of h82 h84 K hZ (Fin n) Y r (by omega) hev hY_reg (Or.inr hY_ev)
    rw [Fintype.card_fin] at hT
    have hn1 : 1 ≤ n := by rw [hn, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega
    exact ⟨n, Y, inferInstance, inferInstance, hn1, hY_reg, hY_nc, hT⟩
  · have hr7 : 7 ≤ r := by omega
    have hodd : Odd r := ⟨r / 2, by omega⟩
    obtain ⟨n, Y, _, _, hn, ⟨hiso⟩, hY_reg, hY_nc⟩ :=
      transport_iso_line (classTwoOdd r) r (classTwoOdd_regular (by omega) hodd)
        (classTwoOdd_not_colorable (by omega) hodd)
    have hY_F3 := transport_dfactor hiso (classTwoOdd_has_three_factor hr7 hodd)
    have hT := example_line_mod4_3_tau_of h82 h84 K hZ (hrect hodd) (Fin n) Y r hr7 h3 hY_reg hY_F3
    rw [Fintype.card_fin] at hT
    have hn1 : 1 ≤ n := by rw [hn, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega
    exact ⟨n, Y, inferInstance, inferInstance, hn1, hY_reg, hY_nc, hT⟩

end CapsetPaper.PartII
