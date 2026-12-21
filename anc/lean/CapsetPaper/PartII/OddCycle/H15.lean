module

public import CapsetPaper.PartII.OddCycle.Corollary832

/-!
# Corollary 8.32 (spectral part) and the discharge of `(H15)` (`H_wclg`)

* `degtwo_tau_of`: under `H_calc`, `H_geod`, `H_cat`, `H_rect`, `H_zhou`, every graph with an
  odd cycle has `τ(G) ≤ L_N`, with `τ(G) = L(G) = κ_P(G) = L_N` when some vertex `c` of degree `2` has
  `G − c` bipartite (Propositions 8.2 and 8.4, Theorem 8.31, Corollary 8.32).
* `wclg_of`: the hypothesis `H_wclg` (an odd cycle with bipartite pieces, each meeting
  the cycle in at most one vertex, pairwise disjoint off the cycle, and a cycle vertex `v` touching no
  piece edge) follows: `v` has degree `2` (`deg_two_of_wclg`), and `G − v` is bipartite
  (`colorable_of_wclg`: the cycle path `G − v` alternates, and each piece is coloured by its own
  2-colouring, shifted to agree at its attachment vertex).
-/

@[expose] public section

namespace CapsetPaper.PartII.OddCycle

open Finset CapsetPaper CapsetPaper.PartII

universe u

variable {V : Type}

/-- The odd cycle of a cycle walk, with `C.f k = c.getVert k` for `0 ≤ k ≤ |c|`. -/
theorem OddCyc.exists_of_walk' {G : SimpleGraph V} {u : V} (c : G.Walk u u) (hc : c.IsCycle)
    (hodd : Odd c.length) :
    ∃ C : OddCyc G, C.n = c.length ∧ ∀ k : ℕ, k ≤ c.length → C.f k = c.getVert k := by
  have h3 := hc.three_le_length
  have hL : c.length % 2 = 1 := Nat.odd_iff.mp hodd
  let p : ℤ → V := fun k => c.getVert k.toNat
  have hinj : ∀ i j : ℤ, 0 ≤ i → i < j → j < (c.length : ℤ) → p i ≠ p j := by
    intro i j hi hij hj he
    have := hc.getVert_injOn' (show i.toNat ≤ c.length - 1 by omega)
      (show j.toNat ≤ c.length - 1 by omega) he
    omega
  have hadj : ∀ k : ℤ, 0 ≤ k → k + 1 < (c.length : ℤ) → G.Adj (p k) (p (k + 1)) := by
    intro k hk hk1
    show G.Adj (c.getVert k.toNat) (c.getVert (k + 1).toNat)
    rw [show (k + 1).toNat = k.toNat + 1 by omega]
    exact c.adj_getVert_succ (by omega)
  have hclose : G.Adj (p ((c.length : ℤ) - 1)) (p 0) := by
    show G.Adj (c.getVert ((c.length : ℤ) - 1).toNat) (c.getVert (0 : ℤ).toNat)
    have := c.adj_getVert_succ (i := c.length - 1) (by omega)
    rw [show c.length - 1 + 1 = c.length by omega, SimpleGraph.Walk.getVert_length] at this
    rw [show ((c.length : ℤ) - 1).toNat = c.length - 1 by omega]
    simpa [SimpleGraph.Walk.getVert_zero] using this
  refine ⟨OddCyc.ofPath c.length h3 hL p hinj hadj hclose, rfl, fun k hk => ?_⟩
  show c.getVert (((k : ℤ) % (c.length : ℤ)).toNat) = c.getVert k
  rcases lt_or_eq_of_le hk with hlt | heq
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
  · rw [heq, Int.emod_self, SimpleGraph.Walk.getVert_length]; simp [SimpleGraph.Walk.getVert_zero]

theorem fin2_add_ne : ∀ p q r : Fin 2, p ≠ q → p + r ≠ q + r := by decide

theorem OddCyc.f_congr {G : SimpleGraph V} (C : OddCyc G) {a b : ℤ} (h : a % C.n = b % C.n) :
    C.f a = C.f b := by
  rw [C.f_emod a, C.f_emod b, h]

theorem fin2_shift_ne : ∀ p q s : Fin 2, p ≠ q → q + (s - p) ≠ s := by decide

section

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Support and edges of a cycle walk in terms of its odd cycle. -/
theorem walk_facts {u : V} (c : G.Walk u u) (C : OddCyc G) (hn : C.n = c.length)
    (hf : ∀ k : ℕ, k ≤ c.length → C.f k = c.getVert k) :
    (∀ x, x ∈ c.support ↔ C.Mem x) ∧
      (∀ a b, s(a, b) ∈ c.edges ↔ ∃ i : ℕ, i < C.n ∧ s(C.f i, C.f (i + 1)) = s(a, b)) := by
  refine ⟨fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun a b => ?_⟩
  · obtain ⟨k, hk, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    exact ⟨k, by rw [hf k hkl, hk]⟩
  · obtain ⟨i, hi0, hi1, rfl⟩ := hx.exists_lt
    rw [show i = ((i.toNat : ℕ) : ℤ) by omega, hf _ (by omega)]
    exact SimpleGraph.Walk.getVert_mem_support _ _
  · rw [SimpleGraph.Walk.mk_mem_edges_iff_exists]
    constructor
    · rintro ⟨i, hi, he⟩
      refine ⟨i, by omega, ?_⟩
      rw [hf i (by omega), show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; ring,
        hf (i + 1) (by omega)]
      exact he
    · rintro ⟨i, hi, he⟩
      refine ⟨i, by omega, ?_⟩
      rw [hf i (by omega), show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; ring,
        hf (i + 1) (by omega)] at he
      exact he

/-- The vertex `v` of `H_wclg` has degree `2`. -/
theorem deg_two_of_wclg (C : OddCyc G) {ι : Type} (B : ι → G.Subgraph)
    (hedges : ∀ a b, G.Adj a b → (∃ i : ℕ, i < C.n ∧ s(C.f i, C.f (i + 1)) = s(a, b)) ∨
      ∃ j, (B j).Adj a b)
    {v : V} (hv : C.Mem v) (hvB : ∀ j w, ¬ (B j).Adj v w) : (G.neighborFinset v).card = 2 := by
  obtain ⟨k, hk0, hk1, rfl⟩ := hv.exists_lt
  have h3 := C.three_le
  have hne : C.f (k + 1) ≠ C.f (k - 1) := C.ne' (by omega) (by omega) (by omega)
  have hnb : G.neighborFinset (C.f k) = {C.f (k + 1), C.f (k - 1)} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      rcases hedges _ _ hw with ⟨i, hi, he⟩ | ⟨j, hj⟩
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          have e := C.emod_eq_of_f_eq h1
          rw [← h2]
          apply C.f_congr
          rw [Int.add_emod, e, ← Int.add_emod]
        · right
          have e := C.emod_eq_of_f_eq h2
          rw [← h1]
          apply C.f_congr
          rw [show (i : ℤ) = ((i : ℤ) + 1) - 1 by ring, Int.sub_emod, e, ← Int.sub_emod]
      · exact absurd hj (hvB j w)
    · rintro (rfl | rfl)
      · exact C.adj k
      · exact C.adj_sub k
  rw [hnb, Finset.card_pair hne]

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- `G − v` is bipartite under `H_wclg`. -/
theorem colorable_of_wclg (C : OddCyc G) {ι : Type} (B : ι → G.Subgraph)
    (hcol : ∀ i, (B i).coe.Colorable 2)
    (hsub : ∀ i, ((B i).verts ∩ {x | C.Mem x}).Subsingleton)
    (hdisj : ∀ i j, i ≠ j → Disjoint ((B i).verts \ {x | C.Mem x}) ((B j).verts \ {x | C.Mem x}))
    (hedges : ∀ a b, G.Adj a b → (∃ i : ℕ, i < C.n ∧ s(C.f i, C.f (i + 1)) = s(a, b)) ∨
      ∃ j, (B j).Adj a b)
    {v : V} (hv : C.Mem v) (hvB : ∀ j w, ¬ (B j).Adj v w) :
    (G.induce {x : V | x ≠ v}).Colorable 2 := by
  classical
  obtain ⟨k, hk0, hk1, rfl⟩ := hv.exists_lt
  let D := C.rot k
  have hDn : D.n = C.n := rfl
  have hD0 : D.f 0 = C.f k := by show C.f (0 + k) = C.f k; rw [zero_add]
  have h3 := C.three_le
  -- the colour of a cycle vertex: the parity of its position from `v`
  let cyc : V → Fin 2 := fun x =>
    if h : ∃ i : ℤ, 0 ≤ i ∧ i < D.n ∧ D.f i = x then
      (if (Classical.choose h) % 2 = 0 then 0 else 1) else 0
  have hcyc : ∀ i : ℤ, 0 ≤ i → i < D.n → cyc (D.f i) = if i % 2 = 0 then 0 else 1 := by
    intro i hi0 hi1
    have hex : ∃ j : ℤ, 0 ≤ j ∧ j < D.n ∧ D.f j = D.f i := ⟨i, hi0, hi1, rfl⟩
    have hs := Classical.choose_spec hex
    have hj : Classical.choose hex = i := D.eq_of_f_eq hs.1 hs.2.1 hi0 hi1 hs.2.2
    show (if h : ∃ j : ℤ, 0 ≤ j ∧ j < D.n ∧ D.f j = D.f i then
      (if (Classical.choose h) % 2 = 0 then (0 : Fin 2) else 1) else 0) = _
    rw [dite_eq_left hex, hj]
  -- the colourings of the pieces and their shifts
  let β : ∀ i, (B i).coe.Coloring (Fin 2) := fun i => (hcol i).some
  let off : ι → Fin 2 := fun i =>
    if h : ∃ a, a ∈ (B i).verts ∧ C.Mem a then cyc (Classical.choose h) -
      β i ⟨Classical.choose h, (Classical.choose_spec h).1⟩ else 0
  have hoff : ∀ i a (ha : a ∈ (B i).verts), C.Mem a → off i = cyc a - β i ⟨a, ha⟩ := by
    intro i a ha hca
    have hex : ∃ a, a ∈ (B i).verts ∧ C.Mem a := ⟨a, ha, hca⟩
    have hs := Classical.choose_spec hex
    have heq : Classical.choose hex = a := hsub i ⟨hs.1, hs.2⟩ ⟨ha, hca⟩
    show (if h : ∃ a, a ∈ (B i).verts ∧ C.Mem a then cyc (Classical.choose h) -
      β i ⟨Classical.choose h, (Classical.choose_spec h).1⟩ else 0) = _
    rw [dite_eq_left hex]
    congr 1
    · rw [heq]
    · congr 1; exact Subtype.ext heq
  -- the colour of a vertex off the cycle: its piece's colour, shifted
  let col : V → Fin 2 := fun x =>
    if C.Mem x then cyc x else
      if h : ∃ i, x ∈ (B i).verts then β (Classical.choose h) ⟨x, Classical.choose_spec h⟩ +
        off (Classical.choose h) else 0
  have hcolp : ∀ i x (hx : x ∈ (B i).verts), ¬ C.Mem x → col x = β i ⟨x, hx⟩ + off i := by
    intro i x hx hcx
    have hex : ∃ i, x ∈ (B i).verts := ⟨i, hx⟩
    have hi : Classical.choose hex = i := by
      by_contra hne
      have := hdisj _ _ hne
      exact Set.disjoint_left.mp this ⟨Classical.choose_spec hex, hcx⟩ ⟨hx, hcx⟩
    show (if C.Mem x then cyc x else
      if h : ∃ i, x ∈ (B i).verts then β (Classical.choose h) ⟨x, Classical.choose_spec h⟩ +
        off (Classical.choose h) else 0) = _
    rw [ite_eq_right hcx, dite_eq_left hex]
    subst hi
    rfl
  have hcolc : ∀ x, C.Mem x → col x = cyc x := fun x hx => by
    show (if C.Mem x then cyc x else _) = _
    rw [ite_eq_left hx]
  refine ⟨SimpleGraph.Coloring.mk (fun x => col x.1) ?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  change G.Adj x y at hxy
  change x ≠ C.f k at hx
  change y ≠ C.f k at hy
  show col x ≠ col y
  rcases hedges x y hxy with ⟨i, hi, he⟩ | ⟨j, hj⟩
  · -- a cycle edge: consecutive positions `p, p + 1` from `v`, both in `[1, n − 1]`
    have hpos : ∀ z : ℤ, C.f z = D.f ((z - k) % C.n) := fun z => by
      show C.f z = C.f ((z - k) % C.n + k)
      apply C.f_congr
      rw [Int.emod_add_emod, sub_add_cancel]
    have hnpos := C.n_pos
    set p := ((i : ℤ) - k) % C.n with hp
    have hp0 : 0 ≤ p := Int.emod_nonneg _ (ne_of_gt hnpos)
    have hp1 : p < C.n := Int.emod_lt_of_pos _ hnpos
    have hq : ((i : ℤ) + 1 - k) % C.n = if p + 1 < C.n then p + 1 else 0 := by
      rw [show (i : ℤ) + 1 - k = ((i : ℤ) - k) + 1 by ring, ← Int.emod_add_emod, ← hp]
      split_ifs with hc
      · exact Int.emod_eq_of_lt (by omega) hc
      · rw [show p + 1 = C.n by omega, Int.emod_self]
    have hfi : C.f i = D.f p := hpos i
    have hfi1 : C.f ((i : ℤ) + 1) = D.f (if p + 1 < C.n then p + 1 else 0) := by
      rw [hpos, hq]
    have hpne : p ≠ 0 := by
      intro h0
      rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
      · apply hx; rw [← h1, hfi, h0, hD0]
      · apply hy; rw [← h1, hfi, h0, hD0]
    have hp1' : p + 1 < C.n := by
      by_contra hc
      rw [Sym2.eq_iff] at he
      rcases he with ⟨_, h2⟩ | ⟨_, h2⟩
      · apply hy; rw [← h2, hfi1, ite_eq_right hc, hD0]
      · apply hx; rw [← h2, hfi1, ite_eq_right hc, hD0]
    rw [ite_eq_left hp1'] at hfi1
    have hcp : cyc (C.f i) ≠ cyc (C.f ((i : ℤ) + 1)) := by
      rw [hfi, hfi1, hcyc p hp0 hp1, hcyc (p + 1) (by omega) hp1']
      by_cases hpar : p % 2 = 0
      · rw [ite_eq_left hpar, ite_eq_right (by omega)]; decide
      · rw [ite_eq_right hpar, ite_eq_left (by omega)]; decide
    rw [Sym2.eq_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, hcolc _ (C.mem_f _), hcolc _ (C.mem_f _)]
      exact hcp
    · rw [← h1, ← h2, hcolc _ (C.mem_f _), hcolc _ (C.mem_f _)]
      exact hcp.symm
  · -- a piece edge
    have hxB : x ∈ (B j).verts := hj.fst_mem
    have hyB : y ∈ (B j).verts := hj.snd_mem
    have hβ : β j ⟨x, hxB⟩ ≠ β j ⟨y, hyB⟩ := (β j).valid (show (B j).coe.Adj ⟨x, hxB⟩ ⟨y, hyB⟩ from hj)
    by_cases hcx : C.Mem x <;> by_cases hcy : C.Mem y
    · exact absurd (hsub j ⟨hxB, hcx⟩ ⟨hyB, hcy⟩) hxy.ne
    · rw [hcolc x hcx, hcolp j y hyB hcy, hoff j x hxB hcx]
      exact (fin2_shift_ne _ _ _ hβ).symm
    · rw [hcolp j x hxB hcx, hcolc y hcy, hoff j y hyB hcy]
      exact fin2_shift_ne _ _ _ hβ.symm
    · rw [hcolp j x hxB hcx, hcolp j y hyB hcy]
      exact fin2_add_ne _ _ _ hβ

end

/-- **Corollary 8.32** (spectral part), from Propositions 8.2 and 8.4, `L ≤ κ` and `κ ≤ κ_P`. -/
theorem degtwo_tau_of (h82 : Proposition_8_2.{u}) (h84 : Proposition_8_4.{u})
    (hLk : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.Nonempty → L G ≤ kappa G)
    (hkP : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      kappa G ≤ kappaP G) :
    Corollary_8_32_tau.{u} := by
  intro K _ hcalc hgeod hcat hR hZ V _ _ G _ hodd
  have h831 := oddCycle_bound_main V G hodd
  have hτκ : tau K G ≤ kappa G := h84.1 K hcalc hgeod hcat hZ V G
  have hκP := hkP V G
  refine ⟨hτκ.trans (hκP.trans h831.2.1), fun hc => ?_⟩
  obtain ⟨hL, hκ, hP⟩ := degtwo_eq_of hLk hkP V G hodd hc
  have hLτ := h82.1 K hR V G
  refine ⟨le_antisymm ?_ hLτ, hL.trans hP.symm, hP⟩
  calc tau K G ≤ kappa G := hτκ
    _ = L G := hκ.trans hL.symm

/-- **Discharge of `(H15)`** (`H_wclg`), from Propositions 8.2 and 8.4, `L ≤ κ` and `κ ≤ κ_P`. -/
theorem wclg_of (h82 : Proposition_8_2.{u}) (h84 : Proposition_8_4.{u})
    (hLk : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.Nonempty → L G ≤ kappa G)
    (hkP : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      kappa G ≤ kappaP G) :
    Theorem_H15_Discharge.{u} := by
  intro K _ hcalc hgeod hcat hR hZ V _ _ G _ u c ι _ B hc hodd hcol hsub hdisj hedge _ hv
  obtain ⟨v, hvs, hvB⟩ := hv
  obtain ⟨C, hn, hf⟩ := OddCyc.exists_of_walk' c hc hodd
  obtain ⟨hsupp, hedg⟩ := walk_facts c C hn hf
  have hedges : ∀ a b, G.Adj a b → (∃ i : ℕ, i < C.n ∧ s(C.f i, C.f (i + 1)) = s(a, b)) ∨
      ∃ j, (B j).Adj a b := by
    intro a b hab
    have : s(a, b) ∈ G.edgeSet := hab
    rw [hedge] at this
    rcases this with h | h
    · exact Or.inl ((hedg a b).mp h)
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
      exact Or.inr ⟨j, hj⟩
  have hsetC : {x | x ∈ c.support} = {x | C.Mem x} := Set.ext fun x => hsupp x
  have hsub' : ∀ i, ((B i).verts ∩ {x | C.Mem x}).Subsingleton := fun i => by
    rw [← hsetC]; exact hsub i
  have hdisj' : ∀ i j, i ≠ j →
      Disjoint ((B i).verts \ {x | C.Mem x}) ((B j).verts \ {x | C.Mem x}) := fun i j hij => by
    rw [← hsetC]; exact hdisj i j hij
  have hvC : C.Mem v := (hsupp v).mp hvs
  have hdeg := deg_two_of_wclg C B hedges hvC hvB
  have hcolG := colorable_of_wclg C B hcol hsub' hdisj' hedges hvC hvB
  have hN3 : 3 ≤ G.edgeFinset.card := le_trans C.three_le C.n_le_card
  obtain ⟨hτ, hL, hP⟩ := (degtwo_tau_of h82 h84 hLk hkP K hcalc hgeod hcat hR hZ V G
    ⟨u, c, hc, hodd⟩).2 ⟨v, hdeg, hcolG⟩
  refine ⟨hτ, ?_⟩
  rw [hL, hP, omega_eq_bound _ hN3]

end CapsetPaper.PartII.OddCycle
