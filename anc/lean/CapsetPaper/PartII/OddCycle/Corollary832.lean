module

public import CapsetPaper.PartII.OddCycle.Theorem831

/-!
# Corollary 8.32 (`gr:cor:degtwo`)

If `G` contains an odd cycle and has a vertex `c` of degree `2` such that `G − c` is bipartite,
then the 3-partition `X | Y | {c}` (`X, Y` the colour classes of `G − c`) has cut weights
`(N − 2, 1, 1)`: the odd cycle passes through `c`, so the two neighbours of `c` are joined by a path
of odd length in `G − c` and lie in different classes.  Hence `L(G) ≥ ω(N − 2, 1, 1) = L_N`
(`L_ge_of_deg2`), and with `L ≤ κ ≤ κ_P` and Theorem 8.31, `L = κ = κ_P = L_N`.

`degtwo_eq_of` takes the two facts `L(G) ≤ κ(G)` (Lemma 8.5, tripods in metric trees) and
`κ(G) ≤ κ_P(G)` (CAT(0) configurations are Ptolemaic) of the Paper II package as arguments
(`L_le_kappa`, `kappa_le_kappaP`); `degtwo_tau_of` and `wclg_of` further
take Propositions 8.2 and 8.4.
-/

@[expose] public section

namespace CapsetPaper.PartII.OddCycle

open Finset CapsetPaper CapsetPaper.PartII

variable {V : Type}

theorem fin2_eq_of_ne_ne : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a = c := by decide

/-- `ω(N − 2, 1, 1) = L_N`. -/
theorem omega_eq_bound (N : ℕ) (hN : 3 ≤ N) : ω ((N : ℝ) - 2) 1 1 = oddCycleBound N := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  unfold oddCycleBound
  rcases eq_or_lt_of_le hN with h3 | h4
  · subst h3
    simp only [ω]
    norm_num
  · have h4' : (4 : ℝ) ≤ N := by exact_mod_cast h4
    rw [show (N : ℝ) - 2 = ((N : ℝ) - 3) + 1 by ring, ω_succ_one_one _ (by linarith)]
    have hpos : (N : ℝ) - 3 + 1 ≠ 0 := by linarith
    have hpos' : (N : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring

section

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The lower bound of Corollary 8.32**: `L(G) ≥ L_N`. -/
theorem L_ge_of_deg2 (C₀ : OddCyc G) {c : V} (hdeg : (G.neighborFinset c).card = 2)
    (hcol : (G.induce {x : V | x ≠ c}).Colorable 2) :
    oddCycleBound G.edgeFinset.card ≤ L G := by
  obtain ⟨κ⟩ := hcol
  let col : V → Fin 2 := fun x => if h : x ≠ c then κ ⟨x, h⟩ else 0
  have hvalid : ∀ x y, x ≠ c → y ≠ c → G.Adj x y → col x ≠ col y := by
    intro x y hx hy hxy
    show (if h : x ≠ c then κ ⟨x, h⟩ else 0) ≠ (if h : y ≠ c then κ ⟨y, h⟩ else 0)
    rw [dite_eq_left hx, dite_eq_left hy]
    exact κ.valid (show (G.induce {x : V | x ≠ c}).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
  -- the odd cycle passes through `c`
  have hc : C₀.Mem c := by
    by_contra hnc
    have hne : ∀ i, C₀.f i ≠ c := fun i h => hnc ⟨i, h⟩
    have halt : ∀ i, col (C₀.f (i + 1)) ≠ col (C₀.f i) := fun i =>
      (hvalid _ _ (hne _) (hne _) (C₀.adj i)).symm
    have h2 : ∀ k : ℕ, col (C₀.f (2 * (k : ℤ))) = col (C₀.f 0) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have a1 := halt (2 * (k : ℤ))
        have a2 := halt (2 * (k : ℤ) + 1)
        rw [show (2 : ℤ) * ((k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 + 1 by push_cast; ring, ← ih]
        exact fin2_eq_of_ne_ne _ _ _ a2 a1
    have hlast := halt (2 * ((C₀.n / 2 : ℕ) : ℤ))
    rw [h2, show 2 * ((C₀.n / 2 : ℕ) : ℤ) + 1 = 0 + C₀.n by have := C₀.odd; omega, C₀.per] at hlast
    exact hlast rfl
  obtain ⟨k, hk⟩ := hc
  let C := C₀.rot k
  have hC0 : C.f 0 = c := by show C₀.f (0 + k) = c; rw [zero_add, hk]
  have hCn : C.n = C₀.n := rfl
  have h3 := C.three_le
  have hodd := C.odd
  -- the two neighbours of `c`
  have hx1 : G.Adj c (C.f 1) := by have := C.adj 0; rwa [zero_add, hC0] at this
  have hx2 : G.Adj c (C.f (-1)) := by have := C.adj (-1); rw [show (-1 : ℤ) + 1 = 0 by ring, hC0] at this; exact this.symm
  have hx12 : C.f 1 ≠ C.f (-1) := C.ne' (by omega) (by omega) (by omega)
  have hnb : G.neighborFinset c = {C.f 1, C.f (-1)} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [SimpleGraph.mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact hx1
      · exact hx2
    · rw [hdeg, Finset.card_pair hx12]
  -- the colours of the two neighbours differ (odd path `f 1, …, f (n − 1)` in `G − c`)
  have hnec : ∀ i : ℤ, 1 ≤ i → i ≤ (C.n : ℤ) - 1 → C.f i ≠ c := fun i h1 h2 => by
    rw [← hC0]; exact C.ne' (by omega) (by omega) (by omega)
  have hpath : ∀ t : ℕ, 2 * t + 1 ≤ C.n - 1 → col (C.f (1 + 2 * (t : ℤ))) = col (C.f 1) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have a1 := hvalid _ _ (hnec (1 + 2 * (t : ℤ)) (by omega) (by omega))
        (hnec (1 + 2 * (t : ℤ) + 1) (by omega) (by omega)) (C.adj _)
      have a2 := hvalid _ _ (hnec (1 + 2 * (t : ℤ) + 1) (by omega) (by omega))
        (hnec (1 + 2 * (t : ℤ) + 1 + 1) (by omega) (by omega)) (C.adj _)
      rw [show (1 : ℤ) + 2 * ((t + 1 : ℕ) : ℤ) = 1 + 2 * (t : ℤ) + 1 + 1 by push_cast; ring,
        ← ih (by omega)]
      exact (fin2_eq_of_ne_ne _ _ _ a1 a2).symm
  have hdiff : col (C.f 1) ≠ col (C.f (-1)) := by
    have e := hpath ((C.n - 3) / 2) (by omega)
    have a := hvalid _ _ (hnec (1 + 2 * (((C.n - 3) / 2 : ℕ) : ℤ)) (by omega) (by omega))
      (hnec (1 + 2 * (((C.n - 3) / 2 : ℕ) : ℤ) + 1) (by omega) (by omega)) (C.adj _)
    rw [e, show 1 + 2 * (((C.n - 3) / 2 : ℕ) : ℤ) + 1 = -1 + C.n by omega, C.per] at a
    exact a
  -- the partition `X | Y | {c}`
  let π : V → Fin 3 := fun v => if v = c then 2 else (col v).castSucc
  have hπc : π c = 2 := by simp [π]
  have hπv : ∀ v, v ≠ c → π v = (col v).castSucc := fun v hv => by simp [π, hv]
  -- every edge avoiding `c` crosses `X | Y`
  have hcross : ∀ e ∈ G.edgeFinset, (e.map π = s(0, 1) ↔ c ∉ e) := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
      constructor
      · intro h
        refine ⟨fun hac => ?_, fun hbc => ?_⟩
        · subst hac
          rw [hπc, Sym2.eq_iff] at h
          rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
        · subst hbc
          rw [hπc, Sym2.eq_iff] at h
          rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
      · rintro ⟨hac, hbc⟩
        rw [hπv a (Ne.symm hac), hπv b (Ne.symm hbc)]
        have hab := hvalid a b (Ne.symm hac) (Ne.symm hbc) he
        revert hab
        generalize col a = p
        generalize col b = q
        revert p q
        decide
  have hcw01 : crossWeight G π 0 1 = G.edgeFinset.card - 2 := by
    unfold crossWeight
    rw [Finset.filter_congr hcross]
    have hsplit := Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (fun e => c ∈ e)
    have hinc : (G.edgeFinset.filter (fun e => c ∈ e)).card = 2 := by
      rw [← SimpleGraph.incidenceFinset_eq_filter, SimpleGraph.card_incidenceFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree, hdeg]
    omega
  -- the neighbour in class `j` (`j = 0, 1`) gives the unique edge between `{c}` and class `j`
  have hcwj : ∀ j : Fin 2, crossWeight G π j.castSucc 2 = 1 := by
    intro j
    -- the neighbour of colour `j`
    obtain ⟨x, hxn, hxj⟩ : ∃ x, (x = C.f 1 ∨ x = C.f (-1)) ∧ col x = j := by
      by_cases h : col (C.f 1) = j
      · exact ⟨C.f 1, Or.inl rfl, h⟩
      · exact ⟨C.f (-1), Or.inr rfl, (fin2_eq_of_ne_ne _ _ _ (Ne.symm h) hdiff).symm⟩
    have hxc : x ≠ c := by
      rcases hxn with rfl | rfl
      · exact hnec 1 (by omega) (by omega)
      · rw [← hC0]; exact C.ne' (by omega) (by omega) (by omega)
    have hxadj : G.Adj c x := by rcases hxn with rfl | rfl; exacts [hx1, hx2]
    unfold crossWeight
    rw [Finset.card_eq_one]
    refine ⟨s(c, x), ?_⟩
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hmap⟩
      induction e using Sym2.ind with
      | h a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
        -- one end is `c` (class `2`), the other has colour `j`
        have key : ∀ p q : V, G.Adj p q → π p = j.castSucc → π q = 2 → s(p, q) = s(c, x) := by
          intro p q hpq hp hq
          have hqc : q = c := by
            by_contra hqc'
            rw [hπv q hqc'] at hq
            revert hq; generalize col q = r; revert r; decide
          rw [hqc] at hpq ⊢
          have hpc : p ≠ c := hpq.ne
          rw [hπv p hpc] at hp
          have hpj : col p = j := Fin.castSucc_injective _ hp
          have hpn : p ∈ G.neighborFinset c := by
            rw [SimpleGraph.mem_neighborFinset]; exact hpq.symm
          rw [hnb] at hpn
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpn
          have hpx : p = x := by
            rcases hpn with h | h <;> rcases hxn with h' | h'
            · rw [h, h']
            · exact absurd (show col (C.f 1) = col (C.f (-1)) by
                rw [← h, ← h']; exact hpj.trans hxj.symm) hdiff
            · exact absurd (show col (C.f 1) = col (C.f (-1)) by
                rw [← h', ← h]; exact hxj.trans hpj.symm) hdiff
            · rw [h, h']
          rw [hpx, Sym2.eq_swap]
        rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact key a b he h1 h2
        · rw [Sym2.eq_swap]; exact key b a he.symm h2 h1
    · rintro rfl
      refine ⟨by rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hxadj, ?_⟩
      simp only [Sym2.map_mk]
      rw [hπc, hπv x hxc, hxj, Sym2.eq_swap]
  have hN3 : 3 ≤ G.edgeFinset.card := le_trans C₀.three_le C₀.n_le_card
  have hL := le_L G π
  rw [hcw01, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, hcwj 0,
    show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, hcwj 1] at hL
  rw [← omega_eq_bound _ hN3]
  rw [Nat.cast_sub (by omega), Nat.cast_ofNat, Nat.cast_one] at hL
  exact hL

end

/-- **Corollary 8.32** (geometric part), from `L ≤ κ` and `κ ≤ κ_P`. -/
theorem degtwo_eq_of
    (hLk : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.Nonempty → L G ≤ kappa G)
    (hkP : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      kappa G ≤ kappaP G) :
    Corollary_8_32 := by
  intro V _ _ G _ hodd ⟨c, hdeg, hcol⟩
  have h831 := oddCycle_bound_main V G hodd
  obtain ⟨u₀, w, hw, hlen⟩ := hodd
  obtain ⟨C₀, -, -⟩ := OddCyc.exists_of_walk w hw hlen
  have hLN := L_ge_of_deg2 C₀ hdeg hcol
  have hE : G.edgeFinset.Nonempty := ⟨s(C₀.f 0, C₀.f 1), by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; simpa using C₀.adj 0⟩
  have h1 := hLk V G hE
  have h2 := hkP V G
  have h3 := h831.2.1
  refine ⟨le_antisymm (h1.trans (h2.trans h3)) hLN, le_antisymm (h2.trans h3) (hLN.trans h1),
    le_antisymm h3 (hLN.trans (h1.trans h2))⟩

end CapsetPaper.PartII.OddCycle
