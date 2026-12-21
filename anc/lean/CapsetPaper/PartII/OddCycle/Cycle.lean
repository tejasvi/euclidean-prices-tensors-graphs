module

public import CapsetPaper.PartII.OddCycle.Defs

/-!
# Odd cycles as periodic labellings (Theorem 8.31)

An odd cycle of `G` is recorded as a periodic map `f : ℤ → V` with odd period `n ≥ 3`, adjacent
consecutive values and no repetition inside a period (`OddCyc`).  This file builds such labellings
from closed paths (`OddCyc.ofPath`) and from cycle walks (`OddCyc.ofWalk`), rotates and reflects
them, splits an odd cycle along a chord (`OddCyc.chord`), counts the cycle edges, and proves the two
combinatorial facts used by the case analysis: the first sign change (`exists_first_nonpos`) and
Lemma 3.3 for a 2-colouring of an odd cycle (`colour_pattern`).
-/

@[expose] public section

namespace CapsetPaper.PartII.OddCycle

open Finset SimpleGraph

variable {V : Type}

/-- An odd cycle of `G` as a periodic labelling of `ℤ`. -/
structure OddCyc (G : SimpleGraph V) where
  n : ℕ
  three_le : 3 ≤ n
  odd : n % 2 = 1
  f : ℤ → V
  per : ∀ i : ℤ, f (i + n) = f i
  ne : ∀ i j : ℤ, i < j → j < i + n → f i ≠ f j
  adj : ∀ i : ℤ, G.Adj (f i) (f (i + 1))

namespace OddCyc

variable {G : SimpleGraph V} (C : OddCyc G)

theorem n_pos : (0 : ℤ) < C.n := by have := C.three_le; omega

theorem per_mul (i : ℤ) : ∀ k : ℕ, C.f (i + k * C.n) = C.f i
  | 0 => by simp
  | k + 1 => by
    have := C.per (i + k * C.n)
    rw [show i + ((k + 1 : ℕ) : ℤ) * C.n = i + k * C.n + C.n by push_cast; ring, this]
    exact per_mul i k

theorem per_sub (i : ℤ) : C.f (i - C.n) = C.f i := by
  have := C.per (i - C.n)
  rw [sub_add_cancel] at this
  exact this.symm

theorem per_int (i k : ℤ) : C.f (i + k * C.n) = C.f i := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · exact C.per_mul i m
  · have := C.per_mul (i + -(m : ℤ) * C.n) m
    rw [show i + -(m : ℤ) * C.n + m * C.n = i by ring] at this
    exact this.symm

theorem f_emod (i : ℤ) : C.f i = C.f (i % C.n) := by
  have h := Int.emod_add_ediv_mul i C.n
  conv_lhs => rw [← h]
  exact C.per_int _ _

theorem adj' (i : ℤ) : G.Adj (C.f (i + 1)) (C.f i) := (C.adj i).symm

theorem adj_sub (i : ℤ) : G.Adj (C.f i) (C.f (i - 1)) := by
  have := C.adj (i - 1)
  rw [sub_add_cancel] at this
  exact this.symm

/-- Two positions with the same vertex differ by a multiple of `n`. -/
theorem eq_of_f_eq {i j : ℤ} (hi : 0 ≤ i) (hi' : i < C.n) (hj : 0 ≤ j) (hj' : j < C.n)
    (h : C.f i = C.f j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (C.ne i j hij (by omega))
  · exact hij
  · exact absurd h.symm (C.ne j i hij (by omega))

theorem ne_of_emod_ne {i j : ℤ} (h : i % C.n ≠ j % C.n) : C.f i ≠ C.f j := by
  rw [C.f_emod i, C.f_emod j]
  intro he
  have hn := C.n_pos
  exact h (C.eq_of_f_eq (Int.emod_nonneg _ (ne_of_gt hn)) (Int.emod_lt_of_pos _ hn)
    (Int.emod_nonneg _ (ne_of_gt hn)) (Int.emod_lt_of_pos _ hn) he)

/-- Positions with the same vertex are congruent mod `n`. -/
theorem emod_eq_of_f_eq {i j : ℤ} (h : C.f i = C.f j) : i % C.n = j % C.n := by
  by_contra hne
  exact C.ne_of_emod_ne hne h

/-- Distinct positions in a window of length `< n` carry distinct vertices. -/
theorem ne' {i j : ℤ} (h : i ≠ j) (h1 : i < j + C.n) (h2 : j < i + C.n) : C.f i ≠ C.f j := by
  rcases lt_or_gt_of_ne h with hij | hij
  · exact C.ne i j hij h2
  · exact fun he => C.ne j i hij h1 he.symm

/-- Rotation: `f' i = f (i + k)`. -/
def rot (k : ℤ) : OddCyc G where
  n := C.n
  three_le := C.three_le
  odd := C.odd
  f := fun i => C.f (i + k)
  per := fun i => by
    show C.f (i + C.n + k) = C.f (i + k)
    rw [show i + C.n + k = i + k + C.n by ring]; exact C.per _
  ne := fun i j hij hj => C.ne (i + k) (j + k) (by omega) (by omega)
  adj := fun i => by
    show G.Adj (C.f (i + k)) (C.f (i + 1 + k))
    rw [show i + 1 + k = i + k + 1 by ring]; exact C.adj _

theorem rot_f (k i : ℤ) : (C.rot k).f i = C.f (i + k) := rfl

theorem rot_n (k : ℤ) : (C.rot k).n = C.n := rfl

/-- Reflection: `f' i = f (k − i)`. -/
def refl (k : ℤ) : OddCyc G where
  n := C.n
  three_le := C.three_le
  odd := C.odd
  f := fun i => C.f (k - i)
  per := fun i => by
    show C.f (k - (i + C.n)) = C.f (k - i)
    rw [show k - (i + C.n) = k - i - C.n by ring]; exact C.per_sub _
  ne := fun i j hij hj => fun h => C.ne (k - j) (k - i) (by omega) (by omega) h.symm
  adj := fun i => by
    show G.Adj (C.f (k - i)) (C.f (k - (i + 1)))
    rw [show k - (i + 1) = k - i - 1 by ring]; exact C.adj_sub _

theorem refl_f (k i : ℤ) : (C.refl k).f i = C.f (k - i) := rfl

theorem refl_n (k : ℤ) : (C.refl k).n = C.n := rfl

/-- `x` is a vertex of the cycle. -/
def Mem (x : V) : Prop := ∃ i : ℤ, C.f i = x

theorem mem_f (i : ℤ) : C.Mem (C.f i) := ⟨i, rfl⟩

theorem Mem.exists_lt {x : V} (h : C.Mem x) : ∃ i : ℤ, 0 ≤ i ∧ i < C.n ∧ C.f i = x := by
  obtain ⟨i, rfl⟩ := h
  have hn := C.n_pos
  exact ⟨i % C.n, Int.emod_nonneg _ (ne_of_gt hn), Int.emod_lt_of_pos _ hn, (C.f_emod i).symm⟩

/-! ### The cycle edges -/

/-- The edges `f i f (i + 1)`, `0 ≤ i < n`. -/
noncomputable def edges [DecidableEq V] : Finset (Sym2 V) :=
  (Finset.range C.n).image fun i : ℕ => s(C.f (i : ℤ), C.f ((i : ℤ) + 1))

theorem edges_card [DecidableEq V] : C.edges.card = C.n := by
  unfold edges
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  simp only at hab
  have h3 := C.three_le
  rw [Sym2.eq_iff] at hab
  rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
  · rcases lt_trichotomy a b with h | h | h
    · exact absurd h1 (C.ne _ _ (by omega) (by omega))
    · exact h
    · exact absurd h1.symm (C.ne _ _ (by omega) (by omega))
  · rcases lt_trichotomy a b with h | h | h
    · rcases lt_or_eq_of_le (show (a : ℤ) + 1 ≤ b by omega) with h' | h'
      · exact absurd h2 (C.ne _ _ h' (by omega))
      · rw [← h'] at h1
        exact absurd h1 (C.ne _ _ (by omega) (by omega))
    · exact h
    · rcases lt_or_eq_of_le (show (b : ℤ) + 1 ≤ a by omega) with h' | h'
      · exact absurd h1.symm (C.ne _ _ h' (by omega))
      · rw [← h'] at h2
        exact absurd h2.symm (C.ne _ _ (by omega) (by omega))

theorem edges_sub [DecidableEq V] [Fintype V] [DecidableRel G.Adj] : C.edges ⊆ G.edgeFinset := by
  intro e he
  unfold edges at he
  simp only [Finset.mem_image, Finset.mem_range] at he
  obtain ⟨i, _, rfl⟩ := he
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact C.adj i

theorem n_le_card [DecidableEq V] [Fintype V] [DecidableRel G.Adj] : C.n ≤ G.edgeFinset.card := by
  rw [← C.edges_card]; exact Finset.card_le_card C.edges_sub

/-- An edge with an end off the cycle is not a cycle edge. -/
theorem not_mem_edges [DecidableEq V] {x y : V} (hx : ¬ C.Mem x) : s(x, y) ∉ C.edges := by
  intro h
  unfold edges at h
  simp only [Finset.mem_image, Finset.mem_range] at h
  obtain ⟨i, _, hi⟩ := h
  rw [Sym2.eq_iff] at hi
  rcases hi with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact hx ⟨_, h1⟩
  · exact hx ⟨_, h2⟩

theorem succ_le_card [DecidableEq V] [Fintype V] [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y)
    (hx : ¬ C.Mem x) : C.n + 1 ≤ G.edgeFinset.card := by
  have hsub : insert s(x, y) C.edges ⊆ G.edgeFinset := by
    intro e he
    rw [Finset.mem_insert] at he
    rcases he with rfl | he
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hxy
    · exact C.edges_sub he
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (C.not_mem_edges hx), C.edges_card] at this
  exact this

end OddCyc

/-! ### Odd cycles from closed paths and from cycle walks -/

/-- A closed path `p 0, …, p (L − 1), p 0` of odd length `L ≥ 3` without repetition. -/
def OddCyc.ofPath {G : SimpleGraph V} (L : ℕ) (hL : 3 ≤ L) (hodd : L % 2 = 1) (p : ℤ → V)
    (hinj : ∀ i j : ℤ, 0 ≤ i → i < j → j < L → p i ≠ p j)
    (hadj : ∀ k : ℤ, 0 ≤ k → k + 1 < L → G.Adj (p k) (p (k + 1)))
    (hclose : G.Adj (p (L - 1)) (p 0)) : OddCyc G where
  n := L
  three_le := hL
  odd := hodd
  f := fun i => p (i % L)
  per := fun i => by
    show p ((i + L) % L) = p (i % L)
    rw [Int.add_emod_right]
  ne := fun i j hij hj => by
    show p (i % L) ≠ p (j % L)
    have hL0 : (0 : ℤ) < L := by omega
    have hi0 := Int.emod_nonneg i (ne_of_gt hL0)
    have hj0 := Int.emod_nonneg j (ne_of_gt hL0)
    have hi1 := Int.emod_lt_of_pos i hL0
    have hj1 := Int.emod_lt_of_pos j hL0
    have hne : i % L ≠ j % L := by
      intro he
      have hd : (L : ℤ) ∣ j - i := by
        rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, he, sub_self, Int.zero_emod]
      obtain ⟨q, hq⟩ := hd
      rcases le_or_gt q 0 with hq0 | hq0
      · have : (L : ℤ) * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hq0
        omega
      · have : (L : ℤ) * 1 ≤ L * q := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact hinj _ _ hi0 h hj1
    · exact fun e => hinj _ _ hj0 h hi1 e.symm
  adj := fun i => by
    show G.Adj (p (i % L)) (p ((i + 1) % L))
    have hL0 : (0 : ℤ) < L := by omega
    have hi0 := Int.emod_nonneg i (ne_of_gt hL0)
    have hi1 := Int.emod_lt_of_pos i hL0
    have hs : (i + 1) % L = (i % L + 1) % L := (Int.emod_add_emod i L 1).symm
    rw [hs]
    by_cases hc : i % L + 1 < L
    · rw [Int.emod_eq_of_lt (by omega) hc]
      exact hadj _ hi0 hc
    · rw [show i % L + 1 = L by omega, Int.emod_self]
      rw [show i % L = (L : ℤ) - 1 by omega]
      exact hclose

theorem OddCyc.ofPath_f {G : SimpleGraph V} (L : ℕ) (hL : 3 ≤ L) (hodd : L % 2 = 1) (p : ℤ → V)
    (hinj) (hadj) (hclose) {k : ℤ} (hk0 : 0 ≤ k) (hk : k < L) :
    (OddCyc.ofPath (G := G) L hL hodd p hinj hadj hclose).f k = p k := by
  show p (k % L) = p k
  rw [Int.emod_eq_of_lt hk0 hk]

theorem OddCyc.ofPath_n {G : SimpleGraph V} (L : ℕ) (hL : 3 ≤ L) (hodd : L % 2 = 1) (p : ℤ → V)
    (hinj) (hadj) (hclose) : (OddCyc.ofPath (G := G) L hL hodd p hinj hadj hclose).n = L := rfl

/-- The odd cycle of a cycle walk of odd length. -/
theorem OddCyc.exists_of_walk {G : SimpleGraph V} {u : V} (c : G.Walk u u) (hc : c.IsCycle)
    (hodd : Odd c.length) : ∃ C : OddCyc G, C.n = c.length ∧ C.f 0 = u := by
  have h3 := hc.three_le_length
  have hL : c.length % 2 = 1 := Nat.odd_iff.mp hodd
  let p : ℤ → V := fun k => c.getVert k.toNat
  have hinj : ∀ i j, 0 ≤ i → i < j → j < (c.length : ℤ) → p i ≠ p j := by
    intro i j hi hij hj he
    have := hc.getVert_injOn' (show i.toNat ≤ c.length - 1 by omega)
      (show j.toNat ≤ c.length - 1 by omega) he
    omega
  have hadj : ∀ k, 0 ≤ k → k + 1 < (c.length : ℤ) → G.Adj (p k) (p (k + 1)) := by
    intro k hk hk1
    show G.Adj (c.getVert k.toNat) (c.getVert (k + 1).toNat)
    rw [show (k + 1).toNat = k.toNat + 1 by omega]
    exact c.adj_getVert_succ (by omega)
  have hclose : G.Adj (p ((c.length : ℤ) - 1)) (p 0) := by
    show G.Adj (c.getVert ((c.length : ℤ) - 1).toNat) (c.getVert (0 : ℤ).toNat)
    have := c.adj_getVert_succ (i := c.length - 1) (by omega)
    rw [show c.length - 1 + 1 = c.length by omega, Walk.getVert_length] at this
    rw [show ((c.length : ℤ) - 1).toNat = c.length - 1 by omega]
    simpa [Walk.getVert_zero] using this
  refine ⟨OddCyc.ofPath c.length h3 hL p hinj hadj hclose, rfl, ?_⟩
  show c.getVert ((0 : ℤ) % (c.length : ℤ)).toNat = u
  simp [Walk.getVert_zero]

/-! ### Edges on odd cycles and chords -/

/-- The edge `u v` lies on an odd cycle, labelled with `f 0 = u`, `f 1 = v`. -/
def OnOddCycle (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ C : OddCyc G, C.f 0 = u ∧ C.f 1 = v

theorem OnOddCycle.symm {G : SimpleGraph V} {u v : V} (h : OnOddCycle G u v) :
    OnOddCycle G v u := by
  obtain ⟨C, h0, h1⟩ := h
  refine ⟨C.refl 1, ?_, ?_⟩
  · rw [OddCyc.refl_f]; simpa using h1
  · rw [OddCyc.refl_f]; simpa using h0

/-- The closing edge of an odd closed path lies on an odd cycle. -/
theorem OddCyc.onOdd_close {G : SimpleGraph V} (L : ℕ) (hL : 3 ≤ L) (hodd : L % 2 = 1) (p : ℤ → V)
    (hinj : ∀ i j : ℤ, 0 ≤ i → i < j → j < L → p i ≠ p j)
    (hadj : ∀ k : ℤ, 0 ≤ k → k + 1 < L → G.Adj (p k) (p (k + 1)))
    (hclose : G.Adj (p (L - 1)) (p 0)) : OnOddCycle G (p ((L : ℤ) - 1)) (p 0) := by
  refine ⟨(OddCyc.ofPath L hL hodd p hinj hadj hclose).rot ((L : ℤ) - 1), ?_, ?_⟩
  · show p ((0 + ((L : ℤ) - 1)) % L) = p ((L : ℤ) - 1)
    rw [zero_add, Int.emod_eq_of_lt (by omega) (by omega)]
  · show p ((1 + ((L : ℤ) - 1)) % L) = p 0
    rw [show (1 : ℤ) + ((L : ℤ) - 1) = L by ring, Int.emod_self]

/-- **Chords.** If both ends of an edge `u v` lie on an odd cycle, then `u v` lies on an odd cycle. -/
theorem OddCyc.chord {G : SimpleGraph V} (C : OddCyc G) {u v : V} (huv : G.Adj u v)
    (hu : C.Mem u) (hv : C.Mem v) : OnOddCycle G u v := by
  obtain ⟨i, hi0, hi1, rfl⟩ := hu.exists_lt
  obtain ⟨j0, hj0, hj1, rfl⟩ := hv.exists_lt
  have hn := C.three_le
  have hnpos := C.n_pos
  obtain ⟨j, hj⟩ : ∃ j, j = (j0 - i) % C.n := ⟨_, rfl⟩
  have hjlo : 0 ≤ j := by rw [hj]; exact Int.emod_nonneg _ (ne_of_gt hnpos)
  have hjhi : j < C.n := by rw [hj]; exact Int.emod_lt_of_pos _ hnpos
  have hfj : C.f j0 = C.f (i + j) := by
    rw [C.f_emod j0, C.f_emod (i + j)]
    congr 1
    rw [hj, add_comm, Int.emod_add_emod, sub_add_cancel]
  rw [hfj] at huv ⊢
  have hjpos : 0 < j := by
    rcases lt_or_eq_of_le hjlo with h | h
    · exact h
    · exfalso; apply huv.ne; rw [← h, add_zero]
  rcases Nat.even_or_odd (j.toNat + 1) with he | ho
  · -- the arc `f (i + j), …, f (i + n)` closed by `u v` has odd length `n − j + 1`
    have hL : (C.n - j.toNat + 1) % 2 = 1 := by
      have := C.odd; rcases he with ⟨t, ht⟩; omega
    have h3 : 3 ≤ C.n - j.toNat + 1 := by omega
    have key := OddCyc.onOdd_close (G := G) (C.n - j.toNat + 1) h3 hL (fun k => C.f (i + j + k))
      (fun a b ha hab hb => C.ne _ _ (by omega) (by omega))
      (fun k _ _ => by
        rw [show i + j + (k + 1) = i + j + k + 1 by ring]
        exact C.adj _)
      (by
        rw [show i + j + (((C.n - j.toNat + 1 : ℕ) : ℤ) - 1) = i + C.n by omega, C.per, add_zero]
        exact huv)
    rwa [show i + j + (((C.n - j.toNat + 1 : ℕ) : ℤ) - 1) = i + C.n by omega, C.per,
      add_zero] at key
  · -- the arc `f i, …, f (i + j)` closed by `v u` has odd length `j + 1`
    have hL : (j.toNat + 1) % 2 = 1 := Nat.odd_iff.mp ho
    have h3 : 3 ≤ j.toNat + 1 := by omega
    have key := OddCyc.onOdd_close (G := G) (j.toNat + 1) h3 hL (fun k => C.f (i + k))
      (fun a b ha hab hb => C.ne _ _ (by omega) (by omega))
      (fun k _ _ => by
        rw [show i + (k + 1) = i + k + 1 by ring]
        exact C.adj _)
      (by
        rw [show i + (((j.toNat + 1 : ℕ) : ℤ) - 1) = i + j by omega, add_zero]
        exact huv.symm)
    rw [show i + (((j.toNat + 1 : ℕ) : ℤ) - 1) = i + j by omega, add_zero] at key
    exact key.symm

/-! ### First sign change -/

/-- If `η 1 > 0` and `η (y₀ + 1) ≤ 0` with `y₀ ≥ 1`, then there is a first `y ∈ [1, y₀]` with
`η > 0` on `[1, y]` and `η (y + 1) ≤ 0`. -/
theorem exists_first_nonpos (η : ℤ → ℝ) (h1 : 0 < η 1) (y₀ : ℕ) (hy₀ : η ((y₀ : ℤ) + 1) ≤ 0) :
    ∃ y : ℕ, 1 ≤ y ∧ y ≤ y₀ ∧ (∀ x : ℤ, 1 ≤ x → x ≤ y → 0 < η x) ∧ η ((y : ℤ) + 1) ≤ 0 := by
  classical
  have hex : ∃ y : ℕ, η ((y : ℤ) + 1) ≤ 0 := ⟨y₀, hy₀⟩
  refine ⟨Nat.find hex, ?_, Nat.find_min' hex hy₀, ?_, Nat.find_spec hex⟩
  · by_contra h0
    have : Nat.find hex = 0 := by omega
    have hs := Nat.find_spec hex
    rw [this] at hs
    simp only [Nat.cast_zero, zero_add] at hs
    linarith
  · intro x hx1 hxy
    have hlt : (x - 1).toNat < Nat.find hex := by omega
    have := not_le.mp (Nat.find_min hex hlt)
    rwa [show ((x - 1).toNat : ℤ) + 1 = x by omega] at this

/-! ### Lemma 3.3: 2-colourings of odd cycles -/

/-- **Lemma 3.3.** For a 2-colouring of an odd cycle (a periodic `c : ℤ → Prop` of odd period),
either three consecutive vertices have the same colour, or some `j` has `c j ↔ c (j + 1)`,
`c (j + 1) ↔ ¬ c (j + 2)` and `c (j + 2) ↔ ¬ c (j + 3)`. -/
theorem colour_pattern (n : ℕ) (hodd : n % 2 = 1) (c : ℤ → Prop) (hper : ∀ i, c (i + n) ↔ c i) :
    (∃ j, (c j ↔ c (j + 1)) ∧ (c (j + 1) ↔ c (j + 2))) ∨
      (∃ j, (c j ↔ c (j + 1)) ∧ (c (j + 1) ↔ ¬ c (j + 2)) ∧ (c (j + 2) ↔ ¬ c (j + 3))) := by
  by_contra hno
  simp only [not_or, not_exists, not_and] at hno
  obtain ⟨h3, hp⟩ := hno
  -- some edge is monochromatic
  have hmono : ∃ j, (c j ↔ c (j + 1)) := by
    by_contra hall
    simp only [not_exists] at hall
    -- all edges bichromatic: `c (j + 2 k) ↔ c j` and `c (j + 2 k + 1) ↔ ¬ c j`
    have hk : ∀ k : ℕ, (c (2 * (k : ℤ)) ↔ c 0) ∧ (c (2 * (k : ℤ) + 1) ↔ ¬ c 0) := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, zero_add]
        refine ⟨trivial, ?_⟩
        have := hall 0
        rw [zero_add] at this
        tauto
      | succ k ih =>
        have e1 := hall (2 * (k : ℤ) + 1)
        have e2 := hall (2 * ((k : ℤ) + 1))
        push_cast
        rw [show 2 * ((k : ℤ) + 1) = 2 * (k : ℤ) + 1 + 1 by ring] at e2 ⊢
        tauto
    obtain ⟨_, hodd'⟩ := hk (n / 2)
    have hn : 2 * ((n / 2 : ℕ) : ℤ) + 1 = 0 + n := by omega
    rw [hn, hper] at hodd'
    tauto
  obtain ⟨j₀, hj₀⟩ := hmono
  -- the monochromatic edges propagate in steps of two
  have hstep : ∀ k : ℕ, (c (j₀ + 2 * k) ↔ c (j₀ + 2 * k + 1)) := by
    intro k
    induction k with
    | zero => simpa using hj₀
    | succ k ih =>
      have a := h3 (j₀ + 2 * k) ih
      have b := hp (j₀ + 2 * k) ih
      push_cast
      rw [show j₀ + 2 * ((k : ℤ) + 1) = j₀ + 2 * k + 2 by ring,
        show j₀ + 2 * k + 2 + 1 = j₀ + 2 * k + 3 by ring]
      have a' : c (j₀ + 2 * k + 1) ↔ ¬ c (j₀ + 2 * k + 2) := by tauto
      have b' := b a'
      tauto
  have hlast := hstep (n / 2)
  have hx := h3 (j₀ + 2 * ((n / 2 : ℕ) : ℤ)) hlast
  rw [show j₀ + 2 * ((n / 2 : ℕ) : ℤ) + 2 = (j₀ + 1) + n by omega, hper,
    show j₀ + 2 * ((n / 2 : ℕ) : ℤ) + 1 = j₀ + n by omega, hper] at hx
  tauto

end CapsetPaper.PartII.OddCycle
