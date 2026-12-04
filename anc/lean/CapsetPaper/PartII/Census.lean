module

public import CapsetPaper.PartII.Defs
public import Mathlib.Data.Nat.Bits
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The census of graphs on at most six vertices: masks and isomorphism certificates

A graph on `Fin k` is encoded by a mask: bit `pidx k u v` is the adjacency of the pair `u < v`
(pairs in lexicographic order).  For every mask `m < 2^{k(k-1)/2}` the census data give a code:
either an isomorphism certificate (an index `i` into the list of census masks and a permutation
`σ` with `Adj_m(u,v) = Adj_{c_i}(σ u, σ v)`) or, for a disconnected mask, the vertex set `S` of a
component (closed under adjacency, containing `0`, not everything).

* `entryOK k cm m code` — the Boolean checker; `entryOK_sound` — a connected mask graph is
  isomorphic to a census graph.
* `maskOf k G`, `eq_maskGraph_maskOf` — every graph on `Fin k` is a mask graph.
-/

@[expose] public section

namespace CapsetPaper.PartII.Census

/-- Dense lexicographic index of the pair `u < v` of `{0, …, k−1}`. -/
def pidx (k u v : ℕ) : ℕ := u * (2 * k - u - 1) / 2 + (v - u - 1)

/-- Adjacency in the mask graph. -/
def adjM (k m u v : ℕ) : Bool := if u = v then false else m.testBit (pidx k (min u v) (max u v))

theorem adjM_comm (k m u v : ℕ) : adjM k m u v = adjM k m v u := by
  unfold adjM
  by_cases h : u = v
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), min_comm, max_comm]

/-- The graph on `Fin k` encoded by the mask `m`. -/
def maskGraph (k m : ℕ) : SimpleGraph (Fin k) where
  Adj u v := adjM k m u v = true
  symm := ⟨fun u v h => by rw [adjM_comm]; exact h⟩
  loopless := ⟨fun u h => by simp [adjM] at h⟩

instance (k m : ℕ) : DecidableRel (maskGraph k m).Adj := fun u v =>
  inferInstanceAs (Decidable (adjM k m u v = true))

/-- The permutation digit `σ(u)` of a code (base-`k` digits from bit `8` on). -/
def sigma (k code u : ℕ) : ℕ := (code >>> 8) / k ^ u % k

/-- The census index of a code. -/
def cidx (code : ℕ) : ℕ := (code >>> 1) % 128

/-- The checker for one mask. -/
def entryOK (k : ℕ) (cm : List ℕ) (m code : ℕ) : Bool :=
  if code % 2 = 1 then
    decide (cidx code < cm.length) &&
    (List.range k).all (fun u => decide (sigma k code u < k)) &&
    (List.range k).all (fun u => (List.range k).all fun v =>
      decide (u = v) || decide (sigma k code u ≠ sigma k code v)) &&
    (List.range k).all (fun u => (List.range k).all fun v =>
      adjM k m u v == adjM k (cm.getD (cidx code) 0) (sigma k code u) (sigma k code v))
  else
    (code >>> 1).testBit 0 && (List.range k).any (fun v => !(code >>> 1).testBit v) &&
    (List.range k).all (fun u => (List.range k).all fun v =>
      !adjM k m u v || (code >>> 1).testBit u == (code >>> 1).testBit v)

/-- **Soundness of the census checker**: a connected mask graph is isomorphic to a census graph. -/
theorem entryOK_sound {k : ℕ} {cm : List ℕ} {m code : ℕ} (h : entryOK k cm m code = true)
    (hconn : (maskGraph k m).Connected) :
    ∃ i < cm.length, Nonempty (maskGraph k m ≃g maskGraph k (cm.getD i 0)) := by
  unfold entryOK at h
  split_ifs at h with hodd
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hi, hlt⟩, hinj⟩, hadj⟩ := h
    let σ : Fin k → Fin k := fun u => ⟨sigma k code u, hlt u u.2⟩
    have hσinj : Function.Injective σ := by
      intro u v huv
      by_contra hne
      have := hinj u u.2 v v.2
      rcases this with h1 | h1
      · exact hne (Fin.ext h1)
      · exact h1 (congrArg Fin.val huv)
    have hσbij : Function.Bijective σ := (Finite.injective_iff_bijective).1 hσinj
    refine ⟨cidx code, hi, ⟨{ toEquiv := Equiv.ofBijective σ hσbij, map_rel_iff' := ?_ }⟩⟩
    intro u v
    simp only [Equiv.ofBijective_apply, maskGraph]
    rw [hadj u u.2 v v.2]
  · exfalso
    simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range,
      Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h0, ⟨v, hv, hvS⟩⟩, hclosed⟩ := h
    have hk : 0 < k := by omega
    have hreach := hconn.preconnected ⟨0, hk⟩ ⟨v, hv⟩
    obtain ⟨w⟩ := hreach
    -- every vertex on a walk from `0` lies in `S`
    have key : ∀ (a b : Fin k) (p : (maskGraph k m).Walk a b),
        (code >>> 1).testBit a = true → (code >>> 1).testBit b = true := by
      intro a b p
      induction p with
      | nil => exact id
      | cons hab _ ih =>
        intro ha
        apply ih
        rcases hclosed _ (Fin.isLt _) _ (Fin.isLt _) with h1 | h1
        · simp [maskGraph] at hab; rw [hab] at h1; exact absurd h1 (by simp)
        · rw [← h1]; exact ha
    have := key _ _ w h0
    rw [hvS] at this
    exact absurd this (by simp)

/-! ### Every graph on `Fin k` is a mask graph -/

/-- The pairs `u < v < k` in lexicographic order. -/
def pairsList (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun u => (List.range k).filterMap fun v =>
    if u < v then some (u, v) else none

/-- A list of bits as a number (bit `i` is the `i`-th entry). -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (bitsToNat l)

theorem testBit_bitsToNat (l : List Bool) (i : ℕ) : (bitsToNat l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [bitsToNat]
  | cons b l ih =>
    cases i with
    | zero => simp [bitsToNat]
    | succ i => simp [bitsToNat, Nat.testBit_bit_succ, ih]

theorem bitsToNat_lt (l : List Bool) : bitsToNat l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsToNat]
  | cons b l ih =>
    simp only [bitsToNat, List.length_cons, Nat.bit_val, pow_succ]
    cases b <;> simp <;> omega

/-- The mask of a graph on `Fin k`. -/
def maskOf (k : ℕ) (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] : ℕ :=
  bitsToNat ((pairsList k).map fun p =>
    if h : p.1 < k ∧ p.2 < k then decide (G.Adj ⟨p.1, h.1⟩ ⟨p.2, h.2⟩) else false)

/-- The facts about `pidx` and `pairsList` used below, checked for one `k`. -/
def PairsOK (k : ℕ) : Prop :=
  ∀ u < k, ∀ v < k, u < v → (pairsList k)[pidx k u v]? = some (u, v)

instance (k : ℕ) : Decidable (PairsOK k) := by unfold PairsOK; infer_instance

theorem eq_maskGraph_maskOf {k : ℕ} (hk : PairsOK k) (G : SimpleGraph (Fin k))
    [DecidableRel G.Adj] : G = maskGraph k (maskOf k G) := by
  ext u v
  simp only [maskGraph, adjM, maskOf, testBit_bitsToNat]
  by_cases huv : u = v
  · subst huv; simp
  · have hne : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
    rw [ite_eq_right hne]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hk u u.2 v v.2 h]
      simp
    · rw [min_eq_right h.le, max_eq_left h.le]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hk v v.2 u u.2 h]
      simp [G.adj_comm]

theorem maskOf_lt (k : ℕ) (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] :
    maskOf k G < 2 ^ (pairsList k).length := by
  have := bitsToNat_lt ((pairsList k).map fun p =>
    if h : p.1 < k ∧ p.2 < k then decide (G.Adj ⟨p.1, h.1⟩ ⟨p.2, h.2⟩) else false)
  unfold maskOf
  simpa using this

/-- **Census reduction**: if every mask below `2^{|pairs|}` has a valid code, every connected
graph on `Fin k` is isomorphic to a census graph. -/
theorem census_of_codes {k : ℕ} {cm : List ℕ} (hk : PairsOK k)
    (hcodes : ∀ m < 2 ^ (pairsList k).length, ∃ code, entryOK k cm m code = true)
    (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ i < cm.length, Nonempty (G ≃g maskGraph k (cm.getD i 0)) := by
  obtain ⟨code, hcode⟩ := hcodes _ (maskOf_lt k G)
  have hG' : (maskGraph k (maskOf k G)).Connected := by
    rw [← eq_maskGraph_maskOf hk G]; exact hG
  obtain ⟨i, hi, ⟨φ⟩⟩ := entryOK_sound hcode hG'
  refine ⟨i, hi, ⟨?_⟩⟩
  rw [eq_maskGraph_maskOf hk G] at *
  exact φ

end CapsetPaper.PartII.Census

end
