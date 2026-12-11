module

public import CapsetPaper.PartII.Colour.Statements
public import CapsetPaper.PartII.Lemmas

/-!
# Theorem 8.23: basic tools

* `triEdges Q` — the edges of the triangle on `Q`; `sum_edgeFinset_eq`: for a triangle
  decomposition `T`, a sum over the edges of `G` is the sum over the members of `T` of the sums over
  their three edges ("the triangles partition `E`").
* `dE d`, `sQ d Q` — `d` on an edge and the side sum `s_Q`; `edgeSum_eq_sum_sQ`, `sQ_three`.
* `crossWeight_eq_sum` — `w_ij(π)` as a sum over the triangles.
* `MassBound d` — the mass rows `2 λᵀ D λ ≤ 1` (the normalization `C(d) ≤ 1`); `massBound_pts`:
  the mass row of a probability vector carried by finitely many listed points, as a double sum
  over the list (repetitions allowed); `MassBound.le_one`.
* `exists_eq_triple`, `exists_third` — a member of `T` through given vertices.
* `finIdx R` — an injection of a three-element set `R` into `Fin 3`.
-/

@[expose] public section

namespace CapsetPaper.PartII.Colour

open Finset CapsetPaper.PartII

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### The edges of a triangle and the edge partition -/

/-- The edges `{uv : u ≠ v ∈ Q}` of the complete graph on `Q`. -/
def triEdges (Q : Finset V) : Finset (Sym2 V) := Q.sym2.filter (fun e => ¬ e.IsDiag)

omit [Fintype V] in
theorem mem_triEdges {Q : Finset V} {u v : V} : s(u, v) ∈ triEdges Q ↔ u ∈ Q ∧ v ∈ Q ∧ u ≠ v := by
  simp only [triEdges, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff, and_assoc]

omit [Fintype V] in
theorem triEdges_three {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    triEdges ({a, b, c} : Finset V) = {s(a, b), s(a, c), s(b, c)} := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
    rw [mem_triEdges]
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨hu, hv, huv⟩
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp_all
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;>
        simp_all [eq_comm]

omit [Fintype V] in
theorem sum_triEdges_three {M : Type*} [AddCommMonoid M] (f : Sym2 V → M) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ e ∈ triEdges ({a, b, c} : Finset V), f e = f s(a, b) + f s(a, c) + f s(b, c) := by
  rw [triEdges_three hab hac hbc, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton,
    add_assoc]
  all_goals simp [hab, hac, hbc, Ne.symm hab, Ne.symm hbc]

section Decomposition

variable {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}

theorem edgeFinset_eq_biUnion (hT : IsTriangleDecomposition G T) :
    G.edgeFinset = T.biUnion triEdges := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_biUnion,
      mem_triEdges]
    constructor
    · intro h
      obtain ⟨Q, ⟨hQ, hu, hv⟩, -⟩ := hT.existsUnique u v h
      exact ⟨Q, hQ, hu, hv, h.ne⟩
    · rintro ⟨Q, hQ, hu, hv, huv⟩
      exact hT.isClique Q hQ hu hv huv

omit [Fintype V] [DecidableRel G.Adj] in
theorem triEdges_pairwiseDisjoint (hT : IsTriangleDecomposition G T) :
    (T : Set (Finset V)).PairwiseDisjoint triEdges := by
  intro Q hQ Q' hQ' hne
  rw [Function.onFun, Finset.disjoint_left]
  intro e he he'
  induction e using Sym2.ind with
  | h u v =>
    rw [mem_triEdges] at he he'
    have hadj := hT.isClique Q hQ he.1 he.2.1 he.2.2
    obtain ⟨Q0, -, huniq⟩ := hT.existsUnique u v hadj
    exact hne ((huniq Q ⟨hQ, he.1, he.2.1⟩).trans (huniq Q' ⟨hQ', he'.1, he'.2.1⟩).symm)

/-- The triangles partition `E`: a sum over the edges is the sum over the triangles of the sums
over their edges. -/
theorem sum_edgeFinset_eq (hT : IsTriangleDecomposition G T) {M : Type*} [AddCommMonoid M]
    (f : Sym2 V → M) : ∑ e ∈ G.edgeFinset, f e = ∑ Q ∈ T, ∑ e ∈ triEdges Q, f e := by
  rw [edgeFinset_eq_biUnion hT, Finset.sum_biUnion (triEdges_pairwiseDisjoint hT)]

end Decomposition

/-! ### Side sums -/

/-- `d` on an edge `e = uv`: `(d(u,v) + d(v,u))/2` (the summand of `edgeSum`). -/
noncomputable def dE (d : V → V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => (d u v + d v u) / 2, fun u v => by simp only [add_comm]⟩

/-- The side sum `s_Q = ∑_{e ⊆ Q} d(e)`. -/
noncomputable def sQ (d : V → V → ℝ) (Q : Finset V) : ℝ := ∑ e ∈ triEdges Q, dE d e

omit [Fintype V] [DecidableEq V] in
theorem dE_mk {d : V → V → ℝ} (hd : IsPseudometric d) (u v : V) : dE d s(u, v) = d u v := by
  simp only [dE, Sym2.lift_mk]
  rw [hd.symm v u]
  ring

theorem edgeSum_eq_sum_sQ {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}
    (hT : IsTriangleDecomposition G T) (d : V → V → ℝ) : edgeSum G d = ∑ Q ∈ T, sQ d Q :=
  sum_edgeFinset_eq hT (dE d)

omit [Fintype V] in
theorem sQ_three {d : V → V → ℝ} (hd : IsPseudometric d) {a b c : V} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : sQ d {a, b, c} = d a b + d a c + d b c := by
  rw [sQ, sum_triEdges_three _ hab hac hbc, dE_mk hd, dE_mk hd, dE_mk hd]

/-- `w_ij(π)` as a sum over the triangles of a decomposition. -/
theorem crossWeight_eq_sum {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}
    (hT : IsTriangleDecomposition G T) (π : V → Fin 3) (i j : Fin 3) :
    crossWeight G π i j =
      ∑ Q ∈ T, ∑ e ∈ triEdges Q, (if e.map π = s(i, j) then 1 else 0) := by
  rw [crossWeight, Finset.card_filter]
  exact sum_edgeFinset_eq hT _

/-! ### Mass rows -/

/-- The **mass rows** with bound `1`: `2 ∑_{u,v} λ_u λ_v d(u,v) ≤ 1` for every probability vector
`λ` (for `d/C(d)` this is `le_Cq`). -/
def MassBound (d : V → V → ℝ) : Prop :=
  ∀ w ∈ probVec V, 2 * ∑ u, ∑ v, w u * w v * d u v ≤ 1

theorem sum_pts_mul {k : ℕ} (p : Fin k → V) (w : Fin k → ℝ) (f : V → ℝ) :
    ∑ u, (∑ i, if p i = u then w i else 0) * f u = ∑ i, w i * f (p i) := by
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

/-- The mass row (with any bound `B`) of the probability vector with mass `w i` at the point `p i`
(`i < k`; the points need not be distinct). -/
theorem le_pts {d : V → V → ℝ} {B : ℝ}
    (hM : ∀ w ∈ probVec V, 2 * ∑ u, ∑ v, w u * w v * d u v ≤ B) {k : ℕ} (p : Fin k → V)
    (w : Fin k → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    2 * ∑ i, ∑ j, w i * w j * d (p i) (p j) ≤ B := by
  set lam : V → ℝ := fun u => ∑ i, if p i = u then w i else 0 with hlam_def
  have hlam : lam ∈ probVec V := by
    refine ⟨fun u => Finset.sum_nonneg fun i _ => ?_, ?_⟩
    · split_ifs
      · exact hw0 i
      · exact le_refl 0
    · simp only [lam]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact hw1
  have hsum : ∀ f : V → ℝ, ∑ u, lam u * f u = ∑ i, w i * f (p i) := fun f => sum_pts_mul p w f
  have key : ∑ u, ∑ v, lam u * lam v * d u v = ∑ i, ∑ j, w i * w j * d (p i) (p j) := by
    calc ∑ u, ∑ v, lam u * lam v * d u v = ∑ u, lam u * ∑ v, lam v * d u v := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          ring
      _ = ∑ u, lam u * ∑ j, w j * d u (p j) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [show (∑ v, lam v * d u v) = ∑ j, w j * d u (p j) from hsum (fun v => d u v)]
      _ = ∑ i, w i * ∑ j, w j * d (p i) (p j) := hsum (fun u => ∑ j, w j * d u (p j))
      _ = ∑ i, ∑ j, w i * w j * d (p i) (p j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  rw [← key]
  exact hM lam hlam

/-- The mass row of the probability vector with mass `w i` at the point `p i`, bound `1`. -/
theorem massBound_pts {d : V → V → ℝ} (hM : MassBound d) {k : ℕ} (p : Fin k → V) (w : Fin k → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    2 * ∑ i, ∑ j, w i * w j * d (p i) (p j) ≤ 1 :=
  le_pts hM p w hw0 hw1

/-- `d ≤ 1` under the mass rows (mass `1/2` at `u` and at `v`). -/
theorem MassBound.le_one {d : V → V → ℝ} (hd : IsPseudometric d) (hM : MassBound d) (u v : V) :
    d u v ≤ 1 := by
  have h := massBound_pts hM ![u, v] ![1 / 2, 1 / 2]
    (fun i => by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [hd.self_eq_zero, hd.self_eq_zero, hd.symm v u] at h
  linarith

omit [DecidableEq V] in
/-- Normalization: `d/C(d)` satisfies the mass rows. -/
theorem massBound_div {d : V → V → ℝ} {C : ℝ} (hC : 0 < C) (h : Cq d ≤ C) :
    MassBound (fun u v => d u v / C) := by
  intro w hw
  have h1 := le_Cq d hw
  have e : ∑ u, ∑ v, w u * w v * (d u v / C) = (∑ u, ∑ v, w u * w v * d u v) / C := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [e, mul_div_assoc', div_le_one hC]
  linarith

/-! ### Triangles through given vertices -/

omit [Fintype V] in
theorem exists_eq_triple {Q : Finset V} (hQ : Q.card = 3) {x : V} (hx : x ∈ Q) :
    ∃ a b, x ≠ a ∧ x ≠ b ∧ a ≠ b ∧ Q = {x, a, b} := by
  have h2 : (Q.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, hQ]
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h2
  have ha : a ∈ Q.erase x := by rw [he]; simp
  have hb : b ∈ Q.erase x := by rw [he]; simp
  refine ⟨a, b, (Finset.ne_of_mem_erase ha).symm, (Finset.ne_of_mem_erase hb).symm, hab, ?_⟩
  rw [← Finset.insert_erase hx, he]

omit [Fintype V] in
theorem exists_third {Q : Finset V} (hQ : Q.card = 3) {u v : V} (hu : u ∈ Q) (hv : v ∈ Q)
    (huv : u ≠ v) : ∃ w, u ≠ w ∧ v ≠ w ∧ Q = {u, v, w} := by
  obtain ⟨a, b, hua, hub, hab, rfl⟩ := exists_eq_triple hQ hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact ⟨b, hub, hab, rfl⟩
  · exact ⟨a, hua, hab.symm, by rw [Finset.pair_comm]⟩

/-! ### An injection of a three-element set into `Fin 3` -/

/-- The position of `z` in a fixed enumeration of `R` when `R` has three elements (and `0`
otherwise). -/
noncomputable def finIdx (R : Finset V) (z : V) : Fin 3 :=
  if h : z ∈ R ∧ R.card = 3 then
    Fintype.equivFinOfCardEq (α := {x // x ∈ R}) (n := 3) (by rw [Fintype.card_coe]; exact h.2)
      ⟨z, h.1⟩
  else 0

omit [Fintype V] in
theorem finIdx_inj {R : Finset V} (hR : R.card = 3) {z z' : V} (hz : z ∈ R) (hz' : z' ∈ R)
    (h : finIdx R z = finIdx R z') : z = z' := by
  unfold finIdx at h
  rw [dite_eq_left ⟨hz, hR⟩, dite_eq_left ⟨hz', hR⟩] at h
  have := (Fintype.equivFinOfCardEq _).injective h
  exact congrArg Subtype.val this

end CapsetPaper.PartII.Colour

end
