module

public import CapsetPaper.PartII.Colour.StepBC
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Theorem 8.23, step (d): chains of triangles and the colouring

`Setup G T d h` collects the hypotheses of step (d) for a normalized Ptolemaic pseudometric `d`
(mass rows with bound `1`) and a parameter `h ≥ 0` with `δ_Q ≤ h²` and `Δ = δ_Q + δ_{Q'} ≤ h²`
(in the proof `h = √ε`); then the paper's `η*` and `μ*` are `2h + h²/3` and
`muB h = 2(2h + h²/3) + 32(h² + h⁴) + 4h²`.

* `Setup.side`, `Setup.adj` — step (a): sides of the triangles of `T` are within `2h + h²/3` of
  `3/4`; adjacent vertices are at distance at least `3/4 − (2h + h²/3)`.
* `Setup.bowtie` — step (c): for two triangles of `T` with a common vertex, every vertex of the
  second lies within `μ*` of a vertex of the first.
* `triGraph T` — the triangles of `T`, adjacent when they share a vertex; `Setup.walk` — along a
  walk of length `k`, every vertex of the last triangle lies within `k μ*` of a vertex of the first
  (induction along the chain); `Setup.near` — within `ρ = (t − 1) μ*` along a path.
* `Setup.colorable` — if `2ρ < 3/4 − η*`, colouring each vertex by the vertex of the reference
  triangle of its component (of `triGraph T`) within `ρ` is a proper `3`-colouring.
-/

@[expose] public section

namespace CapsetPaper.PartII.Colour

open Finset CapsetPaper.PartII

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The bound `μ* = 2η* + 32(h² + h⁴) + 4h²` with `η* = 2h + h²/3`. -/
noncomputable def muB (h : ℝ) : ℝ :=
  2 * (2 * h + h ^ 2 / 3) + 32 * (h ^ 2 + (h ^ 2) ^ 2) + 4 * h ^ 2

theorem muB_nonneg {h : ℝ} (hh : 0 ≤ h) : 0 ≤ muB h := by
  unfold muB; positivity

/-- The hypotheses of step (d). -/
structure Setup (G : SimpleGraph V) (T : Finset (Finset V)) (d : V → V → ℝ) (h : ℝ) : Prop where
  hT : IsTriangleDecomposition G T
  hd : IsPseudometric d
  hP : IsPtolemaic d
  hM : MassBound d
  hh : 0 ≤ h
  hδ : ∀ Q ∈ T, 9 / 4 - sQ d Q ≤ h ^ 2
  hΔ : ∀ Q ∈ T, ∀ Q' ∈ T, Q ≠ Q' → 9 / 2 - sQ d Q - sQ d Q' ≤ h ^ 2
  hsmall : 2 * h + h ^ 2 / 3 ≤ 1 / 4

namespace Setup

variable {G : SimpleGraph V} {T : Finset (Finset V)} {d : V → V → ℝ} {h : ℝ}

/-- Step (a): every side of a triangle of `T` is within `η* = 2h + h²/3` of `3/4`. -/
theorem side (S : Setup G T d h) {Q : Finset V} (hQ : Q ∈ T) {u v : V} (hu : u ∈ Q) (hv : v ∈ Q)
    (huv : u ≠ v) : |d u v - 3 / 4| ≤ 2 * h + h ^ 2 / 3 := by
  obtain ⟨w, huw, hvw, rfl⟩ := exists_third (S.hT.card_eq_three _ hQ) hu hv huv
  have hs := sQ_three S.hd huv huw hvw
  refine side_bound S.hd S.hM u v w S.hh ?_
  rw [← hs]
  exact S.hδ _ hQ

/-- Adjacent vertices are at distance at least `3/4 − η*`. -/
theorem adj (S : Setup G T d h) {u v : V} (huv : G.Adj u v) :
    3 / 4 - (2 * h + h ^ 2 / 3) ≤ d u v := by
  obtain ⟨Q, ⟨hQ, hu, hv⟩, -⟩ := S.hT.existsUnique u v huv
  have := S.side hQ hu hv huv.ne
  rw [abs_le] at this
  linarith [this.1]

/-- Step (c): for distinct triangles `Q, Q'` of `T` with a common vertex, every vertex of `Q'`
lies within `μ*` of some vertex of `Q`. -/
theorem bowtie' (S : Setup G T d h) {Q Q' : Finset V} (hQ : Q ∈ T) (hQ' : Q' ∈ T) (hne : Q ≠ Q')
    {x : V} (hxQ : x ∈ Q) (hxQ' : x ∈ Q') : ∀ v ∈ Q', ∃ w ∈ Q, d v w ≤ muB h := by
  have hη : 0 ≤ 2 * h + h ^ 2 / 3 := by have := S.hh; positivity
  have hμ := muB_nonneg S.hh
  obtain ⟨a, b, hxa, hxb, hab, rfl⟩ := exists_eq_triple (S.hT.card_eq_three _ hQ) hxQ
  obtain ⟨c, e, hxc, hxe, hce, rfl⟩ := exists_eq_triple (S.hT.card_eq_three _ hQ') hxQ'
  have hsQ := sQ_three S.hd hxa hxb hab
  have hsQ' := sQ_three S.hd hxc hxe hce
  have hΔ := S.hΔ _ hQ _ hQ' hne
  rw [hsQ, hsQ'] at hΔ
  have hA := S.side hQ (by simp) (by simp) hab
  have hB := S.side hQ' (by simp) (by simp) hce
  have hB2 : 1 / 2 ≤ d c e := by
    have := (abs_le.1 hB).1
    linarith [S.hsmall]
  have key := bowtie S.hd S.hP S.hM x a b c e (sq_nonneg h) hη hΔ hA hB hB2
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨v, by simp, by rw [S.hd.self_eq_zero]; exact hμ⟩
  · rcases key with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact ⟨a, by simp, by rw [S.hd.symm]; exact h1⟩
    · exact ⟨b, by simp, by rw [S.hd.symm]; exact h2⟩
  · rcases key with ⟨-, h1⟩ | ⟨h2, -⟩
    · exact ⟨b, by simp, by rw [S.hd.symm]; exact h1⟩
    · exact ⟨a, by simp, by rw [S.hd.symm]; exact h2⟩

end Setup

/-- The **triangle graph**: the members of `T`, two of them adjacent when they are distinct and
share a vertex. -/
def triGraph (T : Finset (Finset V)) : SimpleGraph T where
  Adj Q Q' := Q ≠ Q' ∧ ∃ x, x ∈ Q.1 ∧ x ∈ Q'.1
  symm := ⟨fun _ _ ⟨hne, x, h1, h2⟩ => ⟨hne.symm, x, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

namespace Setup

variable {G : SimpleGraph V} {T : Finset (Finset V)} {d : V → V → ℝ} {h : ℝ}

/-- Induction along a chain of triangles: along a walk of length `k` in the triangle graph, every
vertex of the last triangle lies within `k μ*` of a vertex of the first. -/
theorem walk (S : Setup G T d h) {R Q : T} (p : (triGraph T).Walk R Q) :
    ∀ v ∈ Q.1, ∃ z ∈ R.1, d v z ≤ p.length * muB h := by
  induction p with
  | nil =>
    intro v hv
    exact ⟨v, hv, by rw [S.hd.self_eq_zero]; simp⟩
  | @cons R Q₁ Q hadj p ih =>
    intro v hv
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    obtain ⟨z₁, hz₁, hd₁⟩ := ih v hv
    have hadj' := hadj
    obtain ⟨hne, x, hxR, hxQ₁⟩ := hadj'
    obtain ⟨z, hz, hd₂⟩ := S.bowtie' R.2 Q₁.2 (fun h => hne (Subtype.ext h)) hxR hxQ₁ z₁ hz₁
    refine ⟨z, hz, ?_⟩
    linarith [S.hd.triangle v z₁ z]

/-- Every vertex of a triangle reachable from `R` lies within `ρ = (t − 1) μ*` of a vertex of `R`
(a path has at most `t − 1` steps). -/
theorem near (S : Setup G T d h) {R Q : T} (hr : (triGraph T).Reachable R Q) :
    ∀ v ∈ Q.1, ∃ z ∈ R.1, d v z ≤ ((T.card : ℝ) - 1) * muB h := by
  obtain ⟨p⟩ := hr
  have hlen : p.bypass.length < T.card := by
    have := p.bypass_isPath.length_lt
    rwa [Fintype.card_coe] at this
  have hlen' : (p.bypass.length : ℝ) ≤ (T.card : ℝ) - 1 := by
    have : p.bypass.length + 1 ≤ T.card := hlen
    have : ((p.bypass.length + 1 : ℕ) : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  intro v hv
  obtain ⟨z, hz, hdz⟩ := S.walk p.bypass v hv
  exact ⟨z, hz, hdz.trans (mul_le_mul_of_nonneg_right hlen' (muB_nonneg S.hh))⟩

/-- **Step (d)**: if `2ρ < 3/4 − η*` with `ρ = (t − 1) μ*`, then `G` is `3`-colourable. -/
theorem colorable (S : Setup G T d h) (hT1 : 1 ≤ T.card)
    (hnum : 2 * (((T.card : ℝ) - 1) * muB h) < 3 / 4 - (2 * h + h ^ 2 / 3)) : G.Colorable 3 := by
  set ρ := ((T.card : ℝ) - 1) * muB h with hρ
  -- the reference triangle of the component of `Q` in the triangle graph
  let ref : T → T := fun Q => Quot.out ((triGraph T).connectedComponentMk Q)
  have ref_reach : ∀ Q, (triGraph T).Reachable (ref Q) Q := fun Q =>
    SimpleGraph.ConnectedComponent.exact (Quot.out_eq ((triGraph T).connectedComponentMk Q))
  have ref_eq : ∀ Q Q', (triGraph T).Reachable Q Q' → ref Q = ref Q' := fun Q Q' hr =>
    congrArg Quot.out (SimpleGraph.ConnectedComponent.sound hr)
  -- two triangles through a common vertex are in the same component
  have share : ∀ (Q Q' : T) (v : V), v ∈ Q.1 → v ∈ Q'.1 → (triGraph T).Reachable Q Q' := by
    intro Q Q' v hv hv'
    by_cases hQQ : Q = Q'
    · rw [hQQ]
    · exact SimpleGraph.Adj.reachable ⟨hQQ, v, hv, hv'⟩
  obtain ⟨Q₀, hQ₀⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨z₀, hz₀⟩ : Q₀.Nonempty :=
    Finset.card_pos.1 (by rw [S.hT.card_eq_three _ hQ₀]; norm_num)
  -- every vertex gets a reference triangle `R v` and a vertex `z v ∈ R v` within `ρ`
  have key : ∀ v : V, ∃ (R : T) (z : V), z ∈ R.1 ∧
      ∀ Q : T, v ∈ Q.1 → ref Q = R ∧ d v z ≤ ρ := by
    intro v
    by_cases hv : ∃ Q : T, v ∈ Q.1
    · obtain ⟨Q, hvQ⟩ := hv
      obtain ⟨z, hz, hdz⟩ := S.near (ref_reach Q) v hvQ
      exact ⟨ref Q, z, hz, fun Q' hvQ' => ⟨ref_eq _ _ (share Q' Q v hvQ' hvQ), hdz⟩⟩
    · exact ⟨⟨Q₀, hQ₀⟩, z₀, hz₀, fun Q hvQ => absurd ⟨Q, hvQ⟩ hv⟩
  choose R z hz hspec using key
  refine ⟨SimpleGraph.Coloring.mk (fun v => finIdx (R v).1 (z v)) ?_⟩
  intro u v huv hcol
  obtain ⟨Q, ⟨hQ, hu, hv⟩, -⟩ := S.hT.existsUnique u v huv
  obtain ⟨hRu, hdu⟩ := hspec u ⟨Q, hQ⟩ hu
  obtain ⟨hRv, hdv⟩ := hspec v ⟨Q, hQ⟩ hv
  have hR : R u = R v := hRu.symm.trans hRv
  have hzv : z v ∈ (R u).1 := by rw [hR]; exact hz v
  have hcol' : finIdx (R u).1 (z u) = finIdx (R u).1 (z v) := by
    have : finIdx (R v).1 (z v) = finIdx (R u).1 (z v) := by rw [hR]
    exact hcol.trans this
  have hzz := finIdx_inj (S.hT.card_eq_three _ (R u).2) (hz u) hzv hcol'
  have h1 := S.hd.triangle u (z u) v
  rw [hzz, S.hd.symm (z v) v] at h1
  rw [hzz] at hdu
  have h2 := S.adj huv
  linarith

end Setup

end CapsetPaper.PartII.Colour

end
