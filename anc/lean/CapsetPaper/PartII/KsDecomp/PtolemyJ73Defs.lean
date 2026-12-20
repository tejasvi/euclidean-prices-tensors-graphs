module

public import CapsetPaper.PartII.KsDecomp.Defs
public import CapsetPaper.PartII.KsDecomp.StrictEquiv
public import CapsetPaper.PartII.KsDecomp.Johnson73

/-!
# Section 8.8 (version 8): Unconditional Ptolemaic & CAT(0) separation on `J(7, 3)` (statements)

Statements for the final four results of Section 8.8 (Lemmas 8.45–8.46, Proposition 8.47, and
Theorem 8.48), resolving Section 10.2's open question on `J(7, 3)`:
* `Lemma_Ks_Mat33` (Lemma 8.45): sharp `3 × 3` nonnegative matrix quadratic inequality
  `W₁(E) ≤ 2 M (S − M)` for `M ≤ S / 2`, with zero-row/column equality characterization at `M = S / 2`.
* `Lemma_Ks_SixPtPtolemy` (Lemma 8.46): balanced `(3, 3)` six-point Ptolemaic inequality
  `S_AA + S_BB ≤ S_AB`, with zero-distance bijection at `S_AA = S_BB = S_AB / 2`.
* `Proposition_Ks_LK6Rigidity` (Proposition 8.47): every tight Ptolemaic pseudometric on `Λ(K₆)`
  (`Cq d = 1`, `edgeSum = 75 / 2`) forces all six vertex stars to induce the same pushforward
  uniform measure on the metric quotient `Q` with `|Q| ∈ {3, 4, 5}` and multiplicities in `{1, 2}`.
* `Theorem_Ks_J73Full` and `Theorem_Ks_J73Full_tau` (Theorem 8.48 + explicit `L ≥ 648 / 5`):
  `648 / 5 ≤ L(J(7, 3))`, `κ(J(7, 3)) ≤ κ_P(J(7, 3)) < 525 / 4 = SDP(J(7, 3)) = κ_m(J(7, 3))`,
  and `τ(J(7, 3)) < 525 / 4` over every field `K` under `H_calc K`, `H_geod K`, `H_cat K`, `H_zhou K`.
-/

@[expose] public section

namespace CapsetPaper.PartII

open Finset BigOperators CapsetPaper

universe u

/-! ## Helper definitions (no bold markup in docstrings) -/

/-- Row sum `r_i = ∑_j E_{i,j}` of a `3 × 3` real matrix `E`. -/
def mat33RowSum (E : Fin 3 → Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j : Fin 3, E i j

/-- Column sum `c_j = ∑_i E_{i,j}` of a `3 × 3` real matrix `E`. -/
def mat33ColSum (E : Fin 3 → Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  ∑ i : Fin 3, E i j

/-- Total sum `S = ∑_{i,j} E_{i,j}` of a `3 × 3` real matrix `E`. -/
def mat33Total (E : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, E i j

/-- Maximum row or column sum `M = max(max_i r_i, max_j c_j)` of a `3 × 3` matrix `E`. -/
noncomputable def mat33MaxLine (E : Fin 3 → Fin 3 → ℝ) : ℝ :=
  max (max (mat33RowSum E 0) (max (mat33RowSum E 1) (mat33RowSum E 2)))
      (max (mat33ColSum E 0) (max (mat33ColSum E 1) (mat33ColSum E 2)))

/-- The quadratic functional `W₁(E) = ∑_i r_i² + ∑_j c_j² − 2 ∑_{i,j} E_{i,j}²` of Lemma 8.45. -/
def mat33W1 (E : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, mat33RowSum E i ^ 2) + (∑ j : Fin 3, mat33ColSum E j ^ 2) -
  2 * ∑ i : Fin 3, ∑ j : Fin 3, E i j ^ 2

/-- Metric-quotient equivalence relation `u ~ v ↔ d u v = 0` for a pseudometric `d`. -/
def pseudoEquiv {V : Type*} (d : V → V → ℝ) (hd : IsPseudometric d) : Setoid V where
  r u v := d u v = 0
  iseqv :=
    { refl := fun u => hd.self_eq_zero u
      symm := fun {u v} h => by rw [hd.symm]; exact h
      trans := fun {u v w} huv hvw =>
        le_antisymm (by linarith [hd.triangle u v w]) (hd.nonneg u w) }

/-! ## Exported Theorem Statements -/

/-- **Three-by-three matrix quadratic inequality**:
For every `3 × 3` nonnegative real matrix `E` with total sum `S > 0` and maximum row/column sum
`M ≤ S / 2`, `W₁(E) ≤ 2 M (S − M)`. Moreover, if `M = S / 2` and `W₁(E) = S² / 2`, then some row
sum or some column sum vanishes. -/
def Lemma_Ks_Mat33 : Prop :=
  ∀ E : Fin 3 → Fin 3 → ℝ,
    (∀ i j, 0 ≤ E i j) →
    let S := mat33Total E
    let M := mat33MaxLine E
    0 < S → M ≤ S / 2 →
    mat33W1 E ≤ 2 * M * (S - M) ∧
    (M = S / 2 → mat33W1 E = S ^ 2 / 2 → (∃ i : Fin 3, mat33RowSum E i = 0) ∨ (∃ j : Fin 3, mat33ColSum E j = 0))

/-- **Balanced six-point Ptolemaic inequality**:
For every Ptolemaic pseudometric `d` on `Fin 3 ⊕ Fin 3` with `S_AA = d(a₀,a₁) + d(a₀,a₂) + d(a₁,a₂)`,
`S_BB = d(b₀,b₁) + d(b₀,b₂) + d(b₁,b₂)`, and `S_AB = ∑_{i,k} d(a_i, b_k)`, we have
`S_AA + S_BB ≤ S_AB`; moreover, if `S_AA = S_BB = S_AB / 2`, then there exists a permutation
`π : Equiv.Perm (Fin 3)` such that `d(a_i, b_{π i}) = 0` for all `i : Fin 3`. -/
def Lemma_Ks_SixPtPtolemy : Prop :=
  ∀ d : (Fin 3 ⊕ Fin 3) → (Fin 3 ⊕ Fin 3) → ℝ,
    IsPseudometric d → IsPtolemaic d →
    let S_AA := d (Sum.inl 0) (Sum.inl 1) + d (Sum.inl 0) (Sum.inl 2) + d (Sum.inl 1) (Sum.inl 2)
    let S_BB := d (Sum.inr 0) (Sum.inr 1) + d (Sum.inr 0) (Sum.inr 2) + d (Sum.inr 1) (Sum.inr 2)
    let S_AB := ∑ i : Fin 3, ∑ k : Fin 3, d (Sum.inl i) (Sum.inr k)
    S_AA + S_BB ≤ S_AB ∧
    (S_AA = S_AB / 2 → S_BB = S_AB / 2 → ∃ π : Equiv.Perm (Fin 3), ∀ i : Fin 3, d (Sum.inl i) (Sum.inr (π i)) = 0)

/-- **Ptolemaic rigidity on `Λ(K₆)`**:
For every Ptolemaic pseudometric `d` on `E(K₆)` with `Cq d = 1` and `edgeSum Λ(K₆) d = 75 / 2`,
all six vertex stars `K_v` (`v : Fin 6`) have the exact same fibre multiplicities in the metric
quotient `Q = Quotient (pseudoEquiv d hd)`, with `3 ≤ |Q| ≤ 5` and every multiplicity in `{1, 2}`. -/
def Proposition_Ks_LK6Rigidity : Prop := by
  classical
  exact
    ∀ (d : ((⊤ : SimpleGraph (Fin 6)).edgeSet) → ((⊤ : SimpleGraph (Fin 6)).edgeSet) → ℝ)
      (hd : IsPseudometric d),
      IsPtolemaic d → Cq d = 1 →
      edgeSum (⊤ : SimpleGraph (Fin 6)).lineGraph d = 75 / 2 →
      let Q := Quotient (pseudoEquiv d hd)
      let q : (⊤ : SimpleGraph (Fin 6)).edgeSet → Q := Quotient.mk (pseudoEquiv d hd)
      let S : Finset Q := Finset.univ.image q
      let star : Fin 6 → Finset ((⊤ : SimpleGraph (Fin 6)).edgeSet) :=
        fun v => ((⊤ : SimpleGraph (Fin 6)).incidenceFinset v).subtype (· ∈ (⊤ : SimpleGraph (Fin 6)).edgeSet)
      3 ≤ S.card ∧ S.card ≤ 5 ∧
      (∀ u v : Fin 6, ∀ x ∈ S,
        ((star u).filter (fun e => q e = x)).card = ((star v).filter (fun e => q e = x)).card) ∧
      (∀ v : Fin 6, ∀ x ∈ S,
        ((star v).filter (fun e => q e = x)).card = 1 ∨ ((star v).filter (fun e => q e = x)).card = 2)

/-- **Unconditional Ptolemaic and CAT(0) separation on `J(7, 3)`**:
`648 / 5 ≤ L(J(7, 3))`, `κ(J(7, 3)) ≤ κ_P(J(7, 3)) < 525 / 4 = SDP(J(7, 3)) = κ_m(J(7, 3))`. -/
def Theorem_Ks_J73Full : Prop :=
  648 / 5 ≤ L (johnson3 7) ∧
  kappa (johnson3 7) ≤ kappaP (johnson3 7) ∧
  kappaP (johnson3 7) < 525 / 4 ∧
  SDP (johnson3 7) = 525 / 4 ∧
  kappaM (johnson3 7) = 525 / 4

/-- **Spectral separation on `J(7, 3)` over every field**:
Assuming `H_calc K`, `H_geod K`, `H_cat K`, and `H_zhou K` (as in Proposition 8.4),
`τ(J(7, 3)) < 525 / 4` over every field `K`. -/
def Theorem_Ks_J73Full_tau : Prop :=
  ∀ (K : Type u) [Field K],
    H_calc K → H_geod K → H_cat K → H_zhou K →
    tau K (johnson3 7) < 525 / 4

end CapsetPaper.PartII
