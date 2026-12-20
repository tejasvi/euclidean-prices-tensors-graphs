module

public import CapsetPaper.PartII.Colour.OmegaMono
public import CapsetPaper.PartII.Statements
public import Mathlib.Algebra.Field.Basic

/-!
# Section 8.6 (version 7): clique covers, rainbow decompositions, infinite families and Petersen

Definitions and statements for:
* **Lemma 8.16** (`gr:lem:cliquecover`): fractional clique covers bound `κ_m(G)`.
* **Corollary 8.21** (`gr:cor:rainbow`): balanced-profile `s`-clique partitions (and `K_s`-rainbow
  decompositions) give `L(G) = κ(G) = κ_P(G) = κ_m(G) = SDP(G) = t s² / 4` and `τ(G) = t s² / 4`.
* The four infinite families of Corollary 8.21:
  - **Paley graphs of square order** `P_{r²}` (`r` odd prime power), including exact `maxcut`;
  - **Latin square graphs** from nets of order `ℓ` with `h + 1` parallel classes;
  - **Line graphs** of `r`-regular graphs of class one (`r ≥ 2`);
  - **Johnson graphs** `J(v, 3)` with a large set of Steiner triple systems.
* **Proposition 8.22** (`gr:prop:petersen`): for the Petersen graph `P`,
  `κ_P(Λ(P)) < 45/2 = κ_m(Λ(P))`, `τ(Λ(P)) < 45/2`, and `64/3 ≤ L(Λ(P)) ≤ τ(Λ(P))`.
-/

@[expose] public section

namespace CapsetPaper.PartII

open Finset CapsetPaper

universe u

/-! ## Fractional clique covers and `SDP(G)` -/

/-- A **fractional clique cover** of `G` (Lemma 8.16): nonnegative weights `w K ≥ 0` on the cliques
of `G` such that `∑_{K ⊇ {u, v}} w K ≥ 1` for every edge `u v` of `G`. -/
def IsFracCliqueCover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : Finset V → ℝ) : Prop :=
  (∀ K, 0 ≤ w K) ∧
  (∀ K, w K ≠ 0 → G.IsClique (K : Set V)) ∧
  ∀ u v, G.Adj u v → 1 ≤ ∑ K ∈ (Finset.univ : Finset (Finset V)).filter (fun K => u ∈ K ∧ v ∈ K), w K

/-- **Lemma 8.16** (label `gr:lem:cliquecover`):

"Let `w` be a fractional clique cover of `G`.  Every pseudometric `d` on `V` satisfies
`∑_E d ≤ (∑_K w_K |K|² / 4) C(d)`.  Hence `κ_m(G) ≤ ∑_K w_K |K|² / 4`." -/
def Lemma_8_16 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Finset V → ℝ), IsFracCliqueCover G w →
      (∀ d : V → V → ℝ, IsPseudometric d →
        edgeSum G d ≤ (∑ K : Finset V, w K * (K.card : ℝ) ^ 2 / 4) * Cq d) ∧
      kappaM G ≤ ∑ K : Finset V, w K * (K.card : ℝ) ^ 2 / 4

/-- The Goemans–Williamson objective `∑_{uv ∈ E} (1 - ⟨y_u, y_v⟩) / 2` for vectors
`y : V → (V → ℝ)`. -/
noncomputable def sdpVal {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (y : V → V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v => (1 - ∑ i : V, y u i * y v i) / 2,
      fun u v => by
        dsimp only
        have : ∑ i : V, y u i * y v i = ∑ i : V, y v i * y u i :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [this]⟩ e

/-- **`SDP(G)`** (Section 8.6):
`SDP(G) = max { ∑_{uv ∈ E} (1 - ⟨y_u, y_v⟩) / 2 : y_u ∈ ℝ^V, ‖y_u‖ = 1 }`. -/
noncomputable def SDP {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  sSup {r : ℝ | ∃ y : V → V → ℝ, (∀ u, ∑ i : V, (y u i) ^ 2 = 1) ∧ r = sdpVal G y}

/-! ## Clique partitions, balanced profiles, and `K_s`-rainbow decompositions -/

/-- `T` is a partition of `E(G)` into cliques of size `s`. -/
structure IsCliquePartition {V : Type} (G : SimpleGraph V) (T : Finset (Finset V)) (s : ℕ) :
    Prop where
  card_eq : ∀ Q ∈ T, Q.card = s
  isClique : ∀ Q ∈ T, G.IsClique (Q : Set V)
  existsUnique : ∀ u v, G.Adj u v → ∃! Q, Q ∈ T ∧ u ∈ Q ∧ v ∈ Q

/-- The profile `(k₀, k₁, k₂)` of a set `Q` under `π : V → Fin 3`. -/
def profileOf {V : Type} (π : V → Fin 3) (Q : Finset V) (i : Fin 3) : ℕ :=
  (Q.filter (fun v => π v = i)).card

/-- A profile `k : Fin 3 → ℕ` summing to `s ≥ 2` is **balanced** (text before Corollary 8.21):
either `s` is odd and `k_i < s / 2` for all `i`, or `s` is even and `k` is a permutation of
`(s / 2, s / 2, 0)`. -/
def IsBalancedProfile (s : ℕ) (k : Fin 3 → ℕ) : Prop :=
  k 0 + k 1 + k 2 = s ∧
  if Odd s then ∀ i : Fin 3, 2 * k i < s
  else ∃ i : Fin 3, k i = 0 ∧ ∀ j : Fin 3, j ≠ i → 2 * k j = s

/-- A **`K_s`-rainbow decomposition** of `G` with cliques `T`: `E(G)` is partitioned into cliques
of size `s`, and some colouring `χ : V → Fin s` gives the `s` vertices of every `Q ∈ T` distinct
colours. -/
def IsKsRainbow {V : Type} (G : SimpleGraph V) (T : Finset (Finset V)) (s : ℕ) : Prop :=
  IsCliquePartition G T s ∧ ∃ χ : V → Fin s, ∀ Q ∈ T, Set.InjOn χ (Q : Set V)

/-- **Corollary 8.21** (label `gr:cor:rainbow`), metric/SDP equality and rainbow specialization:

"Let `s ≥ 2`, let `E(G)` be partitioned into `t` cliques of size `s`, and suppose that some
`π : V → {1, 2, 3}` gives all of these cliques the same balanced profile.  This holds, for example,
if `G` has a `K_s`-rainbow decomposition with these cliques.  Then
`L(G) = κ(G) = κ_P(G) = κ_m(G) = SDP(G) = t s² / 4`."

Lean: includes the degenerate edgeless case `t = 0` (`T = ∅`), where every invariant equals `0`. -/
def Corollary_8_21 : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (T : Finset (Finset V)) (s : ℕ), 2 ≤ s → IsKsRainbow G T s →
        ∃ (π : V → Fin 3) (k : Fin 3 → ℕ), IsBalancedProfile s k ∧
          ∀ Q ∈ T, ∀ i : Fin 3, profileOf π Q i = k i) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (T : Finset (Finset V)) (s : ℕ), 2 ≤ s → IsCliquePartition G T s →
      ∀ (π : V → Fin 3) (k : Fin 3 → ℕ), IsBalancedProfile s k →
        (∀ Q ∈ T, ∀ i : Fin 3, profileOf π Q i = k i) →
        L G = (T.card : ℝ) * (s : ℝ) ^ 2 / 4 ∧
        kappa G = (T.card : ℝ) * (s : ℝ) ^ 2 / 4 ∧
        kappaP G = (T.card : ℝ) * (s : ℝ) ^ 2 / 4 ∧
        kappaM G = (T.card : ℝ) * (s : ℝ) ^ 2 / 4 ∧
        SDP G = (T.card : ℝ) * (s : ℝ) ^ 2 / 4)

/-- **Corollary 8.21** (label `gr:cor:rainbow`), the `τ` assertion:

"Assuming (H3), and for odd `s` also (H13), `τ(G) = t s² / 4` over every field."

Lean: takes `H_zhou` (Theorem 8.3, package 2.4's `(H14)`) in place of `(H3)` (`H_field`), as in
`Proposition_8_4` and Appendix B; includes `t = 0`. -/
def Corollary_8_21_tau : Prop :=
  ∀ (K : Type u) [Field K], H_zhou K →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (T : Finset (Finset V)) (s : ℕ), 2 ≤ s → IsCliquePartition G T s →
      ∀ (π : V → Fin 3) (k : Fin 3 → ℕ), IsBalancedProfile s k →
        (∀ Q ∈ T, ∀ i : Fin 3, profileOf π Q i = k i) →
        (Odd s → H_rect K) →
        tau K G = (T.card : ℝ) * (s : ℝ) ^ 2 / 4

/-! ## The four infinite families of Corollary 8.21 -/

/-- The **Paley graph** on a field `F`: distinct `x, y ∈ F` are adjacent when `x - y` and `y - x`
are squares in `F` (when `-1` is a square in `F`, e.g. `|F| = r²` for odd `r`, this is simply
`x ≠ y ∧ IsSquare (x - y)`). -/
def paleyGraph (F : Type) [Field F] : SimpleGraph F where
  Adj x y := x ≠ y ∧ IsSquare (x - y) ∧ IsSquare (y - x)
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ => ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- **Corollary 8.21 (a): Paley graphs of square order `q = r²`** (`r ≥ 3` odd), metric/SDP and
`maxcut`: `L = κ = κ_P = κ_m = SDP = r³ (r + 1) / 8` and
`maxcut(P_q) = r (r + 1) (r² - 1) / 8`. -/
def Example_Paley_sq : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [DecidableRel (paleyGraph F).Adj]
    (r : ℕ), Odd r → 3 ≤ r → Fintype.card F = r ^ 2 →
      L (paleyGraph F) = (r : ℝ) ^ 3 * ((r : ℝ) + 1) / 8 ∧
      kappa (paleyGraph F) = (r : ℝ) ^ 3 * ((r : ℝ) + 1) / 8 ∧
      kappaP (paleyGraph F) = (r : ℝ) ^ 3 * ((r : ℝ) + 1) / 8 ∧
      kappaM (paleyGraph F) = (r : ℝ) ^ 3 * ((r : ℝ) + 1) / 8 ∧
      SDP (paleyGraph F) = (r : ℝ) ^ 3 * ((r : ℝ) + 1) / 8 ∧
      (maxcut (paleyGraph F) : ℝ) = (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) ^ 2 - 1) / 8

/-- **Corollary 8.21 (a): Paley graphs of square order `q = r²` (`τ`)**:
assuming `(H3)` and `(H13)`, `τ(P_q) = r³ (r + 1) / 8` over every field.

Lean: takes `H_zhou` (Theorem 8.3, package 2.4's `(H14)`) in place of `(H3)` (`H_field`), as in
Appendix B. -/
def Example_Paley_sq_tau : Prop :=
  ∀ (K : Type u) [Field K], H_zhou K → H_rect K →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [DecidableRel (paleyGraph F).Adj]
      (r : ℕ), Odd r → 3 ≤ r → Fintype.card F = r ^ 2 →
        tau K (paleyGraph F) = (r : ℝ) ^ 3 * ((r : ℝ) + 1) / 8

/-- A **net of order `ℓ` with `h + 1` parallel classes** (Corollary 8.21 (b)): `ℓ²` points and
`h + 1` classes of `ℓ` disjoint lines of `ℓ` points each, two lines of different classes meeting
in exactly one point. -/
structure IsNet (V : Type) [Fintype V] [DecidableEq V] (h ℓ : ℕ)
    (lines : Fin (h + 1) → Fin ℓ → Finset V) : Prop where
  card_pts : Fintype.card V = ℓ ^ 2
  card_line : ∀ c i, (lines c i).card = ℓ
  disjoint_parallel : ∀ c i j, i ≠ j → Disjoint (lines c i) (lines c j)
  meet_unique : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ i₁ i₂, (lines c₁ i₁ ∩ lines c₂ i₂).card = 1
  cover_class : ∀ c v, ∃ i, v ∈ lines c i

/-- The **Latin square graph** of a net: two distinct points are adjacent when they share a line
of one of the first `h` parallel classes (`c : Fin h`, embedded via `Fin.castSucc`). -/
def netGraph {V : Type} [DecidableEq V] {h ℓ : ℕ}
    (lines : Fin (h + 1) → Fin ℓ → Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ (c : Fin h) (i : Fin ℓ), u ∈ lines c.castSucc i ∧ v ∈ lines c.castSucc i
  symm := ⟨fun _ _ ⟨hne, c, i, hu, hv⟩ => ⟨hne.symm, c, i, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- **Corollary 8.21 (b): Latin square graphs** of a net of order `ℓ ≥ 2` with `h + 1` classes
(`h ≥ 1`): `L = κ = κ_P = κ_m = SDP = h ℓ³ / 4`. -/
def Example_Latin : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h ℓ : ℕ) (lines : Fin (h + 1) → Fin ℓ → Finset V)
    [DecidableRel (netGraph lines).Adj], 1 ≤ h → 2 ≤ ℓ → IsNet V h ℓ lines →
      L (netGraph lines) = (h : ℝ) * (ℓ : ℝ) ^ 3 / 4 ∧
      kappa (netGraph lines) = (h : ℝ) * (ℓ : ℝ) ^ 3 / 4 ∧
      kappaP (netGraph lines) = (h : ℝ) * (ℓ : ℝ) ^ 3 / 4 ∧
      kappaM (netGraph lines) = (h : ℝ) * (ℓ : ℝ) ^ 3 / 4 ∧
      SDP (netGraph lines) = (h : ℝ) * (ℓ : ℝ) ^ 3 / 4

/-- **Corollary 8.21 (b): Latin square graphs (`τ`)**:
assuming `(H3)`, and for odd `ℓ` also `(H13)`, `τ = h ℓ³ / 4` over every field.

Lean: takes `H_zhou` in place of `(H3)`, as in Appendix B. -/
def Example_Latin_tau : Prop :=
  ∀ (K : Type u) [Field K], H_zhou K →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (h ℓ : ℕ) (lines : Fin (h + 1) → Fin ℓ → Finset V)
      [DecidableRel (netGraph lines).Adj], 1 ≤ h → 2 ≤ ℓ → IsNet V h ℓ lines →
      (Odd ℓ → H_rect K) →
      tau K (netGraph lines) = (h : ℝ) * (ℓ : ℝ) ^ 3 / 4

/-- **Corollary 8.21 (c): line graphs of `r`-regular graphs of class one** (`r ≥ 2`, `|W| ≥ 1`):
`L = κ = κ_P = κ_m = SDP = |W| r² / 4`. -/
def Example_Line_ClassOne : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
    [DecidableRel X.lineGraph.Adj] (r : ℕ), 2 ≤ r → 1 ≤ Fintype.card W →
    X.IsRegularOfDegree r → X.lineGraph.Colorable r →
      L X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4 ∧
      kappa X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4 ∧
      kappaP X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4 ∧
      kappaM X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4 ∧
      SDP X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4

/-- **Corollary 8.21 (c): line graphs of `r`-regular graphs of class one (`τ`)**:
assuming `(H3)`, and for odd `r` also `(H13)`, `τ(Λ(X)) = |W| r² / 4` over every field.

Lean: takes `H_zhou` in place of `(H3)`, as in Appendix B. -/
def Example_Line_ClassOne_tau : Prop :=
  ∀ (K : Type u) [Field K], H_zhou K →
    ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
      [DecidableRel X.lineGraph.Adj] (r : ℕ), 2 ≤ r → 1 ≤ Fintype.card W →
      X.IsRegularOfDegree r → X.lineGraph.Colorable r → (Odd r → H_rect K) →
        tau K X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4

/-- The **Johnson graph `J(v, 3)`**: vertices are `3`-subsets of `Fin v`, adjacent when they share
`2` elements. -/
def johnson3 (v : ℕ) : SimpleGraph {A : Finset (Fin v) // A.card = 3} where
  Adj A B := (A.1 ∩ B.1).card = 2
  symm := ⟨fun _ _ h => by rwa [Finset.inter_comm]⟩
  loopless := ⟨fun A h => by rw [Finset.inter_self, A.2] at h; omega⟩

instance (v : ℕ) : DecidableRel (johnson3 v).Adj := by
  unfold johnson3; infer_instance

/-- A **large set of Steiner triple systems** of order `v`: a partition of all `3`-subsets of
`Fin v` into `v - 2` Steiner triple systems (every pair of distinct elements lies in exactly one
triple of each colour class). -/
def HasLargeSetSTS (v : ℕ) : Prop :=
  ∃ χ : {A : Finset (Fin v) // A.card = 3} → Fin (v - 2),
    ∀ P : Finset (Fin v), P.card = 2 →
      ∀ A B : {A : Finset (Fin v) // A.card = 3}, P ⊆ A.1 → P ⊆ B.1 → A ≠ B → χ A ≠ χ B

/-- **Corollary 8.21 (d): Johnson graphs `J(v, 3)`** (`v ≥ 4`, given a large set of STS):
`L = κ = κ_P = κ_m = SDP = C(v, 2) (v - 2)² / 4`. -/
def Example_Johnson3 : Prop :=
  ∀ v : ℕ, 4 ≤ v → HasLargeSetSTS v →
    L (johnson3 v) = (v.choose 2 : ℝ) * ((v - 2 : ℕ) : ℝ) ^ 2 / 4 ∧
    kappa (johnson3 v) = (v.choose 2 : ℝ) * ((v - 2 : ℕ) : ℝ) ^ 2 / 4 ∧
    kappaP (johnson3 v) = (v.choose 2 : ℝ) * ((v - 2 : ℕ) : ℝ) ^ 2 / 4 ∧
    kappaM (johnson3 v) = (v.choose 2 : ℝ) * ((v - 2 : ℕ) : ℝ) ^ 2 / 4 ∧
    SDP (johnson3 v) = (v.choose 2 : ℝ) * ((v - 2 : ℕ) : ℝ) ^ 2 / 4

/-- **Corollary 8.21 (d): Johnson graphs `J(v, 3)` (`τ`)**:
assuming `(H3)`, and for odd `v - 2` also `(H13)`, `τ(J(v, 3)) = C(v, 2) (v - 2)² / 4` over every
field (given a large set of STS).

Lean: takes `H_zhou` in place of `(H3)`, as in Appendix B. -/
def Example_Johnson3_tau : Prop :=
  ∀ (K : Type u) [Field K], H_zhou K →
    ∀ v : ℕ, 4 ≤ v → HasLargeSetSTS v → (Odd (v - 2) → H_rect K) →
      tau K (johnson3 v) = (v.choose 2 : ℝ) * ((v - 2 : ℕ) : ℝ) ^ 2 / 4

/-! ## Proposition 8.22: the line graph of the Petersen graph -/

/-- The `10` two-element subsets of `Fin 5` (lexicographic order), indexing vertices of the
Petersen graph `KG(5, 2)`. -/
def petersenPairs : Fin 10 → Fin 5 × Fin 5 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

/-- The **Petersen graph** `P = KG(5, 2)` on `Fin 10`: two pairs are adjacent when they are
disjoint. -/
def petersenGraph : SimpleGraph (Fin 10) where
  Adj u v :=
    (petersenPairs u).1 ≠ (petersenPairs v).1 ∧ (petersenPairs u).1 ≠ (petersenPairs v).2 ∧
    (petersenPairs u).2 ≠ (petersenPairs v).1 ∧ (petersenPairs u).2 ≠ (petersenPairs v).2
  symm := ⟨fun _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ => h1 rfl⟩

instance : DecidableRel petersenGraph.Adj := by
  unfold petersenGraph; infer_instance

/-- **Proposition 8.22** (label `gr:prop:petersen`), the unconditional assertions:

"Let `P` be the Petersen graph.  Then `κ_P(Λ(P)) < 45/2 = κ_m(Λ(P))`.  …  On the other hand
`L(Λ(P)) = 64/3` …"

Lean: proves `κ_P(Λ(P)) < 45/2`, `κ_m(Λ(P)) = 45/2`, and `64/3 ≤ L(Λ(P))` unconditionally (the
upper bound `L(Λ(P)) ≤ 64/3` is the paper's exhaustive computer check over `3¹⁵` maps). -/
def Proposition_8_22 : Prop :=
  ∀ [DecidableRel petersenGraph.lineGraph.Adj],
    kappaP petersenGraph.lineGraph < 45 / 2 ∧
    kappaM petersenGraph.lineGraph = 45 / 2 ∧
    64 / 3 ≤ L petersenGraph.lineGraph

/-- **Proposition 8.22** (label `gr:prop:petersen`), the `τ` assertions:

"Consequently, assuming (H1), (H3), (H5) and (H6), `τ(Λ(P)) < 45/2 = 9/4 |V(P)|` over every field.
… so `τ(Λ(P)) ≥ 64/3` assuming (H13)."

Lean: takes `H_zhou` (Theorem 8.3, package 2.4's `(H14)`) in place of `(H3)` (`H_field`), as in
`Proposition_8_4` and Appendix B. -/
def Proposition_8_22_tau : Prop :=
  ∀ (K : Type u) [Field K] [DecidableRel petersenGraph.lineGraph.Adj],
    (H_calc K → H_geod K → H_cat K → H_zhou K → tau K petersenGraph.lineGraph < 45 / 2) ∧
    (H_rect K → 64 / 3 ≤ tau K petersenGraph.lineGraph)

end CapsetPaper.PartII
