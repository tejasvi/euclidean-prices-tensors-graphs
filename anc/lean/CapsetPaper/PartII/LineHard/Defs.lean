module

public import CapsetPaper.PartII.Clique.Defs
public import CapsetPaper.PartII.Colour.ResistanceDefs

/-!
# Section 8.6 (version 7): remaining Corollary 8.21(c) line-graph families and Corollaries 8.29–8.30 (statements)

* **Corollary 8.21(c) remaining bullets & class-two families**:
  - `Example_Line_EvenEuler` / `_tau`: `r`-regular graphs (`r ≥ 2` even) whose connected components
    each have an even number of edges (in particular every `4 ∣ r` regular graph);
  - `Example_Line_Mod4_1` / `_tau`: `r`-regular graphs (`r ≡ 1 mod 4`, `r ≥ 5`) with a `1`-factor;
  - `Example_Line_Mod4_3` / `_tau`: `r`-regular graphs (`r ≡ 3 mod 4`, `r ≥ 7`) with a `3`-factor;
  - `Example_Line_ClassTwo` / `_tau`: for every `r ≥ 4`, existence of a finite `r`-regular graph
    of class two (`¬ X.lineGraph.Colorable r`) whose line graph still attains
    `L = κ = κ_P = κ_m = SDP = τ = |V(X)| r² / 4`.
* **Corollary 8.29** (`gr:cor:hardness`): octahedron-gadget reduction (`9 |E'|` triangles,
  `β(G) = minMonoEdges H'`) transferring the AOTW 3-colouring hardness gap `(1/17 − 9ε)` to
  `κ_P(G)` and `τ(G)`.
* **Corollary 8.30** (`gr:cor:cubichardness`): cubic-graph gap transfer from Petrank's
  edge-colouring gap `δ` to `κ_P(Λ(X))` and `τ(Λ(X))` with `c = 10⁻⁶ δ`.
-/

@[expose] public section

namespace CapsetPaper.PartII

open Finset CapsetPaper

universe u

/-! ## Corollary 8.21(c): Eulerian even-degree, `1`-factor, `3`-factor, and class-two families -/

/-- Predicate that a subgraph `F ≤ X` is a `d`-factor of `X` (a spanning `d`-regular subgraph). -/
def IsDFactor {W : Type} [Fintype W] [DecidableEq W] (X F : SimpleGraph W)
    [DecidableRel F.Adj] (d : ℕ) : Prop :=
  F ≤ X ∧ F.IsRegularOfDegree d

/-- Predicate that every connected component of `X` contains an even number of edges. -/
def EveryComponentEvenEdges {W : Type} [Fintype W] [DecidableEq W] (X : SimpleGraph W)
    [DecidableRel X.Adj] : Prop := by
  classical
  exact ∀ u : W, Even (X.edgeFinset.filter (fun e => ∃ v ∈ e, X.Reachable u v)).card

/-- **Corollary 8.21(c) (even-degree Eulerian case)** (label `gr:item:line`):

"`r` is even and every component of `X` has an even number of edges: alternate two colours along an
Euler circuit of each component.  This holds for every `X` if `r ≡ 0 (mod 4)`.  In each case
`L(Λ(X)) = κ(Λ(X)) = κ_P(Λ(X)) = κ_m(Λ(X)) = SDP(Λ(X)) = |V(X)| r² / 4`." -/
def Example_Line_EvenEuler : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
    [DecidableRel X.lineGraph.Adj] (r : ℕ),
    2 ≤ r → Even r → X.IsRegularOfDegree r →
    (4 ∣ r ∨ EveryComponentEvenEdges X) →
    L X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4 ∧
    kappa X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4 ∧
    kappaP X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4 ∧
    kappaM X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4 ∧
    SDP X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4

/-- **Corollary 8.21(c) (even-degree Eulerian case, `τ`)** (label `gr:item:line`):

Over every field `K` satisfying `H_zhou K` (standing in for version 7's `(H3)` per Appendix B; no
`(H13)` needed since `r` is even), `τ(Λ(X)) = |V(X)| r² / 4`. -/
def Example_Line_EvenEuler_tau : Prop :=
  ∀ (K : Type u) [Field K], H_zhou K →
  ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
    [DecidableRel X.lineGraph.Adj] (r : ℕ),
    2 ≤ r → Even r → X.IsRegularOfDegree r →
    (4 ∣ r ∨ EveryComponentEvenEdges X) →
    tau K X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4

/-- **Corollary 8.21(c) (`r ≡ 1 mod 4` with a perfect matching)** (label `gr:item:line`):

"`r ≡ 1 (mod 4)`, `r ≥ 5`, and `X` has a perfect matching `M`: ... yields the profile
`(1, (r - 1)/2, (r - 1)/2)`.  In each case
`L(Λ(X)) = κ(Λ(X)) = κ_P(Λ(X)) = κ_m(Λ(X)) = SDP(Λ(X)) = |V(X)| r² / 4`." -/
def Example_Line_Mod4_1 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
    [DecidableRel X.lineGraph.Adj] (r : ℕ),
    5 ≤ r → r % 4 = 1 → X.IsRegularOfDegree r →
    (∃ (M : SimpleGraph W) (_ : DecidableRel M.Adj), IsDFactor X M 1) →
    L X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4 ∧
    kappa X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4 ∧
    kappaP X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4 ∧
    kappaM X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4 ∧
    SDP X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4

/-- **Corollary 8.21(c) (`r ≡ 1 mod 4` with a perfect matching, `τ`)** (label `gr:item:line`):

Over every field `K` satisfying `H_zhou K` (standing in for version 7's `(H3)` per Appendix B) and
`H_rect K` (`(H13)`), `τ(Λ(X)) = |V(X)| r² / 4`. -/
def Example_Line_Mod4_1_tau : Prop :=
  ∀ (K : Type u) [Field K], H_zhou K → H_rect K →
  ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
    [DecidableRel X.lineGraph.Adj] (r : ℕ),
    5 ≤ r → r % 4 = 1 → X.IsRegularOfDegree r →
    (∃ (M : SimpleGraph W) (_ : DecidableRel M.Adj), IsDFactor X M 1) →
    tau K X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4

/-- **Corollary 8.21(c) (`r ≡ 3 mod 4` with a `3`-factor)** (label `gr:item:line`):

"`r ≡ 3 (mod 4)`, `r ≥ 7`, and `X` has a `3`-factor: similarly, with profile
`(3, (r - 3)/2, (r - 3)/2)`.  In each case
`L(Λ(X)) = κ(Λ(X)) = κ_P(Λ(X)) = κ_m(Λ(X)) = SDP(Λ(X)) = |V(X)| r² / 4`." -/
def Example_Line_Mod4_3 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
    [DecidableRel X.lineGraph.Adj] (r : ℕ),
    7 ≤ r → r % 4 = 3 → X.IsRegularOfDegree r →
    (∃ (F : SimpleGraph W) (_ : DecidableRel F.Adj), IsDFactor X F 3) →
    L X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4 ∧
    kappa X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4 ∧
    kappaP X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4 ∧
    kappaM X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4 ∧
    SDP X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4

/-- **Corollary 8.21(c) (`r ≡ 3 mod 4` with a `3`-factor, `τ`)** (label `gr:item:line`):

Over every field `K` satisfying `H_zhou K` (standing in for version 7's `(H3)` per Appendix B) and
`H_rect K` (`(H13)`), `τ(Λ(X)) = |V(X)| r² / 4`. -/
def Example_Line_Mod4_3_tau : Prop :=
  ∀ (K : Type u) [Field K], H_zhou K → H_rect K →
  ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
    [DecidableRel X.lineGraph.Adj] (r : ℕ),
    7 ≤ r → r % 4 = 3 → X.IsRegularOfDegree r →
    (∃ (F : SimpleGraph W) (_ : DecidableRel F.Adj), IsDFactor X F 3) →
    tau K X.lineGraph = (Fintype.card W : ℝ) * (r : ℝ) ^ 2 / 4

/-- **Corollary 8.21(c) (class-two graphs for every `r ≥ 4`)** (label `gr:item:line`):

"For every `r ≥ 4` it also includes graphs of class two": there exists a finite nonempty
`r`-regular graph `X` with `¬ X.lineGraph.Colorable r` such that
`L(Λ(X)) = κ(Λ(X)) = κ_P(Λ(X)) = κ_m(Λ(X)) = SDP(Λ(X)) = |V(X)| r² / 4`. -/
def Example_Line_ClassTwo : Prop :=
  ∀ r : ℕ, 4 ≤ r →
    ∃ (n : ℕ) (X : SimpleGraph (Fin n)) (_ : DecidableRel X.Adj)
      (_ : DecidableRel X.lineGraph.Adj),
      1 ≤ n ∧ X.IsRegularOfDegree r ∧ ¬ X.lineGraph.Colorable r ∧
      L X.lineGraph = (n : ℝ) * (r : ℝ) ^ 2 / 4 ∧
      kappa X.lineGraph = (n : ℝ) * (r : ℝ) ^ 2 / 4 ∧
      kappaP X.lineGraph = (n : ℝ) * (r : ℝ) ^ 2 / 4 ∧
      kappaM X.lineGraph = (n : ℝ) * (r : ℝ) ^ 2 / 4 ∧
      SDP X.lineGraph = (n : ℝ) * (r : ℝ) ^ 2 / 4

/-- **Corollary 8.21(c) (class-two graphs for every `r ≥ 4`, `τ`)** (label `gr:item:line`):

Over every field `K` satisfying `H_zhou K` (standing in for version 7's `(H3)` per Appendix B) and,
for odd `r`, `H_rect K` (`(H13)`), the class-two `r`-regular graph `X` satisfies
`τ(Λ(X)) = |V(X)| r² / 4`. -/
def Example_Line_ClassTwo_tau : Prop :=
  ∀ (K : Type u) [Field K], H_zhou K →
  ∀ r : ℕ, 4 ≤ r → (Odd r → H_rect K) →
    ∃ (n : ℕ) (X : SimpleGraph (Fin n)) (_ : DecidableRel X.Adj)
      (_ : DecidableRel X.lineGraph.Adj),
      1 ≤ n ∧ X.IsRegularOfDegree r ∧ ¬ X.lineGraph.Colorable r ∧
      tau K X.lineGraph = (n : ℝ) * (r : ℝ) ^ 2 / 4

/-! ## Corollary 8.29: Octahedron-gadget reduction from 3-colouring gap to `κ_P` and `τ` -/

/-- A loopless finite multigraph `H'` on vertex set `U` with edges indexed by `E` and endpoints
`src e ≠ dst e`. -/
structure LooplessMultigraph (U E : Type) where
  src : E → U
  dst : E → U
  loopless : ∀ e : E, src e ≠ dst e

/-- Number of monochromatic edges of a multigraph `H'` under `c : U → Fin 3`. -/
def monoEdgeCount {U E : Type} [Fintype E] (H : LooplessMultigraph U E) (c : U → Fin 3) : ℕ :=
  (Finset.univ.filter (fun e : E => c (H.src e) = c (H.dst e))).card

/-- Minimum number of monochromatic edges of `H'` over all maps `U → Fin 3`. -/
def minMonoEdges {U E : Type} [Fintype U] [DecidableEq U] [Fintype E]
    (H : LooplessMultigraph U E) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun c : U → Fin 3 => monoEdgeCount H c)

/-- Local vertex labels inside the edge gadget for `e : E`:
* `Bool.false`: left octahedron `K_{2,2,2}` (`Fin 5` non-anchor vertices; vertex `0` is opposite
  `src e`, vertices `1, 2, 3, 4` form the equatorial 4-cycle with opposite pairs `{1, 3}`, `{2, 4}`);
* `Bool.true`: right octahedron `K_{2,2,2}` (vertex `0` is opposite `dst e`);
* `none`: the apex `w_e` of the bridge triangle `{u_e, v_e, w_e}`. -/
abbrev GadgetLocal : Type := Option (Bool × Fin 5)

/-- Vertex set of the octahedron-gadget graph `G` built from a multigraph `H'` on `(U, E)`:
original vertices `Sum.inl u` plus per-edge gadget vertices `Sum.inr (e, loc)`. -/
abbrev OctaVert (U E : Type) : Type := U ⊕ (E × GadgetLocal)

/-- Adjacency of the octahedron `K_{2,2,2}` on `Option (Fin 5)` (`none` = anchor, `some 0` =
opposite vertex, `some 1, some 3` opposite, `some 2, some 4` opposite). -/
def octaLocalAdj : Option (Fin 5) → Option (Fin 5) → Prop
  | none, none => False
  | none, some j => j ≠ 0
  | some i, none => i ≠ 0
  | some i, some j =>
      i ≠ j ∧
      ¬ (i = 1 ∧ j = 3) ∧ ¬ (i = 3 ∧ j = 1) ∧
      ¬ (i = 2 ∧ j = 4) ∧ ¬ (i = 4 ∧ j = 2)

instance : DecidableRel octaLocalAdj := by
  intro a b; cases a <;> cases b <;> unfold octaLocalAdj <;> infer_instance

/-- Map the 6 local positions of side `side : Bool` in edge `e` into `OctaVert U E`. -/
def octaPos {U E : Type} (H : LooplessMultigraph U E) (e : E) (side : Bool) :
    Option (Fin 5) → OctaVert U E
  | none => Sum.inl (cond side (H.dst e) (H.src e))
  | some j => Sum.inr (e, some (side, j))

/-- The simple octahedron-gadget graph `G` of Corollary 8.29 (`main.tex:1598`): for each edge
`e = (src e, dst e)` of `H'`, two copies of `K_{2,2,2}` anchored at `src e` and `dst e` plus the
bridge triangle on the two opposite vertices `u_e, v_e` and a new apex `w_e`. -/
def octaGadget {U E : Type} (H : LooplessMultigraph U E) : SimpleGraph (OctaVert U E) where
  Adj a b :=
    (∃ e side p q, octaLocalAdj p q ∧ a = octaPos H e side p ∧ b = octaPos H e side q) ∨
    (∃ e : E,
      (a = Sum.inr (e, some (false, 0)) ∧ b = Sum.inr (e, some (true, 0))) ∨
      (a = Sum.inr (e, some (true, 0)) ∧ b = Sum.inr (e, some (false, 0))) ∨
      (a = Sum.inr (e, some (false, 0)) ∧ b = Sum.inr (e, none)) ∨
      (a = Sum.inr (e, none) ∧ b = Sum.inr (e, some (false, 0))) ∨
      (a = Sum.inr (e, some (true, 0)) ∧ b = Sum.inr (e, none)) ∨
      (a = Sum.inr (e, none) ∧ b = Sum.inr (e, some (true, 0))))
  symm := ⟨fun a b h => by
    rcases h with ⟨e, side, p, q, hpq, rfl, rfl⟩ | ⟨e, hbr⟩
    · refine Or.inl ⟨e, side, q, p, ?_, rfl, rfl⟩
      cases p <;> cases q <;> unfold octaLocalAdj at hpq ⊢ <;> tauto
    · refine Or.inr ⟨e, ?_⟩
      rcases hbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        tauto⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨e, side, p, q, hpq, ha, hb⟩ | ⟨e, hbr⟩
    · have hpq_eq : p = q := by
        cases p <;> cases q <;> simp only [octaPos] at ha hb
        · rfl
        · exact absurd (ha.symm.trans hb) (by simp)
        · exact absurd (ha.symm.trans hb) (by simp)
        · have := ha.symm.trans hb; simp at this; exact congrArg some this
      subst hpq_eq
      cases p <;> unfold octaLocalAdj at hpq <;> simp at hpq
    · rcases hbr with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        have := ha.symm.trans hb <;> simp at this⟩

/-- The `4` star-triangles of `K_{2,2,2} = Λ(K_4)` on `Option (Fin 5)` partitioning its `12` edges:
`{none, 1, 2}`, `{none, 3, 4}`, `{0, 1, 4}`, `{0, 2, 3}`. -/
def octaFourTris : Fin 4 → Finset (Option (Fin 5))
  | ⟨0, _⟩ => {none, some 1, some 2}
  | ⟨1, _⟩ => {none, some 3, some 4}
  | ⟨2, _⟩ => {some 0, some 1, some 4}
  | ⟨3, _⟩ => {some 0, some 2, some 3}

/-- The `9` triangles of `octaGadget H` associated with edge `e : E`: `4` on the left octahedron,
`4` on the right octahedron, and the bridge triangle `{u_e, v_e, w_e}`. -/
def edgeNineTris {U E : Type} [DecidableEq U] [DecidableEq E]
    (H : LooplessMultigraph U E) (e : E) : Fin 9 → Finset (OctaVert U E)
  | ⟨0, _⟩ => (octaFourTris 0).image (octaPos H e false)
  | ⟨1, _⟩ => (octaFourTris 1).image (octaPos H e false)
  | ⟨2, _⟩ => (octaFourTris 2).image (octaPos H e false)
  | ⟨3, _⟩ => (octaFourTris 3).image (octaPos H e false)
  | ⟨4, _⟩ => (octaFourTris 0).image (octaPos H e true)
  | ⟨5, _⟩ => (octaFourTris 1).image (octaPos H e true)
  | ⟨6, _⟩ => (octaFourTris 2).image (octaPos H e true)
  | ⟨7, _⟩ => (octaFourTris 3).image (octaPos H e true)
  | ⟨8, _⟩ => {Sum.inr (e, some (false, 0)), Sum.inr (e, some (true, 0)), Sum.inr (e, none)}

/-- The full triangle partition `T` of `octaGadget H` (`9 * |E|` triangles). -/
def octaTriangles {U E : Type} [DecidableEq U] [Fintype E] [DecidableEq E]
    (H : LooplessMultigraph U E) : Finset (Finset (OctaVert U E)) :=
  (Finset.univ : Finset (E × Fin 9)).image (fun p => edgeNineTris H p.1 p.2)

/-- **Corollary 8.29** (label `gr:cor:hardness`, gap-preserving reduction for `κ_P`):

For every loopless finite multigraph `H'` with `m = |E| ≥ 1` edges, the simple graph
`G = octaGadget H'` has a partition `T = octaTriangles H'` into `t = 9 m` triangles such that
`β(G) = minMonoEdges H'`.  Consequently, for every `ε ∈ (0, 1/153)`:
* if `H'` is `3`-colourable (`minMonoEdges H' = 0`), then `κ_P(G) = (9/4) t`;
* if every `3`-colouring of `H'` leaves more than `(1/17 − 9ε) m` monochromatic edges, then
  `κ_P(G) < (9/4) t − 10⁻⁶ (1/153 − ε) t`.

Lean: formalizes the deterministic gap-preserving reduction and exact `β(G) = minMonoEdges H'`
identity; the external NP-hardness theorem `[AOTW14, Theorem 1.1]` and polynomial-time Turing
machine model are not formalized. -/
def Corollary_8_29_reduction : Prop :=
  ∀ (U E : Type) [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E]
    (H : LooplessMultigraph U E) [DecidableRel (octaGadget H).Adj],
    IsTriangleDecomposition (octaGadget H) (octaTriangles H) ∧
    (octaTriangles H).card = 9 * Fintype.card E ∧
    betaTri (octaTriangles H) = minMonoEdges H ∧
    (1 ≤ Fintype.card E →
      (minMonoEdges H = 0 → kappaP (octaGadget H) = 9 / 4 * ((octaTriangles H).card : ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 / 153 →
        (1 / 17 - 9 * ε) * (Fintype.card E : ℝ) < (minMonoEdges H : ℝ) →
        kappaP (octaGadget H) <
          9 / 4 * ((octaTriangles H).card : ℝ) - 1 / 10 ^ 6 * (1 / 153 - ε) * ((octaTriangles H).card : ℝ))

/-- **Corollary 8.29 (`τ` gap transfer)** (label `gr:cor:hardness`):

Assuming `(H1)`, `(H3)`, `(H5)`, `(H6)` and `(H13)` (Lean takes `H_zhou` in place of `(H3)` per
Appendix B), the same completeness and soundness bounds hold for `τ(octaGadget H)` over every field
`K`. -/
def Corollary_8_29_tau : Prop :=
  ∀ (K : Type u) [Field K], H_calc K → H_geod K → H_cat K → H_zhou K → H_rect K →
  ∀ (U E : Type) [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E]
    (H : LooplessMultigraph U E) [DecidableRel (octaGadget H).Adj],
    1 ≤ Fintype.card E →
    (minMonoEdges H = 0 → tau K (octaGadget H) = 9 / 4 * ((octaTriangles H).card : ℝ)) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 / 153 →
      (1 / 17 - 9 * ε) * (Fintype.card E : ℝ) < (minMonoEdges H : ℝ) →
      tau K (octaGadget H) <
        9 / 4 * ((octaTriangles H).card : ℝ) - 1 / 10 ^ 6 * (1 / 153 - ε) * ((octaTriangles H).card : ℝ)

/-! ## Corollary 8.30: Cubic gap transfer from Petrank to `κ_P(Λ(X))` and `τ(Λ(X))` -/

/-- Number of vertices of `X` whose incident edges do not receive pairwise distinct colours under
`π : X.edgeSet → Fin 3`. -/
def badStarCount {W : Type} [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
    (π : X.edgeSet → Fin 3) : ℕ :=
  (Finset.univ.filter fun v : W => ¬ IsRainbow π ((X.incidenceFinset v).subtype (· ∈ X.edgeSet))).card

/-- **Corollary 8.30** (label `gr:cor:cubichardness`, gap transfer for `κ_P(Λ(X))`):

For every `δ > 0` and `c = 10⁻⁶ δ`, and every cubic graph `X` on `n` vertices:
* if `X` is `3`-edge-colourable, then `κ_P(Λ(X)) = (9/4) n`;
* if every map `E(X) → Fin 3` leaves at least `δ n` vertices whose three incident edges do not
  receive three distinct colours, then `κ_P(Λ(X)) ≤ (9/4) n − c n`.

Lean: formalizes the deterministic gap transfer; Petrank's NP-hardness theorem `[Petrank94,
Theorem 5.4]` and polynomial-time complexity classes are not formalized. -/
def Corollary_8_30_reduction : Prop :=
  ∀ (δ : ℝ), 0 < δ →
    let c : ℝ := 1 / 10 ^ 6 * δ
    0 < c ∧
    ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
      [DecidableRel X.lineGraph.Adj],
      X.IsRegularOfDegree 3 →
      (X.lineGraph.Colorable 3 → kappaP X.lineGraph = 9 / 4 * (Fintype.card W : ℝ)) ∧
      ((∀ π : X.edgeSet → Fin 3, δ * (Fintype.card W : ℝ) ≤ (badStarCount X π : ℝ)) →
        kappaP X.lineGraph ≤ 9 / 4 * (Fintype.card W : ℝ) - c * (Fintype.card W : ℝ))

/-- **Corollary 8.30 (`τ` gap transfer)** (label `gr:cor:cubichardness`):

Assuming `(H1)`, `(H3)`, `(H5)`, `(H6)` and `(H13)` (Lean takes `H_zhou` in place of `(H3)` per
Appendix B), the same completeness and soundness bounds hold for `τ(Λ(X))` over every field `K`. -/
def Corollary_8_30_tau : Prop :=
  ∀ (K : Type u) [Field K], H_calc K → H_geod K → H_cat K → H_zhou K → H_rect K →
  ∀ (δ : ℝ), 0 < δ →
    let c : ℝ := 1 / 10 ^ 6 * δ
    0 < c ∧
    ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
      [DecidableRel X.lineGraph.Adj],
      X.IsRegularOfDegree 3 →
      (X.lineGraph.Colorable 3 → tau K X.lineGraph = 9 / 4 * (Fintype.card W : ℝ)) ∧
      ((∀ π : X.edgeSet → Fin 3, δ * (Fintype.card W : ℝ) ≤ (badStarCount X π : ℝ)) →
        tau K X.lineGraph ≤ 9 / 4 * (Fintype.card W : ℝ) - c * (Fintype.card W : ℝ))

end CapsetPaper.PartII
