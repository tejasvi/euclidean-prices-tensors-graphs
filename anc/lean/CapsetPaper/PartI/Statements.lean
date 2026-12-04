module

public import CapsetPaper.PartI.Defs
public import CapsetPaper.CompHyp.ConeCert
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.GromovProduct
public import CapsetPaper.Staircase

/-!
# Part I: statements (statement phase)

One `def … : Prop` per numbered result of Part I (Sections 1–7 of the paper, version 2; printed
numbers of version 2, which in Part I are those of version 1); the docstring gives the printed
number and the paper's statement verbatim, then the Lean reading and every difference of form.
Proofs come later as `theorem … : <Name>`.

**Hypotheses.**  Each statement takes exactly the hypotheses of its "Assume …" as premises,
from `CapsetPaper/Hyp/PartI.lean`, instantiated at the field `k` of the statement.  Where
(H10) is assumed, the paper uses it over the algebraic closure together with (H3) ("By (H3),
(H10) holds over every field", §2.3): the premises are `H_field k (AlgebraicClosure k)` and
`H_tripod (AlgebraicClosure k)`.  Where (H10) is used (Lemma 5.2, Theorems A, B), (H1) is also
assumed over the algebraic closure, `H_calc (AlgebraicClosure k)`, as version 2 of the paper
states explicitly in §2.3: "The source states (H1) for every field; Lemma 5.2, and through it
Theorems A and B, use it both over the base field and over its algebraic closure."  The
quotient clause of (H1) over the closure is what turns the 3-site spectral point given by (H3)
into a spectral space to which (H10) applies.  The computer-assisted Theorems A and B take the
computational hypothesis `CompHyp.ConeCert` as a premise.

**Already formalized (Stage 1, frozen), referenced here:**
* Lemma 6.1 (Coverage) is stated as `Lemma6_1`; Stage 1 proves it as
  `CapsetPaper.Staircase.staircase_covers_quarter_disk`
  (`CapsetPaper/Staircase.lean`; the 21 points of Table 2 with `a² + b² < 0.9`).
* The criterion of §7.3 ("contact points obstruct iff `(1 - √(1-b))² > 1 - a`") is
  `CapsetPaper.TreeCriterion.tree_criterion_iff` (with `tree_criterion`, `tree_criterion_eq`).
* The range `0 < H ≤ α₁`, `0 ≤ 1 - (H/α₁)² ≤ 1` used in Lemma 5.2 is in
  `CapsetPaper/HarmonicMean.lean`.

**Chain (of the proofs).**  `ConeCert` + Lemmas 5.1, 5.2, Proposition 5.5 and the
normalization of §6.1 give `ConeInequality k (1, â, b̂)` at the 23 points; Lemma 4.1 and
Theorem 4.6 (with Lemma 3.1, Propositions 4.3, 4.5, Corollary 3.3) give `R̃(T) ≤ D`; Lemma 6.1
gives the quarter disk.

Indices: the paper's `1, 2, 3` are `0, 1, 2 : Fin 3`; `w = ![w₁, w₂, w₃]`.  `π` is
`Real.pi`; logarithms are to base 2 (`Real.logb 2`).
-/

@[expose] public section

namespace CapsetPaper.PartI

open Set Filter Topology CapsetPaper.Geom
open CapsetPaper.CompHyp.ConeCert (certTable calW AdvA1 AdvA2 AdvA3 AdvA4 Adversary)

universe u v

/-! ### Section 1 -/

/-- **Theorem A** (computer-assisted).  "Assume (H1)–(H6), (H9) and (H10) of Section 2.3.
Over every field, every three-tensor with local ranks `D ≥ 2`, `r₂` and `r₃` satisfying
`(log_D r₂)² + (log_D r₃)² ≤ 4/5` has asymptotic rank exactly `D`.  That is, `ℰ` contains the
quarter disk `{a, b ≥ 0, a² + b² ≤ 4/5}`."

Lean: premise `ConeCert` (computer-assisted); for every field `k` and the hypotheses (H1)–(H6),
(H9), (H10) (with (H3) and (H10) at `AlgebraicClosure k`, and (H1) both at `k` and at
`AlgebraicClosure k`, as §2.3 of version 2 states), both sentences: the tensor form and
`quarter disk ⊆ ExactRegion k`. -/
def TheoremA : Prop :=
  CompHyp.ConeCert →
    ∀ (k : Type u) [Field k], H_calc k → H_calc (AlgebraicClosure k) → H_limits k →
      H_field k (AlgebraicClosure k) →
      H_star k → H_geod k → H_cat k → H_patch k → H_tripod (AlgebraicClosure k) →
        (∀ T : Tensor k (Fin 3), 2 ≤ T.localRank 0 →
          Real.logb (T.localRank 0) (T.localRank 1) ^ 2 +
              Real.logb (T.localRank 0) (T.localRank 2) ^ 2 ≤ 4 / 5 →
            T.asymptoticRank = (T.localRank 0 : ℝ)) ∧
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 4 / 5} ⊆ ExactRegion k

/-- `table1Union` (Table 2 of the paper): the union of the rectangles `[0, a] × [0, b]` and
`[0, b] × [0, a]` over the 23 points `(a, b)` of Table 2 (decimals of `certTable`). -/
def table1Union : Set (ℝ × ℝ) :=
  {q | ∃ p ∈ certTable,
    (q.1 ∈ Icc (0 : ℝ) p.1 ∧ q.2 ∈ Icc (0 : ℝ) p.2.1) ∨
      (q.1 ∈ Icc (0 : ℝ) p.2.1 ∧ q.2 ∈ Icc (0 : ℝ) p.1)}

/-- **Theorem B** (computer-assisted).  "Assume (H1)–(H6), (H9) and (H10).  The 23 points of
Table 2 are certified, so `ℰ` contains the rectangles `[0,a] × [0,b]` and `[0,b] × [0,a]` for
each of them.  Their union contains the quarter disk `a² + b² ≤ 4/5`, and it contains points
whose squared radius and angle from the `a`-axis are, to the printed precision, `0.850` and
`25.0°`, `0.888` and `17.3°`, `0.900` and `15.0°`, and `0.950` and `8.0°`."  (Wording of
version 2.)

Lean (premise `ConeCert`, hypotheses as in Theorem A):
* "certified" is read as its mathematical content (§6.1, proof of Theorems A and B): the cone
  inequality holds for the verified weights `(1, â, b̂)` of `certTable`;
* the rectangles lie in `ExactRegion k`;
* `quarter disk ⊆ table1Union`;
* "to the printed precision": for each pair (squared radius `r²`, angle) there is a point `q` of
  the union with `|q₁² + q₂² - r²| ≤ 0.0005` and `|arctan(q₂/q₁) · 180/π - angle| ≤ 0.05`.  The
  version 1 wording, without "to the printed precision", was imprecise (read exactly, it fails at
  `17.3°` and `15.0°`).  Witnesses: the Table 2 corners `(0.8356, 0.3897)` (`0.8501` at
  `25.003°`), `(0.9, 0.28)` (`0.8884` at `17.28°`), `(0.9164, 0.2455)` (`0.9001` at `14.997°`)
  and `(0.9652, 0.1357)` (`0.9500` at `8.003°`). -/
def TheoremB : Prop :=
  CompHyp.ConeCert →
    ∀ (k : Type u) [Field k], H_calc k → H_calc (AlgebraicClosure k) → H_limits k →
      H_field k (AlgebraicClosure k) →
      H_star k → H_geod k → H_cat k → H_patch k → H_tripod (AlgebraicClosure k) →
        (∀ p ∈ certTable, ConeInequality k ![1, (p.2.2.1 : ℝ), (p.2.2.2 : ℝ)]) ∧
        (∀ p ∈ certTable,
          Icc (0 : ℝ) p.1 ×ˢ Icc (0 : ℝ) p.2.1 ⊆ ExactRegion k ∧
            Icc (0 : ℝ) p.2.1 ×ˢ Icc (0 : ℝ) p.1 ⊆ ExactRegion k) ∧
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 4 / 5} ⊆ table1Union ∧
        ∀ ra ∈ ([(17 / 20, 25), (111 / 125, 173 / 10), (9 / 10, 15), (19 / 20, 8)] : List (ℚ × ℚ)),
          ∃ q ∈ table1Union, |q.1 ^ 2 + q.2 ^ 2 - (ra.1 : ℝ)| ≤ 1 / 2000 ∧
            |Real.arctan (q.2 / q.1) * 180 / Real.pi - (ra.2 : ℝ)| ≤ 1 / 20

/-- The format `D × ⌊D^a⌋ × ⌊D^b⌋` of Proposition 1.1. -/
noncomputable def formatDab (D : ℕ) (a b : ℝ) : Fin 3 → ℕ :=
  ![D, ⌊(D : ℝ) ^ a⌋₊, ⌊(D : ℝ) ^ b⌋₊]

/-- **Generic tensors** of format `n` (over `k`) have property `Q`: `Q` holds outside a proper
Zariski-closed subset of the coefficient space `k^{∏ⱼ n j}`. -/
def GenericallyHolds {k : Type u} [Field k] (n : Fin 3 → ℕ) (Q : Tensor k (Fin 3) → Prop) : Prop :=
  ∃ Z : Set (((j : Fin 3) → Fin (n j)) → k), zariskiClosure Z = Z ∧ Z ≠ univ ∧
    ∀ f ∉ Z, Q (Tensor.ofArray n f)

/-- **Proposition 1.1.**  "Assume (H1), (H4)–(H8) and (H11).  Let `𝕜` be infinite, `0 < a, b ≤ 1`
and `a² + b² > 1`.  There is `ε > 0` such that, for infinitely many `D`, generic tensors in
`𝕜^D ⊗ 𝕜^{⌊D^a⌋} ⊗ 𝕜^{⌊D^b⌋}` have local ranks `D, ⌊D^a⌋, ⌊D^b⌋` and asymptotic rank at least
`D^{1+ε}`.  In particular `(a, b) ∉ ℰ`."

Lean: "generic tensors have `Q`" is `GenericallyHolds` (outside a proper Zariski-closed set). -/
def Prop1_1 : Prop :=
  ∀ (k : Type u) [Field k] [Infinite k], H_calc k → H_star k → H_geod k → H_cat k →
    H_euclid k → H_zariski k → H_hull k →
      ∀ a b : ℝ, 0 < a → a ≤ 1 → 0 < b → b ≤ 1 → 1 < a ^ 2 + b ^ 2 →
        (∃ ε : ℝ, 0 < ε ∧
          {D : ℕ | GenericallyHolds (k := k) (formatDab D a b) fun T =>
            T.localRank 0 = D ∧ T.localRank 1 = ⌊(D : ℝ) ^ a⌋₊ ∧
              T.localRank 2 = ⌊(D : ℝ) ^ b⌋₊ ∧
              (D : ℝ) ^ (1 + ε) ≤ T.asymptoticRank}.Infinite) ∧
        (a, b) ∉ ExactRegion k

/-! ### Section 2 -/

open Classical in
/-- **Lemma 2.1 (Hull points).**  "Assume (H1) and (H5).  Let `V` be a finite set of sites in a
Hadamard spectral space and `z` a point of the closed convex hull of `V`.  Then
`δ(V ∪ {z}) = δ(V)`." -/
def Lemma2_1 : Prop :=
  ∀ (k : Type u) [Field k], H_calc k → H_geod k →
    ∀ (Y : Type) [MetricSpace Y] (P : SpectralSpace k Y), IsHadamard Y →
      ∀ (V : Finset Y) (z : Y), z ∈ geodClosedConvexHull (V : Set Y) →
        P.δ (insert z V) = P.δ V

/-- **Lemma 2.2 (Blow-up).**  "Assume (H1), (H2), (H5) and (H6).  Let `Y` be a Hadamard spectral
space and `y ∈ Y`.  Let `Y_y` be the pointed ultralimit of `(Y, y)` with distances and prices
multiplied by `n`, along a nonprincipal ultrafilter.  Then:
(i) `Y_y` is a Hadamard spectral space;
(ii) there is an isometric embedding of `C(Σ̄_y Y)` into `Y_y` with convex image, which sends
`t·[c]` to the class of `(c(t/n))_n` for every geodesic `c` issuing from `y`;
(iii) let `p₁, …, p_k ∈ Y` and `r_m = d(y, p_m)`; if `p_m ≠ y` let `u_m ∈ Σ_y Y` be the direction
of `[y, p_m]`, and if `p_m = y` read `r_m u_m` as the apex `o`.  Then
`H_{Y_y}(T; (r_m u_m)_m) ≤ H_Y(T; (p_m)_m)` for every nonzero tensor `T` placed at these points."

Lean: for every model `(L, cls)` of `Y_y` (`IsTangentUltralimit`; Lean index `n` ↦ factor
`n + 1`, `Geom.tangentScale`):
(i) `L` carries prices `P_L` given by (H2) (`IsTangentPrices`) and is Hadamard;
and for every model `(Sig, dir)` of `Σ̄_y Y` (models exist when a nontrivial geodesic issues from
`y`, `directions_completion_exists`; part (i) does not depend on them):
(ii) a cone embedding `emb` (polar coordinates) with convex image and
`emb t (dir c) = cls (n ↦ c (t/(n+1)))`;
(iii) for every such `P_L`, every nonzero tensor with legs `ι` placed at `p : ι → Y`:
`P_L(T; emb (d(y, p_m)) u_m) ≤ P(T; p)` with `u_m = directionOf dir y (p m)` (for `p_m = y` the
radius is `0`, so the point is the apex `emb 0 _` whatever `u_m` is). -/
def Lemma2_2 : Prop :=
  ∀ (k : Type u) [Field k], H_calc k → H_limits k → H_geod k → H_cat k →
    ∀ (Y : Type) [MetricSpace Y] (P : SpectralSpace k Y), IsHadamard Y → ∀ y : Y,
      ∀ (ω : Ultrafilter ℕ) (L : Type) [MetricSpace L] (cls : (ℕ → Y) → L),
        IsTangentUltralimit ω y cls →
          ((∃ PL : SpectralSpace k L, IsTangentPrices P ω y cls PL) ∧ IsHadamard L) ∧
          ∀ (Sig : Type) [MetricSpace Sig] (dir : (ℝ → Y) → Sig), IsDirectionsCompletion y dir →
            ∃ emb : ℝ → Sig → L, IsConvexConeEmbedding emb ∧
              (∀ c : ℝ → Y, IsGeodesicFrom c y → ∀ t : ℝ, 0 ≤ t →
                emb t (dir c) = cls (fun n => c (t / tangentScale n))) ∧
              ∀ PL : SpectralSpace k L, IsTangentPrices P ω y cls PL →
                ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Tensor k ι), T.Nonzero →
                  ∀ p : ι → Y,
                    PL.price T (fun m => emb (dist y (p m)) (directionOf dir y (p m))) ≤
                      P.price T p

/-- **Lemma 2.3 (Join formula).**  "Let `Σ` be a complete CAT(1) space and `y = ρv ∈ C(Σ)` with
`ρ > 0`.  For `m = 1, 2` let `z_m = t_m v_m ≠ y` with `ζ_m = d(v, v_m) < π`, and let `a_m` be the
angle at `y` between the geodesic `[y, z_m]` and the outward radial direction.  Then
`h_m := |y, z_m| = (ρ² + t_m² - 2ρ t_m cos ζ_m)^{1/2}`, `cos a_m = (t_m cos ζ_m - ρ)/h_m`,
`sin a_m = t_m sin ζ_m / h_m`.  If `ζ₁, ζ₂ > 0`, let `ψ` be the angle at `v` in `Σ` between the
geodesics `[v, v₁]` and `[v, v₂]`.  Then the angle `β` at `y` between `[y, z₁]` and `[y, z₂]`
satisfies `cos β = cos a₁ cos a₂ + sin a₁ sin a₂ cos ψ` (6).  If `ζ_m = 0` for some `m`, then
`sin a_m = 0` and `cos β = cos a₁ cos a₂`.  If `ζ_m = π`, the same holds with `a_m = π`."

Lean: `C(Σ)` is any metric space `K` with polar coordinates `emb` (`IsEuclideanCone`; the cone is
defined for `diam Σ ≤ π`, §2.4, so `DiamLePi` is assumed); `z_m = emb (t m) (vv m)`, `t m ≥ 0`;
`a_m = alexAngle [y, z_m] (s ↦ emb (ρ + s) v)`; `β = angleAt y z₁ z₂`; `ψ = angleAt v v₁ v₂`
(in `Σ`).  **Form:** the setup says `ζ_m < π` but the last sentence treats `ζ_m = π`; we allow
`ζ_m ≤ π` (automatic from `diam Σ ≤ π`), claim the formulas for `h_m, a_m` when `ζ_m < π`, (6)
when `0 < ζ₁, ζ₂ < π`, and the two degenerate sentences as stated. -/
def Lemma2_3 : Prop :=
  ∀ (Sig : Type u) [MetricSpace Sig] (K : Type v) [MetricSpace K] (emb : ℝ → Sig → K),
    CompleteSpace Sig → IsCAT1 Sig → DiamLePi Sig → IsEuclideanCone emb →
      ∀ (ρ : ℝ) (v : Sig), 0 < ρ → ∀ (t : Fin 2 → ℝ) (vv : Fin 2 → Sig), (∀ m, 0 ≤ t m) →
        (∀ m, emb (t m) (vv m) ≠ emb ρ v) →
          let y := emb ρ v
          let z : Fin 2 → K := fun m => emb (t m) (vv m)
          let ζ : Fin 2 → ℝ := fun m => dist v (vv m)
          let h : Fin 2 → ℝ := fun m => dist y (z m)
          let a : Fin 2 → ℝ := fun m => alexAngle (geodPath y (z m)) (fun s => emb (ρ + s) v)
          let β := angleAt y (z 0) (z 1)
          (∀ m, ζ m < Real.pi →
            h m = Real.sqrt (ρ ^ 2 + t m ^ 2 - 2 * ρ * t m * Real.cos (ζ m)) ∧
              Real.cos (a m) = (t m * Real.cos (ζ m) - ρ) / h m ∧
              Real.sin (a m) = t m * Real.sin (ζ m) / h m) ∧
          ((∀ m, 0 < ζ m ∧ ζ m < Real.pi) →
            Real.cos β = Real.cos (a 0) * Real.cos (a 1) +
              Real.sin (a 0) * Real.sin (a 1) * Real.cos (angleAt v (vv 0) (vv 1))) ∧
          (∀ m, ζ m = 0 → Real.sin (a m) = 0 ∧ Real.cos β = Real.cos (a 0) * Real.cos (a 1)) ∧
          (∀ m, ζ m = Real.pi → a m = Real.pi ∧ Real.cos β = Real.cos (a 0) * Real.cos (a 1))

/-! ### Section 3 -/

/-- **Lemma 3.1.**  "Let `Y` be a complete CAT(0) space and `X` the closed convex hull of
`x₁, x₂, x₃`.  Then `f_w` attains its infimum over `Y` at a point of `X`."  (Weights
`w ∈ ℝ³_{≥0}`, as fixed at the start of §3.) -/
def Lemma3_1 : Prop :=
  ∀ (Y : Type u) [MetricSpace Y], IsHadamard Y → ∀ (x : Fin 3 → Y) (w : Fin 3 → ℝ),
    (∀ i, 0 ≤ w i) → ∃ p ∈ geodClosedConvexHull (range x), IsWeightedFermatPoint w x p

/-- **Proposition 3.2 (Star bound).**  "Assume (H1), (H4) and (H5).  Let `x₁, x₂, x₃` realize
the spectral point `F` in a Hadamard spectral space `Y`, let `X` be their closed convex hull and
`p ∈ X`.  Every three-tensor `T` with local ranks `r₁, r₂, r₃` satisfies
`log F(T) ≤ ∑ᵢ log(rᵢ) d(p, xᵢ)`."  (Lean's `logb 2 0 = 0`; for `T = 0` both sides are junk
values and the inequality is `logb 2 (F 0) ≤ 0`.) -/
def Prop3_2 : Prop :=
  ∀ (k : Type u) [Field k], H_calc k → H_star k → H_geod k →
    ∀ (Y : Type) [MetricSpace Y] (P : SpectralSpace k Y), IsHadamard Y →
      ∀ (x : Fin 3 → Y) (F : SpectralPoint k (Fin 3)), P.Realizes x F →
        ∀ p ∈ geodClosedConvexHull (range x), ∀ T : Tensor k (Fin 3),
          Real.logb 2 (F T : ℝ) ≤ ∑ i, Real.logb 2 (T.localRank i) * dist p (x i)

/-- **Corollary 3.3 (Fermat–Weber criterion).**  "Assume (H1), (H4), (H5) and (H6).  Let
`w ∈ ℝ³_{≥0}` and suppose that `FW_w(x) ≤ δ(x)` (7) for every three sites `x` in every
Hadamard spectral space over `𝕜`.  Then, for every real `D ≥ 1`, every three-tensor `T` over `𝕜`
with `rᵢ(T) ≤ D^{wᵢ}` for `i = 1, 2, 3` satisfies `R̃(T) ≤ D`."

**Form:** `D` is a real number `≥ 1`, as in version 2 (version 1 left its range implicit; for `D < 1` the
claim fails, e.g. `w = 0`, `T = ⟨1⟩`). -/
def Cor3_3 : Prop :=
  ∀ (k : Type u) [Field k], H_calc k → H_star k → H_geod k → H_cat k →
    ∀ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) →
      (∀ (Y : Type) [MetricSpace Y] (P : SpectralSpace k Y), IsHadamard Y →
        ∀ x : Fin 3 → Y, FW w x ≤ δ3 P x) →
      ∀ D : ℝ, 1 ≤ D → ∀ T : Tensor k (Fin 3), (∀ i, (T.localRank i : ℝ) ≤ D ^ w i) →
        T.asymptoticRank ≤ D

/-- **Lemma 3.4.**  "Assume (H1), (H4)–(H7) and (H11).  Let `x₁, x₂, x₃ ∈ ℝ²` have positive
diameter and let `F` be the spectral point on three parties obtained from (H7) by placing party
`i` at `xᵢ`.  Then `g_F(w) ≥ FW_w(x)/W(x)` for every `w ∈ ℤ³_{≥0}`."

Lean: `P` is any Euclidean price structure as in (H7) (`δ(S) = W(S)`, the mean width, for finite
`S` of positive diameter); `F` is the spectral point with `log F(T) = H(T; x)/W(x)` for nonzero
`T` (party `i` placed at `xᵢ`, prices normalized so that `δ = 1`). -/
def Lemma3_4 : Prop :=
  ∀ (k : Type u) [Field k], H_calc k → H_star k → H_geod k → H_cat k → H_euclid k → H_hull k →
    ∀ P : SpectralSpace k E2,
      (∀ S : Finset E2, 0 < Metric.diam (S : Set E2) → P.δ S = meanWidth (S : Set E2)) →
      ∀ x : Fin 3 → E2, 0 < Metric.diam (range x) →
        ∀ F : SpectralPoint k (Fin 3),
          (∀ T : Tensor k (Fin 3), T.Nonzero → Real.logb 2 (F T : ℝ) = P.price T x / halfPerim x) →
          ∀ w : Fin 3 → ℕ, FW (fun i => (w i : ℝ)) x / halfPerim x ≤ gF k F w

/-- **Lemma 3.5.**  "Assume (H1) and (H8), and let `𝕜` be infinite.  For every format and every
`c ≥ 0`, the set of tensors `T` in that format with `R̃(T) ≤ c` is Zariski closed.  Consequently,
if `T₀` is a tensor in the format and `c < R̃(T₀)`, then generic tensors `T` in the format satisfy
`R̃(T) > c`."  (Three-tensor formats `𝕜^{n₁} ⊗ 𝕜^{n₂} ⊗ 𝕜^{n₃}`, coefficient arrays.) -/
def Lemma3_5 : Prop :=
  ∀ (k : Type u) [Field k] [Infinite k], H_calc k → H_zariski k →
    ∀ (n : Fin 3 → ℕ) (c : ℝ), 0 ≤ c →
      zariskiClosure {f : ((j : Fin 3) → Fin (n j)) → k | (Tensor.ofArray n f).asymptoticRank ≤ c} =
          {f | (Tensor.ofArray n f).asymptoticRank ≤ c} ∧
        ∀ f₀ : ((j : Fin 3) → Fin (n j)) → k, c < (Tensor.ofArray n f₀).asymptoticRank →
          GenericallyHolds (k := k) n fun T => c < T.asymptoticRank

/-! ### Section 4 -/

/-- **Lemma 4.1.**  "The weights `(1, a, b)` with `a, b ∈ [0, 1]` and `a² + b² ≤ 1` are
flat-admissible." -/
def Lemma4_1 : Prop :=
  ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ^ 2 + b ^ 2 ≤ 1 →
    IsFlatAdmissible ![1, a, b]

/-- **Lemma 4.2 (Flat inequality).**  "If `w` is flat-admissible, then `FW_w(x) ≤ W(x)` for all
`x₁, x₂, x₃` in a Euclidean space."  (Flat-admissibility is defined for `w ∈ ℝ³_{≥0}`; Euclidean
spaces are `ℝⁿ`, every `n`.) -/
def Lemma4_2 : Prop :=
  ∀ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) → IsFlatAdmissible w →
    ∀ (n : ℕ) (x : Fin 3 → EuclideanSpace ℝ (Fin n)), FW w x ≤ halfPerim x

/-- **Proposition 4.3.**  "Assume (H1), (H2), (H5), (H6) and (H9).  Let `w ∈ [0,1]³` be
flat-admissible and let `x` be three sites of a Hadamard spectral space `Y`.  If some site `x_k`
is a weighted Fermat point of `x`, then `FW_w(x) ≤ δ(x)`." -/
def Prop4_3 : Prop :=
  ∀ (k : Type u) [Field k], H_calc k → H_limits k → H_geod k → H_cat k → H_patch k →
    ∀ w : Fin 3 → ℝ, (∀ i, w i ∈ Icc (0 : ℝ) 1) → IsFlatAdmissible w →
      ∀ (Y : Type) [MetricSpace Y] (P : SpectralSpace k Y), IsHadamard Y → ∀ x : Fin 3 → Y,
        (∃ i, IsWeightedFermatPoint w x (x i)) → FW w x ≤ δ3 P x

/-- **Definition 4.4** is `CapsetPaper.PartI.IsConeConfig` (`PartI/Defs.lean`, docstring quotes
the definition); "the cone inequality holds for `w`" (9) is `ConeInequality`. -/
abbrev Def4_4 := @IsConeConfig

/-- **Proposition 4.5.**  "Assume (H1), (H2), (H5) and (H6).  Let `x` be three sites of a
Hadamard spectral space `Y` and `q` a weighted Fermat point of `x` that is not a site.  Let `uᵢ`
be the direction of `[q, xᵢ]` and `rᵢ = d(q, xᵢ)`.  Then `(Y_q, Σ̄_q Y, u, r)` is a `w`-admissible
cone configuration, `FW_w(x) = ∑ᵢ wᵢ rᵢ`, and `δ(x) ≥ δ(r₁u₁, r₂u₂, r₃u₃)`."

Lean: models `(Sig, dir)` of `Σ̄_q Y` and `(L, cls)` of `Y_q` with the prices of (H2)
(`IsTangentPrices`), and the cone embedding `emb` of Lemma 2.2(ii) (characterized by
`emb t (dir c) = cls (n ↦ c(t/(n+1)))`; any `emb` with this property).  **Form:** `w ∈ ℝ³_{≥0}`
is assumed (Definition 4.4 is made for such `w`). -/
def Prop4_5 : Prop :=
  ∀ (k : Type u) [Field k], H_calc k → H_limits k → H_geod k → H_cat k →
    ∀ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) →
      ∀ (Y : Type) [MetricSpace Y] (P : SpectralSpace k Y), IsHadamard Y →
        ∀ (x : Fin 3 → Y) (q : Y), IsWeightedFermatPoint w x q → (∀ i, q ≠ x i) →
          ∀ (Sig : Type) [MetricSpace Sig] (dir : (ℝ → Y) → Sig), IsDirectionsCompletion q dir →
            ∀ (ω : Ultrafilter ℕ) (L : Type) [MetricSpace L] (cls : (ℕ → Y) → L),
              IsTangentUltralimit ω q cls →
                ∀ PL : SpectralSpace k L, IsTangentPrices P ω q cls PL →
                  ∀ emb : ℝ → Sig → L, IsConeEmbedding emb →
                    (∀ c : ℝ → Y, IsGeodesicFrom c q → ∀ t : ℝ, 0 ≤ t →
                      emb t (dir c) = cls (fun n => c (t / tangentScale n))) →
                    let u : Fin 3 → Sig := fun i => directionOf dir q (x i)
                    let r : Fin 3 → ℝ := fun i => dist q (x i)
                    IsConeConfig w PL emb u r ∧ FW w x = ∑ i, w i * r i ∧
                      δ3 PL (conePt emb u r) ≤ δ3 P x

/-- **Theorem 4.6.**  "Assume (H1), (H2), (H4)–(H6) and (H9).  Let `w ∈ [0,1]³` be
flat-admissible and suppose the cone inequality holds for `w`.  Then (7) holds for every three
sites of every Hadamard spectral space.  Consequently, for every real `D ≥ 1`, every three-tensor
`T` with `rᵢ(T) ≤ D^{wᵢ}` satisfies `R̃(T) ≤ D`."  (`D ≥ 1` real, as in Corollary 3.3.) -/
def Thm4_6 : Prop :=
  ∀ (k : Type u) [Field k], H_calc k → H_limits k → H_star k → H_geod k → H_cat k → H_patch k →
    ∀ w : Fin 3 → ℝ, (∀ i, w i ∈ Icc (0 : ℝ) 1) → IsFlatAdmissible w → ConeInequality k w →
      (∀ (Y : Type) [MetricSpace Y] (P : SpectralSpace k Y), IsHadamard Y →
        ∀ x : Fin 3 → Y, FW w x ≤ δ3 P x) ∧
      ∀ D : ℝ, 1 ≤ D → ∀ T : Tensor k (Fin 3), (∀ i, (T.localRank i : ℝ) ≤ D ^ w i) →
        T.asymptoticRank ≤ D

/-! ### Section 5

"Throughout this section `(T, Σ, u, r)` is a cone configuration as in Definition 4.4, and
`δ = δ(p₁, p₂, p₃)` is computed in `T`. … First variation (8) is used only in
Proposition 5.5."  Lemmas 5.1, 5.2 and 5.4 are stated for `IsConeConfigData` (no weight
condition); Proposition 5.5 for `w`-admissible configurations. -/

/-- **Lemma 5.1.**  "Assume (H1).  Then `δ ≥ max_{i<j} d_{ij}`."  (`d_{ij} = |pᵢpⱼ|`.) -/
def Lemma5_1 : Prop :=
  ∀ (k : Type u) [Field k], H_calc k →
    ∀ (T : Type) [MetricSpace T] (P : SpectralSpace k T) (Sig : Type) [MetricSpace Sig]
      (emb : ℝ → Sig → T) (u : Fin 3 → Sig) (r : Fin 3 → ℝ), IsConeConfigData P emb u r →
        ∀ i j : Fin 3, i < j → dist (conePt emb u r i) (conePt emb u r j) ≤ δ3 P (conePt emb u r)

/-- **Lemma 5.2.**  "Assume (H1), (H3) and (H10).  Then `δ ≥ D*(α)`, where `α` are the Gromov
arms of `p₁, p₂, p₃`.  Moreover `D*` is nondecreasing in each `α_m` on `ℝ³_{>0}`, with
`∂D*/∂α_m = 1 - (H/α_m)² ∈ [0, 1]`, `H = (α₁⁻¹ + α₂⁻¹ + α₃⁻¹)⁻¹ ≤ min_m α_m` (13)."

Lean: Gromov arms `αᵢ = ½(dᵢⱼ + dᵢₖ - dⱼₖ)` are `Metric.gromovProduct pᵢ pⱼ pₖ`; `D*` is 
`CapsetPaper.Dstar`; the second part is pure calculus on `ℝ³_{>0}`, coordinatewise. -/
def Lemma5_2 : Prop :=
  (∀ (k : Type u) [Field k], H_calc k → H_calc (AlgebraicClosure k) →
    H_field k (AlgebraicClosure k) → H_tripod (AlgebraicClosure k) →
      ∀ (T : Type) [MetricSpace T] (P : SpectralSpace k T) (Sig : Type) [MetricSpace Sig]
        (emb : ℝ → Sig → T) (u : Fin 3 → Sig) (r : Fin 3 → ℝ), IsConeConfigData P emb u r →
          CapsetPaper.Dstar (fun i => Metric.gromovProduct (conePt emb u r i)
              (conePt emb u r (i + 1)) (conePt emb u r (i + 2))) ≤ δ3 P (conePt emb u r)) ∧
  ∀ α : Fin 3 → ℝ, (∀ i, 0 < α i) → ∀ m : Fin 3,
    MonotoneOn (fun t => CapsetPaper.Dstar (Function.update α m t)) (Ioi 0) ∧
      HasDerivAt (fun t => CapsetPaper.Dstar (Function.update α m t))
        (1 - (((α 0)⁻¹ + (α 1)⁻¹ + (α 2)⁻¹)⁻¹ / α m) ^ 2) (α m) ∧
      1 - (((α 0)⁻¹ + (α 1)⁻¹ + (α 2)⁻¹)⁻¹ / α m) ^ 2 ∈ Icc (0 : ℝ) 1 ∧
      ((α 0)⁻¹ + (α 1)⁻¹ + (α 2)⁻¹)⁻¹ ≤ α m

/-- **Lemma 5.3.**  "`𝒲` is nondecreasing in `R_a`, `R_b` and `h`, concave in `c`, and its
partial derivatives in `R_a`, `R_b` and `h` lie in `[0, 1]` wherever they exist."  (`𝒲` is (14),
`CompHyp.ConeCert.calW`, on its domain `R_a, R_b, h ≥ 0`, `c ∈ [-1, 1]`.)  The derivative clause
uses the two-sided `HasDerivAt` of the formula, also at boundary points `R_a = 0`, `R_b = 0`,
`h = 0`, where it involves `calW` slightly outside the paper's domain; it is still true (the
`R_a`-derivative is `(1 + (R_a + hc)/√(R_a² + h² + 2R_a hc))/2 ∈ [0, 1]`, similarly for `R_b`,
and the `h`-derivative is `≥ 0` by convexity), and where `√` has a kink the derivative does not
exist and the clause is vacuous. -/
def Lemma5_3 : Prop :=
  (∀ Rb h c : ℝ, 0 ≤ Rb → 0 ≤ h → c ∈ Icc (-1 : ℝ) 1 →
    MonotoneOn (fun Ra => calW Ra Rb h c) (Ici 0)) ∧
  (∀ Ra h c : ℝ, 0 ≤ Ra → 0 ≤ h → c ∈ Icc (-1 : ℝ) 1 →
    MonotoneOn (fun Rb => calW Ra Rb h c) (Ici 0)) ∧
  (∀ Ra Rb c : ℝ, 0 ≤ Ra → 0 ≤ Rb → c ∈ Icc (-1 : ℝ) 1 →
    MonotoneOn (fun h => calW Ra Rb h c) (Ici 0)) ∧
  (∀ Ra Rb h : ℝ, 0 ≤ Ra → 0 ≤ Rb → 0 ≤ h → ConcaveOn ℝ (Icc (-1 : ℝ) 1) (fun c => calW Ra Rb h c)) ∧
  ∀ Ra Rb h c D : ℝ, 0 ≤ Ra → 0 ≤ Rb → 0 ≤ h → c ∈ Icc (-1 : ℝ) 1 →
    (HasDerivAt (fun t => calW t Rb h c) D Ra → D ∈ Icc (0 : ℝ) 1) ∧
    (HasDerivAt (fun t => calW Ra t h c) D Rb → D ∈ Icc (0 : ℝ) 1) ∧
    (HasDerivAt (fun t => calW Ra Rb t c) D h → D ∈ Icc (0 : ℝ) 1)

/-- **Lemma 5.4 (Side bound).**  "Assume (H1), (H2), (H5), (H6) and (H9).  Let `{i, j, k} =
{1, 2, 3}` and let `y` be a point of the open geodesic segment `(pᵢ, pⱼ)` of `T`.  Put
`Rᵢ = |ypᵢ|`, `Rⱼ = |ypⱼ|` and `h = |ypₖ|`.  If `h > 0`, let `βⱼ` and `βᵢ` be the angles at `y`
between `[y, pₖ]` and `[y, pⱼ]`, respectively `[y, pᵢ]`.  Then
`δ ≥ max(𝒲(Rᵢ, Rⱼ, h, cos βⱼ), 𝒲(Rⱼ, Rᵢ, h, cos βᵢ))`.  If `h = 0`, then `δ ≥ Rᵢ + Rⱼ`."

Lean: the far index `k` is `l`; the open segment is `geodSeg pᵢ pⱼ ∖ {pᵢ, pⱼ}`. -/
def Lemma5_4 : Prop :=
  ∀ (k : Type u) [Field k], H_calc k → H_limits k → H_geod k → H_cat k → H_patch k →
    ∀ (T : Type) [MetricSpace T] (P : SpectralSpace k T) (Sig : Type) [MetricSpace Sig]
      (emb : ℝ → Sig → T) (u : Fin 3 → Sig) (r : Fin 3 → ℝ), IsConeConfigData P emb u r →
        ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
          let p := conePt emb u r
          ∀ y : T, y ∈ geodSeg (p i) (p j) → y ≠ p i → y ≠ p j →
            (0 < dist y (p l) →
              max (calW (dist y (p i)) (dist y (p j)) (dist y (p l))
                    (Real.cos (angleAt y (p l) (p j))))
                  (calW (dist y (p j)) (dist y (p i)) (dist y (p l))
                    (Real.cos (angleAt y (p l) (p i)))) ≤ δ3 P p) ∧
            (dist y (p l) = 0 → dist y (p i) + dist y (p j) ≤ δ3 P p)

/-- **Proposition 5.5 (Side certificate).**  "Assume the hypotheses of Lemma 5.4, and let
`(T, Σ, u, r)` be `w`-admissible.  In the notation above, the data `(ζ, ψᵢ, ψⱼ)` satisfy:
(A1) `max(|θᵢₖ - φ|, |θⱼₖ - (θ - φ)|) ≤ ζ ≤ min(φ + θᵢₖ, θ - φ + θⱼₖ, π)`;
(A2) `wᵢ cos φ + wⱼ cos(θ - φ) + wₖ cos ζ ≤ 0`;
(A3) `ψᵢ + ψⱼ ≥ π`;
(A4) if `0 < ζ < π`, `θⱼₖ < π` and `(θ - φ) + ζ + θⱼₖ < 2π`, then `ψⱼ ≤ γ(θ - φ, ζ; θⱼₖ)`, and if
`0 < ζ < π`, `θᵢₖ < π` and `φ + ζ + θᵢₖ < 2π`, then `ψᵢ ≤ γ(φ, ζ; θᵢₖ)`.
Here `γ(A, B; C) = arccos ((cos C - cos A cos B)/(sin A sin B))` is the angle opposite `C` in
the spherical triangle with sides `A, B, C`.  Consequently
`δ ≥ min {max(𝒲(Rᵢ, Rⱼ, h, cos βⱼ), 𝒲(Rⱼ, Rᵢ, h, cos βᵢ))}`, the minimum over all
`(ζ, ψᵢ, ψⱼ) ∈ [0, π]³` satisfying (A1)–(A4), with `h, βᵢ, βⱼ` given by (16)."

"The notation above" (§5.3): `θ = θᵢⱼ < π`, `0 < φ < θ`, `v ∈ Σ` the point at distance `φ` from
`uᵢ` on the geodesic `[uᵢ, uⱼ]`, `y = ρv` with `ρ, Rᵢ = |ρv, rᵢuᵢ|, Rⱼ = |ρv, rⱼuⱼ|, aⱼ` by
(15); `ζ = d(v, uₖ)`; for `0 < ζ < π`, `ψᵢ, ψⱼ` the angles at `v` in `Σ` between `[v, uₖ]` and
`[v, uᵢ]`, resp. `[v, uⱼ]`; `h = (ρ² + rₖ² - 2ρrₖ cos ζ)^{1/2}`, `cos aₖ = (rₖ cos ζ - ρ)/h`,
`sin aₖ = rₖ sin ζ/h`, and (16).

Lean: (A1)–(A4) are `CompHyp.ConeCert.AdvA1`–`AdvA4`, `Adversary` their conjunction.  (A1), (A2)
are claimed for `ζ`; (A3), (A4) for `0 < ζ < π` (only then are `ψᵢ, ψⱼ` defined; for
`ζ ∈ {0, π}` (16) holds for every choice of `ψ`).  "`δ ≥ min{…}`" is stated as: every lower
bound `M` of the bracket over the admissible data satisfies `M ≤ δ`. -/
def Prop5_5 : Prop :=
  ∀ (k : Type u) [Field k], H_calc k → H_limits k → H_geod k → H_cat k → H_patch k →
    ∀ (w : Fin 3 → ℝ) (T : Type) [MetricSpace T] (P : SpectralSpace k T) (Sig : Type)
      [MetricSpace Sig] (emb : ℝ → Sig → T) (u : Fin 3 → Sig) (r : Fin 3 → ℝ),
      IsConeConfig w P emb u r →
        ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
          let p := conePt emb u r
          let θ := dist (u i) (u j)
          let θik := dist (u i) (u l)
          let θjk := dist (u j) (u l)
          θ < Real.pi → ∀ φ : ℝ, 0 < φ → φ < θ → ∀ c : ℝ → Sig, IsGeodesicPath c (u i) (u j) →
            let v := c φ
            let ζ := dist v (u l)
            let ψi := angleAt v (u l) (u i)
            let ψj := angleAt v (u l) (u j)
            let ρ := r i * r j * Real.sin θ / (r i * Real.sin φ + r j * Real.sin (θ - φ))
            let y := emb ρ v
            let Ri := dist y (p i)
            let Rj := dist y (p j)
            let caj := (r j * Real.cos (θ - φ) - r i * Real.cos φ) / dist (p i) (p j)
            let saj := (r j * Real.sin (θ - φ) + r i * Real.sin φ) / dist (p i) (p j)
            (AdvA1 θ θik θjk φ ζ ∧ AdvA2 θ (w i) (w j) (w l) φ ζ ∧
              (0 < ζ ∧ ζ < Real.pi → AdvA3 ψi ψj ∧ AdvA4 θ θik θjk φ ζ ψi ψj)) ∧
            ∀ M : ℝ,
              (∀ ζ' ψi' ψj' : ℝ, ζ' ∈ Icc 0 Real.pi → ψi' ∈ Icc 0 Real.pi →
                ψj' ∈ Icc 0 Real.pi → Adversary θ θik θjk (w i) (w j) (w l) φ ζ' ψi' ψj' →
                  let h := Real.sqrt (ρ ^ 2 + r l ^ 2 - 2 * ρ * r l * Real.cos ζ')
                  let cak := (r l * Real.cos ζ' - ρ) / h
                  let sak := r l * Real.sin ζ' / h
                  M ≤ max (calW Ri Rj h (caj * cak + saj * sak * Real.cos ψj'))
                    (calW Rj Ri h (-(caj * cak) + saj * sak * Real.cos ψi'))) →
              M ≤ δ3 P p

/-! ### Sections 6 and 7 -/

/-- **Lemma 6.1 (Coverage).**  "Let `P` be the 21 points of Table 2 with `a² + b² < 0.9`.  If
`a, b ≥ 0` and `a² + b² ≤ 4/5`, then `(a, b) ≤ p` or `(b, a) ≤ p` coordinatewise for some
`p ∈ P`."

Lean: `P` is the set of points `(a, b)` of `certTable` (decimals) with `a² + b² < 9/10`.  Stage 1
proves the same conclusion for its own list, `CapsetPaper.Staircase.staircase_covers_quarter_disk`
(over `Staircase.P`); `Lemma6_1_bridge` ties that list to `certTable`. -/
def Lemma6_1 : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 + b ^ 2 ≤ 4 / 5 →
    ∃ p ∈ certTable, p.1 ^ 2 + p.2.1 ^ 2 < 9 / 10 ∧
      ((a ≤ p.1 ∧ b ≤ p.2.1) ∨ (b ≤ p.1 ∧ a ≤ p.2.1))

/-- `table1Below09` (Table 2 of the paper): the points `(a, b)` of Table 2 (decimals of
`certTable`, in its order) with `a² + b² < 9/10`, as real pairs. -/
noncomputable def table1Below09 : List (ℝ × ℝ) :=
  (certTable.filter fun p => decide (p.1 ^ 2 + p.2.1 ^ 2 < 9 / 10)).map
    fun p => ((p.1 : ℝ), (p.2.1 : ℝ))

/-- **Bridge** (a finite check, to be proved by computation): Stage 1's 21-point list is the list
of the points of Table 2 with `a² + b² < 9/10`, in the same order.  With it,
`Staircase.staircase_covers_quarter_disk` proves `Lemma6_1`. -/
def Lemma6_1_bridge : Prop := CapsetPaper.Staircase.P = table1Below09

/-- **Lemma 7.1.**  "Let `0 < a, b ≤ 1` and `a² + b² > 1`.  There is a planar triangle `x` with
`FW_{(1,a,b)}(x) > W(x)`." -/
def Lemma7_1 : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ 1 → 0 < b → b ≤ 1 → 1 < a ^ 2 + b ^ 2 →
    ∃ x : Fin 3 → E2, halfPerim x < FW ![1, a, b] x

end CapsetPaper.PartI

end
