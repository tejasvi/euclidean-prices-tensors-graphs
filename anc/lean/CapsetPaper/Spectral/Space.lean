module

public import CapsetPaper.Spectral.Point
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Data.Fin.VecNotation

/-!
# Spectral spaces

The paper's §2.2 (version 2, following [E, §2.2]):

"A *spectral space* is a metric space `Y` with a price `H(T;x)` for every nonzero tensor `T`
and every placement `x` of its indices at points of `Y`, such that binary wires cost their
length, a nonzero tensor whose indices all sit at one site has price zero, and, on each finite
set `S ⊂ Y` of positive diameter, the prices have the form `δ(S) log F_S(T)` for a spectral
point `F_S` on `S`.  Multiplying all distances and prices by a constant `t > 0` gives a spectral
space.  A *Hadamard spectral space* is a spectral space whose metric is complete and CAT(0).
For three points `x` of a Euclidean space, `W(x) = ½(|x₁x₂| + |x₂x₃| + |x₁x₃|)` denotes half the
perimeter.  When `x₁, x₂, x₃` are points of a spectral space with `δ(x₁,x₂,x₃) = 1`, the formula
`log F(T) = H(T;x)` defines a spectral point `F` on three parties, and we say that `x`
*realizes* `F`."

* `SpectralSpace K Y` — spectral-space prices on the metric space `Y` over the field `K`.
  A tensor with legs `ι` (any finite type) placed by `x : ι → Y` has price `P.price T x`.
  In the local form, `T.group x` is the tensor on the parties `S` obtained by grouping the legs
  at each site (in [E, Theorem 1.1]'s words: "group the indices at each site and adjoin a
  one-dimensional factor at each unused site").
* `P.δ S` — the price of the shared binary label `Δ_S(2)` placed with one leg at each point of
  the finite set `S` (this is the unit tensor `⟨2⟩` on the leg set `S`).
* `P.Realizes x F`.
* A *Hadamard spectral space* is a `SpectralSpace K Y` together with
  `CapsetPaper.Geom.IsHadamard Y` (complete and CAT(0)); no separate structure is introduced.
* `Dstar α` — the function `D*(α)` of the paper's (3).  (Half the perimeter `W(x)` is 
  `CapsetPaper.Geom.halfPerim`.)

Form notes.  (1) Prices of zero tensors are junk values; every axiom is about nonzero tensors.
(2) The structure is [E, §2.2]'s definition.  Its field `price_site` is [E]'s axiom "Nonzero
tensors at a single site and nonzero scalars on no legs have price zero" (no legs is the case
`ι` empty).  Version 2 of the paper includes this clause in its definition, as [E] does: "a
nonzero tensor whose indices all sit at one site has price zero" (version 1 listed it only
under (H1)).  When `Y` has at least two points, `price_site` also follows from `local_form` (a
tensor at one site is restriction-equivalent to `⟨1⟩` on any two-point `S`).  [E]'s remaining
axiom, "inserting trivial slots leaves prices unchanged", follows from `local_form` when `Y` has
at least two points and from `price_site` otherwise, so the class is exactly [E]'s.  (3) The
scale `δ(S)` in the local form is the price of `Δ_S(2)` placed at `S`, as in [E] ("The scale
`δ(S)` is the price of `Δ_S(2)`, since `F_S(Δ_S(2)) = 2`").  (4) Rescaling is not formalized as
an operation; (H2) is stated with explicit scale factors.  (5) Inside `local_form`, `↥S` carries
the classical `DecidableEq` (`open Classical`); comparisons with other instances, e.g. on
`Fin 3` in `Realizes`, go through `Subsingleton (DecidableEq _)`.
-/

@[expose] public section

namespace CapsetPaper

open Tensor NNReal

universe u

open Classical in
/-- A **spectral space** over the field `K` on the metric space `Y` (the paper's §2.2, [E, §2.2]):
a price `price T x` for every tensor `T` with a finite leg type `ι` and every placement
`x : ι → Y`, such that
* binary wires cost their length: the `2 × 2` identity (the unit tensor `⟨2⟩` on two legs)
  placed at `(a, b)` has price `dist a b`;
* on each finite set `S ⊆ Y` of positive diameter, there is a spectral point `F_S` on `S` with
  `H(T;x) = δ(S) · log₂ F_S(T_x)` for every nonzero `T` placed in `S`, where `T_x` groups the
  legs at each point of `S` and `δ(S)` is the price of `Δ_S(2)` placed at `S`;
* a nonzero tensor whose indices all sit at one site (in particular a nonzero scalar, on no
  legs) has price zero (the paper's §2.2 in version 2, [E, §2.2]). -/
structure SpectralSpace (K : Type u) [Field K] (Y : Type) [MetricSpace Y] where
  /-- the price `H(T;x)` of the tensor `T` with legs `ι` at the placement `x` -/
  price : {ι : Type} → [Fintype ι] → [DecidableEq ι] → Tensor K ι → (ι → Y) → ℝ
  /-- binary wires cost their length -/
  price_wire : ∀ a b : Y, price (Tensor.unit 2 : Tensor K (Fin 2)) ![a, b] = dist a b
  /-- local form on finite sets of positive diameter -/
  local_form : ∀ S : Finset Y, 0 < Metric.diam (S : Set Y) →
    ∃ F : SpectralPoint K S, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Tensor K ι)
      (x : ι → S), T.Nonzero →
        price T (fun i => (x i : Y)) =
          price (Tensor.unit 2 : Tensor K S) (fun s => (s : Y)) * Real.logb 2 (F (T.group x) : ℝ)
  /-- The paper's §2.2 (version 2): "a nonzero tensor whose indices all sit at one site has price
  zero"; [E, §2.2]: "Nonzero tensors at a single site and nonzero scalars on no legs have price
  zero."  (`ι` empty is the case of no legs.) -/
  price_site : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Tensor K ι) (x : ι → Y),
    T.Nonzero → (∀ i j, x i = x j) → price T x = 0

namespace SpectralSpace

variable {K : Type u} [Field K] {Y : Type} [MetricSpace Y]

open Classical in
/-- **Shared-label price** `δ(S)` in a spectral space: the price of `Δ_S(2)`, the binary label
shared by the points of the finite set `S` (one leg at each point). -/
noncomputable def δ (P : SpectralSpace K Y) (S : Finset Y) : ℝ :=
  P.price (Tensor.unit 2 : Tensor K S) (fun s => (s : Y))

/-- `x` **realizes** the spectral point `F` on three parties (the paper's §2.2): `δ(x₁,x₂,x₃) = 1`
(the binary label shared by the three placed legs has price `1`) and `log₂ F(T) = H(T;x)` for
every nonzero tensor `T` on three parties (legs `0, 1, 2` placed at `x 0, x 1, x 2`). -/
def Realizes (P : SpectralSpace K Y) (x : Fin 3 → Y) (F : SpectralPoint K (Fin 3)) : Prop :=
  P.price (Tensor.unit 2 : Tensor K (Fin 3)) x = 1 ∧
    ∀ T : Tensor K (Fin 3), T.Nonzero → Real.logb 2 (F T : ℝ) = P.price T x

end SpectralSpace

/-- The function `D*(α) = α₁ + α₂ + α₃ − (α₁⁻¹ + α₂⁻¹ + α₃⁻¹)⁻¹` of the paper's (3), "where the
last term is zero if some `αᵢ = 0`" (indices `0, 1, 2`). -/
noncomputable def Dstar (α : Fin 3 → ℝ) : ℝ :=
  α 0 + α 1 + α 2 -
    (if α 0 = 0 ∨ α 1 = 0 ∨ α 2 = 0 then 0 else ((α 0)⁻¹ + (α 1)⁻¹ + (α 2)⁻¹)⁻¹)

end CapsetPaper

end
