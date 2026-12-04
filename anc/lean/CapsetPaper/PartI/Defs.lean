module

public import CapsetPaper.Hyp.PartI
public import CapsetPaper.Metric.CAT1
public import CapsetPaper.Metric.Angle
public import CapsetPaper.Metric.Directions
public import CapsetPaper.Metric.Cone
public import CapsetPaper.Metric.Ultralimit
public import CapsetPaper.Metric.FermatWeber

/-!
# Part I: definitions used by the statements

* `ExactRegion k` — the paper's `ℰ` (§1.2) over the field `k`.
* `δ3 P x` — `δ(x) = δ(x₁, x₂, x₃)`: the price of the binary label shared by three sites
  (the unit tensor `⟨2⟩` on three legs placed at `x`), as in `SpectralSpace.Realizes` and
  `H_tripod`.
* `IsTangentPrices P ω y cls P_L` — the prices of the tangent space `Y_y` (Lemma 2.2): the
  ultralimit of the prices of `Y` multiplied by `n`, as provided by (H2)
  (`H_limits_ultralimit` with `Y n = Y`, `o n = y`, `s = Geom.tangentScale`).
* `IsConeConfigData`, `IsConeConfig w` — Definition 4.4 (without, resp. with, `w` and first
  variation (8)); `conePt ι u r i = rᵢuᵢ`.
* `ConeInequality k w` — "the cone inequality holds for `w`" (9).

Conventions: parties, sites and indices `1, 2, 3` of the paper are `0, 1, 2 : Fin 3`; weights
`w = (w₁, w₂, w₃)` are `w : Fin 3 → ℝ`; spaces live in `Type` (as in `Hyp/PartI.lean`).
-/

@[expose] public section

namespace CapsetPaper.PartI

open Set Filter Topology CapsetPaper.Geom

universe u

variable {k : Type u} [Field k]

/-- **The region `ℰ`** (§1.2): the set of `(a, b) ∈ [0, 1]²` such that `R̃(T) = D` for every
three-tensor `T` over `k` with `r₁(T) = D ≥ 2`, `r₂(T) ≤ D^a`, `r₃(T) ≤ D^b`.  (Local ranks
`r₁, r₂, r₃` are `localRank 0, 1, 2`.) -/
def ExactRegion (k : Type u) [Field k] : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
    ∀ T : Tensor k (Fin 3), 2 ≤ T.localRank 0 →
      (T.localRank 1 : ℝ) ≤ (T.localRank 0 : ℝ) ^ p.1 →
      (T.localRank 2 : ℝ) ≤ (T.localRank 0 : ℝ) ^ p.2 →
        T.asymptoticRank = (T.localRank 0 : ℝ)}

/-- `δ(x₁, x₂, x₃)`: the price of the binary label shared by the three sites `x` (the unit tensor
`⟨2⟩` on three legs, placed at `x 0, x 1, x 2`). -/
noncomputable def δ3 {Y : Type} [MetricSpace Y] (P : SpectralSpace k Y) (x : Fin 3 → Y) : ℝ :=
  P.price (Tensor.unit 2 : Tensor k (Fin 3)) x

/-- The prices `P_L` on the tangent space `(L, cls)` of `Y` at `y` (Lemma 2.2: "with distances
and prices multiplied by `n`"): for every nonzero tensor and every placement by admissible
sequences, `P_L`'s price is the `ω`-limit of the rescaled prices in `Y` ((H2), "the price of a
configuration in the limit is the ultralimit of the prices of representing configurations"). -/
def IsTangentPrices {Y : Type} [MetricSpace Y] (P : SpectralSpace k Y) (ω : Ultrafilter ℕ)
    (y : Y) {L : Type} [MetricSpace L] (cls : (ℕ → Y) → L) (PL : SpectralSpace k L) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Tensor k ι), T.Nonzero → ∀ x : ι → ℕ → Y,
    (∀ i, IsScaledBounded (Y := fun _ => Y) (fun _ => y) tangentScale (x i)) →
      Tendsto (fun n => tangentScale n * P.price T (fun i => x i n)) (ω : Filter ℕ)
        (𝓝 (PL.price T (fun i => cls (x i))))

/-- The points `pᵢ = rᵢuᵢ` of a cone configuration (images under the cone embedding `ι`). -/
def conePt {T Sig : Type} (ι : ℝ → Sig → T) (u : Fin 3 → Sig) (r : Fin 3 → ℝ) (i : Fin 3) : T :=
  ι (r i) (u i)

/-- **Cone configuration data** (Definition 4.4 without the weight condition): a Hadamard
spectral space `T` (prices `P`), a complete CAT(1) space `Sig` of diameter at most `π` with
`C(Sig)` embedded isometrically as a convex subset of `T` (polar coordinates `ι`), points
`u₁, u₂, u₃ ∈ Sig` and radii `r₁, r₂, r₃ > 0`.  (§5 works with such data: "First variation (8)
is used only in Proposition 5.5".)  `P` is the spectral structure of `T`; it is part of the data
but is not otherwise constrained. -/
def IsConeConfigData {T : Type} [MetricSpace T] (_P : SpectralSpace k T) {Sig : Type}
    [MetricSpace Sig] (ι : ℝ → Sig → T) (_u : Fin 3 → Sig) (r : Fin 3 → ℝ) : Prop :=
  IsHadamard T ∧ CompleteSpace Sig ∧ IsCAT1 Sig ∧ DiamLePi Sig ∧ IsConvexConeEmbedding ι ∧
    ∀ i, 0 < r i

/-- **Definition 4.4.**  "Let `w ∈ ℝ³_{≥0}`.  A *`w`-admissible cone configuration* consists of a
Hadamard spectral space `T`, a complete CAT(1) space `Σ` of diameter at most `π` with `C(Σ)`
embedded isometrically as a convex subset of `T`, points `u₁, u₂, u₃ ∈ Σ` and radii
`r₁, r₂, r₃ > 0`, such that `∑ᵢ wᵢ cos d(v, uᵢ) ≤ 0` for all `v ∈ Σ` (8).  Its points are
`pᵢ = rᵢuᵢ ∈ C(Σ)`, and we write `θᵢⱼ = d(uᵢ, uⱼ) ∈ [0, π]`."

Lean: the data `(T, P, Sig, ι, u, r)` with `IsConeConfigData`, `w ≥ 0` and (8); the points
are `conePt ι u r i = ι (r i) (u i)` and `θᵢⱼ = dist (u i) (u j)`. -/
def IsConeConfig (w : Fin 3 → ℝ) {T : Type} [MetricSpace T] (P : SpectralSpace k T) {Sig : Type}
    [MetricSpace Sig] (ι : ℝ → Sig → T) (u : Fin 3 → Sig) (r : Fin 3 → ℝ) : Prop :=
  IsConeConfigData P ι u r ∧ (∀ i, 0 ≤ w i) ∧
    ∀ v : Sig, ∑ i, w i * Real.cos (dist v (u i)) ≤ 0

/-- **The cone inequality holds for `w`** (§4.3, (9)): `δ(p₁, p₂, p₃) ≥ w₁r₁ + w₂r₂ + w₃r₃` for
every `w`-admissible cone configuration over `k`. -/
def ConeInequality (k : Type u) [Field k] (w : Fin 3 → ℝ) : Prop :=
  ∀ (T : Type) [MetricSpace T] (P : SpectralSpace k T) (Sig : Type) [MetricSpace Sig]
    (ι : ℝ → Sig → T) (u : Fin 3 → Sig) (r : Fin 3 → ℝ), IsConeConfig w P ι u r →
      ∑ i, w i * r i ≤ δ3 P (conePt ι u r)

end CapsetPaper.PartI

end
