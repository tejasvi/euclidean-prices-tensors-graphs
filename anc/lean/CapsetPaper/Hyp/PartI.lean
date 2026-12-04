module

public import CapsetPaper.Spectral.Space
public import CapsetPaper.Spectral.MeanWidth
public import CapsetPaper.Metric.CAT0
public import CapsetPaper.Metric.Flat
public import CapsetPaper.Metric.Ultralimit
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# The external results (H1)–(H12) of the paper's §2.3

"The results of the three preprints that we use are the following.  Each is stated once here and
cited by its label." (§2.3)  Each `H_…` below is a `Prop`; theorems take the hypotheses named in
their "Assume …" as explicit premises.  Every hypothesis is parametrized by the field `K` over
which tensors are taken (the paper fixes a field `𝕜`; each (Hn) is a theorem of the cited source
over that field), and (H3) by a pair of fields.

Docstrings quote the paper's (Hn) verbatim, cite the source, and record every difference of
form.  Where (Hn) has several assertions, it is the conjunction of named parts.

Conventions (see `Spectral/Point.lean`, `Spectral/Space.lean`):
* tensors with legs `ι` placed at parties `x : ι → J` of a spectral point have the price
  `F.priceAt T x`; in a spectral space `P` on `Y`, at `x : ι → Y`, the price `P.price T x`;
* metric spaces, party sets and leg sets live in `Type`; `K` is arbitrary.
-/

@[expose] public section

namespace CapsetPaper

open Tensor NNReal Filter Topology

universe u v

variable (K : Type u) [Field K]

/-! ### (H1) Price calculus -/

/-- **(H1), first assertion** (tree bound (4)) [E, §2.2, (2.1)].  Paper: "If a tree, possibly with
auxiliary vertices, connects the parties of `S`, then `diam(S) ≤ δ(S) ≤ ∑_{ab in the tree} d(a,b)`."

Lean: for a spectral point `F` on `J`, a nonempty `S ⊆ J`, and a tree `T` on a vertex set
`W ⊇ S` of parties (the auxiliary vertices are `W ∖ S`). -/
def H_calc_tree : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (F : SpectralPoint K J) (S : Finset J), S.Nonempty →
    ∀ (W : Finset J), S ⊆ W → ∀ (T : SimpleGraph W) [DecidableRel T.Adj], T.IsTree →
      F.diam S ≤ F.δ S ∧ F.δ S ≤ ∑ e ∈ T.edgeFinset, F.dSym (e.map Subtype.val)

/-- **(H1), second assertion** (moving indices) [E, (2.2)].  Paper: "Moving the indices of a tensor
from sites `x_i` to sites `y_i` changes its price by at most `∑_i d(x_i,y_i) log q_i`, where `q_i`
are the index dimensions [E, (2.2)]."

Lean: a nonzero tensor with legs `ι` placed at parties `x`, resp. `y`, of a spectral point;
`q_i = |T.idx i|`.  (Sites of a spectral space are covered through the local form; [E] proves
(2.2) for spectral points.) -/
def H_calc_move : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (F : SpectralPoint K J) (ι : Type) [Fintype ι]
    [DecidableEq ι] (T : Tensor K ι), T.Nonzero → ∀ x y : ι → J,
      |F.priceAt T x - F.priceAt T y| ≤
        ∑ i, F.d (x i) (y i) * Real.logb 2 (Fintype.card (T.idx i) : ℝ)

/-- **(H1), third assertion** [E, §2.2].  Paper: "A nonzero tensor whose indices all sit at one site
has price zero." (Stated for placements at the parties of a spectral point, where it also follows
from the definitions: the grouped tensor is restriction-equivalent to `⟨1⟩`.  In a spectral
space the clause is the structure field `SpectralSpace.price_site`, [E, §2.2].) -/
def H_calc_site : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (F : SpectralPoint K J) (ι : Type) [Fintype ι]
    [DecidableEq ι] (T : Tensor K ι), T.Nonzero → ∀ j : J, F.priceAt T (fun _ => j) = 0

/-- **(H1), fourth assertion** [E, §2.2, "Normalization on subsets"].  Paper: "A spectral point `F`
on `J` is the same thing as a spectral space on the metric quotient of `(J, d_F)` with
`δ(J) = 1`, by the normalization on subsets of [E, Section 2.2]; its diameter is positive by
(4)."

Lean (the direction used, from `F` to the space): there are a metric space `Q`, a surjection
`π : J → Q` with `dist (π a) (π b) = d_F(a,b)` (so `Q` is the metric quotient of `(J, d_F)`),
and spectral-space prices on `Q` with `H_Q(T; π ∘ x) = H_F(T; x)` for every nonzero tensor and
placement at the parties.  `δ(J) = 1` follows (`Δ_J(2) = ⟨2⟩`), as does positivity of the
diameter (from `H_calc_tree`); the converse direction (a spectral space on a finite metric
space with `δ = 1` gives a spectral point) is the definition of a spectral space.  Not stronger
than the source: the space [E] builds on the quotient is a spectral space in [E]'s sense, which
includes `price_site` (all legs at one point of `Q` means all legs at parties at `d_F`-distance
zero, whose price is `0` by (2.2) and single-site zero for `F`). -/
def H_calc_quotient : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (F : SpectralPoint K J),
    ∃ (Q : Type) (_ : MetricSpace Q) (P : SpectralSpace K Q) (π : J → Q),
      Function.Surjective π ∧ (∀ a b, dist (π a) (π b) = F.d a b) ∧
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Tensor K ι), T.Nonzero →
          ∀ x : ι → J, P.price T (π ∘ x) = F.priceAt T x

/-- **(H1) Price calculus** [E, Section 2.2]: the conjunction of its four assertions.

Paper (verbatim): "*Price calculus* [E, Section 2.2].  If a tree, possibly with auxiliary
vertices, connects the parties of `S`, then `diam(S) ≤ δ(S) ≤ ∑_{ab in the tree} d(a,b)` (4).
Moving the indices of a tensor from sites `x_i` to sites `y_i` changes its price by at most
`∑_i d(x_i,y_i) log q_i`, where `q_i` are the index dimensions [E, (2.2)].  A nonzero tensor
whose indices all sit at one site has price zero.  A spectral point `F` on `J` is the same
thing as a spectral space on the metric quotient of `(J,d_F)` with `δ(J)=1`, by the
normalization on subsets of [E, Section 2.2]; its diameter is positive by (4)." -/
def H_calc : Prop :=
  H_calc_tree K ∧ H_calc_move K ∧ H_calc_site K ∧ H_calc_quotient K

/-! ### (H2) Limits -/

/-- **(H2), completions** [E, §2.3].  Lean: for every completion `Z` of a spectral space `Y`
(`Z` complete, `e : Y → Z` an isometry with dense range) there are spectral-space prices on `Z`
such that the price of every nonzero tensor at a placement `z` in `Z` is the limit of its
prices at placements `x_n` in `Y` with `e ∘ x_n → z`.  Not stronger than [E, §2.3]: the limit
prices satisfy `price_site`, since by (2.2) a placement whose legs converge to one point has
prices tending to the single-site price `0`. -/
def H_limits_completion : Prop :=
  ∀ (Y Z : Type) [MetricSpace Y] [MetricSpace Z] [CompleteSpace Z] (P : SpectralSpace K Y)
    (e : Y → Z), Isometry e → DenseRange e →
      ∃ P' : SpectralSpace K Z, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Tensor K ι),
        T.Nonzero → ∀ (z : ι → Z) (x : ℕ → ι → Y),
          (∀ i, Tendsto (fun n => e (x n i)) atTop (𝓝 (z i))) →
            Tendsto (fun n => P.price T (x n)) atTop (𝓝 (P'.price T z))

/-- **(H2), pointed ultralimits, possibly after rescaling** [E, §2.3].  Lean: spectral spaces
`(Y_n, P_n)` (`n ∈ ℕ`), basepoints `o_n`, scale factors `s_n > 0` (distances and prices of
`Y_n` multiplied by `s_n`), an ultrafilter `ω` on `ℕ`, and any model `(L, cls)` of the pointed
ultralimit (`Geom.IsPointedUltralimit ω o s cls`: for admissible sequences,
`d(cls x, cls x') = lim_ω s_n d(x_n, x'_n)`, and every point of `L` is `cls x` for an admissible
`x`).  Then `L` carries spectral-space prices with `H(T; cls ∘ x) = lim_ω s_n H_n(T; x_n)` for
admissible representing sequences ("the price of a configuration in the limit is the ultralimit
of the prices of representing configurations").  (Form notes: stated for every model of the
ultralimit rather than for one construction; ultrafilters on `ℕ` only, which is weaker than
[E]'s unrestricted statement and covers the paper's uses.  The limit prices satisfy
`price_site`: for legs at one point of `L`, `|s_n H_n(T;x_n)| ≤ ∑_i s_n d(x_i n, x_0 n) log q_i`
by (2.2), and the right side tends to `0` along `ω`; so the statement is not stronger than [E].) -/
def H_limits_ultralimit : Prop :=
  ∀ (ω : Ultrafilter ℕ) (Y : ℕ → Type) [∀ n, MetricSpace (Y n)]
    (P : ∀ n, SpectralSpace K (Y n)) (o : ∀ n, Y n) (s : ℕ → ℝ), (∀ n, 0 < s n) →
      ∀ (L : Type) [MetricSpace L] (cls : (∀ n, Y n) → L), Geom.IsPointedUltralimit ω o s cls →
        ∃ P' : SpectralSpace K L, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Tensor K ι),
          T.Nonzero → ∀ x : ι → ∀ n, Y n, (∀ i, Geom.IsScaledBounded o s (x i)) →
            Tendsto (fun n => s n * (P n).price T (fun i => x i n)) (ω : Filter ℕ)
              (𝓝 (P'.price T (fun i => cls (x i))))

/-- **(H2) Limits** [E, Section 2.3].

Paper (verbatim): "*Limits* [E, Section 2.3].  Metric completions and pointed ultralimits,
possibly after rescaling, of spectral spaces are spectral spaces.  The price of a configuration in
the limit is the (ultra)limit of the prices of representing configurations." -/
def H_limits : Prop :=
  H_limits_completion K ∧ H_limits_ultralimit K

/-! ### (H3) Scalar extension -/

/-- **(H3) Scalar extension** [E, Lemma 2.3], for the field extension `k ⊆ K` (`[Algebra k K]`).

Paper (verbatim): "*Scalar extension* [E, Lemma 2.3].  For a field extension `𝕜 ⊆ K`, the possible
joint values of spectral points on any family of tensors defined over `𝕜` are the same over `𝕜`
and over `K`."

Lean: for every finite party set `J` and every family `(T_a)_{a∈A}` of tensors over `k`, the set
of value vectors `(F(T_a))_a` of spectral points `F` over `k` equals the set of value vectors
`(F'(T_a))_a` of spectral points `F'` over `K`, the `T_a` regarded over `K`. -/
def H_field (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K] : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (A : Type) (T : A → Tensor k J),
    {w : A → ℝ≥0 | ∃ F : SpectralPoint k J, ∀ a, F (T a) = w a} =
      {w : A → ℝ≥0 | ∃ F' : SpectralPoint K J, ∀ a, F' ((T a).map (algebraMap k K)) = w a}

/-! ### (H4) Exact extension -/

/-- The function `g_F(w) = sup {(1/h) log F(T) : h ≥ 1, 0 ≠ T ∈ ⊗_{j∈J} 𝕜^{2^{h w_j}}}` of (H4). -/
noncomputable def gF {J : Type} [Fintype J] [DecidableEq J] (F : SpectralPoint K J)
    (w : J → ℕ) : ℝ :=
  sSup {r : ℝ | ∃ h : ℕ, 1 ≤ h ∧ ∃ c : ((j : J) → Fin (2 ^ (h * w j))) → K, c ≠ 0 ∧
    r = (1 / (h : ℝ)) * F.price (Tensor.ofArray (fun j => 2 ^ (h * w j)) c)}

/-- **(H4) Exact extension** [E, Theorem 3.1, part 2, and its proof].

Paper (verbatim): "*Exact extension* [E, Theorem 3.1, part 2, and its proof].  Let `F` be a
spectral point on `J` and `w ∈ ℤ_{≥0}^J`.  Put
`g_F(w) = sup {(1/h) log F(T) : h ≥ 1, 0 ≠ T ∈ ⊗_{j∈J} 𝕜^{2^{h w_j}}}`.
Then `g_F(w) = min_{F'} ∑_j w_j d_{F'}(p,j)`, the minimum over the spectral points `F'` on
`J ∪ {p}` that extend `F`, that is, `F'(T) = F(T)` for every tensor on `J` (with a trivial leg at
`p`).  In particular `g_F(w) ≤ ∑_j w_j d_{F'}(p,j)` for every such extension."

Lean: `J ∪ {p}` is `Option J` with `p = none`; "with a trivial leg at `p`" is
`Tensor.extendTrivial`; "minimum" is `IsLeast` (attained, and a lower bound). -/
def H_star : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (F : SpectralPoint K J) (w : J → ℕ),
    IsLeast {s : ℝ | ∃ F' : SpectralPoint K (Option J),
        (∀ T : Tensor K J, F' T.extendTrivial = F T) ∧
          s = ∑ j, (w j : ℝ) * F'.d none (some j)}
      (gF K F w)

/-! ### (H5) Geodesic extension, (H6) Curvature -/

/-- **(H5), first assertion** [E, Corollary 3.4]: every spectral space embeds isometrically, with
prices unchanged, into a complete uniquely geodesic spectral space.  (The target is taken in
`Type`, like all spaces here.  The target [E] constructs is a spectral space in [E]'s sense, so
it satisfies `price_site`; the statement is not stronger than the source.) -/
def H_geod_embed : Prop :=
  ∀ (Y : Type) [MetricSpace Y] (P : SpectralSpace K Y),
    ∃ (Z : Type) (_ : MetricSpace Z) (P' : SpectralSpace K Z) (e : Y → Z),
      CompleteSpace Z ∧ Geom.IsUniquelyGeodesic Z ∧ Isometry e ∧
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Tensor K ι), T.Nonzero →
          ∀ x : ι → Y, P'.price T (e ∘ x) = P.price T x

/-- **(H5), second assertion** [E, Corollary 3.4]: prices are convex along simultaneous
constant-speed geodesics.  Lean: in every spectral space, for a nonzero tensor with legs `ι`
and constant-speed geodesics `γ_i : [0,1] → Y` (`Geom.IsConstSpeedGeodesic`), the price
`t ↦ H(T; (γ_i(t))_i)` is convex on `[0,1]`.  (Form note: [E] states it in this generality
("In particular in any spectral space …"); it is equivalent, given the first assertion, to the
same statement in complete uniquely geodesic spectral spaces.) -/
def H_geod_convex : Prop :=
  ∀ (Y : Type) [MetricSpace Y] (P : SpectralSpace K Y) (ι : Type) [Fintype ι] [DecidableEq ι]
    (T : Tensor K ι), T.Nonzero → ∀ (γ : ι → ℝ → Y) (x y : ι → Y),
      (∀ i, Geom.IsConstSpeedGeodesic (γ i) (x i) (y i)) →
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t => P.price T (fun i => γ i t))

/-- **(H5) Geodesic extension** [E, Corollary 3.4].

Paper (verbatim): "*Geodesic extension* [E, Corollary 3.4].  Every spectral space embeds, with
prices unchanged, into a complete uniquely geodesic spectral space.  Prices are convex along
simultaneous constant-speed geodesics." -/
def H_geod : Prop :=
  H_geod_embed K ∧ H_geod_convex K

/-- **(H6) Curvature** [E, Theorem 4.3].

Paper (verbatim): "*Curvature* [E, Theorem 4.3].  Every complete geodesic spectral space is
CAT(0)."

Lean: a complete geodesic metric space carrying spectral-space prices is CAT(0)
(`Geom.IsCAT0`). -/
def H_cat : Prop :=
  ∀ (Y : Type) [MetricSpace Y], Nonempty (SpectralSpace K Y) → CompleteSpace Y →
    Geom.IsGeodesicSpace Y → Geom.IsCAT0 Y

/-! ### (H7) Euclidean prices, (H8) Closure, (H9) Patch law -/

/-- **(H7) Euclidean prices** [E, Theorem 1.1] (the case of the Hilbert space `ℝ²`).

Paper (verbatim): "*Euclidean prices* [E, Theorem 1.1].  For every finite set `S ⊂ ℝ²` of
positive diameter there is a spectral point `F_S` on `S` such that the plane, with the prices
`W(S) log F_S(T)` on each such `S`, is a spectral space; there `δ(S) = W(S)` is the mean width
of `S`, which for three points is `W`."

Lean: the Euclidean plane carries spectral-space prices with `δ(S) = W(S)` (
`Geom.meanWidth`, [E, §5.2]) for every finite `S` of positive diameter.  This is equivalent to
the paper's formulation: by the local form, prices on `S` are then `W(S) log F_S(T)`, and
conversely such prices give `δ(S) = W(S) log F_S(Δ_S(2)) = W(S)`.  "Which for three points is
`W`" is the classical fact `MeanWidthThreePoints`, not part of the hypothesis.  [E, Theorem 1.1]'s
assignment is a spectral space in [E]'s sense, so it satisfies `price_site` (here also implied by
`local_form`, the plane having two points); not stronger than the source. -/
def H_euclid : Prop :=
  ∃ P : SpectralSpace K (EuclideanSpace ℝ (Fin 2)),
    ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
      0 < Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) →
        P.δ S = Geom.meanWidth (S : Set (EuclideanSpace ℝ (Fin 2)))

/-- **(H8) Closure** [E, Lemma 2.1].

Paper (verbatim): "*Closure* [E, Lemma 2.1].  In a fixed tensor format and at a fixed placement, a
price bound that holds on a set of tensors holds on its Zariski closure."

Lean: format = legs `ι` with dimensions `q i` (coefficient arrays on `∏_i Fin (q i)`), placement
`x : ι → Y` in a spectral space; as in [E, Lemma 2.1], the bound concerns nonzero tensors. -/
def H_zariski : Prop :=
  ∀ (Y : Type) [MetricSpace Y] (P : SpectralSpace K Y) (ι : Type) [Fintype ι] [DecidableEq ι]
    (q : ι → ℕ) (x : ι → Y) (A : Set (((i : ι) → Fin (q i)) → K)) (B : ℝ),
      (∀ c ∈ A, c ≠ 0 → P.price (Tensor.ofArray q c) x ≤ B) →
        ∀ c ∈ zariskiClosure A, c ≠ 0 → P.price (Tensor.ofArray q c) x ≤ B

/-- **(H9) Patch law** [C, proof of Lemma 2.2], derived there from [E, Proposition 5.2 and
Theorem 5.3].

Paper (verbatim): "*Patch law* [C, proof of Lemma 2.2], derived there from [E, Proposition 5.2
and Theorem 5.3].  Let `Q` be a convex subset of a spectral space that is isometric to a convex
subset of some `ℝ^m` with nonempty interior.  For every finite nonempty `V ⊆ Q`, `δ(V)` is the
mean width of `V`, normalized as in [E, Section 5.2] so that a segment has mean width equal to
its length.  For three points of a plane this is `W(V)`."

Lean: `e : Q → ℝ^m` is a flat chart of `Q` ( `Geom.IsFlatChart`: `Q` is convex in the
spectral space — any two points are joined by a geodesic and every geodesic between points of
`Q` stays in `Q` — and `e` is an isometry of `Q` onto a convex subset of `ℝ^m` with nonempty
interior); then for every finite nonempty `V ⊆ Q`, `δ(V) = W(e(V))` ( `Geom.meanWidth`).
The last sentence is the classical fact `MeanWidthThreePoints`, not part of the hypothesis. -/
def H_patch : Prop :=
  ∀ (Y : Type) [MetricSpace Y] (P : SpectralSpace K Y) (Q : Set Y) (m : ℕ)
    (e : Q → EuclideanSpace ℝ (Fin m)), Geom.IsFlatChart Q m e →
      ∀ V : Finset Y, V.Nonempty → (V : Set Y) ⊆ Q →
        P.δ V = Geom.meanWidth (e '' {q : Q | (q : Y) ∈ V})

/-! ### (H10) Tripod principle, (H11) Hull determination, (H12) Square matrix multiplication -/

/-- **(H10) Tripod principle** [N, Proposition 8.1, first assertion], over an algebraically closed
field `K`.

Paper (verbatim): "*Tripod principle* [N, Proposition 8.1, first assertion].  Over an
algebraically closed field, let three sites have pairwise distances `d_ij = α_i + α_j` with
`α_i ≥ 0`.  Then `δ ≥ D*(α)`."

Lean: three sites `x 0, x 1, x 2` of a spectral space over `K` (not necessarily distinct) with
`dist (x i) (x j) = α i + α j` for `i ≠ j`; `δ` is the price of the binary label shared by the
three sites (legs `0, 1, 2` of `⟨2⟩` placed at `x`), [N]'s "common-label rate `D(a)`" ("The first
assertion applies to any placement with the specified distances").  The paper's remark that
(H10) holds over every field is derived from (H3), not assumed. -/
def H_tripod (K : Type u) [Field K] [IsAlgClosed K] : Prop :=
  ∀ (Y : Type) [MetricSpace Y] (P : SpectralSpace K Y) (x : Fin 3 → Y) (α : Fin 3 → ℝ),
    (∀ i, 0 ≤ α i) → (∀ i j, i ≠ j → dist (x i) (x j) = α i + α j) →
      Dstar α ≤ P.price (Tensor.unit 2 : Tensor K (Fin 3)) x

/-- **(H11) Hull determination** [N, Lemma 5.2] (its first assertion).

Paper (verbatim): "*Hull determination* [N, Lemma 5.2].  Price data on a subset of a complete
CAT(0) spectral space determine all prices on its closed geodesic convex hull, up to a
price-preserving isometry fixing the data."

Lean: two complete CAT(0) spectral spaces `Y, Y'` (`Geom.IsHadamard`), `A ⊆ Y` and `f : Y → Y'`
preserving the prices of all nonzero tensors placed in `A` ("the same price data").  Then some
`g : Y → Y'` agrees with `f` on `A` and is isometric and price-preserving on the closed geodesic
convex hull `Geom.geodClosedConvexHull A`.  (Form note: stated as a price-preserving isometric
embedding of the hull fixing the data, which is implied by [N, Lemma 5.2].  That its image is the
hull of `f(A)` — the image is complete, hence closed, and geodesically convex in the uniquely
geodesic `Y'`, so it contains the hull of `f(A)`; conversely the preimage of that hull is closed
and convex and contains `A` — is a separate lemma to be proved (noted during the statement audit), not
assumed.) -/
def H_hull : Prop :=
  ∀ (Y Y' : Type) [MetricSpace Y] [MetricSpace Y'] (P : SpectralSpace K Y)
    (P' : SpectralSpace K Y'), Geom.IsHadamard Y → Geom.IsHadamard Y' →
      ∀ (A : Set Y) (f : Y → Y'),
        (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Tensor K ι), T.Nonzero →
          ∀ x : ι → Y, (∀ i, x i ∈ A) → P'.price T (f ∘ x) = P.price T x) →
        ∃ g : Y → Y', (∀ a ∈ A, g a = f a) ∧
          (∀ y ∈ Geom.geodClosedConvexHull A, ∀ z ∈ Geom.geodClosedConvexHull A,
            dist (g y) (g z) = dist y z) ∧
          ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Tensor K ι), T.Nonzero →
            ∀ x : ι → Y, (∀ i, x i ∈ Geom.geodClosedConvexHull A) →
              P'.price T (g ∘ x) = P.price T x

/-- **(H12) Square matrix multiplication** [N, Corollary 1.2].

Paper (verbatim): "*Square matrix multiplication* [N, Corollary 1.2].  Over every field,
`R̃(T_n) = n^{9/4}`."

Lean: over the field `K`, for every `n ≥ 2` (the range of [N, Corollary 1.2]),
`R̃(T_n) = n^{9/4}` with `T_n = mmTensor n n n`. -/
def H_square : Prop :=
  ∀ n : ℕ, 2 ≤ n → (Tensor.mmTensor n n n : Tensor K (Fin 3)).asymptoticRank = (n : ℝ) ^ (9 / 4 : ℝ)

end CapsetPaper

end
