module

public import CapsetPaper.Tensor.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.NNReal.Basic

/-!
# Spectral points, prices, and the statement of Strassen's duality theorem

The paper's §2.1–2.2, following [E, §2.1–2.2].

"A *spectral point* is a map `F` from tensors on `J` to `ℝ_{≥0}` with `F(⟨r⟩) = r` that is
monotone under restriction, additive under `⊕` and multiplicative under `⊗`." (§2.1)

"For a spectral point `F` on `J`, the *price* of a nonzero tensor is `H(T) = log F(T)`.  For
`S ⊆ J` let `Δ_S(q)` be the tensor sharing one `q`-valued label among the parties in `S`, with
one-dimensional spaces elsewhere, and put `δ(S) = H(Δ_S(2))`, `d(a,b) = H(Δ_{{a,b}}(2))`."
(§2.2; logarithms are to base 2.)

* `SpectralPoint K J` — spectral points on the party set `J` over `K`.
* `F.price T = log₂ F(T)`; `F.priceAt T x` — the price `H(T;x)` of a tensor with legs `ι`
  placed at the parties `x i` ([E, §2.2]: "We group the indices at each party and write
  `H(T;x)` for the resulting price").
* `F.δ S`, `F.d a b`, `F.dSym e` (`d` on unordered pairs), `F.diam S`.
* `StrassenDuality K` — the statement of Strassen's duality theorem (2):
  `R̃(T) = max_F F(T)`; it is classical and will be proved, not assumed.

Form notes.  Prices are real numbers; the paper's `H(0) = -∞` is not used (all price
statements are about nonzero tensors; Mathlib's `logb 2 0 = 0` is a junk value).  Spectral
points exist only when `|J| ≥ 2` (for `|J| ≤ 1` the unit tensors `⟨r⟩` are restriction-equivalent
to `⟨1⟩`); [E, §2.1] fixes "a finite set `J` of at least two parties".
-/

@[expose] public section

namespace CapsetPaper

open Tensor NNReal

universe u

/-- A **spectral point** on the party set `J` over the field `K` (the paper's §2.1, [E, §2.1]):
a map `F` from tensors on `J` to `ℝ_{≥0}` with `F(⟨r⟩) = r` for every `r ∈ ℕ`, monotone under
restriction, additive under `⊕` and multiplicative under `⊗`.  ([E] lists "preserves 0 and 1";
`F(⟨0⟩) = 0`, `F(⟨1⟩) = 1` are the cases `r = 0, 1`.) -/
structure SpectralPoint (K : Type u) [Field K] (J : Type) [Fintype J] [DecidableEq J] where
  /-- the map `F` -/
  toFun : Tensor K J → ℝ≥0
  /-- `F(⟨r⟩) = r` -/
  map_unit' : ∀ r : ℕ, toFun (Tensor.unit r) = r
  /-- monotone under restriction -/
  mono' : ∀ X Y : Tensor K J, X ≤ Y → toFun X ≤ toFun Y
  /-- additive under `⊕` -/
  map_dsum' : ∀ X Y : Tensor K J, toFun (X.dsum Y) = toFun X + toFun Y
  /-- multiplicative under `⊗` -/
  map_tmul' : ∀ X Y : Tensor K J, toFun (X.tmul Y) = toFun X * toFun Y

namespace SpectralPoint

variable {K : Type u} [Field K] {J : Type} [Fintype J] [DecidableEq J]

instance : CoeFun (SpectralPoint K J) (fun _ => Tensor K J → ℝ≥0) := ⟨SpectralPoint.toFun⟩

variable (F : SpectralPoint K J)

/-- The **price** `H(T) = log₂ F(T)` of a (nonzero) tensor. -/
noncomputable def price (T : Tensor K J) : ℝ := Real.logb 2 (F T : ℝ)

/-- The price `H(T;x)` of a tensor `T` with legs `ι` placed at the parties `x i` (indices
grouped at each party, [E, §2.2]). -/
noncomputable def priceAt {ι : Type} [Fintype ι] [DecidableEq ι] (T : Tensor K ι) (x : ι → J) :
    ℝ :=
  F.price (T.group x)

/-- **Shared-label price** `δ(S) = H(Δ_S(2))`. -/
noncomputable def δ (S : Finset J) : ℝ := F.price (Tensor.diag (· ∈ S) 2)

/-- **Wire price** `d(a,b) = H(Δ_{{a,b}}(2)) = H(E_{ab}(2))`. -/
noncomputable def d (a b : J) : ℝ := F.price (Tensor.wire s(a, b) 2)

/-- The wire price as a function of the unordered pair `e = s(a, b)`: `dSym s(a,b) = d a b`
(definitionally). -/
noncomputable def dSym (e : Sym2 J) : ℝ := F.price (Tensor.wire e 2)

/-- The diameter `diam(S) = max_{a,b∈S} d(a,b)` of `S` for the wire prices (`0` for `S = ∅`). -/
noncomputable def diam (S : Finset J) : ℝ :=
  sSup ((fun p : J × J => F.d p.1 p.2) '' ((S ×ˢ S : Finset (J × J)) : Set (J × J)))

end SpectralPoint

/-- **Strassen's duality theorem** (the paper's (2), [Strassen88]), as a statement over the field
`K`: for every finite party set `J` with at least two parties and every tensor `T` on `J`,
`R̃(T) = max_F F(T)`, the maximum over all spectral points on `J` (attained, and an upper bound
for every spectral point).  Classical; to be proved (by the rules of the development).  (Form note: the
hypothesis `2 ≤ |J|` is implicit in the paper; for `|J| ≤ 1` there are no spectral points.) -/
def StrassenDuality (K : Type u) [Field K] : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J], 2 ≤ Fintype.card J →
    ∀ T : Tensor K J,
      IsGreatest (Set.range fun F : SpectralPoint K J => ((F T : ℝ≥0) : ℝ)) T.asymptoticRank

end CapsetPaper

end
