import CapsetPaper.Spectral.Point

/-!
# OpenAI's spectral points, restated on raw tensors (bridge B0)

OpenAI's spectral points on a finite nonempty party set `I` are the elements
`φ ∈ normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)` (`SpectralBooks/Spectrum.lean:21-23`):
maps on the quotient `TensorClass I K` of raw tensors by mutual restriction
(`SiteTensor/Quotient.lean`) with `f 0 = 0`, `f 1 = 1`, additive, multiplicative and monotone.  On
`TensorClass` (`TensorSemiring.lean`), `0 = ofRaw (Raw.zero I K)`, `1 = ofRaw (Raw.one I K)`, `+` and `*`
are induced by `Raw.add` and `Raw.mul` (`Quotient.map₂`), and `≤` by `Raw.Restricts`.  Hence `φ ↦ φ ∘ ofRaw`
is a bijection from these spectral points onto the maps `g` on raw tensors with `g Raw.zero = 0`,
`g Raw.one = 1`, `g (Raw.add X Y) = g X + g Y`, `g (Raw.mul X Y) = g X * g Y` and `g` monotone under
`Raw.Restricts` (such `g` are constant on mutual-restriction classes, so they descend).
`OAISpectralPoint K I` below is that presentation, with OpenAI's raw tensors read as Paper II's
`Tensor K I` (the same three fields) and with OpenAI's operations restated verbatim.  OpenAI files read
at `openai/math@92b516ef8e2abf66c3db7aa31438d3010bc7956f`; line numbers refer to that commit
(`TensorClass`, `ofRaw`, `≤`: `SiteTensor/Quotient.lean:18-19, 24-25, 30-36`; the operations on it:
`TensorSemiring.lean:27-36`, `[Nonempty I]` at `:62`, `CommSemiring` at `:74-89`).
* `rawZero` = `Raw.zero` (`SiteTensor/Raw.lean:57-58`), `rawOne` = `Raw.one` (`:61-62`);
* `rawAdd` = `Raw.add` (`SiteTensor/Ops.lean:18-19`), via `pushCoeff` and `sumCoeff`
  (`SiteTensor/SumDef.lean:22-23, 69-70`);
* `Raw.mul` (`SiteTensor/Raw.lean:65-67`) is Paper II's `Tensor.tmul` verbatim (same local bases
  `X.idx i × Y.idx i`, same coefficient formula), so `tmul` is used;
* `rawRestricts` = `Raw.Restricts` = `Crossing.IsRestriction X.coeff Y.coeff` (`Crossing.lean:119-122`).

OpenAI opens `Classical`; here the decidable equality on `I` (used for the finite type of index
functions) is a binder, which is equivalent since `DecidableEq` and `Fintype` are subsingletons.
OpenAI's spectral points need `[Nonempty I]`; `OAISpectralPoint K ∅` is empty (on `∅` tensors are
scalars, `rawRestricts` is equality and `rawAdd` adds, so `g 1 + g (-1) = g 0 = 0` contradicts
`g rawOne = 1`), and every use has a nonempty party set.
-/

namespace CapsetPaper.OAIBridge

open Tensor NNReal

universe u

section Ops

variable {I : Type} {K : Type u}

/-- OpenAI's `Raw.zero I K`: empty local bases, coefficient `0`. -/
def rawZero (I : Type) (K : Type u) [Zero K] : Tensor K I where
  idx _ := PEmpty
  coeff _ := 0

/-- OpenAI's `Raw.one I K`: one-element local bases, coefficient `1`. -/
def rawOne (I : Type) (K : Type u) [One K] : Tensor K I where
  idx _ := PUnit
  coeff _ := 1

open Classical in
/-- OpenAI's `pushCoeff f T y = ∑ x, if f x = y then T x else 0` (`SiteTensor/SumDef.lean:22-23`). -/
noncomputable def pushCoeff {X Y : Type*} [Fintype X] [AddCommMonoid K] (f : X → Y) (T : X → K)
    (y : Y) : K :=
  ∑ x, if f x = y then T x else 0

/-- OpenAI's `sumCoeff T U y = pushCoeff (inl ∘ ·) T y + pushCoeff (inr ∘ ·) U y`
(`SiteTensor/SumDef.lean:69-70`): the block direct sum of coefficient arrays. -/
noncomputable def sumCoeff [Fintype I] [DecidableEq I] [AddCommMonoid K] {A B : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (y : ∀ i, A i ⊕ B i) : K :=
  pushCoeff (fun x i => (Sum.inl (x i) : A i ⊕ B i)) T y +
    pushCoeff (fun x i => (Sum.inr (x i) : A i ⊕ B i)) U y

/-- OpenAI's `Raw.add X Y` (`SiteTensor/Ops.lean:18-19`): local bases `X.idx i ⊕ Y.idx i`,
coefficients `sumCoeff X.coeff Y.coeff`. -/
noncomputable def rawAdd [Fintype I] [DecidableEq I] [AddCommMonoid K] (X Y : Tensor K I) :
    Tensor K I where
  idx i := X.idx i ⊕ Y.idx i
  coeff := sumCoeff X.coeff Y.coeff

/-- OpenAI's restriction `Raw.Restricts X Y = Crossing.IsRestriction X.coeff Y.coeff`
(`Crossing.lean:119-122`): `∃ M, ∀ x, X x = ∑ a, Y a * ∏ i, M i (x i) (a i)`. -/
def rawRestricts [Fintype I] [DecidableEq I] [CommSemiring K] (X Y : Tensor K I) : Prop :=
  ∃ M : ∀ i, X.idx i → Y.idx i → K, ∀ x, X.coeff x = ∑ a, Y.coeff a * ∏ i, M i (x i) (a i)

end Ops

/-- OpenAI's spectral points on `I` (elements of `normalizedSpectrum` on `TensorClass.{0} I K`),
presented by their values `T ↦ φ (ofRaw T)` on raw tensors (see the module docstring). -/
structure OAISpectralPoint (K : Type u) [Field K] (I : Type) [Fintype I] [DecidableEq I] where
  /-- the values on raw tensors -/
  toFun : Tensor K I → ℝ≥0
  /-- `φ 0 = 0` -/
  map_zero : toFun (rawZero I K) = 0
  /-- `φ 1 = 1` -/
  map_one : toFun (rawOne I K) = 1
  /-- `φ (x + y) = φ x + φ y` -/
  map_add : ∀ X Y : Tensor K I, toFun (rawAdd X Y) = toFun X + toFun Y
  /-- `φ (x * y) = φ x * φ y` (`Raw.mul` is `Tensor.tmul`) -/
  map_mul : ∀ X Y : Tensor K I, toFun (X.tmul Y) = toFun X * toFun Y
  /-- `x ≤ y → φ x ≤ φ y` -/
  mono : ∀ X Y : Tensor K I, rawRestricts X Y → toFun X ≤ toFun Y

end CapsetPaper.OAIBridge
