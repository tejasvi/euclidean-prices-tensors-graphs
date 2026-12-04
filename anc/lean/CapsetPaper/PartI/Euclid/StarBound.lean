module

public import CapsetPaper.PartI.Euclid.ConciseRed
public import CapsetPaper.PartI.Euclid.Criterion
public import CapsetPaper.PartI.Euclid.TripodBound
public import CapsetPaper.PartII.Prop84

/-!
# The star bound at every point, by moving indices

Paper (Prop 3.2): "Let `x₁, x₂, x₃` realize the spectral point `F` in a Hadamard spectral space
`Y`, let `X` be their closed convex hull and `p ∈ X`.  Every three-tensor `T` with local ranks
`r₁, r₂, r₃` satisfies `log F(T) ≤ ∑ᵢ log(rᵢ) d(p, xᵢ)`."  The frozen statement `Prop3_2` is
proved by `CapsetPaper.PartI.prop3_2` (`PartI/Proof/Prop3_2.lean`).

This file keeps an alternative core lemma, valid at every point `p` of the spectral space (the
hull is not needed):
* `star_bound_dims` — for nonzero `T` with local bases of sizes `qᵢ`:
  `log F(T) ≤ ∑ᵢ log(qᵢ) d(p, xᵢ)`.  On `S = {x₁, x₂, x₃, p}` the local form gives
  `log F(T) = H(T; x) = δ_S log F_S(T at x)`; moving the legs of `T` to `p` changes
  `log F_S(T at ·)` by at most `∑ᵢ d_{F_S}(xᵢ, p) log qᵢ` ((H1), second assertion) and ends at the
  single-site price `0` ((H1), third assertion); `δ_S d_{F_S}(a, b) = d(a, b)` (the wire `E_ab(2)`
  and `⟨2⟩` placed at `a, b` agree, `spectralPoint_wire_eq`; `d_{F_S}(a, a) = 0`).
  With `exists_concise` (`ConciseRed.lean`) the `qᵢ` can be replaced by the local ranks.
-/

@[expose] public section

namespace CapsetPaper.PartI.Euclid

open CapsetPaper.Tensor CapsetPaper.Geom Set

universe u

variable {k : Type u} [Field k]

/-- **Star bound with local dimensions**, at every point `p` of the spectral space. -/
theorem star_bound_dims (hcalc : H_calc k) {Y : Type} [MetricSpace Y] (P : SpectralSpace k Y)
    (x : Fin 3 → Y) (F : SpectralPoint k (Fin 3)) (hx : P.Realizes x F) (p : Y)
    (T : Tensor k (Fin 3)) (hT : T.Nonzero) :
    Real.logb 2 (F T : ℝ) ≤ ∑ i, Real.logb 2 (Fintype.card (T.idx i) : ℝ) * dist p (x i) := by
  classical
  set S : Finset Y := insert p (Finset.univ.image x) with hS
  have hxS : ∀ i, x i ∈ S := fun i =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (Finset.mem_univ i))
  have hpS : p ∈ S := Finset.mem_insert_self p _
  set x' : Fin 3 → S := fun i => ⟨x i, hxS i⟩ with hx'def
  set p' : S := ⟨p, hpS⟩ with hp'def
  have hbdd : Bornology.IsBounded (S : Set Y) := S.finite_toSet.isBounded
  -- positive diameter (otherwise `δ(x) = 0`)
  have hpos : 0 < Metric.diam (S : Set Y) := by
    by_contra h0
    have h0' : Metric.diam (S : Set Y) = 0 := le_antisymm (not_lt.1 h0) Metric.diam_nonneg
    have heq : ∀ i j, x i = x j := fun i j => dist_le_zero.1 (by
      have := Metric.dist_le_diam_of_mem hbdd (hxS i) (hxS j); rwa [h0'] at this)
    have hδ0 : δ3 P x = 0 := P.price_site (Fin 3) (unit 2) x (unit_two_nonzero (Fin 3)) heq
    have hδ1 : δ3 P x = 1 := hx.1
    linarith
  obtain ⟨FS, hFS⟩ := P.local_form S hpos
  set δS := P.price (unit 2 : Tensor k S) (fun s => (s : Y)) with hδS
  have : Nonempty S := ⟨p'⟩
  -- `δS > 0`
  have h3 : δ3 P x = δS * Real.logb 2 (FS ((unit 2 : Tensor k (Fin 3)).group x') : ℝ) :=
    hFS (Fin 3) (unit 2) x' (unit_two_nonzero (Fin 3))
  have hL3 : 0 ≤ Real.logb 2 (FS ((unit 2 : Tensor k (Fin 3)).group x') : ℝ) :=
    Real.logb_nonneg (by norm_num) (one_le_spectralPoint FS (group_unit_two_nonzero _))
  have hδpos : 0 < δS := by
    have h1 : δ3 P x = 1 := hx.1
    rw [h3] at h1
    by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonpos_of_nonneg hneg hL3
    linarith
  -- wires: `δS · d_{F_S}(a, b) = d(a, b)`
  have hwire : ∀ a b : S, δS * FS.d a b = dist (a : Y) (b : Y) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rw [FS.d_self, mul_zero, dist_self]
    · have hw := hFS (Fin 2) (unit 2) ![a, b] (unit_two_nonzero (Fin 2))
      have e : (fun l => ((![a, b] l : S) : Y)) = ![(a : Y), (b : Y)] := by
        funext l; fin_cases l <;> rfl
      rw [e, P.price_wire] at hw
      rw [hw, SpectralPoint.d, SpectralPoint.price, spectralPoint_wire_eq FS hab]
  -- moving all legs to `p` ((H1), second and third assertions)
  have hmove := hcalc.2.1 S FS (Fin 3) T hT x' (fun _ => p')
  have hsite := hcalc.2.2.1 S FS (Fin 3) T hT p'
  have hle : FS.priceAt T x' ≤
      ∑ i, FS.d (x' i) p' * Real.logb 2 (Fintype.card (T.idx i) : ℝ) := by
    have := (abs_le.1 hmove).2
    rw [hsite, sub_zero] at this
    exact this
  -- `log F(T) = δS · log F_S(T at x)`
  have hT' : Real.logb 2 (F T : ℝ) = δS * FS.priceAt T x' := by
    rw [hx.2 T hT]
    exact hFS (Fin 3) T x' hT
  rw [hT']
  calc δS * FS.priceAt T x' ≤
        δS * ∑ i, FS.d (x' i) p' * Real.logb 2 (Fintype.card (T.idx i) : ℝ) :=
        mul_le_mul_of_nonneg_left hle hδpos.le
    _ = ∑ i, Real.logb 2 (Fintype.card (T.idx i) : ℝ) * dist p (x i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, hwire, dist_comm]
        ring

end CapsetPaper.PartI.Euclid

end
