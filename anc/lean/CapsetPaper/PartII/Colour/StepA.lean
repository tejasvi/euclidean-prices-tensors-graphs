module

public import CapsetPaper.PartII.Colour.Basic

/-!
# Theorem 8.23, step (a): sides

For three points `u, v, w` with sides `z = d(u,v)`, `y = d(u,w)`, `x = d(v,w)` and side sum
`s = x + y + z`, the vector `λ = (1/3)·1 + (1/6)(r − r̄)` (here `r_u − r̄ = s/3 − x`, …) gives
`2 λᵀ D λ = 4s/9 + R/9 + (nonnegative terms)` with `R = ∑ (s/3 − side)²`, so the mass row yields
`R ≤ 9 − 4s = 4δ` (`stepA`).  Hence every side is within `2h + h²/3` of `3/4` as soon as
`δ = 9/4 − s ≤ h²` (`side_bound`); the paper's `η_Q = 2√δ_Q + δ_Q/3`, with `√δ_Q ≤ h`.
-/

@[expose] public section

namespace CapsetPaper.PartII.Colour

open Finset CapsetPaper.PartII

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Step (a)**: `R ≤ 4δ`, i.e. `∑ (s/3 − side)² ≤ 9 − 4s`, for any three points (side sum
`s = d(u,v) + d(u,w) + d(v,w)`). -/
theorem stepA {d : V → V → ℝ} (hd : IsPseudometric d) (hM : MassBound d) (u v w : V) :
    ((d u v + d u w + d v w) / 3 - d v w) ^ 2 + ((d u v + d u w + d v w) / 3 - d u w) ^ 2 +
      ((d u v + d u w + d v w) / 3 - d u v) ^ 2 ≤ 9 - 4 * (d u v + d u w + d v w) := by
  have hx0 := hd.nonneg v w
  have hy0 := hd.nonneg u w
  have hz0 := hd.nonneg u v
  have hx1 := MassBound.le_one hd hM v w
  have hy1 := MassBound.le_one hd hM u w
  have hz1 := MassBound.le_one hd hM u v
  have h := massBound_pts hM ![u, v, w]
    ![1 / 3 + ((d u v + d u w + d v w) / 3 - d v w) / 6,
      1 / 3 + ((d u v + d u w + d v w) / 3 - d u w) / 6,
      1 / 3 + ((d u v + d u w + d v w) / 3 - d u v) / 6]
    (fun i => by
      fin_cases i <;> simp <;> linarith)
    (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h
  rw [hd.self_eq_zero u, hd.self_eq_zero v, hd.self_eq_zero w, hd.symm v u, hd.symm w u,
    hd.symm w v] at h
  nlinarith [mul_nonneg hz0 (sq_nonneg ((d u v + d u w + d v w) / 3 - d v w +
      ((d u v + d u w + d v w) / 3 - d u w))),
    mul_nonneg hy0 (sq_nonneg ((d u v + d u w + d v w) / 3 - d v w +
      ((d u v + d u w + d v w) / 3 - d u v))),
    mul_nonneg hx0 (sq_nonneg ((d u v + d u w + d v w) / 3 - d u w +
      ((d u v + d u w + d v w) / 3 - d u v))),
    mul_nonneg (sub_nonneg.2 hz1) (add_nonneg (sq_nonneg ((d u v + d u w + d v w) / 3 - d v w))
      (sq_nonneg ((d u v + d u w + d v w) / 3 - d u w))),
    mul_nonneg (sub_nonneg.2 hy1) (add_nonneg (sq_nonneg ((d u v + d u w + d v w) / 3 - d v w))
      (sq_nonneg ((d u v + d u w + d v w) / 3 - d u v))),
    mul_nonneg (sub_nonneg.2 hx1) (add_nonneg (sq_nonneg ((d u v + d u w + d v w) / 3 - d u w))
      (sq_nonneg ((d u v + d u w + d v w) / 3 - d u v)))]

/-- The side sum of three points is at most `9/4` (`δ ≥ 0`). -/
theorem sum_le_nine_fourths {d : V → V → ℝ} (hd : IsPseudometric d) (hM : MassBound d)
    (u v w : V) : d u v + d u w + d v w ≤ 9 / 4 := by
  have := stepA hd hM u v w
  nlinarith [sq_nonneg ((d u v + d u w + d v w) / 3 - d v w),
    sq_nonneg ((d u v + d u w + d v w) / 3 - d u w),
    sq_nonneg ((d u v + d u w + d v w) / 3 - d u v)]

/-- **Sides**: if `δ = 9/4 − s ≤ h²` (`h ≥ 0`), the side `d(u,v)` is within `2h + h²/3` of `3/4`. -/
theorem side_bound {d : V → V → ℝ} (hd : IsPseudometric d) (hM : MassBound d) (u v w : V)
    {h : ℝ} (hh : 0 ≤ h) (hδ : 9 / 4 - (d u v + d u w + d v w) ≤ h ^ 2) :
    |d u v - 3 / 4| ≤ 2 * h + h ^ 2 / 3 := by
  have hA := stepA hd hM u v w
  have hs := sum_le_nine_fourths hd hM u v w
  have hsq : ((d u v + d u w + d v w) / 3 - d u v) ^ 2 ≤ (2 * h) ^ 2 := by
    nlinarith [sq_nonneg ((d u v + d u w + d v w) / 3 - d v w),
      sq_nonneg ((d u v + d u w + d v w) / 3 - d u w)]
  have h2 := abs_le_of_sq_le_sq' hsq (by linarith)
  rw [abs_le]
  constructor <;> nlinarith [h2.1, h2.2]

end CapsetPaper.PartII.Colour

end
