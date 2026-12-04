module

public import CapsetPaper.PartI.Statements

/-!
# Lemma 4.1: flat-admissibility of `(1, a, b)` for `a² + b² ≤ 1`

Paper, §4.1: a triangle that is not acute lies in the disk whose diameter is its longest side;
an acute triangle lies in its circumscribed disk, whose radius `ρ` satisfies
`4ρ² < ℓ₂² + ℓ₃² ≤ a² + b² ≤ 1`.

Lean: coordinates in `E2`.  With `P = z 0` at the origin, `u = z 1 - P`, `v = z 2 - P`,
`A = |u|²`, `B = |v|²`, `g = ⟨u, v⟩`: if `g ≤ 0`, `g ≥ A` or `g ≥ B` the triangle has a non-acute
angle and the midpoint of the opposite side works; otherwise the circumcenter
`o = ((A v₁ - B u₁), (B u₀ - A v₀)) / (2 (u₀ v₁ - u₁ v₀))` has `4|o|² = ABC/D² < A + B`
(`D² = AB - g²`, `C = A + B - 2g`).
-/

@[expose] public section

namespace CapsetPaper.PartI.Euclid

open CapsetPaper.Geom

/-- Squared distance in `E2` in coordinates. -/
theorem E2_dist_sq (x y : E2) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Distance in `E2` in coordinates. -/
theorem E2_dist_eq (x y : E2) : dist x y = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [← E2_dist_sq, Real.sqrt_sq dist_nonneg]

theorem E2_dist_le_of_sq {x y : E2} {r : ℝ} (hr : 0 ≤ r)
    (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ r ^ 2) : dist x y ≤ r := by
  rw [E2_dist_eq]
  calc Real.sqrt _ ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt h
    _ = r := Real.sqrt_sq hr

/-- The point `(a, b)` of `E2`. -/
noncomputable def mkE2 (a b : ℝ) : E2 := !₂[a, b]

@[simp] theorem mkE2_zero (a b : ℝ) : (mkE2 a b) 0 = a := by simp [mkE2]

@[simp] theorem mkE2_one (a b : ℝ) : (mkE2 a b) 1 = b := by simp [mkE2]

/-- The circumcenter estimate (pure algebra): for `0 < g < A`, `g < B` with `A = u₀² + u₁²`,
`B = v₀² + v₁²`, `g = u₀v₀ + u₁v₁`, the point `o` equidistant from `0, u, v` has
`4|o|² < A + B`. -/
theorem circum_bound (u₀ u₁ v₀ v₁ : ℝ) (hg0 : 0 < u₀ * v₀ + u₁ * v₁)
    (hgA : u₀ * v₀ + u₁ * v₁ < u₀ ^ 2 + u₁ ^ 2) (hgB : u₀ * v₀ + u₁ * v₁ < v₀ ^ 2 + v₁ ^ 2) :
    let A := u₀ ^ 2 + u₁ ^ 2
    let B := v₀ ^ 2 + v₁ ^ 2
    let D := u₀ * v₁ - u₁ * v₀
    let o₀ := (A * v₁ - B * u₁) / (2 * D)
    let o₁ := (B * u₀ - A * v₀) / (2 * D)
    D ≠ 0 ∧ 4 * (o₀ ^ 2 + o₁ ^ 2) < A + B ∧
      (o₀ - u₀) ^ 2 + (o₁ - u₁) ^ 2 = o₀ ^ 2 + o₁ ^ 2 ∧
      (o₀ - v₀) ^ 2 + (o₁ - v₁) ^ 2 = o₀ ^ 2 + o₁ ^ 2 := by
  intro A B D o₀ o₁
  set g := u₀ * v₀ + u₁ * v₁ with hg
  have hA : 0 < A := lt_trans hg0 hgA
  have hB : 0 < B := lt_trans hg0 hgB
  have hD2 : D ^ 2 = A * B - g ^ 2 := by simp only [D, A, B, g]; ring
  have hgg : g ^ 2 < A * B := by nlinarith
  have hDpos : 0 < D ^ 2 := by rw [hD2]; linarith
  have hD : D ≠ 0 := fun h => by rw [h] at hDpos; simp at hDpos
  have h2D : (2 * D) ≠ 0 := mul_ne_zero two_ne_zero hD
  -- `o · u = A/2`, `o · v = B/2`
  have hou : o₀ * u₀ + o₁ * u₁ = A / 2 := by
    simp only [o₀, o₁]
    field_simp
    simp only [D]
    ring
  have hov : o₀ * v₀ + o₁ * v₁ = B / 2 := by
    simp only [o₀, o₁]
    field_simp
    simp only [D]
    ring
  -- `|o|² = A B C / (4 D²)` with `C = A + B - 2g`
  have hoo : o₀ ^ 2 + o₁ ^ 2 = A * B * (A + B - 2 * g) / (4 * D ^ 2) := by
    simp only [o₀, o₁]
    field_simp
    simp only [A, B, g]
    ring
  refine ⟨hD, ?_, ?_, ?_⟩
  · rw [hoo, ← sub_pos]
    have key : A * B * (A + B - 2 * g) < (A + B) * D ^ 2 := by
      rw [hD2]
      have h1 : (A + B) * g < 2 * (A * B) := by nlinarith
      nlinarith
    have h4 : 0 < 4 * D ^ 2 := by positivity
    have : A + B - 4 * (A * B * (A + B - 2 * g) / (4 * D ^ 2)) =
        ((A + B) * D ^ 2 - A * B * (A + B - 2 * g)) / D ^ 2 := by
      field_simp
    rw [this]
    exact div_pos (by linarith) hDpos
  · nlinarith [hou]
  · nlinarith [hov]

/-- The coordinate form of Lemma 4.1: a triangle `0, u, v` with `|u| ≤ b`, `|v| ≤ a`,
`|u - v| ≤ 1` (`a² + b² ≤ 1`) lies in a disk of radius `1/2` around some `o`. -/
theorem flat_coord {a b : ℝ} (ha2 : a ^ 2 ≤ 1) (hb2 : b ^ 2 ≤ 1) (hab : a ^ 2 + b ^ 2 ≤ 1)
    {u₀ u₁ v₀ v₁ : ℝ} (hA : u₀ ^ 2 + u₁ ^ 2 ≤ b ^ 2) (hB : v₀ ^ 2 + v₁ ^ 2 ≤ a ^ 2)
    (hC : (u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2 ≤ 1) :
    ∃ o₀ o₁ : ℝ, o₀ ^ 2 + o₁ ^ 2 ≤ (1 / 2) ^ 2 ∧ (u₀ - o₀) ^ 2 + (u₁ - o₁) ^ 2 ≤ (1 / 2) ^ 2 ∧
      (v₀ - o₀) ^ 2 + (v₁ - o₁) ^ 2 ≤ (1 / 2) ^ 2 := by
  by_cases hg0 : u₀ * v₀ + u₁ * v₁ ≤ 0
  · -- non-acute at `0`: midpoint of `[u, v]`
    refine ⟨(u₀ + v₀) / 2, (u₁ + v₁) / 2, ?_, ?_, ?_⟩
    · have e : ((u₀ + v₀) / 2) ^ 2 + ((u₁ + v₁) / 2) ^ 2 =
          ((u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2) / 4 + (u₀ * v₀ + u₁ * v₁) := by ring
      rw [e]; norm_num; linarith
    · have e : (u₀ - (u₀ + v₀) / 2) ^ 2 + (u₁ - (u₁ + v₁) / 2) ^ 2 =
          ((u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2) / 4 := by ring
      rw [e]; norm_num; linarith
    · have e : (v₀ - (u₀ + v₀) / 2) ^ 2 + (v₁ - (u₁ + v₁) / 2) ^ 2 =
          ((u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2) / 4 := by ring
      rw [e]; norm_num; linarith
  by_cases hgA : u₀ ^ 2 + u₁ ^ 2 ≤ u₀ * v₀ + u₁ * v₁
  · -- non-acute at `u`: midpoint of `[0, v]`
    refine ⟨v₀ / 2, v₁ / 2, ?_, ?_, ?_⟩
    · have e : (v₀ / 2) ^ 2 + (v₁ / 2) ^ 2 = (v₀ ^ 2 + v₁ ^ 2) / 4 := by ring
      rw [e]; norm_num; linarith
    · have e : (u₀ - v₀ / 2) ^ 2 + (u₁ - v₁ / 2) ^ 2 =
          (u₀ ^ 2 + u₁ ^ 2) - (u₀ * v₀ + u₁ * v₁) + (v₀ ^ 2 + v₁ ^ 2) / 4 := by ring
      rw [e]; norm_num; linarith
    · have e : (v₀ - v₀ / 2) ^ 2 + (v₁ - v₁ / 2) ^ 2 = (v₀ ^ 2 + v₁ ^ 2) / 4 := by ring
      rw [e]; norm_num; linarith
  by_cases hgB : v₀ ^ 2 + v₁ ^ 2 ≤ u₀ * v₀ + u₁ * v₁
  · -- non-acute at `v`: midpoint of `[0, u]`
    refine ⟨u₀ / 2, u₁ / 2, ?_, ?_, ?_⟩
    · have e : (u₀ / 2) ^ 2 + (u₁ / 2) ^ 2 = (u₀ ^ 2 + u₁ ^ 2) / 4 := by ring
      rw [e]; norm_num; linarith
    · have e : (u₀ - u₀ / 2) ^ 2 + (u₁ - u₁ / 2) ^ 2 = (u₀ ^ 2 + u₁ ^ 2) / 4 := by ring
      rw [e]; norm_num; linarith
    · have e : (v₀ - u₀ / 2) ^ 2 + (v₁ - u₁ / 2) ^ 2 =
          (v₀ ^ 2 + v₁ ^ 2) - (u₀ * v₀ + u₁ * v₁) + (u₀ ^ 2 + u₁ ^ 2) / 4 := by ring
      rw [e]; norm_num; linarith
  -- acute: the circumcenter
  push Not at hg0 hgA hgB
  obtain ⟨-, hlt, hu, hv⟩ := circum_bound u₀ u₁ v₀ v₁ hg0 hgA hgB
  set o₀ := ((u₀ ^ 2 + u₁ ^ 2) * v₁ - (v₀ ^ 2 + v₁ ^ 2) * u₁) / (2 * (u₀ * v₁ - u₁ * v₀))
  set o₁ := ((v₀ ^ 2 + v₁ ^ 2) * u₀ - (u₀ ^ 2 + u₁ ^ 2) * v₀) / (2 * (u₀ * v₁ - u₁ * v₀))
  have hoo : o₀ ^ 2 + o₁ ^ 2 ≤ (1 / 2) ^ 2 := by norm_num; linarith
  refine ⟨o₀, o₁, hoo, ?_, ?_⟩
  · have e : (u₀ - o₀) ^ 2 + (u₁ - o₁) ^ 2 = (o₀ - u₀) ^ 2 + (o₁ - u₁) ^ 2 := by ring
    rw [e, hu]; exact hoo
  · have e : (v₀ - o₀) ^ 2 + (v₁ - o₁) ^ 2 = (o₀ - v₀) ^ 2 + (o₁ - v₁) ^ 2 := by ring
    rw [e, hv]; exact hoo

/-- **Lemma 4.1.** -/
theorem lemma_4_1 : Lemma4_1 := by
  intro a b ha hb hab z hz
  have h0 : dist (z 1) (z 2) ≤ 1 := by simpa using hz 0
  have h1 : dist (z 2) (z 0) ≤ a := by simpa using hz 1
  have h2 : dist (z 0) (z 1) ≤ b := by
    have := hz 2
    simpa [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] using this
  have hsq : ∀ (x y : E2) (r : ℝ), dist x y ≤ r →
      (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ r ^ 2 := by
    intro x y r h
    rw [← E2_dist_sq]
    exact pow_le_pow_left₀ dist_nonneg h 2
  have hA := hsq _ _ _ h2
  have hB := hsq _ _ _ h1
  have hC := hsq _ _ _ h0
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
  have hb2 : b ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
  obtain ⟨o₀, o₁, e0, e1, e2⟩ := flat_coord (u₀ := z 1 0 - z 0 0) (u₁ := z 1 1 - z 0 1)
    (v₀ := z 2 0 - z 0 0) (v₁ := z 2 1 - z 0 1) ha2 hb2 hab
    (by nlinarith [hA]) (by nlinarith [hB]) (by rw [one_pow] at hC; nlinarith [hC])
  set c := mkE2 (z 0 0 + o₀) (z 0 1 + o₁) with hc
  have d0 : dist (z 0) c ≤ 1 / 2 := by
    refine E2_dist_le_of_sq (by norm_num) ?_
    simp only [hc, mkE2_zero, mkE2_one]
    have e : (z 0 0 - (z 0 0 + o₀)) ^ 2 + (z 0 1 - (z 0 1 + o₁)) ^ 2 = o₀ ^ 2 + o₁ ^ 2 := by ring
    rw [e]; exact e0
  have d1 : dist (z 1) c ≤ 1 / 2 := by
    refine E2_dist_le_of_sq (by norm_num) ?_
    simp only [hc, mkE2_zero, mkE2_one]
    have e : (z 1 0 - (z 0 0 + o₀)) ^ 2 + (z 1 1 - (z 0 1 + o₁)) ^ 2 =
        (z 1 0 - z 0 0 - o₀) ^ 2 + (z 1 1 - z 0 1 - o₁) ^ 2 := by ring
    rw [e]; exact e1
  have d2 : dist (z 2) c ≤ 1 / 2 := by
    refine E2_dist_le_of_sq (by norm_num) ?_
    simp only [hc, mkE2_zero, mkE2_one]
    have e : (z 2 0 - (z 0 0 + o₀)) ^ 2 + (z 2 1 - (z 0 1 + o₁)) ^ 2 =
        (z 2 0 - z 0 0 - o₀) ^ 2 + (z 2 1 - z 0 1 - o₁) ^ 2 := by ring
    rw [e]; exact e2
  refine ⟨c, fun i => ?_⟩
  fin_cases i
  exacts [d0, d1, d2]

end CapsetPaper.PartI.Euclid

end
