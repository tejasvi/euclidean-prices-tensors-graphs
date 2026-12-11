module

public import CapsetPaper.PartII.Colour.StepA

/-!
# Theorem 8.23, steps (b) and (c): bowties

For two triangles `Q = {x,a,b}` and `Q' = {x,c,e}` with the common vertex `x`:

* (b) the vector with mass `1/3` at `x` and `1/6` at `a, b, c, e` gives
  `σ = d(a,c) + d(a,e) + d(b,c) + d(b,e) ≤ 2Δ + A + B`, where `A = d(a,b)`, `B = d(c,e)` and
  `Δ = δ_Q + δ_{Q'}`; the four triangle slacks `θ₁, …, θ₄ ≥ 0` sum to `2σ − 2A − 2B ≤ 4Δ`;
* (c) Ptolemy's inequality for the pairing `{ab | ce}` becomes
  `2p(B − p) ≤ p(θ₂ − θ₃) + (B − p)θ₁ + (A − p)θ₃ + θ₁θ₃` with `p = d(a,c)`, and with `B ≥ 1/2`
  either `p` or `|B − p|` is at most `32(Δ + Δ²)`; so `c, e` lie within
  `μ = 2η + 32(Δ + Δ²) + 4Δ` of `a, b` in some order.

`stepC_real` is the real-number core of (c); `bowtie` assembles (b) and (c).  The bounds are stated
with an upper bound `H ≥ Δ` (the paper's `Δ`) and `η ≥ |A − 3/4|, |B − 3/4|`.
-/

@[expose] public section

namespace CapsetPaper.PartII.Colour

open Finset CapsetPaper.PartII

/-- Step (c): Ptolemy's inequality `AB ≤ ps + rq` in the form
`2p(B − p) ≤ p(θ₂ − θ₃) + (B − p)θ₁ + (A − p)θ₃ + θ₁θ₃` (an identity). -/
theorem stepC_key {A B p q r s : ℝ} (hPt : A * B ≤ p * s + r * q) :
    2 * (p * (B - p)) ≤ p * ((r + s - A) - (p + r - B)) + (B - p) * (p + q - A) +
      (A - p) * (p + r - B) + (p + q - A) * (p + r - B) := by
  have e : p * ((r + s - A) - (p + r - B)) + (B - p) * (p + q - A) + (A - p) * (p + r - B) +
      (p + q - A) * (p + r - B) - 2 * (p * (B - p)) = p * s + r * q - A * B := by ring
  linarith

/-- Step (c): the right-hand side is at most `4H + 16H²` (distances in `[0,1]`, slacks in
`[0, 4H]`). -/
theorem stepC_bound {A B p θ₁ θ₂ θ₃ H : ℝ} (hH : 0 ≤ H) (hA1 : A ≤ 1) (hB1 : B ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h1 : 0 ≤ θ₁) (h2 : 0 ≤ θ₂) (h3 : 0 ≤ θ₃) (h1le : θ₁ ≤ 4 * H)
    (h3le : θ₃ ≤ 4 * H) (hsum : θ₁ + θ₂ + θ₃ ≤ 4 * H) :
    p * (θ₂ - θ₃) + (B - p) * θ₁ + (A - p) * θ₃ + θ₁ * θ₃ ≤ 4 * H + 16 * H ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.2 hp1) h2, mul_nonneg hp0 h3,
    mul_nonneg (show 0 ≤ 1 - (B - p) by linarith) h1,
    mul_nonneg (show 0 ≤ 1 - (A - p) by linarith) h3,
    mul_le_mul h1le h3le h3 (by linarith : (0 : ℝ) ≤ 4 * H)]

/-- Step (c): with `B ≥ 1/2`, `p(B − p) ≤ 2H + 8H²` and `p − B ≤ 4H` (when `p > B`), either `p` or
`|B − p|` is at most `32(H + H²)`. -/
theorem stepC_dich {B p H : ℝ} (hH : 0 ≤ H) (hB2 : 1 / 2 ≤ B) (hp0 : 0 ≤ p)
    (hpB : p * (B - p) ≤ 2 * H + 8 * H ^ 2) (hgt : B < p → p - B ≤ 4 * H) :
    p ≤ 32 * (H + H ^ 2) ∨ |B - p| ≤ 32 * (H + H ^ 2) := by
  have hH2 : 0 ≤ H ^ 2 := sq_nonneg H
  rcases le_or_gt p B with hle | hlt
  · rcases le_or_gt p (B / 2) with h1 | h1
    · left
      have : p / 4 ≤ p * (B - p) := by
        nlinarith [mul_nonneg hp0 (show 0 ≤ B - p - 1 / 4 by linarith)]
      linarith
    · right
      have : (B - p) / 4 ≤ p * (B - p) := by
        nlinarith [mul_nonneg (show 0 ≤ B - p by linarith) (show 0 ≤ p - 1 / 4 by linarith)]
      rw [abs_le]
      constructor <;> linarith
  · right
    have := hgt hlt
    rw [abs_le]
    constructor <;> linarith

/-- **Step (c)**, real-number form.  `A = d(a,b)`, `B = d(c,e)`, `p = d(a,c)`, `q = d(b,c)`,
`r = d(a,e)`, `s = d(b,e)`; triangle inequalities `t1`–`t4` (the slacks `θ₁, …, θ₄`); the bowtie
mass row `hσ`; Ptolemy `hPt` for the pairing `{ab | ce}`. -/
theorem stepC_real {A B p q r s H η : ℝ} (hH : 0 ≤ H) (hη : 0 ≤ η)
    (hA1 : A ≤ 1) (hB1 : B ≤ 1) (hB2 : 1 / 2 ≤ B)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (t1 : A ≤ p + q) (t2 : A ≤ r + s) (t3 : B ≤ p + r) (t4 : B ≤ q + s)
    (hσ : p + q + r + s ≤ 2 * H + A + B) (hAB : |A - B| ≤ 2 * η)
    (hPt : A * B ≤ p * s + r * q) :
    (p ≤ 2 * η + 32 * (H + H ^ 2) + 4 * H ∧ s ≤ 2 * η + 32 * (H + H ^ 2) + 4 * H) ∨
      (r ≤ 2 * η + 32 * (H + H ^ 2) + 4 * H ∧ q ≤ 2 * η + 32 * (H + H ^ 2) + 4 * H) := by
  obtain ⟨hAB1, hAB2⟩ := abs_le.1 hAB
  have hH2 : 0 ≤ H ^ 2 := sq_nonneg H
  have hpB : p * (B - p) ≤ 2 * H + 8 * H ^ 2 := by
    have k1 := stepC_key hPt
    have k2 := stepC_bound (A := A) (B := B) (p := p) (θ₁ := p + q - A) (θ₂ := r + s - A)
      (θ₃ := p + r - B) hH hA1 hB1 hp0 hp1 (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    linarith
  rcases stepC_dich hH hB2 hp0 hpB (fun _ => by linarith) with h | h
  · left
    constructor <;> linarith
  · right
    obtain ⟨h1, h2⟩ := abs_le.1 h
    constructor <;> linarith

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Steps (b) and (c)**: for `Q = {x,a,b}` and `Q' = {x,c,e}` with
`Δ = 9/2 − s_Q − s_{Q'} ≤ H`, `|A − 3/4|, |B − 3/4| ≤ η` and `B ≥ 1/2`, the vertices `c, e` lie
within `μ = 2η + 32(H + H²) + 4H` of `a, b` in some order. -/
theorem bowtie {d : V → V → ℝ} (hd : IsPseudometric d) (hP : IsPtolemaic d) (hM : MassBound d)
    (x a b c e : V) {H η : ℝ} (hH : 0 ≤ H) (hη : 0 ≤ η)
    (hΔ : 9 / 2 - (d x a + d x b + d a b) - (d x c + d x e + d c e) ≤ H)
    (hA : |d a b - 3 / 4| ≤ η) (hB : |d c e - 3 / 4| ≤ η) (hB2 : 1 / 2 ≤ d c e) :
    (d a c ≤ 2 * η + 32 * (H + H ^ 2) + 4 * H ∧ d b e ≤ 2 * η + 32 * (H + H ^ 2) + 4 * H) ∨
      (d a e ≤ 2 * η + 32 * (H + H ^ 2) + 4 * H ∧
        d b c ≤ 2 * η + 32 * (H + H ^ 2) + 4 * H) := by
  -- (b): the bowtie mass row
  have hm := massBound_pts hM ![x, a, b, c, e] ![1 / 3, 1 / 6, 1 / 6, 1 / 6, 1 / 6]
    (fun i => by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_five]; norm_num)
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons] at hm
  have hσ : d a c + d b c + d a e + d b e ≤ 2 * H + d a b + d c e := by
    linarith [hd.self_eq_zero x, hd.self_eq_zero a, hd.self_eq_zero b, hd.self_eq_zero c,
      hd.self_eq_zero e, hd.symm a x, hd.symm b x, hd.symm c x, hd.symm e x, hd.symm b a,
      hd.symm c a, hd.symm e a, hd.symm c b, hd.symm e b, hd.symm e c]
  have hAB : |d a b - d c e| ≤ 2 * η := by
    obtain ⟨h1, h2⟩ := abs_le.1 hA
    obtain ⟨h3, h4⟩ := abs_le.1 hB
    rw [abs_le]
    constructor <;> linarith
  -- triangle inequalities (the slacks `θ₁, …, θ₄`)
  have t1 : d a b ≤ d a c + d b c := by
    have := hd.triangle a c b; rw [hd.symm c b] at this; exact this
  have t2 : d a b ≤ d a e + d b e := by
    have := hd.triangle a e b; rw [hd.symm e b] at this; exact this
  have t3 : d c e ≤ d a c + d a e := by
    have := hd.triangle c a e; rw [hd.symm c a] at this; exact this
  have t4 : d c e ≤ d b c + d b e := by
    have := hd.triangle c b e; rw [hd.symm c b] at this; exact this
  exact stepC_real hH hη (MassBound.le_one hd hM a b) (MassBound.le_one hd hM c e) hB2
    (hd.nonneg a c) (MassBound.le_one hd hM a c) (hd.nonneg b c)
    t1 t2 t3 t4 (by linarith) hAB (hP a b c e)

end CapsetPaper.PartII.Colour

end
