module

public import CapsetPaper.PartII.Colour.ResistanceDefs
public import CapsetPaper.PartII.Colour.StepA

/-!
# Lemma 8.26 (two triangles) and Proposition 8.25 (uniform gap `10⁻⁶`)

Follows the proof of Proposition 8.25 and Lemma 8.26 in exact rational arithmetic (no square roots):
with `h_s = 1/1000`, `h = 1/1500`, `η = 2/1000 + 1/(3·10⁶)` and `ρ = 1/1000 + 2/(3·10⁶)`:
* `row_sum_bound`: for any triangle `Q₀ = {z₀, z₁, z₂}` with `δ_{Q₀} ≤ 10⁻⁶` and any vertex `v`,
  `d(v, z₀) + d(v, z₁) + d(v, z₂) ≤ 3/2 + ρ` (using `massBound_pts`).
* `entry_bound`: each `d(v, z_j) ≤ 3/4 + ρ + η`.
* `two_triangles_core`: for two good triples `z, y : Fin 3 → V` (`δ ≤ 10⁻⁶`), the rescaled matrix
  `x_{ij} = (4/3) d(y_i, z_j)` satisfies `∑_{i,j} x_{ij} (1 + a - x_{ij}) ≤ K < 0.141` via the sum
  of the nine `2×2` permanents and Ptolemy's inequality. Each row and column has a unique entry
  `≤ 2K`, giving a bijection `σ : Fin 3 → Fin 3` with `d(y_i, z_{σ(i)}) < d(y_i, z_j)` for
  `j ≠ σ(i)`.
* `lemma_8_26`: packages `two_triangles_core` as a bijection `↥Q₁ → ↥Q₀`.
* `kappaP_le_sub_betaTri`: `kappaP G ≤ 9t/4 - 10⁻⁶ β(G)` for every triangle decomposition `T`.
-/

@[expose] public section

namespace CapsetPaper.PartII.Colour

open Finset CapsetPaper.PartII

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- `Cq d = 1` gives `MassBound d`. -/
theorem massBound_of_Cq_eq_one {d : V → V → ℝ} (hC : Cq d = 1) : MassBound d := by
  intro w hw
  have h := le_Cq d hw
  linarith

/-- Concrete rational constants for `δ ≤ 10⁻⁶` (`h_s = 1/1000`). -/
noncomputable def etaC : ℝ := 2 / 1000 + 1 / (3 * 10 ^ 6)
noncomputable def rhoC : ℝ := 1 / 1000 + 2 / (3 * 10 ^ 6)
noncomputable def aC : ℝ := 4 / 3 * (rhoC + etaC)
noncomputable def bC : ℝ := 4 / 3 * rhoC
noncomputable def pC : ℝ := 8 / 3 * etaC
noncomputable def KC : ℝ := 6 * aC + 15 * bC + 18 * pC + 3 * aC * bC + 3 * bC ^ 2

theorem etaC_bounds : 0 ≤ etaC ∧ etaC < 21 / 10000 := by
  unfold etaC
  constructor <;> norm_num

theorem rhoC_bounds : 0 ≤ rhoC ∧ rhoC < 101 / 100000 := by
  unfold rhoC
  constructor <;> norm_num

theorem aC_nonneg : 0 ≤ aC := by
  unfold aC
  linarith [etaC_bounds.1, rhoC_bounds.1]

theorem bC_lt : bC < 14 / 10000 := by
  unfold bC
  linarith [rhoC_bounds.2]

theorem KC_lt : KC < 141 / 1000 := by
  unfold KC aC bC pC rhoC etaC
  norm_num

theorem side_good {d : V → V → ℝ} (hd : IsPseudometric d) (hM : MassBound d) (u v w : V)
    (hδ : 9 / 4 - (d u v + d u w + d v w) ≤ 1 / 10 ^ 6) : |d u v - 3 / 4| ≤ etaC := by
  have h := side_bound hd hM u v w (h := 1 / 1000) (by norm_num) (by linarith)
  have heq : 2 * (1 / 1000 : ℝ) + (1 / 1000) ^ 2 / 3 = etaC := by norm_num [etaC]
  rwa [heq] at h

/-- **Row sums**: for a good triangle `{z₀, z₁, z₂}` (`δ ≤ 10⁻⁶`) and any vertex `v`,
`d(v, z₀) + d(v, z₁) + d(v, z₂) ≤ 3/2 + ρ`. -/
theorem row_sum_bound {d : V → V → ℝ} (hd : IsPseudometric d) (hM : MassBound d)
    (z₀ z₁ z₂ v : V) (hδ : 9 / 4 - (d z₀ z₁ + d z₀ z₂ + d z₁ z₂) ≤ 1 / 10 ^ 6) :
    d v z₀ + d v z₁ + d v z₂ ≤ 3 / 2 + rhoC := by
  have h := massBound_pts hM ![z₀, z₁, z₂, v]
    ![(1 - 1 / 1500) / 3, (1 - 1 / 1500) / 3, (1 - 1 / 1500) / 3, 1 / 1500]
    (fun i => by fin_cases i <;> norm_num)
    (by simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]; norm_num)
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at h
  rw [hd.self_eq_zero z₀, hd.self_eq_zero z₁, hd.self_eq_zero z₂, hd.self_eq_zero v,
    hd.symm z₁ z₀, hd.symm z₂ z₀, hd.symm z₂ z₁, hd.symm z₀ v, hd.symm z₁ v, hd.symm z₂ v] at h
  unfold rhoC
  linarith

/-- Each distance from `v` to a vertex of a good triangle is at most `3/4 + ρ + η`. -/
theorem entry_bound {d : V → V → ℝ} (hd : IsPseudometric d) (hM : MassBound d)
    (z₀ z₁ z₂ v : V) (hδ : 9 / 4 - (d z₀ z₁ + d z₀ z₂ + d z₁ z₂) ≤ 1 / 10 ^ 6) :
    d v z₀ ≤ 3 / 4 + rhoC + etaC := by
  have hr := row_sum_bound hd hM z₀ z₁ z₂ v hδ
  have hs := side_good hd hM z₁ z₂ z₀ (by
    have h1 := hd.symm z₀ z₁; have h2 := hd.symm z₀ z₂; linarith)
  have hlo : 3 / 4 - etaC ≤ d z₁ z₂ := by linarith [(abs_le.mp hs).1]
  have htri : d z₁ z₂ ≤ d v z₁ + d v z₂ := by
    have := hd.triangle z₁ v z₂
    rw [hd.symm z₁ v] at this
    exact this
  linarith

/-- The sum of the nine `2×2` permanents of a `3×3` real matrix. -/
theorem perm3_identity (x : Fin 3 → Fin 3 → ℝ) :
    2 * ((x 0 0 * x 1 1 + x 0 1 * x 1 0) + (x 0 0 * x 1 2 + x 0 2 * x 1 0) +
         (x 0 1 * x 1 2 + x 0 2 * x 1 1) +
         (x 0 0 * x 2 1 + x 0 1 * x 2 0) + (x 0 0 * x 2 2 + x 0 2 * x 2 0) +
         (x 0 1 * x 2 2 + x 0 2 * x 2 1) +
         (x 1 0 * x 2 1 + x 1 1 * x 2 0) + (x 1 0 * x 2 2 + x 1 2 * x 2 0) +
         (x 1 1 * x 2 2 + x 1 2 * x 2 1)) =
      (∑ i, ∑ j, x i j) ^ 2 - ∑ i, (∑ j, x i j) ^ 2 - ∑ j, (∑ i, x i j) ^ 2 +
        ∑ i, ∑ j, (x i j) ^ 2 := by
  simp only [Fin.sum_univ_three]
  ring

/-- Side lower bound for any ordered pair of distinct indices of a good triple. -/
theorem triple_side_lo {d : V → V → ℝ} (hd : IsPseudometric d) (hM : MassBound d) (z : Fin 3 → V)
    (hz : 9 / 4 - (d (z 0) (z 1) + d (z 0) (z 2) + d (z 1) (z 2)) ≤ 1 / 10 ^ 6) :
    ∀ j l : Fin 3, j ≠ l → 3 / 4 - etaC ≤ d (z j) (z l) := by
  have h01 : 3 / 4 - etaC ≤ d (z 0) (z 1) := by
    linarith [(abs_le.mp (side_good hd hM (z 0) (z 1) (z 2) hz)).1]
  have h02 : 3 / 4 - etaC ≤ d (z 0) (z 2) := by
    have := side_good hd hM (z 0) (z 2) (z 1) (by rw [hd.symm (z 2) (z 1)]; linarith)
    linarith [(abs_le.mp this).1]
  have h12 : 3 / 4 - etaC ≤ d (z 1) (z 2) := by
    have := side_good hd hM (z 1) (z 2) (z 0)
      (by rw [hd.symm (z 1) (z 0), hd.symm (z 2) (z 0)]; linarith)
    linarith [(abs_le.mp this).1]
  intro j l hjl
  fin_cases j <;> fin_cases l
  · exact absurd rfl hjl
  · exact h01
  · exact h02
  · rw [hd.symm]; exact h01
  · exact absurd rfl hjl
  · exact h12
  · rw [hd.symm]; exact h02
  · rw [hd.symm]; exact h12
  · exact absurd rfl hjl

/-- **Two triangles** (matrix form): for two good triples `z, y : Fin 3 → V` (`δ ≤ 10⁻⁶`), there is
a bijection `σ : Fin 3 → Fin 3` such that `z (σ i)` is the strictly unique nearest point of `z` to
`y i`. -/
theorem two_triangles_core {d : V → V → ℝ} (hd : IsPseudometric d) (hP : IsPtolemaic d)
    (hM : MassBound d) (z y : Fin 3 → V)
    (hz : 9 / 4 - (d (z 0) (z 1) + d (z 0) (z 2) + d (z 1) (z 2)) ≤ 1 / 10 ^ 6)
    (hy : 9 / 4 - (d (y 0) (y 1) + d (y 0) (y 2) + d (y 1) (y 2)) ≤ 1 / 10 ^ 6) :
    ∃ σ : Fin 3 → Fin 3, Function.Bijective σ ∧
      ∀ i j : Fin 3, j ≠ σ i → d (y i) (z (σ i)) < d (y i) (z j) := by
  let x : Fin 3 → Fin 3 → ℝ := fun i j => 4 / 3 * d (y i) (z j)
  have hz_side := triple_side_lo hd hM z hz
  have hy_side := triple_side_lo hd hM y hy
  -- Entry bounds `0 ≤ x i j ≤ 1 + aC`
  have hx0 : ∀ i j, 0 ≤ x i j := fun i j => mul_nonneg (by norm_num) (hd.nonneg _ _)
  have hx_le : ∀ i j, x i j ≤ 1 + aC := by
    intro i j
    have h1 : d (y i) (z j) ≤ 3 / 4 + rhoC + etaC := by
      fin_cases j
      · exact entry_bound hd hM (z 0) (z 1) (z 2) (y i) hz
      · exact entry_bound hd hM (z 1) (z 0) (z 2) (y i) (by rw [hd.symm (z 1) (z 0)]; linarith)
      · exact entry_bound hd hM (z 2) (z 0) (z 1) (y i)
          (by rw [hd.symm (z 2) (z 0), hd.symm (z 2) (z 1)]; linarith)
    dsimp only [x]
    unfold aC
    linarith
  -- Row and column sum bounds `≤ 2 + bC`
  have hrow : ∀ i, ∑ j, x i j ≤ 2 + bC := by
    intro i
    have hr := row_sum_bound hd hM (z 0) (z 1) (z 2) (y i) hz
    simp only [Fin.sum_univ_three, x]
    unfold bC
    linarith
  have hcol : ∀ j, ∑ i, x i j ≤ 2 + bC := by
    intro j
    have hc := row_sum_bound hd hM (y 0) (y 1) (y 2) (z j) hy
    rw [hd.symm (z j) (y 0), hd.symm (z j) (y 1), hd.symm (z j) (y 2)] at hc
    simp only [Fin.sum_univ_three, x]
    unfold bC
    linarith
  -- Each `2×2` permanent is at least `1 - pC`
  have hperm : ∀ i k j l : Fin 3, i ≠ k → j ≠ l → 1 - pC ≤ x i j * x k l + x i l * x k j := by
    intro i k j l hik hjl
    have hpt' : d (y i) (y k) * d (z j) (z l) ≤
        d (y i) (z j) * d (y k) (z l) + d (y i) (z l) * d (y k) (z j) :=
      hP (y i) (y k) (z j) (z l)
    have h1 := hy_side i k hik
    have h2 := hz_side j l hjl
    have hpos : (0 : ℝ) ≤ 3 / 4 - etaC := by linarith [etaC_bounds.2]
    have hmul : (3 / 4 - etaC) ^ 2 ≤ d (y i) (y k) * d (z j) (z l) := by nlinarith
    have hsq : 1 - pC ≤ (4 / 3 * (3 / 4 - etaC)) ^ 2 := by
      have : 4 / 3 * (3 / 4 - etaC) = 1 - 4 / 3 * etaC := by ring
      rw [this]
      have hp : pC = 8 / 3 * etaC := rfl
      nlinarith [sq_nonneg (4 / 3 * etaC)]
    dsimp only [x]
    nlinarith
  -- Sum of permanents gives `S^2/3 + W ≥ 18(1 - pC)` and `∑ x(1+a-x) ≤ KC`
  let S : ℝ := ∑ i, ∑ j, x i j
  let W : ℝ := ∑ i, ∑ j, (x i j) ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hx0 i j
  have hSle : S ≤ 6 + 3 * bC := by
    have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2
    simp only [Fin.sum_univ_three] at h0 h1 h2
    dsimp only [S]
    simp only [Fin.sum_univ_three]
    linarith
  have hrc : S ^ 2 / 3 ≤ ∑ i, (∑ j, x i j) ^ 2 ∧ S ^ 2 / 3 ≤ ∑ j, (∑ i, x i j) ^ 2 := by
    constructor
    · dsimp only [S]
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg ((x 0 0 + x 0 1 + x 0 2) - (x 1 0 + x 1 1 + x 1 2)),
        sq_nonneg ((x 0 0 + x 0 1 + x 0 2) - (x 2 0 + x 2 1 + x 2 2)),
        sq_nonneg ((x 1 0 + x 1 1 + x 1 2) - (x 2 0 + x 2 1 + x 2 2))]
    · have hScol : S = ∑ j, ∑ i, x i j := Finset.sum_comm
      rw [hScol]
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg ((x 0 0 + x 1 0 + x 2 0) - (x 0 1 + x 1 1 + x 2 1)),
        sq_nonneg ((x 0 0 + x 1 0 + x 2 0) - (x 0 2 + x 1 2 + x 2 2)),
        sq_nonneg ((x 0 1 + x 1 1 + x 2 1) - (x 0 2 + x 1 2 + x 2 2))]
  have hSW : 18 * (1 - pC) ≤ S ^ 2 / 3 + W := by
    have hid := perm3_identity x
    have hp9 : 9 * (1 - pC) ≤
        (x 0 0 * x 1 1 + x 0 1 * x 1 0) + (x 0 0 * x 1 2 + x 0 2 * x 1 0) +
        (x 0 1 * x 1 2 + x 0 2 * x 1 1) +
        (x 0 0 * x 2 1 + x 0 1 * x 2 0) + (x 0 0 * x 2 2 + x 0 2 * x 2 0) +
        (x 0 1 * x 2 2 + x 0 2 * x 2 1) +
        (x 1 0 * x 2 1 + x 1 1 * x 2 0) + (x 1 0 * x 2 2 + x 1 2 * x 2 0) +
        (x 1 1 * x 2 2 + x 1 2 * x 2 1) := by
      linarith [hperm 0 1 0 1 (by decide) (by decide), hperm 0 1 0 2 (by decide) (by decide),
        hperm 0 1 1 2 (by decide) (by decide), hperm 0 2 0 1 (by decide) (by decide),
        hperm 0 2 0 2 (by decide) (by decide), hperm 0 2 1 2 (by decide) (by decide),
        hperm 1 2 0 1 (by decide) (by decide), hperm 1 2 0 2 (by decide) (by decide),
        hperm 1 2 1 2 (by decide) (by decide)]
    linarith [hrc.1, hrc.2]
  have hsum_quad : ∑ i, ∑ j, x i j * (1 + aC - x i j) ≤ KC := by
    have heq : ∑ i, ∑ j, x i j * (1 + aC - x i j) = (1 + aC) * S - W := by
      dsimp only [S, W]
      simp only [Fin.sum_univ_three]
      ring
    rw [heq]
    have h1a : (0 : ℝ) ≤ 1 + aC := by linarith [aC_nonneg]
    have hmul1 : (1 + aC) * S ≤ (1 + aC) * (6 + 3 * bC) := mul_le_mul_of_nonneg_left hSle h1a
    have hS2 : S ^ 2 ≤ (6 + 3 * bC) ^ 2 := by nlinarith
    have hKeq : (1 + aC) * (6 + 3 * bC) + (6 + 3 * bC) ^ 2 / 3 - 18 * (1 - pC) = KC := by
      unfold KC
      ring
    linarith
  -- Every entry satisfies `x i j ≤ 2 * KC` or `1 - 2 * KC ≤ x i j`
  have hgap : ∀ i j, x i j ≤ 2 * KC ∨ 1 - 2 * KC ≤ x i j := by
    intro i j
    have hterm : x i j * (1 + aC - x i j) ≤ KC := by
      have hnonneg : ∀ i' j', 0 ≤ x i' j' * (1 + aC - x i' j') := fun i' j' =>
        mul_nonneg (hx0 i' j') (sub_nonneg.mpr (hx_le i' j'))
      have h1 : x i j * (1 + aC - x i j) ≤ ∑ j', x i j' * (1 + aC - x i j') :=
        Finset.single_le_sum (f := fun j' => x i j' * (1 + aC - x i j'))
          (fun j' _ => hnonneg i j') (Finset.mem_univ j)
      have h2 : ∑ j', x i j' * (1 + aC - x i j') ≤ ∑ i', ∑ j', x i' j' * (1 + aC - x i' j') :=
        Finset.single_le_sum (f := fun i' => ∑ j', x i' j' * (1 + aC - x i' j'))
          (fun i' _ => Finset.sum_nonneg fun j' _ => hnonneg i' j') (Finset.mem_univ i)
      linarith
    have ha0 := aC_nonneg
    by_cases hmid : x i j ≤ (1 + aC) / 2
    · left
      have : (1 / 2 : ℝ) ≤ 1 + aC - x i j := by linarith
      nlinarith [hx0 i j]
    · right
      have : (1 / 2 : ℝ) ≤ x i j := by linarith
      nlinarith [hx_le i j]
  -- Numerical facts about `KC`, `etaC`, `bC`
  have hnum1 : 4 * KC < 1 - 4 / 3 * etaC := by linarith [KC_lt, etaC_bounds.2]
  have hnum2 : 2 + bC < 3 * (1 - 2 * KC) := by linarith [KC_lt, bC_lt]
  have hnum3 : 2 * KC < 1 - 2 * KC := by linarith [KC_lt]
  -- At most one small entry per row and per column
  have hrow_uniq : ∀ i j l : Fin 3, x i j ≤ 2 * KC → x i l ≤ 2 * KC → j = l := by
    intro i j l hj hl
    by_contra hne
    have htri : d (z j) (z l) ≤ d (y i) (z j) + d (y i) (z l) := by
      have := hd.triangle (z j) (y i) (z l)
      rw [hd.symm (z j) (y i)] at this
      exact this
    have hs := hz_side j l hne
    dsimp only [x] at hj hl
    linarith
  have hcol_uniq : ∀ i k j : Fin 3, x i j ≤ 2 * KC → x k j ≤ 2 * KC → i = k := by
    intro i k j hi hk
    by_contra hne
    have htri : d (y i) (y k) ≤ d (y i) (z j) + d (y k) (z j) := by
      have := hd.triangle (y i) (z j) (y k)
      rw [hd.symm (z j) (y k)] at this
      exact this
    have hs := hy_side i k hne
    dsimp only [x] at hi hk
    linarith
  -- At least one small entry per row
  have hrow_ex : ∀ i : Fin 3, ∃ j : Fin 3, x i j ≤ 2 * KC := by
    intro i
    by_contra hnone
    push Not at hnone
    have hbig : ∀ j : Fin 3, 1 - 2 * KC ≤ x i j := fun j =>
      (hgap i j).resolve_left (not_le.mpr (hnone j))
    have hr := hrow i
    simp only [Fin.sum_univ_three] at hr
    linarith [hbig 0, hbig 1, hbig 2]
  choose σ hσ using hrow_ex
  have hσ_inj : Function.Injective σ := fun i k hik =>
    hcol_uniq i k (σ i) (hσ i) (hik ▸ hσ k)
  refine ⟨σ, Finite.injective_iff_bijective.mp hσ_inj, fun i j hj => ?_⟩
  have hnot : ¬ x i j ≤ 2 * KC := fun hle => hj (hrow_uniq i j (σ i) hle (hσ i))
  have hbig : 1 - 2 * KC ≤ x i j := (hgap i j).resolve_left hnot
  have hsm := hσ i
  dsimp only [x] at hsm hbig
  linarith

/-- **Lemma 8.26** (two triangles, for `δ_{Q_0}, δ_{Q_1} ≤ 10⁻⁶`). -/
theorem two_triangles_le {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}
    (hT : IsTriangleDecomposition G T) {d : V → V → ℝ} (hd : IsPseudometric d) (hP : IsPtolemaic d)
    (hM : MassBound d) {Q₀ Q₁ : Finset V} (hQ₀ : Q₀ ∈ T) (hQ₁ : Q₁ ∈ T)
    (hδ₀ : 9 / 4 - sQ d Q₀ ≤ 1 / 10 ^ 6) (hδ₁ : 9 / 4 - sQ d Q₁ ≤ 1 / 10 ^ 6) :
    ∃ σ : ↥Q₁ → ↥Q₀, Function.Bijective σ ∧
      ∀ y : ↥Q₁, ∀ z : ↥Q₀, z ≠ σ y → d y.1 (σ y).1 < d y.1 z.1 := by
  obtain ⟨z₀, z₁, z₂, hz01, hz02, hz12, hQ₀eq⟩ := Finset.card_eq_three.mp (hT.card_eq_three Q₀ hQ₀)
  obtain ⟨y₀, y₁, y₂, hy01, hy02, hy12, hQ₁eq⟩ := Finset.card_eq_three.mp (hT.card_eq_three Q₁ hQ₁)
  have hz_sum : sQ d Q₀ = d z₀ z₁ + d z₀ z₂ + d z₁ z₂ := by
    rw [hQ₀eq]; exact sQ_three hd hz01 hz02 hz12
  have hy_sum : sQ d Q₁ = d y₀ y₁ + d y₀ y₂ + d y₁ y₂ := by
    rw [hQ₁eq]; exact sQ_three hd hy01 hy02 hy12
  let zf : Fin 3 → V := ![z₀, z₁, z₂]
  let yf : Fin 3 → V := ![y₀, y₁, y₂]
  have hz_mem : ∀ j : Fin 3, zf j ∈ Q₀ := by
    intro j; rw [hQ₀eq]; fin_cases j <;> simp [zf]
  have hy_mem : ∀ i : Fin 3, yf i ∈ Q₁ := by
    intro i; rw [hQ₁eq]; fin_cases i <;> simp [yf]
  have hz_inj : Function.Injective zf := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [zf] at hab <;>
      first | rfl | exact absurd hab hz01 | exact absurd hab.symm hz01 |
        exact absurd hab hz02 | exact absurd hab.symm hz02 |
        exact absurd hab hz12 | exact absurd hab.symm hz12
  have hy_inj : Function.Injective yf := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [yf] at hab <;>
      first | rfl | exact absurd hab hy01 | exact absurd hab.symm hy01 |
        exact absurd hab hy02 | exact absurd hab.symm hy02 |
        exact absurd hab hy12 | exact absurd hab.symm hy12
  have hz_surj : ∀ z : ↥Q₀, ∃ j : Fin 3, zf j = z.1 := by
    rintro ⟨z, hz⟩; rw [hQ₀eq] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hy_surj : ∀ y : ↥Q₁, ∃ i : Fin 3, yf i = y.1 := by
    rintro ⟨y, hy⟩; rw [hQ₁eq] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  let ez : Fin 3 ≃ ↥Q₀ := Equiv.ofBijective (fun j => ⟨zf j, hz_mem j⟩)
    ⟨fun a b h => hz_inj (congrArg Subtype.val h), fun z => by
      obtain ⟨j, hj⟩ := hz_surj z; exact ⟨j, Subtype.ext hj⟩⟩
  let ey : Fin 3 ≃ ↥Q₁ := Equiv.ofBijective (fun i => ⟨yf i, hy_mem i⟩)
    ⟨fun a b h => hy_inj (congrArg Subtype.val h), fun y => by
      obtain ⟨i, hi⟩ := hy_surj y; exact ⟨i, Subtype.ext hi⟩⟩
  obtain ⟨σ, hσ_bij, hσ_near⟩ := two_triangles_core hd hP hM zf yf
    (by simpa [zf, hz_sum] using hδ₀) (by simpa [yf, hy_sum] using hδ₁)
  refine ⟨fun y => ez (σ (ey.symm y)),
    ez.bijective.comp (hσ_bij.comp ey.symm.bijective), fun y z hzne => ?_⟩
  have hjne : ez.symm z ≠ σ (ey.symm y) := fun h => hzne (by
    have := congrArg ez h; simpa using this)
  have h1 := hσ_near (ey.symm y) (ez.symm z) hjne
  have hy_eq : yf (ey.symm y) = y.1 := by
    change (ey (ey.symm y)).1 = y.1; simp
  have hz_eq : zf (ez.symm z) = z.1 := by
    change (ez (ez.symm z)).1 = z.1; simp
  have hσ_eq : zf (σ (ey.symm y)) = (ez (σ (ey.symm y))).1 := rfl
  rwa [hy_eq, hz_eq, hσ_eq] at h1

/-- If `d` (`IsPseudometric`, `IsPtolemaic`, `MassBound`) has `Q₀ ∈ T` good (`δ_{Q₀} ≤ 10⁻⁶`),
colouring vertices in good triangles by their unique nearest point of `Q₀` makes every good
triangle rainbow. -/
theorem exists_rainbow_good {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}
    (hT : IsTriangleDecomposition G T) {d : V → V → ℝ} (hd : IsPseudometric d) (hP : IsPtolemaic d)
    (hM : MassBound d) {Q₀ : Finset V} (hQ₀ : Q₀ ∈ T) (hδ₀ : 9 / 4 - sQ d Q₀ ≤ 1 / 10 ^ 6) :
    ∃ π : V → Fin 3, ∀ Q ∈ T, 9 / 4 - sQ d Q ≤ 1 / 10 ^ 6 → IsRainbow π Q := by
  classical
  obtain ⟨z₀, z₁, z₂, hz01, hz02, hz12, hQ₀eq⟩ := Finset.card_eq_three.mp (hT.card_eq_three Q₀ hQ₀)
  let zf : Fin 3 → V := ![z₀, z₁, z₂]
  have hz_mem : ∀ j : Fin 3, zf j ∈ Q₀ := fun j => by rw [hQ₀eq]; fin_cases j <;> simp [zf]
  have hmin : ∀ v : V, ∃ j : Fin 3, ∀ l : Fin 3, d v (zf j) ≤ d v (zf l) := fun v => by
    obtain ⟨j, -, hj⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 3)) (fun j => d v (zf j))
      Finset.univ_nonempty
    exact ⟨j, fun l => hj l (Finset.mem_univ l)⟩
  choose π hπ using hmin
  refine ⟨π, fun Q hQ hδQ => ?_⟩
  obtain ⟨σ, hσ_bij, hσ_near⟩ := two_triangles_le hT hd hP hM hQ₀ hQ hδ₀ hδQ
  have hEq : ∀ y (hy : y ∈ Q), zf (π y) = (σ ⟨y, hy⟩).1 := by
    intro y hy
    by_contra hne
    have hlt := hσ_near ⟨y, hy⟩ ⟨zf (π y), hz_mem (π y)⟩ (fun h => hne (congrArg Subtype.val h))
    have hmem : (σ ⟨y, hy⟩).1 ∈ ({z₀, z₁, z₂} : Finset V) := hQ₀eq ▸ (σ ⟨y, hy⟩).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    obtain ⟨l, hl⟩ : ∃ l : Fin 3, zf l = (σ ⟨y, hy⟩).1 := by
      rcases hmem with h | h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
      · exact ⟨2, h.symm⟩
    have hle := hπ y l
    rw [hl] at hle
    linarith
  intro u hu v hv huv hcol
  have h1 : (σ ⟨u, hu⟩).1 = (σ ⟨v, hv⟩).1 := by rw [← hEq u hu, ← hEq v hv, hcol]
  have h2 := hσ_bij.1 (Subtype.ext h1)
  exact huv (congrArg Subtype.val h2)

/-- Every `Q ∈ T` has `sQ d Q ≤ 9/4` (`δ_Q ≥ 0`). -/
theorem sQ_le_nine_fourths {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}
    (hT : IsTriangleDecomposition G T) {d : V → V → ℝ} (hd : IsPseudometric d) (hM : MassBound d)
    {Q : Finset V} (hQ : Q ∈ T) : sQ d Q ≤ 9 / 4 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (hT.card_eq_three Q hQ)
  rw [sQ_three hd hab hac hbc]
  exact sum_le_nine_fourths hd hM a b c

/-- Bound `kappaOver G cls` from a uniform `edgeSum G d ≤ B * Cq d`. -/
theorem kappaOver_le_of (G : SimpleGraph V) [DecidableRel G.Adj] (cls : (V → V → ℝ) → Prop)
    (hcls : ∀ d, cls d → IsPseudometric d) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ d, cls d → edgeSum G d ≤ B * Cq d) : kappaOver G cls ≤ B := by
  unfold kappaOver
  rcases Set.eq_empty_or_nonempty
      {r : ℝ | ∃ d : V → V → ℝ, cls d ∧ d ≠ 0 ∧ r = edgeSum G d / Cq d} with he | hne
  · rw [he, Real.sSup_empty]
    exact hB0
  · refine csSup_le hne ?_
    rintro _ ⟨d, hd, hne', rfl⟩
    have hpm := hcls d hd
    have hCpos : 0 < Cq d := by
      obtain ⟨u, hu⟩ := Function.ne_iff.1 hne'
      obtain ⟨v, hv⟩ := Function.ne_iff.1 hu
      have h0 := hpm.nonneg u v
      have h1 := dist_le_Cq hpm u v
      simp only [Pi.zero_apply] at hv
      exact lt_of_lt_of_le (lt_of_le_of_ne h0 (Ne.symm hv)) h1
    rw [div_le_iff₀ hCpos]
    exact hB d hd

/-- Core bound for Proposition 8.27 and Proposition 8.25: for every Ptolemaic pseudometric `d`
with `MassBound d`, `edgeSum G d ≤ 9/4 * T.card - 10⁻⁶ * betaTri T`. -/
theorem edgeSum_le_of_betaTri {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}
    (hT : IsTriangleDecomposition G T) {d : V → V → ℝ} (hd : IsPseudometric d) (hP : IsPtolemaic d)
    (hM : MassBound d) :
    edgeSum G d ≤ 9 / 4 * (T.card : ℝ) - 1 / 10 ^ 6 * (betaTri T : ℝ) := by
  classical
  let bad : Finset (Finset V) := T.filter (fun Q => 1 / 10 ^ 6 < 9 / 4 - sQ d Q)
  let good : Finset (Finset V) := T.filter (fun Q => ¬ 1 / 10 ^ 6 < 9 / 4 - sQ d Q)
  have hsum_delta : ∑ Q ∈ T, (9 / 4 - sQ d Q) = 9 / 4 * (T.card : ℝ) - edgeSum G d := by
    rw [edgeSum_eq_sum_sQ hT d, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hbad_le : 1 / 10 ^ 6 * (bad.card : ℝ) ≤ 9 / 4 * (T.card : ℝ) - edgeSum G d := by
    rw [← hsum_delta]
    have hsub : bad ⊆ T := Finset.filter_subset _ _
    calc 1 / 10 ^ 6 * (bad.card : ℝ)
        = ∑ _Q ∈ bad, (1 / 10 ^ 6 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ Q ∈ bad, (9 / 4 - sQ d Q) :=
          Finset.sum_le_sum fun Q hQ => (Finset.mem_filter.mp hQ).2.le
      _ ≤ ∑ Q ∈ T, (9 / 4 - sQ d Q) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun Q hQ _ =>
            sub_nonneg.mpr (sQ_le_nine_fourths hT hd hM hQ)
  have hbeta_le : betaTri T ≤ bad.card := by
    by_cases hgood : good.Nonempty
    · obtain ⟨Q₀, hQ₀g⟩ := hgood
      have hQ₀T : Q₀ ∈ T := (Finset.mem_filter.mp hQ₀g).1
      have hδ₀ : 9 / 4 - sQ d Q₀ ≤ 1 / 10 ^ 6 := not_lt.mp (Finset.mem_filter.mp hQ₀g).2
      obtain ⟨π, hπ⟩ := exists_rainbow_good hT hd hP hM hQ₀T hδ₀
      calc betaTri T ≤ nonRainbowCount T π :=
            Finset.inf'_le (f := fun π : V → Fin 3 => nonRainbowCount T π) (Finset.mem_univ π)
        _ ≤ bad.card := by
            apply Finset.card_le_card
            intro Q hQ
            rw [Finset.mem_filter] at hQ ⊢
            refine ⟨hQ.1, ?_⟩
            by_contra hle
            exact hQ.2 (hπ Q hQ.1 (not_lt.mp hle))
    · rw [Finset.not_nonempty_iff_eq_empty] at hgood
      have hbad_eq : bad = T := by
        ext Q
        simp only [bad, Finset.mem_filter, and_iff_left_iff_imp]
        intro hQT
        by_contra hle
        have : Q ∈ good := Finset.mem_filter.mpr ⟨hQT, hle⟩
        rw [hgood] at this
        exact Finset.notMem_empty Q this
      rw [hbad_eq]
      calc betaTri T ≤ nonRainbowCount T (fun _ => 0) :=
            Finset.inf'_le (f := fun π : V → Fin 3 => nonRainbowCount T π) (Finset.mem_univ _)
        _ ≤ T.card := Finset.card_filter_le _ _
  have hbetaR : (betaTri T : ℝ) ≤ (bad.card : ℝ) := by exact_mod_cast hbeta_le
  linarith

/-- Uniform gap for `kappaP G` in terms of `betaTri T`: `kappaP G ≤ 9t/4 - 10⁻⁶ β(G)`. -/
theorem kappaP_le_sub_betaTri {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}
    (hT : IsTriangleDecomposition G T) :
    kappaP G ≤ 9 / 4 * (T.card : ℝ) - 1 / 10 ^ 6 * (betaTri T : ℝ) := by
  have hbeta_le_t : betaTri T ≤ T.card := by
    calc betaTri T ≤ nonRainbowCount T (fun _ => 0) :=
          Finset.inf'_le (f := fun π : V → Fin 3 => nonRainbowCount T π) (Finset.mem_univ _)
      _ ≤ T.card := Finset.card_filter_le _ _
  have hnonneg : 0 ≤ 9 / 4 * (T.card : ℝ) - 1 / 10 ^ 6 * (betaTri T : ℝ) := by
    have : (betaTri T : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hbeta_le_t
    linarith
  refine kappaOver_le_of G (fun d => IsPseudometric d ∧ IsPtolemaic d) (fun _ hd => hd.1) hnonneg ?_
  intro d ⟨hd, hP⟩
  rcases eq_or_lt_of_le (Cq_nonneg hd.nonneg) with hC0 | hCpos
  · have hd0 : ∀ u v, d u v = 0 := fun u v =>
      le_antisymm (by have := dist_le_Cq hd u v; linarith) (hd.nonneg u v)
    have hes : edgeSum G d = 0 := by
      rw [edgeSum]
      refine Finset.sum_eq_zero fun e _ => ?_
      induction e using Sym2.ind with
      | h u v => simp [hd0 u v, hd0 v u]
    rw [hes, ← hC0, mul_zero]
  · let d' : V → V → ℝ := fun u v => d u v / Cq d
    have hd' : IsPseudometric d' :=
      { self_eq_zero := fun u => by simp [d', hd.self_eq_zero]
        symm := fun u v => by simp [d', hd.symm u v]
        triangle := fun u v w => by
          dsimp only [d']
          rw [← add_div]
          exact div_le_div_of_nonneg_right (hd.triangle u v w) hCpos.le }
    have hP' : IsPtolemaic d' := fun a b c e => by
      dsimp only [d']
      have h1 := hP a b c e
      have hsq : 0 < Cq d * Cq d := mul_pos hCpos hCpos
      have h2 := div_le_div_of_nonneg_right h1 hsq.le
      simpa [div_mul_div_comm, add_div] using h2
    have hM' : MassBound d' := massBound_div hCpos le_rfl
    have hbound := edgeSum_le_of_betaTri hT hd' hP' hM'
    have hes : edgeSum G d' = edgeSum G d / Cq d := by
      rw [edgeSum, edgeSum, Finset.sum_div]
      refine Finset.sum_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | h u v => simp only [Sym2.lift_mk, d']; ring
    rw [hes, div_le_iff₀ hCpos] at hbound
    exact hbound

/-- If `¬ G.Colorable 3` and `IsTriangleDecomposition G T`, then `1 ≤ betaTri T`. -/
theorem one_le_betaTri_of_not_colorable {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset (Finset V)} (hT : IsTriangleDecomposition G T) (hnc : ¬ G.Colorable 3) :
    1 ≤ betaTri T := by
  by_contra h0
  have hb0 : betaTri T = 0 := by omega
  obtain ⟨π, -, hπ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun π : V → Fin 3 => nonRainbowCount T π)
  have hnr : nonRainbowCount T π = 0 := by rw [← hπ, ← hb0]; rfl
  rw [nonRainbowCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hnr
  apply hnc
  refine ⟨SimpleGraph.Coloring.mk π fun {u v} huv => ?_⟩
  obtain ⟨Q, ⟨hQT, huQ, hvQ⟩, -⟩ := hT.existsUnique u v huv
  have hrb : IsRainbow π Q := by
    have := hnr hQT
    push Not at this
    exact this
  exact hrb u huQ v hvQ huv.ne

end CapsetPaper.PartII.Colour

namespace CapsetPaper.PartII

open Colour

/-- **Lemma 8.26**. -/
theorem lemma_8_26 : Lemma_8_26 := by
  intro V _ _ G _ T hT d hd hP hC Q₀ hQ₀ Q₁ hQ₁ hδ₀ hδ₁
  exact two_triangles_le hT hd hP (massBound_of_Cq_eq_one hC) hQ₀ hQ₁ hδ₀.le hδ₁.le

end CapsetPaper.PartII
