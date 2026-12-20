module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-!
# Hoeffding's lemma and McDiarmid's bounded-differences inequality on finite Bernoulli cubes

Elementary, measure-theory-free formalization on `(ι → Bool)` with product Bernoulli weights
`bernWeight p x = ∏ i, (if x i then p else 1 - p)`:
* `hoeffding_bern`: `p * exp ((1 - p) * u) + (1 - p) * exp (-p * u) ≤ exp (u ^ 2 / 8)` for all
  `p ∈ [0, 1]` and `u ∈ ℝ` (via `deriv` and monotonicity on `(-∞, 0]` and `[0, ∞)`).
* `mcdiarmid_mgf`: induction on `m` gives
  `E[exp (t * (F - E[F]))] ≤ exp (t ^ 2 * (∑ i, c i ^ 2) / 8)`.
* `mcdiarmid_two_sided`: for any finite index type `ι`, any `F : (ι → Bool) → ℝ` with coordinate
  differences bounded by `c : ι → ℝ` (`0 < ∑ i, c i ^ 2`), and any `δ ≥ 0`,
  `Pr(|F - E[F]| > δ) ≤ 2 * exp (-2 * δ ^ 2 / ∑ i, c i ^ 2)`.
-/

@[expose] public section

namespace CapsetPaper.PartII.Random

open Finset

/-! ## Product Bernoulli expectation on `ι → Bool` -/

/-- Product Bernoulli weight `∏ i, (if x i then p else 1 - p)` on `ι → Bool`. -/
def bernWeight {ι : Type*} [Fintype ι] (p : ℝ) (x : ι → Bool) : ℝ :=
  ∏ i : ι, if x i then p else 1 - p

/-- Expectation `∑ x, bernWeight p x * f x` on `ι → Bool`. -/
def bernExp {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ x : ι → Bool, bernWeight p x * f x

theorem bernWeight_nonneg {ι : Type*} [Fintype ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : ι → Bool) : 0 ≤ bernWeight p x :=
  Finset.prod_nonneg fun i _ => by cases x i <;> simp <;> linarith

theorem sum_bernWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    ∑ x : ι → Bool, bernWeight p x = 1 := by
  unfold bernWeight
  rw [← Fintype.prod_sum (fun (_ : ι) (b : Bool) => if b then p else 1 - p)]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [Fintype.sum_bool]; simp

theorem bernExp_const {ι : Type*} [Fintype ι] [DecidableEq ι] (p c : ℝ) :
    bernExp p (fun _ : ι → Bool => c) = c := by
  unfold bernExp
  rw [← Finset.sum_mul, sum_bernWeight, one_mul]

theorem bernExp_add {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (f g : (ι → Bool) → ℝ) :
    bernExp p (fun x => f x + g x) = bernExp p f + bernExp p g := by
  unfold bernExp
  simp_rw [mul_add, Finset.sum_add_distrib]

theorem bernExp_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (f g : (ι → Bool) → ℝ) :
    bernExp p (fun x => f x - g x) = bernExp p f - bernExp p g := by
  unfold bernExp
  simp_rw [mul_sub, Finset.sum_sub_distrib]

theorem bernExp_mul_const {ι : Type*} [Fintype ι] [DecidableEq ι] (p c : ℝ) (f : (ι → Bool) → ℝ) :
    bernExp p (fun x => c * f x) = c * bernExp p f := by
  unfold bernExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

theorem bernExp_le_bernExp {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : (ι → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : bernExp p f ≤ bernExp p g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (bernWeight_nonneg hp0 hp1 x)

theorem bernExp_sum {ι α : Type*} [Fintype ι] [DecidableEq ι] (s : Finset α) (p : ℝ)
    (f : α → (ι → Bool) → ℝ) :
    bernExp p (fun x => ∑ a ∈ s, f a x) = ∑ a ∈ s, bernExp p (f a) := by
  unfold bernExp
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Indicator probability of a subset `S` of coordinates all being `true`. -/
theorem bernExp_prod_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (S : Finset ι) :
    bernExp p (fun x => if ∀ i ∈ S, x i = true then (1 : ℝ) else 0) = p ^ S.card := by
  unfold bernExp bernWeight
  have hterm : ∀ x : ι → Bool,
      (∏ i : ι, if x i then p else 1 - p) * (if ∀ i ∈ S, x i = true then (1 : ℝ) else 0) =
      ∏ i : ι, if i ∈ S then (if x i then p else 0) else (if x i then p else 1 - p) := by
    intro x
    by_cases hS : ∀ i ∈ S, x i = true
    · rw [ite_eq_left hS, mul_one]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · simp [hi, hS i hi]
      · simp [hi]
    · rw [ite_eq_right hS, mul_zero]
      push Not at hS
      obtain ⟨i₀, hi₀S, hxi₀⟩ := hS
      have hfalse : x i₀ = false := by cases h : x i₀ <;> simp_all
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀S, hfalse])).symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) =>
    if i ∈ S then (if b then p else 0) else (if b then p else 1 - p))]
  have hfac : ∀ i : ι,
      (∑ b : Bool, if i ∈ S then (if b then p else 0) else (if b then p else 1 - p)) =
      if i ∈ S then p else 1 := fun i => by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S <;> simp [hi]
  simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 2
  ext i; simp

/-! ## Hoeffding's lemma for a single Bernoulli random variable -/

theorem hoeffding_bern {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ℝ) :
    p * Real.exp ((1 - p) * u) + (1 - p) * Real.exp (-p * u) ≤ Real.exp (u ^ 2 / 8) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp; positivity
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
  · simp; positivity
  let h : ℝ → ℝ := fun t => 1 - p + p * Real.exp t
  have hh_pos : ∀ t : ℝ, 0 < h t := fun t => by
    dsimp only [h]; have := Real.exp_pos t; nlinarith
  let ψ : ℝ → ℝ := fun t => t ^ 2 / 8 + p * t - Real.log (h t)
  let ψ' : ℝ → ℝ := fun t => t / 4 + p - p * Real.exp t / h t
  have hderiv_ψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t => by
    have hd1 : HasDerivAt (fun x => x ^ 2 / 8) (t / 4) t := by
      have := (hasDerivAt_pow 2 t).div_const 8
      convert this using 1; ring
    have hd2 : HasDerivAt (fun x => p * x) p t := by
      simpa using (hasDerivAt_id t).const_mul p
    have hdh : HasDerivAt h (p * Real.exp t) t := by
      have := ((Real.hasDerivAt_exp t).const_mul p).const_add (1 - p)
      simpa [h] using this
    have hd3 : HasDerivAt (fun x => Real.log (h x)) (p * Real.exp t / h t) t :=
      hdh.log (hh_pos t).ne'
    exact (hd1.add hd2).sub hd3
  have hderiv_ψ' : ∀ t : ℝ, HasDerivAt ψ'
      (1 / 4 - p * Real.exp t * (1 - p) / (h t) ^ 2) t := fun t => by
    have hd1 : HasDerivAt (fun x => x / 4 + p) (1 / 4) t := by
      simpa using ((hasDerivAt_id t).div_const 4).add_const p
    have hnum : HasDerivAt (fun x => p * Real.exp x) (p * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul p
    have hdh : HasDerivAt h (p * Real.exp t) t := by
      have := ((Real.hasDerivAt_exp t).const_mul p).const_add (1 - p)
      simpa [h] using this
    have hquot := hnum.div hdh (hh_pos t).ne'
    convert hd1.sub hquot using 1
    dsimp only [h]; field_simp [(hh_pos t).ne']; ring
  have hψ'_mono : Monotone ψ' := by
    refine monotone_of_deriv_nonneg (fun t => (hderiv_ψ' t).differentiableAt) fun t => ?_
    rw [(hderiv_ψ' t).deriv]
    have hpos2 : 0 < (h t) ^ 2 := sq_pos_of_pos (hh_pos t)
    rw [sub_nonneg, div_le_iff₀ hpos2]
    dsimp only [h]
    nlinarith [sq_nonneg (1 - p - p * Real.exp t)]
  have hψ'0 : ψ' 0 = 0 := by dsimp only [ψ', h]; simp
  have hψ0 : ψ 0 = 0 := by dsimp only [ψ, h]; simp
  have hψ_nn : 0 ≤ ψ u := by
    by_cases hu : 0 ≤ u
    · have hmono : MonotoneOn ψ (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hderiv_ψ t).continuousAt.continuousWithinAt)
          (fun t _ => (hderiv_ψ t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hderiv_ψ t).deriv, ← hψ'0]
            exact hψ'_mono (le_of_lt (by simpa using ht)))
      rw [← hψ0]
      exact hmono (by simp) hu hu
    · push Not at hu
      have hanti : AntitoneOn ψ (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun t _ => (hderiv_ψ t).continuousAt.continuousWithinAt)
          (fun t _ => (hderiv_ψ t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hderiv_ψ t).deriv, ← hψ'0]
            exact hψ'_mono (le_of_lt (by simpa using ht)))
      rw [← hψ0]
      exact hanti hu.le (by simp) hu.le
  -- Exponentiate `log (h u) ≤ p * u + u ^ 2 / 8`
  have hlog : Real.log (h u) ≤ p * u + u ^ 2 / 8 := by dsimp only [ψ] at hψ_nn; linarith
  have hexp : h u ≤ Real.exp (p * u + u ^ 2 / 8) := by
    rw [← Real.exp_log (hh_pos u)]
    exact Real.exp_le_exp.mpr hlog
  have hmul := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (-p * u)).le
  rw [← Real.exp_add] at hmul
  have hL : Real.exp (-p * u) * h u = p * Real.exp ((1 - p) * u) + (1 - p) * Real.exp (-p * u) := by
    dsimp only [h]
    have h1 : Real.exp (-p * u) * Real.exp u = Real.exp ((1 - p) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-p * u) * (1 - p + p * Real.exp u)
        = p * (Real.exp (-p * u) * Real.exp u) + (1 - p) * Real.exp (-p * u) := by ring
      _ = p * Real.exp ((1 - p) * u) + (1 - p) * Real.exp (-p * u) := by rw [h1]
  have hR : -p * u + (p * u + u ^ 2 / 8) = u ^ 2 / 8 := by ring
  rw [hL, hR] at hmul
  exact hmul

/-- Two-point Hoeffding MGF bound: if `|a - b| ≤ c`, then
`p * exp(t * (a - (p*a + (1-p)*b))) + (1-p) * exp(t * (b - (p*a + (1-p)*b))) ≤ exp(t^2 * c^2 / 8)`. -/
theorem hoeffding_two_point {p a b c t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hdiff : |a - b| ≤ c) :
    p * Real.exp (t * (a - (p * a + (1 - p) * b))) +
      (1 - p) * Real.exp (t * (b - (p * a + (1 - p) * b))) ≤
      Real.exp (t ^ 2 * c ^ 2 / 8) := by
  have h1 : t * (a - (p * a + (1 - p) * b)) = (1 - p) * (t * (a - b)) := by ring
  have h2 : t * (b - (p * a + (1 - p) * b)) = -p * (t * (a - b)) := by ring
  rw [h1, h2]
  refine le_trans (hoeffding_bern hp0 hp1 (t * (a - b))) (Real.exp_le_exp.mpr ?_)
  have hsq : (a - b) ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs (a - b)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have hmul : (t * (a - b)) ^ 2 ≤ t ^ 2 * c ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left hsq (sq_nonneg t)
  linarith

/-! ## McDiarmid's MGF bound and tail inequality -/

theorem mcdiarmid_mgf_fin : ∀ (m : ℕ) {p : ℝ}, 0 ≤ p → p ≤ 1 →
    ∀ (F : (Fin m → Bool) → ℝ) (c : Fin m → ℝ),
      (∀ (x : Fin m → Bool) (i : Fin m),
        |F (Function.update x i true) - F (Function.update x i false)| ≤ c i) →
      ∀ t : ℝ,
        bernExp p (fun x => Real.exp (t * (F x - bernExp p F))) ≤
          Real.exp (t ^ 2 * (∑ i : Fin m, (c i) ^ 2) / 8)
  | 0, p, _, _, F, _, _, t => by
    have hconst : ∀ x : Fin 0 → Bool, F x = F Fin.elim0 :=
      fun x => congrArg F (funext fun i => Fin.elim0 i)
    have hexp : bernExp p F = F Fin.elim0 := by
      have : F = fun _ => F Fin.elim0 := funext hconst
      rw [this, bernExp_const]
    have hfun : (fun x : Fin 0 → Bool => Real.exp (t * (F x - bernExp p F))) = fun _ => 1 := by
      funext x; rw [hconst x, hexp, sub_self, mul_zero, Real.exp_zero]
    rw [hfun, bernExp_const]; simp
  | m + 1, p, hp0, hp1, F, c, hc, t => by
    let F_t : (Fin m → Bool) → ℝ := fun y => F (Fin.cons true y)
    let F_f : (Fin m → Bool) → ℝ := fun y => F (Fin.cons false y)
    let G : (Fin m → Bool) → ℝ := fun y => p * F_t y + (1 - p) * F_f y
    -- Split any `bernExp` on `Fin (m + 1) → Bool` into head + tail
    have hsplit : ∀ H : (Fin (m + 1) → Bool) → ℝ,
        bernExp p H = bernExp p (fun y : Fin m → Bool =>
          p * H (Fin.cons true y) + (1 - p) * H (Fin.cons false y)) := by
      intro H
      unfold bernExp
      let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
        { toFun := fun q => Fin.cons q.1 q.2
          invFun := fun x => (x 0, Fin.tail x)
          left_inv := fun ⟨b, y⟩ => by ext <;> simp
          right_inv := fun x => Fin.cons_self_tail x }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hwt : ∀ b : Bool, bernWeight p (Fin.cons b y) =
          (if b then p else 1 - p) * bernWeight p y := fun b => by
        unfold bernWeight
        rw [Fin.prod_univ_succ]
        simp
      simp only [e, Equiv.coe_fn_mk, hwt, ↓reduceIte, Bool.false_eq_true]
      ring
    have hEF : bernExp p F = bernExp p G := hsplit F
    have hG_bd : ∀ (y : Fin m → Bool) (i : Fin m),
        |G (Function.update y i true) - G (Function.update y i false)| ≤ c i.succ := by
      intro y i
      have hcons : ∀ b b' : Bool,
          (Fin.cons b (Function.update y i b') : Fin (m + 1) → Bool) =
            Function.update (Fin.cons b y : Fin (m + 1) → Bool) i.succ b' := by
        intro b b'; funext j
        refine Fin.cases ?_ ?_ j
        · simp [Function.update, (Fin.succ_ne_zero i).symm]
        · intro k
          by_cases hk : k = i
          · subst hk; simp [Function.update]
          · have hne : k.succ ≠ i.succ := fun h => hk (Fin.succ_injective _ h)
            simp [Function.update, hk, hne]
      have h1 : |F_t (Function.update y i true) - F_t (Function.update y i false)| ≤ c i.succ := by
        dsimp only [F_t]; rw [hcons, hcons]; exact hc (Fin.cons true y) i.succ
      have h2 : |F_f (Function.update y i true) - F_f (Function.update y i false)| ≤ c i.succ := by
        dsimp only [F_f]; rw [hcons, hcons]; exact hc (Fin.cons false y) i.succ
      have hdiff : G (Function.update y i true) - G (Function.update y i false) =
          p * (F_t (Function.update y i true) - F_t (Function.update y i false)) +
          (1 - p) * (F_f (Function.update y i true) - F_f (Function.update y i false)) := by
        dsimp only [G]; ring
      have h1p : 0 ≤ 1 - p := by linarith
      rw [hdiff]
      calc |p * (F_t (Function.update y i true) - F_t (Function.update y i false)) +
              (1 - p) * (F_f (Function.update y i true) - F_f (Function.update y i false))|
          ≤ |p * (F_t (Function.update y i true) - F_t (Function.update y i false))| +
              |(1 - p) * (F_f (Function.update y i true) - F_f (Function.update y i false))| :=
            abs_add_le _ _
        _ = p * |F_t (Function.update y i true) - F_t (Function.update y i false)| +
              (1 - p) * |F_f (Function.update y i true) - F_f (Function.update y i false)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg h1p]
        _ ≤ p * c i.succ + (1 - p) * c i.succ := by nlinarith
        _ = c i.succ := by ring
    have hpt : ∀ y : Fin m → Bool,
        p * Real.exp (t * (F_t y - bernExp p G)) + (1 - p) * Real.exp (t * (F_f y - bernExp p G)) ≤
          Real.exp (t ^ 2 * (c 0) ^ 2 / 8) * Real.exp (t * (G y - bernExp p G)) := by
      intro y
      have h0 : |F_t y - F_f y| ≤ c 0 := by
        have ht0 : Function.update (Fin.cons false y : Fin (m + 1) → Bool) 0 true =
            (Fin.cons true y : Fin (m + 1) → Bool) := by
          funext j; refine Fin.cases ?_ ?_ j <;> simp [Function.update]
        have hf0 : Function.update (Fin.cons false y : Fin (m + 1) → Bool) 0 false =
            (Fin.cons false y : Fin (m + 1) → Bool) := by
          funext j; refine Fin.cases ?_ ?_ j <;> simp [Function.update]
        have h := hc (Fin.cons false y) 0
        rw [ht0, hf0] at h
        exact h
      have hhoef := hoeffding_two_point (t := t) hp0 hp1 h0
      have hfac := mul_le_mul_of_nonneg_right hhoef (Real.exp_pos (t * (G y - bernExp p G))).le
      have hL : (p * Real.exp (t * (F_t y - G y)) + (1 - p) * Real.exp (t * (F_f y - G y))) *
            Real.exp (t * (G y - bernExp p G)) =
          p * Real.exp (t * (F_t y - bernExp p G)) +
            (1 - p) * Real.exp (t * (F_f y - bernExp p G)) := by
        have e1 : Real.exp (t * (F_t y - G y)) * Real.exp (t * (G y - bernExp p G)) =
            Real.exp (t * (F_t y - bernExp p G)) := by rw [← Real.exp_add]; congr 1; ring
        have e2 : Real.exp (t * (F_f y - G y)) * Real.exp (t * (G y - bernExp p G)) =
            Real.exp (t * (F_f y - bernExp p G)) := by rw [← Real.exp_add]; congr 1; ring
        calc (p * Real.exp (t * (F_t y - G y)) + (1 - p) * Real.exp (t * (F_f y - G y))) *
              Real.exp (t * (G y - bernExp p G))
            = p * (Real.exp (t * (F_t y - G y)) * Real.exp (t * (G y - bernExp p G))) +
              (1 - p) * (Real.exp (t * (F_f y - G y)) * Real.exp (t * (G y - bernExp p G))) := by ring
          _ = p * Real.exp (t * (F_t y - bernExp p G)) +
              (1 - p) * Real.exp (t * (F_f y - bernExp p G)) := by rw [e1, e2]
      dsimp only [G] at hL ⊢
      linarith
    have hIH := mcdiarmid_mgf_fin m hp0 hp1 G (fun i => c i.succ) hG_bd t
    rw [hsplit, hEF]
    calc bernExp p (fun y => p * Real.exp (t * (F_t y - bernExp p G)) +
            (1 - p) * Real.exp (t * (F_f y - bernExp p G)))
        ≤ bernExp p (fun y => Real.exp (t ^ 2 * (c 0) ^ 2 / 8) * Real.exp (t * (G y - bernExp p G))) :=
          bernExp_le_bernExp hp0 hp1 hpt
      _ = Real.exp (t ^ 2 * (c 0) ^ 2 / 8) * bernExp p (fun y => Real.exp (t * (G y - bernExp p G))) :=
          bernExp_mul_const _ _ _
      _ ≤ Real.exp (t ^ 2 * (c 0) ^ 2 / 8) * Real.exp (t ^ 2 * (∑ i : Fin m, (c i.succ) ^ 2) / 8) :=
          mul_le_mul_of_nonneg_left hIH (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 * (∑ i : Fin (m + 1), (c i) ^ 2) / 8) := by
          rw [← Real.exp_add, Fin.sum_univ_succ]; congr 1; ring

/-- General finite-index McDiarmid MGF bound on `ι → Bool`. -/
theorem mcdiarmid_mgf {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : (ι → Bool) → ℝ) (c : ι → ℝ)
    (hc : ∀ (x : ι → Bool) (i : ι),
      |F (Function.update x i true) - F (Function.update x i false)| ≤ c i) (t : ℝ) :
    bernExp p (fun x => Real.exp (t * (F x - bernExp p F))) ≤
      Real.exp (t ^ 2 * (∑ i : ι, (c i) ^ 2) / 8) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let eFun : (Fin (Fintype.card ι) → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  have hwt : ∀ y : Fin (Fintype.card ι) → Bool, bernWeight p (eFun y) = bernWeight p y := fun y => by
    unfold bernWeight
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun k _ => by simp [eFun]
  have hexp_eq : ∀ H : (ι → Bool) → ℝ, bernExp p H = bernExp p (fun y => H (eFun y)) := fun H => by
    unfold bernExp
    rw [← Equiv.sum_comp eFun]
    exact Finset.sum_congr rfl fun y _ => by rw [hwt y]
  have hc' : ∀ (y : Fin (Fintype.card ι) → Bool) (k : Fin (Fintype.card ι)),
      |F (eFun (Function.update y k true)) - F (eFun (Function.update y k false))| ≤ c (e k) := by
    intro y k
    have hupd : ∀ b : Bool, eFun (Function.update y k b) = Function.update (eFun y) (e k) b := by
      intro b; funext i
      by_cases hi : i = e k
      · subst hi; simp [eFun, Function.update]
      · have hne : e.symm i ≠ k := fun h => hi (by rw [← h, Equiv.apply_symm_apply])
        simp [eFun, Function.update, hi, hne]
    rw [hupd, hupd]; exact hc (eFun y) (e k)
  rw [hexp_eq (fun x => Real.exp (t * (F x - bernExp p F))), hexp_eq F]
  have hsum : ∑ k : Fin (Fintype.card ι), (c (e k)) ^ 2 = ∑ i : ι, (c i) ^ 2 :=
    Equiv.sum_comp e (fun i => (c i) ^ 2)
  rw [← hsum]
  exact mcdiarmid_mgf_fin (Fintype.card ι) hp0 hp1 (fun y => F (eFun y)) (fun k => c (e k)) hc' t

/-- One-sided McDiarmid upper tail inequality on `ι → Bool`. -/
theorem mcdiarmid_upper_tail {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : (ι → Bool) → ℝ) (c : ι → ℝ)
    (hc : ∀ (x : ι → Bool) (i : ι),
      |F (Function.update x i true) - F (Function.update x i false)| ≤ c i)
    {S δ : ℝ} (hS : 0 < S) (hS_ge : ∑ i : ι, (c i) ^ 2 ≤ S) (hδ : 0 ≤ δ) :
    (∑ x : ι → Bool, if δ < F x - bernExp p F then bernWeight p x else 0) ≤
      Real.exp (-2 * δ ^ 2 / S) := by
  let t : ℝ := 4 * δ / S
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hS.le
  have hmarkov : Real.exp (t * δ) *
      (∑ x : ι → Bool, if δ < F x - bernExp p F then bernWeight p x else 0) ≤
      bernExp p (fun x => Real.exp (t * (F x - bernExp p F))) := by
    rw [Finset.mul_sum]
    change (∑ x : ι → Bool, Real.exp (t * δ) * if δ < F x - bernExp p F then bernWeight p x else 0) ≤
      ∑ x : ι → Bool, bernWeight p x * Real.exp (t * (F x - bernExp p F))
    refine Finset.sum_le_sum fun x _ => ?_
    have hw := bernWeight_nonneg hp0 hp1 x
    by_cases hx : δ < F x - bernExp p F
    · rw [ite_eq_left hx, mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le ht0)) hw
    · rw [ite_eq_right hx, mul_zero]
      exact mul_nonneg hw (Real.exp_pos _).le
  have hmgf := mcdiarmid_mgf hp0 hp1 F c hc t
  have hmgf' : bernExp p (fun x => Real.exp (t * (F x - bernExp p F))) ≤
      Real.exp (t ^ 2 * S / 8) := by
    refine le_trans hmgf (Real.exp_le_exp.mpr ?_)
    have hmul : t ^ 2 * (∑ i : ι, (c i) ^ 2) ≤ t ^ 2 * S :=
      mul_le_mul_of_nonneg_left hS_ge (sq_nonneg t)
    linarith
  have hcomb : Real.exp (t * δ) *
      (∑ x : ι → Bool, if δ < F x - bernExp p F then bernWeight p x else 0) ≤
      Real.exp (t ^ 2 * S / 8) := le_trans hmarkov hmgf'
  have hdiv := (le_div_iff₀' (Real.exp_pos (t * δ))).mpr hcomb
  rw [← Real.exp_sub] at hdiv
  have hexp_eq : t ^ 2 * S / 8 - t * δ = -2 * δ ^ 2 / S := by
    dsimp only [t]; field_simp [hS.ne']; ring
  rwa [hexp_eq] at hdiv

/-- Two-sided McDiarmid bounded-differences inequality on `ι → Bool`. -/
theorem mcdiarmid_two_sided {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : (ι → Bool) → ℝ) (c : ι → ℝ)
    (hc : ∀ (x : ι → Bool) (i : ι),
      |F (Function.update x i true) - F (Function.update x i false)| ≤ c i)
    {S δ : ℝ} (hS : 0 < S) (hS_ge : ∑ i : ι, (c i) ^ 2 ≤ S) (hδ : 0 ≤ δ) :
    (∑ x : ι → Bool, if δ < |F x - bernExp p F| then bernWeight p x else 0) ≤
      2 * Real.exp (-2 * δ ^ 2 / S) := by
  have hup := mcdiarmid_upper_tail hp0 hp1 F c hc hS hS_ge hδ
  have hc_neg : ∀ (x : ι → Bool) (i : ι),
      |(-F (Function.update x i true)) - (-F (Function.update x i false))| ≤ c i := fun x i => by
    rw [show -F (Function.update x i true) - -F (Function.update x i false) =
      -(F (Function.update x i true) - F (Function.update x i false)) by ring, abs_neg]
    exact hc x i
  have hlo := mcdiarmid_upper_tail hp0 hp1 (fun x => -F x) c hc_neg hS hS_ge hδ
  have hEneg : bernExp p (fun x => -F x) = -bernExp p F := by
    have := bernExp_mul_const p (-1) F
    simpa using this
  rw [hEneg] at hlo
  have hsum_le : (∑ x : ι → Bool, if δ < |F x - bernExp p F| then bernWeight p x else 0) ≤
      (∑ x : ι → Bool, if δ < F x - bernExp p F then bernWeight p x else 0) +
      (∑ x : ι → Bool, if δ < -F x - -bernExp p F then bernWeight p x else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hw := bernWeight_nonneg hp0 hp1 x
    by_cases h1 : δ < F x - bernExp p F
    · have ha : δ < |F x - bernExp p F| := lt_of_lt_of_le h1 (le_abs_self _)
      simp only [ha, h1, ↓reduceIte]; split_ifs <;> linarith
    · by_cases h2 : δ < -F x - -bernExp p F
      · have ha : δ < |F x - bernExp p F| := by
          rw [← abs_neg]
          exact lt_of_lt_of_le (by linarith) (le_abs_self _)
        simp only [ha, h1, h2, ↓reduceIte]; linarith
      · have ha : ¬ δ < |F x - bernExp p F| := by
          intro habs
          rcases lt_abs.mp habs with h | h
          · exact h1 h
          · exact h2 (by linarith)
        simp only [ha, h1, h2, ↓reduceIte, add_zero, le_refl]
  linarith

end CapsetPaper.PartII.Random
