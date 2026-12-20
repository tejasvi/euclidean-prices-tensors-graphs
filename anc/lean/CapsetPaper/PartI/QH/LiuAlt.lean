import CapsetPaper.PartI.QH.QuadHeight
import CapsetPaper.Hyp.PartII
import CapsetPaper.PartI.Proof.Lemma2_1

/-!
# CAT(0) variance inequality and Liu's comparison altitude lemma (`lem:liualt`)

Source: Paper II v7 (`FINAL_8`), §7.6 (Lemma 7.6 = `lem:liualt`, after [Liu26, Lemma 4.2]; and the
CAT(0) variance inequality used in the proof of Theorem 7.4).

* `cat0_variance`: in a Hadamard space, for sites `x₁, …, x_k` and weights `a_i ≥ 0` with `∑ a_i = 1`,
  there is a point `y` (the barycenter) with `(∑ a_i d(x_i, y))² ≤ ∑ a_i d(x_i, y)² ≤
  (1/2) ∑_{i,j} a_i a_j d(x_i, x_j)²`.
* `quad_mass_of_H_zhou`: from `H_zhou K` (Theorem 8.3, `Cq(d_F) ≤ 1`), for any finite type `V` and
  nonnegative `b : V → ℝ`, `∑_{u,v} b_u b_v d_F(u, v) ≤ (1/2) (∑ b_u)²`.
* `liu_alt_explicit` and `liu_alt_14`: Lemma 7.6 (proved directly from the 3-point quadratic mass
  inequality and `cat0_stewart`), giving both the explicit Heron bound needed for Remark 7.9 and
  `y² ≤ 14 t (η + √(η t))`.
-/

namespace CapsetPaper.PartI.QH

open Set Filter Topology Finset CapsetPaper.Geom CapsetPaper.PartI

universe u

/-! ### CAT(0) variance inequality -/

theorem cauchy_schwarz_prob {k : ℕ} {a d : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) :
    (∑ i, a i * d i) ^ 2 ≤ ∑ i, a i * d i ^ 2 := by
  have hdiff : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, a i * a j * (d i - d j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (ha i) (ha j)) (sq_nonneg _)
  have hexp : (∑ i : Fin k, ∑ j : Fin k, a i * a j * (d i - d j) ^ 2) =
      2 * (∑ i, a i) * (∑ i, a i * d i ^ 2) - 2 * (∑ i, a i * d i) ^ 2 := by
    have h1 : ∀ i j : Fin k, a i * a j * (d i - d j) ^ 2 =
        a j * (a i * d i ^ 2) + a i * (a j * d j ^ 2) - 2 * ((a i * d i) * (a j * d j)) :=
      fun i j => by ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hexp, hsum] at hdiff
  linarith

/-- **CAT(0) variance inequality**: in a Hadamard space, the barycenter `y` of sites `x` with
probability weights `a` satisfies `(∑ a_i d(x_i, y))² ≤ ∑ a_i d(x_i, y)² ≤
(1/2) ∑_{i,j} a_i a_j d(x_i, x_j)²`. -/
theorem cat0_variance {Y : Type*} [MetricSpace Y] (hHad : IsHadamard Y) {k : ℕ} [NeZero k]
    (x : Fin k → Y) (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) :
    ∃ y : Y, (∑ i, a i * dist (x i) y) ^ 2 ≤ ∑ i, a i * dist (x i) y ^ 2 ∧
      ∑ i, a i * dist (x i) y ^ 2 ≤ (1 / 2) * ∑ i, ∑ j, a i * a j * dist (x i) (x j) ^ 2 := by
  have : Nonempty Y := ⟨x 0⟩
  have : CompleteSpace Y := hHad.2
  have hX : IsCAT0 Y := hHad.1
  set E : Y → ℝ := fun y => ∑ i, a i * dist (x i) y ^ 2 with hEdef
  have hE0 : ∀ y, 0 ≤ E y := fun y =>
    Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _)
  have hbdd : BddBelow (range E) := ⟨0, by rintro _ ⟨y, rfl⟩; exact hE0 y⟩
  set r := ⨅ y : Y, E y with hrdef
  have hr_le : ∀ y, r ≤ E y := fun y => ciInf_le hbdd y
  have hseq : ∀ n : ℕ, ∃ y : Y, E y < r + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact exists_lt_of_ciInf_lt (by linarith)
  choose yn hyn using hseq
  -- CN inequality at midpoints makes `(yn)` Cauchy
  have hmid : ∀ u v : Y, ∃ μ : Y, IsMidpoint μ u v := by
    intro u v
    obtain ⟨c, hc⟩ := hX.1 u v
    have hm : dist u v / 2 ∈ Icc (0 : ℝ) (dist u v) :=
      ⟨by positivity, by linarith [dist_nonneg (x := u) (y := v)]⟩
    exact ⟨c (dist u v / 2), hc.dist_start hm, by rw [hc.dist_end hm]; ring⟩
  have hclose : ∀ n m : ℕ, dist (yn n) (yn m) ^ 2 ≤ 2 / ((n : ℝ) + 1) + 2 / ((m : ℝ) + 1) := by
    intro n m
    obtain ⟨μ, hμ⟩ := hmid (yn n) (yn m)
    have hcn : E μ ≤ (1 / 2) * E (yn n) + (1 / 2) * E (yn m) - (1 / 4) * dist (yn n) (yn m) ^ 2 := by
      have h1 : ∀ i : Fin k, a i * dist (x i) μ ^ 2 ≤
          a i * ((1 / 2) * dist (x i) (yn n) ^ 2 + (1 / 2) * dist (x i) (yn m) ^ 2 -
            (1 / 4) * dist (yn n) (yn m) ^ 2) := fun i =>
        mul_le_mul_of_nonneg_left (by linarith [hX.2 (x i) (yn n) (yn m) μ hμ]) (ha i)
      have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
      have hrhs : (∑ i : Fin k, a i * ((1 / 2) * dist (x i) (yn n) ^ 2 +
          (1 / 2) * dist (x i) (yn m) ^ 2 - (1 / 4) * dist (yn n) (yn m) ^ 2)) =
          (1 / 2) * E (yn n) + (1 / 2) * E (yn m) - (1 / 4) * dist (yn n) (yn m) ^ 2 := by
        have h3 : ∀ i : Fin k, a i * ((1 / 2) * dist (x i) (yn n) ^ 2 +
            (1 / 2) * dist (x i) (yn m) ^ 2 - (1 / 4) * dist (yn n) (yn m) ^ 2) =
            (1 / 2) * (a i * dist (x i) (yn n) ^ 2) + (1 / 2) * (a i * dist (x i) (yn m) ^ 2) -
              (1 / 4) * dist (yn n) (yn m) ^ 2 * a i := fun i => by ring
        simp only [h3, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum,
          mul_one]
        rfl
      rw [hrhs] at h2
      exact h2
    have hrμ := hr_le μ
    have hn' := hyn n
    have hm' := hyn m
    have e1 : 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
    have e2 : 2 / ((m : ℝ) + 1) = 2 * (1 / ((m : ℝ) + 1)) := by ring
    rw [e1, e2]
    linarith
  have hcauchy : CauchySeq yn := by
    apply cauchySeq_of_le_tendsto_0 (fun N : ℕ => Real.sqrt (4 / ((N : ℝ) + 1)))
    · intro n m N hn hm
      apply Real.le_sqrt_of_sq_le
      have h1 : 2 / ((n : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)
      have h2 : 2 / ((m : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hm 1)
      have := hclose n m
      have e : 4 / ((N : ℝ) + 1) = 2 / ((N : ℝ) + 1) + 2 / ((N : ℝ) + 1) := by ring
      linarith
    · have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4)
      rw [mul_zero] at h
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h
      rw [Real.sqrt_zero] at h2
      exact h2.congr fun N => by simp only [Function.comp]; congr 1; ring
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hEcont : Continuous E :=
    continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_const.dist continuous_id).pow 2)
  have hEy_le : ∀ z : Y, E y ≤ E z := by
    intro z
    have hlim : Tendsto (fun n => E (yn n)) atTop (𝓝 (E y)) := (hEcont.tendsto y).comp hy
    have hEr : E y ≤ r := by
      have := le_of_tendsto_of_tendsto' hlim
        ((tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat)
        (fun n => (hyn n).le)
      rwa [add_zero] at this
    exact hEr.trans (hr_le z)
  -- Stewart along `[y, z]` gives `d(y, z)² ≤ E z - E y`
  have hvar : ∀ z : Y, dist y z ^ 2 ≤ E z - E y := by
    intro z
    obtain ⟨γ, hγ⟩ := hX.1 y z
    have hstep : ∀ t ∈ Ioc (0 : ℝ) 1, (1 - t) * dist y z ^ 2 ≤ E z - E y := by
      intro t ht
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have h1 : ∀ i : Fin k, a i * dist (x i) (γ (t * dist y z)) ^ 2 ≤
          a i * ((1 - t) * dist (x i) y ^ 2 + t * dist (x i) z ^ 2 - t * (1 - t) * dist y z ^ 2) :=
        fun i => mul_le_mul_of_nonneg_left (cat0_stewart Y hX y z (x i) γ hγ t htI) (ha i)
      have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
      have hrhs : (∑ i : Fin k, a i * ((1 - t) * dist (x i) y ^ 2 + t * dist (x i) z ^ 2 -
          t * (1 - t) * dist y z ^ 2)) =
          (1 - t) * E y + t * E z - t * (1 - t) * dist y z ^ 2 := by
        have h3 : ∀ i : Fin k, a i * ((1 - t) * dist (x i) y ^ 2 + t * dist (x i) z ^ 2 -
            t * (1 - t) * dist y z ^ 2) =
            (1 - t) * (a i * dist (x i) y ^ 2) + t * (a i * dist (x i) z ^ 2) -
              t * (1 - t) * dist y z ^ 2 * a i := fun i => by ring
        simp only [h3, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum,
          mul_one]
        rfl
      rw [hrhs] at h2
      have hmin := hEy_le (γ (t * dist y z))
      have h3 : t * ((1 - t) * dist y z ^ 2) ≤ t * (E z - E y) := by linarith
      exact le_of_mul_le_mul_left h3 ht.1
    apply le_of_forall_pos_le_add'
    intro ε hε
    by_cases hD0 : dist y z = 0
    · have := hstep 1 ⟨one_pos, le_rfl⟩
      rw [hD0] at this ⊢; linarith
    · have hD2 : 0 < dist y z ^ 2 := by positivity
      set t := min 1 (ε / dist y z ^ 2) with htdef
      have ht0 : 0 < t := lt_min one_pos (by positivity)
      have ht1 : t ≤ 1 := min_le_left _ _
      have htε : t * dist y z ^ 2 ≤ ε := by
        have := min_le_right 1 (ε / dist y z ^ 2)
        rw [← htdef] at this
        calc t * dist y z ^ 2 ≤ ε / dist y z ^ 2 * dist y z ^ 2 :=
              mul_le_mul_of_nonneg_right this hD2.le
          _ = ε := by field_simp
      have := hstep t ⟨ht0, ht1⟩
      linarith
  -- average over `z = x j`
  have havg : E y ≤ (1 / 2) * ∑ i, ∑ j, a i * a j * dist (x i) (x j) ^ 2 := by
    have h1 : ∀ j : Fin k, a j * dist (x j) y ^ 2 ≤ a j * (E (x j) - E y) := fun j => by
      rw [dist_comm (x j) y]
      exact mul_le_mul_of_nonneg_left (hvar (x j)) (ha j)
    have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
    have hrhs : (∑ j : Fin k, a j * (E (x j) - E y)) =
        (∑ i : Fin k, ∑ j : Fin k, a i * a j * dist (x i) (x j) ^ 2) - E y := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
      congr 1
      simp only [hEdef, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hrhs] at h2
    linarith
  exact ⟨y, cauchy_schwarz_prob ha hsum, havg⟩

/-! ### Quadratic mass inequality from `H_zhou` -/

/-- From `H_zhou K` (`Cq(d_F) ≤ 1`), `∑_{i,j} b_i b_j d_F(i, j) ≤ (1/2) (∑ b_i)²` for all
nonnegative `b`. -/
theorem quad_mass_of_H_zhou {K : Type u} [Field K] (hzhou : H_zhou K) {V : Type} [Fintype V]
    [DecidableEq V] (F : SpectralPoint K V) (b : V → ℝ) (hb : ∀ v, 0 ≤ b v) :
    ∑ u, ∑ v, b u * b v * F.d u v ≤ (1 / 2) * (∑ u, b u) ^ 2 := by
  set S := ∑ u, b u with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun u _ => hb u
  rcases eq_or_lt_of_le hS0 with h0 | hSpos
  · have hbz : ∀ u, b u = 0 := fun u =>
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hb v).1 h0.symm u (Finset.mem_univ u)
    simp [hbz]; positivity
  set w : V → ℝ := fun u => b u / S with hwdef
  have hw_mem : w ∈ PartII.probVec V := by
    refine ⟨fun u => div_nonneg (hb u) hSpos.le, ?_⟩
    rw [hwdef, ← Finset.sum_div, div_self hSpos.ne']
  have hbdd : BddAbove ((fun w' : V → ℝ => ∑ u, ∑ v, w' u * w' v * F.d u v) '' PartII.probVec V) := by
    refine ⟨∑ u : V, ∑ v : V, |F.d u v|, ?_⟩
    rintro _ ⟨w', ⟨hw0, hwsum⟩, rfl⟩
    have hw1 : ∀ u, w' u ≤ 1 := fun u => by
      have := Finset.single_le_sum (fun v _ => hw0 v) (Finset.mem_univ u)
      linarith
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    have h1 : w' u * w' v ≤ 1 := by nlinarith [hw0 u, hw0 v, hw1 u, hw1 v]
    calc w' u * w' v * F.d u v ≤ w' u * w' v * |F.d u v| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (hw0 u) (hw0 v))
      _ ≤ 1 * |F.d u v| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = |F.d u v| := one_mul _
  have hCq := (hzhou V F).1
  unfold PartII.Cq at hCq
  have hle : ∑ u, ∑ v, w u * w v * F.d u v ≤ 1 / 2 := by
    have := le_csSup hbdd ⟨w, hw_mem, rfl⟩
    linarith
  have hscale : ∑ u, ∑ v, b u * b v * F.d u v = S ^ 2 * ∑ u, ∑ v, w u * w v * F.d u v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hwdef]; field_simp
  rw [hscale]
  nlinarith

/-- Three-site specialization of the quadratic mass inequality. -/
theorem quad_mass_three {Y : Type*} [MetricSpace Y] {k : ℕ} {x : Fin k → Y}
    (hqm : ∀ b : Fin k → ℝ, (∀ i, 0 ≤ b i) →
      ∑ i, ∑ j, b i * b j * dist (x i) (x j) ≤ (1 / 2) * (∑ i, b i) ^ 2)
    (iA iB iX : Fin k) {wA wB wX : ℝ} (hA : 0 ≤ wA) (hB : 0 ≤ wB) (hX : 0 ≤ wX) :
    wA * wB * dist (x iA) (x iB) + wA * wX * dist (x iA) (x iX) + wB * wX * dist (x iB) (x iX) ≤
      (1 / 4) * (wA + wB + wX) ^ 2 := by
  classical
  set b : Fin k → ℝ := fun i =>
    (if i = iA then wA else 0) + (if i = iB then wB else 0) + (if i = iX then wX else 0) with hbdef
  have hb0 : ∀ i, 0 ≤ b i := fun i => by
    show 0 ≤ (if i = iA then wA else 0) + (if i = iB then wB else 0) + (if i = iX then wX else 0)
    split_ifs <;> linarith
  have hsum : ∑ i, b i = wA + wB + wX := by
    simp only [hbdef, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hq := hqm b hb0
  rw [hsum] at hq
  -- expand `∑_i ∑_j b_i b_j d(x_i, x_j)` using `d(x_i, x_i) = 0` and symmetry
  have hexp : ∑ i, ∑ j, b i * b j * dist (x i) (x j) =
      2 * (wA * wB * dist (x iA) (x iB) + wA * wX * dist (x iA) (x iX) +
        wB * wX * dist (x iB) (x iX)) := by
    have h1 : ∀ i : Fin k, ∑ j : Fin k, b j * dist (x i) (x j) =
        wA * dist (x i) (x iA) + wB * dist (x i) (x iB) + wX * dist (x i) (x iX) := by
      intro i
      simp only [hbdef, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    have h2 : ∑ i, ∑ j, b i * b j * dist (x i) (x j) =
        ∑ i, b i * (wA * dist (x i) (x iA) + wB * dist (x i) (x iB) + wX * dist (x i) (x iX)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← h1 i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h2]
    simp only [hbdef, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, dist_self, mul_zero, zero_add, add_zero]
    rw [dist_comm (x iB) (x iA), dist_comm (x iX) (x iA), dist_comm (x iX) (x iB)]
    ring
  linarith

/-! ### Lemma 7.6 (after [Liu26, Lemma 4.2]): explicit and `C_L = 14` forms -/

/-- **Lemma 7.6 (`lem:liualt`), explicit form** (used for both Theorem 7.4 and Remark 7.9):
for sites `A, B, x` in a CAT(0) space with `D = d(A, B) = 1 - η ≥ 1/2`, `D ≤ 1`, `p = d(A, x) ≤ D`,
`q = d(B, x) ≤ D`, and the 3-point quadratic mass inequality, putting `t = min p q`,
`s = (D² + p² - q²) / (2D)`, `y = √(p² - s²)`, `v = p - q`, `b = 1 - v² / D`:
* `0 ≤ s ≤ D` and `min s (D - s) ≤ t`;
* `d(x, γ c)² ≤ (c - s)² + y²` for `c ∈ [0, D]` along `γ = [A, B]`;
* `η ≤ b ≤ η + 4 t`, `p + q ≤ 1 + √(η b)` and
  `y² ≤ t (η + √(η b)) (2 - η + √(η b)) / D`. -/
theorem liu_alt_explicit {Y : Type*} [MetricSpace Y] (hX : IsCAT0 Y) {A B x : Y}
    (hDlo : 1 / 2 ≤ dist A B) (hDhi : dist A B ≤ 1)
    (hpD : dist A x ≤ dist A B) (hqD : dist B x ≤ dist A B)
    (hqm : ∀ wA wB wX : ℝ, 0 ≤ wA → 0 ≤ wB → 0 ≤ wX →
      wA * wB * dist A B + wA * wX * dist A x + wB * wX * dist B x ≤
        (1 / 4) * (wA + wB + wX) ^ 2) :
    let D := dist A B
    let η := 1 - D
    let p := dist A x
    let q := dist B x
    let t := min p q
    let s := (D ^ 2 + p ^ 2 - q ^ 2) / (2 * D)
    let y := Real.sqrt (p ^ 2 - s ^ 2)
    let b := 1 - (p - q) ^ 2 / D
    (0 ≤ s ∧ s ≤ D) ∧ min s (D - s) ≤ t ∧ 0 ≤ p ^ 2 - s ^ 2 ∧
      (∀ c ∈ Icc (0 : ℝ) D, dist x (geodPath A B c) ^ 2 ≤ (c - s) ^ 2 + y ^ 2) ∧
      (η ≤ b ∧ b ≤ η + 4 * t) ∧
      p + q ≤ 1 + Real.sqrt (η * b) ∧
      y ^ 2 ≤ t * (η + Real.sqrt (η * b)) * (2 - η + Real.sqrt (η * b)) / D := by
  intro D η p q t s y b
  have hDpos : 0 < D := by linarith
  have hη0 : 0 ≤ η := by linarith
  have hp0 : 0 ≤ p := dist_nonneg
  have hq0 : 0 ≤ q := dist_nonneg
  have ht0 : 0 ≤ t := le_min hp0 hq0
  -- triangle inequalities
  have htri1 : D ≤ p + q := by have := dist_triangle A x B; rw [dist_comm x B] at this; exact this
  have htri2 : p ≤ D + q := dist_triangle A B x
  have htri3 : q ≤ D + p := by have := dist_triangle B A x; rw [dist_comm B A] at this; exact this
  -- `0 ≤ s ≤ D` and `min s (D - s) ≤ t`
  have hs0 : 0 ≤ s := by
    rw [show s = (D ^ 2 + p ^ 2 - q ^ 2) / (2 * D) from rfl]
    apply div_nonneg _ (by positivity)
    nlinarith [sq_nonneg p]
  have hsD : s ≤ D := by
    rw [show s = (D ^ 2 + p ^ 2 - q ^ 2) / (2 * D) from rfl, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg q]
  have hsp : s ≤ p := by
    rw [show s = (D ^ 2 + p ^ 2 - q ^ 2) / (2 * D) from rfl, div_le_iff₀ (by positivity)]
    have : (D - p) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have hDsq : D - s ≤ q := by
    have : D - s = (D ^ 2 + q ^ 2 - p ^ 2) / (2 * D) := by dsimp only [s]; field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]
    have : (D - q) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have hmin : min s (D - s) ≤ t := le_min ((min_le_left _ _).trans hsp) ((min_le_right _ _).trans hDsq)
  -- Heron identity: `p² - s² = ((p + q)² - D²)(D² - (p - q)²) / (4 D²) ≥ 0`
  have hheron : p ^ 2 - s ^ 2 = ((p + q) ^ 2 - D ^ 2) * (D ^ 2 - (p - q) ^ 2) / (4 * D ^ 2) := by
    dsimp only [s]; field_simp; ring
  have hv_le : |p - q| ≤ D := abs_le.2 ⟨by linarith, by linarith⟩
  have hv2_le : (p - q) ^ 2 ≤ D ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv_le 2
  have hps0 : 0 ≤ p ^ 2 - s ^ 2 := by
    rw [hheron]
    apply div_nonneg (mul_nonneg _ (by linarith)) (by positivity)
    have : D ^ 2 ≤ (p + q) ^ 2 := pow_le_pow_left₀ hDpos.le htri1 2
    linarith
  have hysq : y ^ 2 = p ^ 2 - s ^ 2 := Real.sq_sqrt hps0
  -- CAT(0) comparison distance bound via `cat0_stewart`
  have hdist : ∀ c ∈ Icc (0 : ℝ) D, dist x (geodPath A B c) ^ 2 ≤ (c - s) ^ 2 + y ^ 2 := by
    intro c hc
    have hγ : IsGeodesicPath (geodPath A B) A B := geodPath_spec (hX.1 A B)
    have hlam : c / D ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hc.1 hDpos.le, (div_le_one hDpos).2 hc.2⟩
    have hst := cat0_stewart Y hX A B x (geodPath A B) hγ (c / D) hlam
    rw [div_mul_cancel₀ _ hDpos.ne'] at hst
    rw [dist_comm x A, dist_comm x B] at hst
    have hid : (1 - c / D) * p ^ 2 + c / D * q ^ 2 - c / D * (1 - c / D) * D ^ 2 =
        (c - s) ^ 2 + (p ^ 2 - s ^ 2) := by
      dsimp only [s]; field_simp; ring
    rw [hid, ← hysq] at hst
    exact hst
  -- bounds on `b = 1 - (p - q)² / D`
  have hb_lo : η ≤ b := by
    have : (p - q) ^ 2 / D ≤ D := (div_le_iff₀ hDpos).2 (by nlinarith)
    linarith
  have hb_hi : b ≤ η + 4 * t := by
    have h1 : D - |p - q| ≤ 2 * t := by
      rcases le_total p q with hpq | hqp
      · rw [abs_of_nonpos (by linarith), show t = p from min_eq_left hpq]; linarith
      · rw [abs_of_nonneg (by linarith), show t = q from min_eq_right hqp]; linarith
    have h2 : D ^ 2 - (p - q) ^ 2 ≤ 4 * D * t := by
      have : D ^ 2 - (p - q) ^ 2 = (D - |p - q|) * (D + |p - q|) := by rw [← sq_abs (p - q)]; ring
      rw [this]
      have h3 : 0 ≤ D - |p - q| := by linarith
      have h4 : D + |p - q| ≤ 2 * D := by linarith
      calc (D - |p - q|) * (D + |p - q|) ≤ (2 * t) * (2 * D) :=
            mul_le_mul h1 h4 (by positivity) (by positivity)
        _ = 4 * D * t := by ring
    have h3 : D - (p - q) ^ 2 / D ≤ 4 * t := by
      rw [show D - (p - q) ^ 2 / D = (D ^ 2 - (p - q) ^ 2) / D by field_simp, div_le_iff₀ hDpos]
      linarith
    linarith
  -- `p + q ≤ 1 + √(η b)`
  have hpq_le : p + q ≤ 1 + Real.sqrt (η * b) := by
    rcases eq_or_lt_of_le hη0 with hη0' | hηpos
    · -- `η = 0`, `D = 1`
      have hD1 : D = 1 := by linarith
      rw [← hη0', zero_mul, Real.sqrt_zero, add_zero]
      apply le_of_forall_pos_le_add'
      intro ε hε
      set θ := min 1 (2 * ε) with hθdef
      have hθ0 : 0 < θ := lt_min one_pos (by positivity)
      have hqm' : (1 / 2) * (1 / 2) * D + (1 / 2) * θ * p + (1 / 2) * θ * q ≤
          (1 / 4) * (1 / 2 + 1 / 2 + θ) ^ 2 :=
        hqm (1 / 2) (1 / 2) θ (by norm_num) (by norm_num) hθ0.le
      rw [hD1] at hqm'
      have h1 : θ * (p + q - 1) ≤ θ * (θ / 2) := by linarith
      have h2 : p + q - 1 ≤ θ / 2 := le_of_mul_le_mul_left h1 hθ0
      have h3 : θ / 2 ≤ ε := by linarith [min_le_right (1 : ℝ) (2 * ε)]
      linarith
    · have hbpos : 0 < b := lt_of_lt_of_le hηpos hb_lo
      set θ := Real.sqrt (η / b) with hθdef
      have hθ0 : 0 < θ := Real.sqrt_pos.2 (div_pos hηpos hbpos)
      have hθsq : θ ^ 2 = η / b := Real.sq_sqrt (div_nonneg hηpos.le hbpos.le)
      have hθ1 : θ ≤ 1 := Real.sqrt_le_one.2 ((div_le_one hbpos).2 hb_lo)
      set z := θ * (p - q) / D with hzdef
      have hzabs : |z| ≤ 1 := by
        rw [hzdef, abs_div, abs_mul, abs_of_pos hθ0, abs_of_pos hDpos, div_le_one hDpos]
        calc θ * |p - q| ≤ 1 * D := mul_le_mul hθ1 hv_le (abs_nonneg _) zero_le_one
          _ = D := one_mul D
      have hwA : 0 ≤ (1 + z) / 2 := by linarith [(abs_le.1 hzabs).1]
      have hwB : 0 ≤ (1 - z) / 2 := by linarith [(abs_le.1 hzabs).2]
      have hqm' : ((1 + z) / 2) * ((1 - z) / 2) * D + ((1 + z) / 2) * θ * p + ((1 - z) / 2) * θ * q ≤
          (1 / 4) * ((1 + z) / 2 + (1 - z) / 2 + θ) ^ 2 :=
        hqm ((1 + z) / 2) ((1 - z) / 2) θ hwA hwB hθ0.le
      have halg : 2 * θ * (p + q - 1) ≤ η + (θ ^ 2 + D * z ^ 2 - 2 * θ * z * (p - q)) := by
        linarith
      have hsimp : θ ^ 2 + D * z ^ 2 - 2 * θ * z * (p - q) = b * θ ^ 2 := by
        rw [hzdef]; dsimp only [b]; field_simp; ring
      rw [hsimp, hθsq, mul_div_cancel₀ _ hbpos.ne'] at halg
      have hmul : 2 * θ * (p + q - 1) ≤ 2 * θ * Real.sqrt (η * b) := by
        have h1 : θ * Real.sqrt (η * b) = η := by
          rw [hθdef, ← Real.sqrt_mul (div_nonneg hηpos.le hbpos.le),
            show η / b * (η * b) = η ^ 2 by field_simp, Real.sqrt_sq hηpos.le]
        linarith
      have := le_of_mul_le_mul_left hmul (by positivity : (0 : ℝ) < 2 * θ)
      linarith
  -- explicit Heron bound
  have hy_exp : y ^ 2 ≤ t * (η + Real.sqrt (η * b)) * (2 - η + Real.sqrt (η * b)) / D := by
    rw [hysq, hheron]
    have hD2v : D ^ 2 - (p - q) ^ 2 ≤ 4 * D * t := by
      have h1 : D - |p - q| ≤ 2 * t := by
        rcases le_total p q with hpq | hqp
        · rw [abs_of_nonpos (by linarith), show t = p from min_eq_left hpq]; linarith
        · rw [abs_of_nonneg (by linarith), show t = q from min_eq_right hqp]; linarith
      have : D ^ 2 - (p - q) ^ 2 = (D - |p - q|) * (D + |p - q|) := by rw [← sq_abs (p - q)]; ring
      rw [this]
      calc (D - |p - q|) * (D + |p - q|) ≤ (2 * t) * (2 * D) :=
            mul_le_mul h1 (by linarith) (by positivity) (by positivity)
        _ = 4 * D * t := by ring
    have h1 : 0 ≤ (p + q) ^ 2 - D ^ 2 := by
      have : D ^ 2 ≤ (p + q) ^ 2 := pow_le_pow_left₀ hDpos.le htri1 2
      linarith
    have h2 : (p + q) ^ 2 - D ^ 2 ≤ (η + Real.sqrt (η * b)) * (2 - η + Real.sqrt (η * b)) := by
      have hfac : (p + q) ^ 2 - D ^ 2 = (p + q - D) * (p + q + D) := by ring
      rw [hfac]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have h2η : 0 ≤ 2 - η + Real.sqrt (η * b) := by linarith [Real.sqrt_nonneg (η * b)]
    have hnum : ((p + q) ^ 2 - D ^ 2) * (D ^ 2 - (p - q) ^ 2) ≤
        ((η + Real.sqrt (η * b)) * (2 - η + Real.sqrt (η * b))) * (4 * D * t) :=
      mul_le_mul h2 hD2v (by linarith) (mul_nonneg (by positivity) h2η)
    calc ((p + q) ^ 2 - D ^ 2) * (D ^ 2 - (p - q) ^ 2) / (4 * D ^ 2)
        ≤ ((η + Real.sqrt (η * b)) * (2 - η + Real.sqrt (η * b))) * (4 * D * t) / (4 * D ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = t * (η + Real.sqrt (η * b)) * (2 - η + Real.sqrt (η * b)) / D := by field_simp
  exact ⟨⟨hs0, hsD⟩, hmin, hps0, hdist, ⟨hb_lo, hb_hi⟩, hpq_le, hy_exp⟩

/-- **Lemma 7.6 (`lem:liualt`) with `C_L = 14`**: `y² ≤ 14 t (η + √(η t))`. -/
theorem liu_alt_14 {Y : Type*} [MetricSpace Y] (hX : IsCAT0 Y) {A B x : Y}
    (hDlo : 1 / 2 ≤ dist A B) (hDhi : dist A B ≤ 1)
    (hpD : dist A x ≤ dist A B) (hqD : dist B x ≤ dist A B)
    (hqm : ∀ wA wB wX : ℝ, 0 ≤ wA → 0 ≤ wB → 0 ≤ wX →
      wA * wB * dist A B + wA * wX * dist A x + wB * wX * dist B x ≤
        (1 / 4) * (wA + wB + wX) ^ 2) :
    let D := dist A B
    let η := 1 - D
    let p := dist A x
    let q := dist B x
    let t := min p q
    let s := (D ^ 2 + p ^ 2 - q ^ 2) / (2 * D)
    let y := Real.sqrt (p ^ 2 - s ^ 2)
    y ^ 2 ≤ 14 * t * (η + Real.sqrt (η * t)) := by
  intro D η p q t s y
  obtain ⟨-, -, -, -, ⟨hb_lo, hb_hi⟩, -, hy_exp⟩ :=
    liu_alt_explicit hX hDlo hDhi hpD hqD hqm
  set b := 1 - (p - q) ^ 2 / D
  have hDpos : 0 < D := by linarith
  have hη0 : 0 ≤ η := by linarith
  have ht0 : 0 ≤ t := le_min dist_nonneg dist_nonneg
  have hb1 : b ≤ 1 := by
    have : 0 ≤ (p - q) ^ 2 / D := by positivity
    linarith
  have hrt1 : Real.sqrt (η * b) ≤ 1 :=
    Real.sqrt_le_one.2 (by nlinarith)
  have hrt_le : Real.sqrt (η * b) ≤ η + 2 * Real.sqrt (η * t) := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    have h1 : η * b ≤ η * (η + 4 * t) := mul_le_mul_of_nonneg_left hb_hi hη0
    have h2 : (η + 2 * Real.sqrt (η * t)) ^ 2 = η ^ 2 + 4 * η * Real.sqrt (η * t) + 4 * (η * t) := by
      have : Real.sqrt (η * t) ^ 2 = η * t := Real.sq_sqrt (mul_nonneg hη0 ht0)
      nlinarith
    have h3 : 0 ≤ 4 * η * Real.sqrt (η * t) := by positivity
    nlinarith
  have hfac1 : η + Real.sqrt (η * b) ≤ 2 * (η + Real.sqrt (η * t)) := by linarith
  have hfac2 : 2 - η + Real.sqrt (η * b) ≤ 3 := by linarith
  have hnum : t * (η + Real.sqrt (η * b)) * (2 - η + Real.sqrt (η * b)) ≤
      t * (2 * (η + Real.sqrt (η * t))) * 3 := by
    have h1 : t * (η + Real.sqrt (η * b)) ≤ t * (2 * (η + Real.sqrt (η * t))) :=
      mul_le_mul_of_nonneg_left hfac1 ht0
    have h2η : 0 ≤ 2 - η + Real.sqrt (η * b) := by linarith [Real.sqrt_nonneg (η * b)]
    exact mul_le_mul h1 hfac2 h2η (by positivity)
  have hdiv : t * (η + Real.sqrt (η * b)) * (2 - η + Real.sqrt (η * b)) / D ≤
      t * (2 * (η + Real.sqrt (η * t))) * 3 / (1 / 2) := by
    calc t * (η + Real.sqrt (η * b)) * (2 - η + Real.sqrt (η * b)) / D
        ≤ t * (2 * (η + Real.sqrt (η * t))) * 3 / D := div_le_div_of_nonneg_right hnum hDpos.le
      _ ≤ t * (2 * (η + Real.sqrt (η * t))) * 3 / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hDlo
  have h12 : t * (2 * (η + Real.sqrt (η * t))) * 3 / (1 / 2) = 12 * t * (η + Real.sqrt (η * t)) := by
    ring
  have h14 : 12 * t * (η + Real.sqrt (η * t)) ≤ 14 * t * (η + Real.sqrt (η * t)) := by
    have : 0 ≤ t * (η + Real.sqrt (η * t)) := by positivity
    linarith
  linarith

end CapsetPaper.PartI.QH
