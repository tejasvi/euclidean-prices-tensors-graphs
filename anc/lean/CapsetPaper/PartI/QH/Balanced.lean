import CapsetPaper.PartI.QH.BalancedGeo
import CapsetPaper.PartI.Euclid.EuclidPoint
import CapsetPaper.PartI.Proof.Concise
import CapsetPaper.Tensor.Group
import CapsetPaper.Tensor.Strassen.Main

/-!
# Theorem 7.4 (Nearly balanced formats) and Corollary 7.5 (Zhou's Problem 8.3)

Source: Paper II v7 (`FINAL_8`), §7.6 (`thm:balanced`, `cor:oddcubic`).

* `formatWeight n`, `formatWeights n`, `formatSup K n` (`U_K(n₁, …, n_k)`), `oddCubicExp K m`
  (`σ_{2m+1}(K)`).
* `spectral_realize_hadamard`: realizes any spectral point `F : SpectralPoint K (Fin k)` in a
  Hadamard spectral space `(Y, P)` with `d(x_i, x_j) = F.d i j ≤ 1`, `δ(x_i, x_j, x_l) ≤ 1`,
  quadratic mass inequality from `H_zhou K`, and the moving bound `log₂ F(T) ≤ ∑ log₂|T.idx i| d(x_i, y)`.
* `thm74_balanced` (**Theorem 7.4**): assuming `(H1)` (at `K` and `AlgebraicClosure K`), `(H2)`,
  `(H3)`, `(H5)`, `(H6)`, `(H9)`, `(H10)` and `H_zhou K` (Theorem 8.3, named `(H14)` in
  `Hyp/PartII.lean`; Lemma 7.6 is proved from `H_zhou K` rather than assumed), there exist absolute
  `δ₀ > 0` and `C` (proved with witnesses `δ₀ = 10⁻⁶`, `C = 140`) such that for every field `K`,
  every `k ≥ 2` and every format `(n₁, …, n_k)` with `n_i ≥ 1`, `W = ∑ log₂ n_i > 0` and
  `0 < δ ≤ δ₀`, `log₂ U_K(n) / W ≤ Kb + C δ²` with `Kb = 1/2 - δ` (and the direct bound for every
  tensor in the format).
* `cor75_oddcubic_upper`, `cor75_oddcubic_lower`, `cor75_oddcubic` (**Corollary 7.5**): under the
  same hypotheses (`(H1)`–`(H3)`, `(H5)`, `(H6)`, `(H9)`, `(H10)` and `H_zhou K`), for `m ≥ m₀`,
  `σ_{2m+1}(K) ≤ m + 2/(g₀ m) < m + 3.1/m`; assuming also `(H4)`, `(H7)` and `(H11)`,
  `m² / √(m² - 1/4) ≤ σ_{2m+1}(K)` for every `m ≥ 1`.
-/

namespace CapsetPaper.PartI.QH

open Set Finset CapsetPaper.Geom CapsetPaper.PartI CapsetPaper.Tensor

universe u

/-! ### Format definitions and `σ_{2m+1}(K)` -/

/-- Total logarithmic dimension `W = ∑_i log₂ n_i` of a format `n : Fin k → ℕ`. -/
noncomputable def formatWeight {k : ℕ} (n : Fin k → ℕ) : ℝ :=
  ∑ i, Real.logb 2 (n i : ℝ)

/-- Normalized logarithmic dimensions `a_i = log₂ n_i / W`. -/
noncomputable def formatWeights {k : ℕ} (n : Fin k → ℕ) : Fin k → ℝ :=
  fun i => Real.logb 2 (n i : ℝ) / formatWeight n

/-- `U_K(n₁, …, n_k)`: the supremum of asymptotic ranks of `k`-tensors over `K` in format `n`. -/
noncomputable def formatSup (K : Type u) [Field K] {k : ℕ} (n : Fin k → ℕ) : ℝ :=
  sSup {r : ℝ | ∃ c : ((i : Fin k) → Fin (n i)) → K, r = (Tensor.ofArray n c).asymptoticRank}

/-- `σ_{2m+1}(K)`: the supremum of `log_n R̃(T)` over all `n ≥ 2` and all nonzero `(2m+1)`-tensors
over `K` with local dimensions at most `n` ([Zhou26b, Definition 3.26]). -/
noncomputable def oddCubicExp (K : Type u) [Field K] (m : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ), 2 ≤ n ∧ ∃ (d : Fin (2 * m + 1) → ℕ), (∀ i, d i ≤ n) ∧
    ∃ c : ((i : Fin (2 * m + 1)) → Fin (d i)) → K,
      (Tensor.ofArray d c).Nonzero ∧
      r = Real.logb (n : ℝ) (Tensor.ofArray d c).asymptoticRank}

theorem formatWeights_nonneg {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 1 ≤ n i)
    (hW : 0 < formatWeight n) (i : Fin k) : 0 ≤ formatWeights n i := by
  unfold formatWeights
  exact div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn i)) hW.le

theorem formatWeights_sum {k : ℕ} {n : Fin k → ℕ} (hW : 0 < formatWeight n) :
    ∑ i, formatWeights n i = 1 := by
  unfold formatWeights
  rw [← Finset.sum_div]
  exact div_self hW.ne'

theorem exists_nonzero_ofArray (K : Type u) [Field K] {k : ℕ} {n : Fin k → ℕ}
    (hn : ∀ i, 1 ≤ n i) :
    ∃ c : ((i : Fin k) → Fin (n i)) → K, (Tensor.ofArray n c).Nonzero := by
  classical
  let z : (i : Fin k) → Fin (n i) := fun i => ⟨0, by have := hn i; omega⟩
  refine ⟨fun g => if g = z then 1 else 0, z, ?_⟩
  show (if z = z then (1 : K) else 0) ≠ 0
  simp

theorem one_le_formatSup_of_bdd {K : Type u} [Field K] {k : ℕ} [NeZero k] {n : Fin k → ℕ} (hn : ∀ i, 1 ≤ n i)
    (hbdd : BddAbove {r : ℝ | ∃ c : ((i : Fin k) → Fin (n i)) → K,
      r = (Tensor.ofArray n c).asymptoticRank}) :
    1 ≤ formatSup K n := by
  obtain ⟨c, hc⟩ := exists_nonzero_ofArray K hn
  exact (one_le_asymptoticRank hc).trans (le_csSup hbdd ⟨c, rfl⟩)

/-! ### Realizing a spectral point in a Hadamard spectral space -/

theorem spectralPoint_group_id_eq {K : Type u} [Field K] {J : Type} [Fintype J] [DecidableEq J]
    (F : SpectralPoint K J) (T : Tensor K J) : F (T.group id) = F T :=
  le_antisymm (F.mono' _ _ (group_id_le T)) (F.mono' _ _ (le_group_id T))

/-- Realize a spectral point `F` on `Fin k` (`k ≥ 1`) in a Hadamard spectral space `(Y, P)`, with
pairwise distances `= F.d ≤ 1`, triple prices `≤ 1`, quadratic mass inequality from `H_zhou K`,
and the moving bound `log₂ F(T) ≤ ∑ log₂|T.idx i| · d(x_i, y)`. -/
theorem spectral_realize_hadamard {K : Type u} [Field K] (hcalc : H_calc K) (hgeod : H_geod K)
    (hcat : H_cat K) (hzhou : H_zhou K) {k : ℕ} [NeZero k] (F : SpectralPoint K (Fin k)) :
    ∃ (Y : Type) (_ : MetricSpace Y) (P : SpectralSpace K Y) (x : Fin k → Y),
      IsHadamard Y ∧
      (∀ i j, dist (x i) (x j) = F.d i j) ∧
      (∀ i j, dist (x i) (x j) ≤ 1) ∧
      (∀ i j l, δ3 P ![x i, x j, x l] ≤ 1) ∧
      (∀ b : Fin k → ℝ, (∀ i, 0 ≤ b i) →
        ∑ i, ∑ j, b i * b j * dist (x i) (x j) ≤ (1 / 2) * (∑ i, b i) ^ 2) ∧
      (∀ T : Tensor K (Fin k), T.Nonzero → ∀ y : Y,
        Real.logb 2 (F T : ℝ) ≤ ∑ i, Real.logb 2 (Fintype.card (T.idx i) : ℝ) * dist (x i) y) := by
  obtain ⟨Q, _, PQ, π, -, hπd, hπp⟩ := hcalc.2.2.2 (Fin k) F
  obtain ⟨Y, _, P, e, hYc, hYu, he, hep⟩ := hgeod.1 Q PQ
  have hY : IsCAT0 Y := hcat Y ⟨P⟩ hYc hYu.1
  have hHad : IsHadamard Y := ⟨hY, hYc⟩
  set x : Fin k → Y := fun i => e (π i) with hxdef
  have hdx : ∀ i j, dist (x i) (x j) = F.d i j := fun i j => by
    rw [hxdef, he.dist_eq, hπd]
  have hF_unit : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → Fin k),
      (F ((Tensor.unit 2 : Tensor K ι).group q) : ℝ) ≤ 2 := by
    intro ι _ _ q
    have h1 := F.mono' _ _ (group_unit_le_unit (K := K) q 2)
    have h2 : (F (Tensor.unit 2 : Tensor K (Fin k)) : ℝ) = 2 := by
      have := F.map_unit' 2; exact_mod_cast this
    have h3 : ((F ((Tensor.unit 2 : Tensor K ι).group q) : NNReal) : ℝ) ≤
        ((F (Tensor.unit 2 : Tensor K (Fin k)) : NNReal) : ℝ) := by exact_mod_cast h1
    linarith
  have hprice_x : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Tensor K ι), T.Nonzero →
      ∀ q : ι → Fin k, P.price T (x ∘ q) = F.priceAt T q := by
    intro ι _ _ T hT q
    have h1 := hep ι T hT (π ∘ q)
    have h2 := hπp ι T hT q
    show P.price T (e ∘ (π ∘ q)) = F.priceAt T q
    rw [h1, h2]
  have hδ3 : ∀ i j l, δ3 P ![x i, x j, x l] ≤ 1 := by
    intro i j l
    have heq : ![x i, x j, x l] = x ∘ ![i, j, l] := by funext m; fin_cases m <;> rfl
    show P.price (Tensor.unit 2 : Tensor K (Fin 3)) ![x i, x j, x l] ≤ 1
    rw [heq, hprice_x (Fin 3) (Tensor.unit 2) (unit2_nonzero K) ![i, j, l]]
    unfold SpectralPoint.priceAt SpectralPoint.price
    have hle := hF_unit (Fin 3) ![i, j, l]
    rcases eq_or_lt_of_le (NNReal.coe_nonneg (F ((Tensor.unit 2 : Tensor K (Fin 3)).group ![i, j, l])))
      with h0 | hpos
    · rw [← h0, Real.logb_zero]; norm_num
    · calc Real.logb 2 (F ((Tensor.unit 2 : Tensor K (Fin 3)).group ![i, j, l]) : ℝ)
          ≤ Real.logb 2 2 := Real.logb_le_logb_of_le (by norm_num) hpos hle
        _ = 1 := Real.logb_self_eq_one one_lt_two
  have hd1 : ∀ i j, dist (x i) (x j) ≤ 1 := fun i j =>
    (Euclid.dist_le_delta3 P ![x i, x j, x j] 0 1).trans (hδ3 i j j)
  have hqm : ∀ b : Fin k → ℝ, (∀ i, 0 ≤ b i) →
      ∑ i, ∑ j, b i * b j * dist (x i) (x j) ≤ (1 / 2) * (∑ i, b i) ^ 2 := fun b hb => by
    simp_rw [hdx]
    exact quad_mass_of_H_zhou hzhou F b hb
  have hmove : ∀ T : Tensor K (Fin k), T.Nonzero → ∀ y : Y,
      Real.logb 2 (F T : ℝ) ≤ ∑ i, Real.logb 2 (Fintype.card (T.idx i) : ℝ) * dist (x i) y := by
    intro T hT y
    have hpm := price_move_le hcalc.2.1 P T hT x (fun _ => y)
    have hsite : P.price T (fun _ => y) = 0 := P.price_site (Fin k) T (fun _ => y) hT (fun _ _ => rfl)
    have hpx : P.price T x = Real.logb 2 (F T : ℝ) := by
      have h1 := hprice_x (Fin k) T hT id
      rw [show x ∘ id = x from rfl] at h1
      rw [h1, SpectralPoint.priceAt, SpectralPoint.price, spectralPoint_group_id_eq]
    rw [hsite, sub_zero, hpx] at hpm
    have h1 := (le_abs_self _).trans hpm
    calc Real.logb 2 (F T : ℝ) ≤ ∑ i, dist (x i) y * Real.logb 2 (Fintype.card (T.idx i) : ℝ) := h1
      _ = ∑ i, Real.logb 2 (Fintype.card (T.idx i) : ℝ) * dist (x i) y :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
  exact ⟨Y, inferInstance, P, x, hHad, hdx, hd1, hδ3, hqm, hmove⟩

/-- Bridge from an `inf_y H(y) ≤ B` bound on every Hadamard spectral realization to asymptotic rank
of every tensor in format `n` (via Strassen duality). -/
theorem asymptoticRank_le_of_infH {K : Type u} [Field K] (hcalc : H_calc K) (hgeod : H_geod K)
    (hcat : H_cat K) (hzhou : H_zhou K) {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ}
    (hW : 0 < formatWeight n) {B : ℝ}
    (hinf : ∀ (Y : Type) [MetricSpace Y] (P : SpectralSpace K Y), IsHadamard Y →
      ∀ x : Fin k → Y, (∀ i j, dist (x i) (x j) ≤ 1) →
      (∀ i j l, δ3 P ![x i, x j, x l] ≤ 1) →
      (∀ b : Fin k → ℝ, (∀ i, 0 ≤ b i) →
        ∑ i, ∑ j, b i * b j * dist (x i) (x j) ≤ (1 / 2) * (∑ i, b i) ^ 2) →
      ∃ y : Y, ∑ i, formatWeights n i * dist (x i) y ≤ B)
    (T : Tensor K (Fin k)) (hTdim : ∀ i, Fintype.card (T.idx i) ≤ n i) :
    T.asymptoticRank ≤ (2 : ℝ) ^ (formatWeight n * B) := by
  have : NeZero k := ⟨by omega⟩
  by_cases hT : T.Nonzero
  · have hcardk : 2 ≤ Fintype.card (Fin k) := by rw [Fintype.card_fin]; exact hk
    obtain ⟨⟨F, hFT⟩, -⟩ := strassenDuality K (Fin k) hcardk T
    obtain ⟨Y, _, P, x, hHad, -, hd1, hδ3, hqm, hmove⟩ :=
      spectral_realize_hadamard hcalc hgeod hcat hzhou F
    obtain ⟨y, hy⟩ := hinf Y P hHad x hd1 hδ3 hqm
    have hlog : Real.logb 2 T.asymptoticRank ≤ formatWeight n * B := by
      have h1 : Real.logb 2 (F T : ℝ) ≤ ∑ i, Real.logb 2 (Fintype.card (T.idx i) : ℝ) * dist (x i) y :=
        hmove T hT y
      have h2 : ∑ i, Real.logb 2 (Fintype.card (T.idx i) : ℝ) * dist (x i) y ≤
          ∑ i, Real.logb 2 (n i : ℝ) * dist (x i) y := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ dist_nonneg
        obtain ⟨g, -⟩ := hT
        have hpos : (0 : ℝ) < (Fintype.card (T.idx i) : ℝ) := by
          exact_mod_cast Fintype.card_pos_iff.2 ⟨g i⟩
        exact Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast hTdim i)
      have h3 : ∑ i, Real.logb 2 (n i : ℝ) * dist (x i) y =
          formatWeight n * ∑ i, formatWeights n i * dist (x i) y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold formatWeights
        rw [← mul_assoc, mul_div_cancel₀ _ hW.ne']
      rw [← hFT]
      calc Real.logb 2 (F T : ℝ) ≤ formatWeight n * ∑ i, formatWeights n i * dist (x i) y := by linarith
        _ ≤ formatWeight n * B := mul_le_mul_of_nonneg_left hy hW.le
    have hpos : 0 < T.asymptoticRank := lt_of_lt_of_le zero_lt_one (one_le_asymptoticRank hT)
    calc T.asymptoticRank = (2 : ℝ) ^ Real.logb 2 T.asymptoticRank :=
          (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
      _ ≤ (2 : ℝ) ^ (formatWeight n * B) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
  · -- zero tensor has asymptotic rank `0 ≤ 2 ^ _`
    have h0 : T.asymptoticRank = 0 := by
      have hle : T ≤ (Tensor.unit 0 : Tensor K (Fin k)) := by
        refine ⟨fun _ _ => Fin.elim0, fun i => ?_⟩
        have hTi : T.coeff i = 0 := by
          by_contra hne; exact hT ⟨i, hne⟩
        rw [hTi]; exact (Finset.sum_eq_zero fun g _ => Fin.elim0 (g 0)).symm
      have h1 : T.asymptoticRank ≤ (Tensor.unit 0 : Tensor K (Fin k)).asymptoticRank :=
        asymptoticRank_mono hle
      have h2 : (Tensor.unit 0 : Tensor K (Fin k)).asymptoticRank = 0 := by
        have hcardk : 2 ≤ Fintype.card (Fin k) := by rw [Fintype.card_fin]; exact hk
        obtain ⟨⟨F, hF0⟩, -⟩ := strassenDuality K (Fin k) hcardk (Tensor.unit 0)
        dsimp only at hF0; rw [← hF0, F.map_unit' 0]; simp
      exact le_antisymm (h1.trans h2.le) (asymptoticRank_nonneg T)
    rw [h0]
    exact (Real.rpow_pos_of_pos (by norm_num) _).le

/-! ### Theorem 7.4: nearly balanced formats -/

/-- Tight-site altitude bound from `liu_alt_14` with `κ = 50` and `C₃ = 80`. -/
theorem tight_bound_50_80 {Y : Type*} [MetricSpace Y] (hY : IsCAT0 Y) {A B z : Y}
    (hDlo : 1 / 2 ≤ dist A B) (hDhi : dist A B ≤ 1)
    (hpD : dist A z ≤ dist A B) (hqD : dist B z ≤ dist A B)
    (hη0 : 0 ≤ 1 - dist A B)
    (hqm : ∀ wA wB wX : ℝ, 0 ≤ wA → 0 ≤ wB → 0 ≤ wX →
      wA * wB * dist A B + wA * wX * dist A z + wB * wX * dist B z ≤
        (1 / 4) * (wA + wB + wX) ^ 2)
    (ht : min (dist A z) (dist B z) ≤ 50 * (1 - dist A B)) :
    dist A z ^ 2 - ((dist A B ^ 2 + dist A z ^ 2 - dist B z ^ 2) / (2 * dist A B)) ^ 2 ≤
      (80 : ℝ) ^ 2 * (1 - dist A B) ^ 2 := by
  set η := 1 - dist A B
  set t := min (dist A z) (dist B z)
  have hliu := liu_alt_14 hY hDlo hDhi hpD hqD hqm
  have hps0 := (liu_alt_explicit hY hDlo hDhi hpD hqD hqm).2.2.1
  dsimp only at hliu hps0
  rw [Real.sq_sqrt hps0] at hliu
  have hrt : Real.sqrt (η * t) ≤ 8 * η := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    have : η * t ≤ η * (50 * η) := mul_le_mul_of_nonneg_left ht hη0
    nlinarith
  have ht0 : 0 ≤ t := le_min dist_nonneg dist_nonneg
  have h1 : 14 * t * (η + Real.sqrt (η * t)) ≤ 14 * (50 * η) * (9 * η) :=
    mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) (by linarith) (by positivity) (by positivity)
  linarith

/-- Geometric core for Theorem 7.4 (with `δ ≤ 10⁻⁶`, `κ = 50`, `C₃ = 80`, `μ = 40 / √δ`):
`∃ y, H(y) ≤ K + 2 a*² / (K g₀)` with either `a* = 0` or `a* = a i < 4 δ`. -/
theorem balanced_infH_explicit {Kf : Type u} [Field Kf] (hcalc : H_calc Kf)
    (hcalcK : H_calc (AlgebraicClosure Kf)) (hlim : H_limits Kf)
    (hfield : H_field Kf (AlgebraicClosure Kf)) (hgeod : H_geod Kf) (hcat : H_cat Kf)
    (hpatch : H_patch Kf) (htri : H_tripod (AlgebraicClosure Kf))
    {Y : Type} [MetricSpace Y] (P : SpectralSpace Kf Y) (hHad : IsHadamard Y)
    {k : ℕ} [NeZero k] (x : Fin k → Y) (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1)
    (hδpos : 0 < balance a) (hδle : balance a ≤ 1 / 1000000)
    (hd1 : ∀ i j, dist (x i) (x j) ≤ 1)
    (hδ3 : ∀ i j l, δ3 P ![x i, x j, x l] ≤ 1)
    (hqm : ∀ b : Fin k → ℝ, (∀ i, 0 ≤ b i) →
      ∑ i, ∑ j, b i * b j * dist (x i) (x j) ≤ (1 / 2) * (∑ i, b i) ^ 2) :
    let δ := balance a
    let K := 1 / 2 - δ
    ∃ y : Y, (∑ i, a i * dist (x i) y ≤ K) ∨
      ∃ i : Fin k, a i < 4 * δ ∧ ∑ i', a i' * dist (x i') y ≤ K + 2 * a i ^ 2 / (K * g0) := by
  intro δ K
  by_cases hex : ∃ y : Y, ∑ i, a i * dist (x i) y ≤ K
  · obtain ⟨y, hy⟩ := hex; exact ⟨y, Or.inl hy⟩
  push Not at hex
  have hsqδ : Real.sqrt δ ≤ 1 / 1000 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
  have hrtpos : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδpos
  have hrtsq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδpos.le
  set μ : ℝ := 40 / Real.sqrt δ with hμdef
  have hμpos : 0 < μ := by positivity
  have hKge : 2 / 5 ≤ K := by dsimp only [K, δ]; linarith
  have hCμ : (80 : ℝ) ^ 2 / (2 * μ) = 80 * Real.sqrt δ := by
    rw [hμdef]; field_simp; ring
  have h2δμ : 2 * δ * μ = 80 * Real.sqrt δ := by
    rw [hμdef]; field_simp; rw [hrtsq]; ring
  have hK1_ge : K / 2 ≤ K - (80 : ℝ) ^ 2 / (2 * μ) := by rw [hCμ]; linarith
  have hK1_pos : 0 < K - (80 : ℝ) ^ 2 / (2 * μ) := by linarith
  have hcase1 : 2 * δ * (50 + μ) ≤ K - (80 : ℝ) ^ 2 / (2 * μ) := by
    have : 2 * δ * (50 + μ) = 100 * δ + 2 * δ * μ := by ring
    rw [this, h2δμ, hCμ]; linarith
  have hc0_le : ∀ η : ℝ, 0 < η → η < 1 - 4 * K ^ 2 → (50 + μ) * η ≤ (1 - η) / 2 := by
    intro η hηpos hηlt
    have hη4 : η < 4 * δ := by
      have : 1 - 4 * K ^ 2 = 4 * δ - 4 * δ ^ 2 := by dsimp only [K, δ]; ring
      nlinarith [sq_nonneg δ]
    have h1 : (50 + μ) * η ≤ (50 + μ) * (4 * δ) :=
      mul_le_mul_of_nonneg_left hη4.le (by positivity)
    have h2 : (50 + μ) * (4 * δ) = 200 * δ + 2 * (2 * δ * μ) := by ring
    rw [h2, h2δμ] at h1
    linarith
  have hDhalf : 1 / 2 ≤ 4 * K ^ 2 := by nlinarith
  obtain ⟨y, D, η, zS, hS, aS, hDlo, hD1, hηeq, hηpos, hηlt, hzS_ge, hzS_half, hh0, hhz, ha2,
      ⟨iS, hiS⟩, hqh, -, hHy⟩ :=
    balanced_geo_master hcalc hcalcK hlim hfield hgeod hcat hpatch htri P hHad x a ha hsum hδpos
      hd1 hδ3 hqm hex thirtytwo_div_g0_le (by norm_num : (0 : ℝ) < 80) hμpos hDhalf hc0_le
      hcase1
      (fun iA iB i hdiam hDlo' hηpos' _ ht =>
        tight_bound_50_80 hHad.1 hDlo' (hd1 iA iB) (hdiam iA i) (hdiam iB i) hηpos'.le
          (fun wA wB wX hA hB hX => quad_mass_three hqm iA iB i hA hB hX) ht)
  rcases le_or_gt (4 * δ) aS with ha4 | halt4
  · exfalso
    have h16 : 16 * δ ≤ (K - (80 : ℝ) ^ 2 / (2 * μ)) * g0 := by
      have := g0_bounds.1; nlinarith
    have hzSpos : 0 < zS := lt_of_lt_of_le (mul_pos (by positivity) hηpos) hzS_ge
    have hle0 := balanced_case2_ge4 hδpos hK1_pos hzSpos hh0 hhz ha4 h16 hqh
    have hHy' : (∑ i, a i * dist (x i) y) - K ≤ aS * hS - (K - 80 ^ 2 / (2 * μ)) * η - (aS - 2 * δ) * zS := hHy
    linarith [hex y]
  · refine ⟨y, Or.inr ⟨iS, by rwa [hiS], ?_⟩⟩
    have hlt := balanced_case2_lt4 hK1_pos hηpos (by linarith [mul_pos (by positivity : (0 : ℝ) < 50 + μ) hηpos])
      (by linarith) hh0 hhz ha2 hqh
    have hK1_le : aS ^ 2 / ((K - (80 : ℝ) ^ 2 / (2 * μ)) * g0) ≤ 2 * aS ^ 2 / (K * g0) := by
      have h1 : (K / 2) * g0 ≤ (K - (80 : ℝ) ^ 2 / (2 * μ)) * g0 :=
        mul_le_mul_of_nonneg_right hK1_ge g0_pos.le
      have h2 := div_le_div_of_nonneg_left (sq_nonneg aS) (mul_pos (by linarith) g0_pos) h1
      have h3 : aS ^ 2 / (K / 2 * g0) = 2 * aS ^ 2 / (K * g0) := by
        have hK0' : K ≠ 0 := by linarith
        have hg00 : g0 ≠ 0 := g0_pos.ne'
        field_simp
      linarith
    have hHy' : (∑ i, a i * dist (x i) y) - K ≤ aS * hS - (K - 80 ^ 2 / (2 * μ)) * η - (aS - 2 * δ) * zS := hHy
    rw [hiS]
    linarith

/-- **Theorem 7.4 (`thm:balanced`)**: assuming `(H1)` (at `K` and `AlgebraicClosure K`), `(H2)`,
`(H3)`, `(H5)`, `(H6)`, `(H9)`, `(H10)` and `H_zhou K` (Theorem 8.3 / `(H14)`), there are absolute
constants `δ₀ > 0` and `C` such that for every field `K`, every `k ≥ 2` and every format
`(n₁, …, n_k)` with `n_i ≥ 1`, `W = ∑ log₂ n_i > 0` and `0 < δ ≤ δ₀`,
`log₂ U_K(n) / W ≤ Kb + C δ²` where `Kb = 1/2 - δ` (and the same bound holds for every individual
tensor of the format). -/
theorem thm74_balanced :
    ∃ (δ₀ C : ℝ), 0 < δ₀ ∧
      ∀ (K : Type u) [Field K], H_calc K → H_calc (AlgebraicClosure K) → H_limits K →
        H_field K (AlgebraicClosure K) → H_geod K → H_cat K → H_patch K →
        H_tripod (AlgebraicClosure K) → H_zhou K →
        ∀ (k : ℕ), 2 ≤ k → ∀ (n : Fin k → ℕ), (∀ i, 1 ≤ n i) → 0 < formatWeight n →
          let δ := balance (formatWeights n)
          let Kb := 1 / 2 - δ
          0 < δ → δ ≤ δ₀ →
            Real.logb 2 (formatSup K n) / formatWeight n ≤ Kb + C * δ ^ 2 ∧
            ∀ T : Tensor K (Fin k), (∀ i, Fintype.card (T.idx i) ≤ n i) →
              T.asymptoticRank ≤ (2 : ℝ) ^ (formatWeight n * (Kb + C * δ ^ 2)) := by
  refine ⟨1 / 1000000, 140, by norm_num, ?_⟩
  intro K _ hcalc hcalcK hlim hfield hgeod hcat hpatch htri hzhou k hk n hn hW δ Kb hδpos hδle
  have : NeZero k := ⟨by omega⟩
  have hKb : 2 / 5 ≤ Kb := by dsimp only [Kb, δ]; linarith
  have hinf : ∀ (Y : Type) [MetricSpace Y] (P : SpectralSpace K Y), IsHadamard Y →
      ∀ x : Fin k → Y, (∀ i j, dist (x i) (x j) ≤ 1) →
      (∀ i j l, δ3 P ![x i, x j, x l] ≤ 1) →
      (∀ b : Fin k → ℝ, (∀ i, 0 ≤ b i) →
        ∑ i, ∑ j, b i * b j * dist (x i) (x j) ≤ (1 / 2) * (∑ i, b i) ^ 2) →
      ∃ y : Y, ∑ i, formatWeights n i * dist (x i) y ≤ Kb + 140 * δ ^ 2 := by
    intro Y _ P hHad x hd1 hδ3 hqm
    obtain ⟨y, hy⟩ := balanced_infH_explicit hcalc hcalcK hlim hfield hgeod hcat hpatch htri P hHad
      x (formatWeights n) (formatWeights_nonneg hn hW) (formatWeights_sum hW) hδpos hδle hd1 hδ3 hqm
    refine ⟨y, ?_⟩
    rcases hy with h1 | ⟨i, hi, h2⟩
    · have h1' : ∑ i, formatWeights n i * dist (x i) y ≤ Kb := h1
      have : 0 ≤ 140 * δ ^ 2 := by positivity
      linarith
    · have h2' : ∑ i', formatWeights n i' * dist (x i') y ≤ Kb + 2 * formatWeights n i ^ 2 / (Kb * g0) := h2
      have hi' : formatWeights n i < 4 * δ := hi
      have hai0 : 0 ≤ formatWeights n i := formatWeights_nonneg hn hW i
      have hsq : formatWeights n i ^ 2 ≤ 16 * δ ^ 2 := by nlinarith
      have hKg : 1 / 4 ≤ Kb * g0 := by nlinarith [g0_bounds.1]
      have hbound : 2 * formatWeights n i ^ 2 / (Kb * g0) ≤ 140 * δ ^ 2 := by
        rw [div_le_iff₀ (mul_pos (by linarith) g0_pos)]
        nlinarith
      linarith
  have hTbound : ∀ T : Tensor K (Fin k), (∀ i, Fintype.card (T.idx i) ≤ n i) →
      T.asymptoticRank ≤ (2 : ℝ) ^ (formatWeight n * (Kb + 140 * δ ^ 2)) :=
    fun T hT => asymptoticRank_le_of_infH hcalc hgeod hcat hzhou hk hW hinf T hT
  refine ⟨?_, hTbound⟩
  have hbdd : BddAbove {r : ℝ | ∃ c : ((i : Fin k) → Fin (n i)) → K,
      r = (Tensor.ofArray n c).asymptoticRank} := by
    refine ⟨(2 : ℝ) ^ (formatWeight n * (Kb + 140 * δ ^ 2)), ?_⟩
    rintro _ ⟨c, rfl⟩
    exact hTbound (Tensor.ofArray n c) (fun i => by show Fintype.card (Fin (n i)) ≤ n i; rw [Fintype.card_fin])
  have hne : {r : ℝ | ∃ c : ((i : Fin k) → Fin (n i)) → K,
      r = (Tensor.ofArray n c).asymptoticRank}.Nonempty := ⟨_, fun _ => 0, rfl⟩
  have hU_le : formatSup K n ≤ (2 : ℝ) ^ (formatWeight n * (Kb + 140 * δ ^ 2)) :=
    csSup_le hne (by rintro _ ⟨c, rfl⟩; exact hTbound _ (fun i => by show Fintype.card (Fin (n i)) ≤ n i; rw [Fintype.card_fin]))
  have hU_pos : 0 < formatSup K n := lt_of_lt_of_le zero_lt_one (one_le_formatSup_of_bdd hn hbdd)
  rw [div_le_iff₀ hW]
  calc Real.logb 2 (formatSup K n)
      ≤ Real.logb 2 ((2 : ℝ) ^ (formatWeight n * (Kb + 140 * δ ^ 2))) :=
        Real.logb_le_logb_of_le (by norm_num) hU_pos hU_le
    _ = formatWeight n * (Kb + 140 * δ ^ 2) := Real.logb_rpow (by norm_num) (by norm_num)
    _ = (Kb + 140 * δ ^ 2) * formatWeight n := mul_comm _ _

/-! ### Corollary 7.5: odd cubical formats `σ_{2m+1}(K)` (upper and lower bounds) -/

theorem logb_change_base {n x : ℝ} (hn : 1 < n) :
    Real.logb n x = Real.logb 2 x / Real.logb 2 n := by
  unfold Real.logb
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hn0 : Real.log n ≠ 0 := (Real.log_pos hn).ne'
  field_simp

/-- **Corollary 7.5, upper bound**: assuming `(H1)` (at `K` and `AlgebraicClosure K`), `(H2)`,
`(H3)`, `(H5)`, `(H6)`, `(H9)`, `(H10)` and `H_zhou K` (Theorem 8.3 / `(H14)`), there is an absolute
`m₀` such that for every field `K` and every `m ≥ m₀`,
`σ_{2m+1}(K) ≤ m + 2 / (g₀ m) < m + 3.1 / m`. -/
theorem cor75_oddcubic_upper :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K], H_calc K → H_calc (AlgebraicClosure K) → H_limits K →
      H_field K (AlgebraicClosure K) → H_geod K → H_cat K → H_patch K →
      H_tripod (AlgebraicClosure K) → H_zhou K →
      ∀ m : ℕ, m₀ ≤ m →
        oddCubicExp K m ≤ (m : ℝ) + 2 / (g0 * (m : ℝ)) ∧
          (m : ℝ) + 2 / (g0 * (m : ℝ)) < (m : ℝ) + 31 / (10 * (m : ℝ)) := by
  refine ⟨500000, fun K _ hcalc hcalcK hlim hfield hgeod hcat hpatch htri hzhou m hm => ?_⟩
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine ⟨?_, ?_⟩
  · set k : ℕ := 2 * m + 1 with hkdef
    have : NeZero k := ⟨by omega⟩
    have hk2 : 2 ≤ k := by omega
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    set a : Fin k → ℝ := fun _ => (1 : ℝ) / (k : ℝ) with hadef
    have hδeq : balance a = 1 / (2 * (k : ℝ)) := balance_uniform_odd m
    have hδpos : 0 < balance a := by rw [hδeq]; positivity
    have hδle : balance a ≤ 1 / 1000000 := by
      rw [hδeq, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (500000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hk' : (k : ℝ) = 2 * (m : ℝ) + 1 := by rw [hkdef]; push_cast; ring
      linarith
    have hKeq : 1 / 2 - balance a = (m : ℝ) / (k : ℝ) := by
      rw [hδeq]
      have hk' : (k : ℝ) = 2 * (m : ℝ) + 1 := by rw [hkdef]; push_cast; ring
      field_simp; linarith
    have ha_sum : ∑ i : Fin k, a i = 1 := by
      rw [hadef, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp
    have hB_eq : (k : ℝ) * ((m : ℝ) / (k : ℝ) + 2 * (1 / (k : ℝ)) ^ 2 / (((m : ℝ) / (k : ℝ)) * g0)) =
        (m : ℝ) + 2 / (g0 * (m : ℝ)) := by
      have hg00 : g0 ≠ 0 := g0_pos.ne'
      field_simp
    -- every tensor of dimension `≤ n` (`n ≥ 2`) satisfies `log_n R̃(T) ≤ m + 2/(g₀ m)`
    have hall : ∀ (n : ℕ), 2 ≤ n → ∀ (d : Fin k → ℕ), (∀ i, d i ≤ n) →
        ∀ c : ((i : Fin k) → Fin (d i)) → K, (Tensor.ofArray d c).Nonzero →
          Real.logb (n : ℝ) (Tensor.ofArray d c).asymptoticRank ≤ (m : ℝ) + 2 / (g0 * (m : ℝ)) := by
      intro n hn d hd c hnz
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hlogn : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos one_lt_two hn1
      set nvec : Fin k → ℕ := fun _ => n
      have hW : formatWeight nvec = (k : ℝ) * Real.logb 2 (n : ℝ) := by
        unfold formatWeight; dsimp only [nvec]; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hWpos : 0 < formatWeight nvec := by rw [hW]; positivity
      have hfw : formatWeights nvec = a := by
        funext i; unfold formatWeights; rw [hW]; dsimp only [nvec, a]; field_simp
      set B : ℝ := (m : ℝ) / (k : ℝ) + 2 * (1 / (k : ℝ)) ^ 2 / (((m : ℝ) / (k : ℝ)) * g0)
      have hinf : ∀ (Y : Type) [MetricSpace Y] (P : SpectralSpace K Y), IsHadamard Y →
          ∀ x : Fin k → Y, (∀ i j, dist (x i) (x j) ≤ 1) →
          (∀ i j l, δ3 P ![x i, x j, x l] ≤ 1) →
          (∀ b : Fin k → ℝ, (∀ i, 0 ≤ b i) →
            ∑ i, ∑ j, b i * b j * dist (x i) (x j) ≤ (1 / 2) * (∑ i, b i) ^ 2) →
          ∃ y : Y, ∑ i, formatWeights nvec i * dist (x i) y ≤ B := by
        intro Y _ P hHad x hd1 hδ3 hqm
        rw [hfw]
        obtain ⟨y, hy⟩ := balanced_infH_explicit hcalc hcalcK hlim hfield hgeod hcat hpatch htri P
          hHad x a (fun _ => by positivity) ha_sum hδpos hδle hd1 hδ3 hqm
        refine ⟨y, ?_⟩
        rcases hy with h1 | ⟨i, -, h2⟩
        · rw [hKeq] at h1; have : 0 ≤ 2 * (1 / (k : ℝ)) ^ 2 / ((m : ℝ) / (k : ℝ) * g0) := by
            have := g0_pos; positivity
          linarith
        · rw [hKeq] at h2; exact h2
      have hark := asymptoticRank_le_of_infH hcalc hgeod hcat hzhou hk2 hWpos hinf
        (Tensor.ofArray d c) (fun i => by show Fintype.card (Fin (d i)) ≤ n; rw [Fintype.card_fin]; exact hd i)
      have hpos : 0 < (Tensor.ofArray d c).asymptoticRank :=
        lt_of_lt_of_le zero_lt_one (one_le_asymptoticRank hnz)
      have hlog2 : Real.logb 2 (Tensor.ofArray d c).asymptoticRank ≤ formatWeight nvec * B := by
        calc Real.logb 2 (Tensor.ofArray d c).asymptoticRank
            ≤ Real.logb 2 ((2 : ℝ) ^ (formatWeight nvec * B)) :=
              Real.logb_le_logb_of_le (by norm_num) hpos hark
          _ = formatWeight nvec * B := Real.logb_rpow (by norm_num) (by norm_num)
      rw [logb_change_base hn1, div_le_iff₀ hlogn]
      rw [hW] at hlog2
      have : (k : ℝ) * Real.logb 2 (n : ℝ) * B = ((m : ℝ) + 2 / (g0 * (m : ℝ))) * Real.logb 2 (n : ℝ) := by
        rw [← hB_eq]; ring
      linarith
    have hne : {r : ℝ | ∃ (n : ℕ), 2 ≤ n ∧ ∃ (d : Fin k → ℕ), (∀ i, d i ≤ n) ∧
        ∃ c : ((i : Fin k) → Fin (d i)) → K, (Tensor.ofArray d c).Nonzero ∧
          r = Real.logb (n : ℝ) (Tensor.ofArray d c).asymptoticRank}.Nonempty := by
      obtain ⟨c, hnz⟩ := exists_nonzero_ofArray K (n := fun _ : Fin k => 2) (fun _ => by omega)
      exact ⟨_, 2, le_rfl, fun _ => 2, fun _ => le_rfl, c, hnz, rfl⟩
    apply csSup_le hne
    rintro _ ⟨n, hn, d, hd, c, hnz, rfl⟩
    exact hall n hn d hd c hnz
  · -- `2 / (g₀ m) < 31 / (10 m)`
    have h1 : 2 / g0 < 31 / 10 := two_div_g0_lt
    have h2 : 2 / (g0 * (m : ℝ)) = (2 / g0) / (m : ℝ) := by ring
    have h3 : 31 / (10 * (m : ℝ)) = (31 / 10) / (m : ℝ) := by ring
    rw [h2, h3]
    linarith [div_lt_div_of_pos_right h1 hmpos]

/-! ### Corollary 7.5, lower bound (Zhou's Euclidean median certificate) -/

/-- The Euclidean spectral point of three distinct points of `ℝ²` (`H_euclid`). -/
theorem euclid_point_3 {K : Type u} [Field K] (P : SpectralSpace K E2)
    (hP : ∀ S : Finset E2, 0 < Metric.diam (S : Set E2) → P.δ S = meanWidth (S : Set E2))
    (x : Fin 3 → E2) (hx : Function.Injective x) :
    ∃ F : SpectralPoint K (Fin 3), ∀ T : Tensor K (Fin 3), T.Nonzero →
      Real.logb 2 (F T : ℝ) = P.price T x / halfPerim x := by
  let _ : DecidableEq E2 := fun a b => Classical.propDecidable (a = b)
  set S : Finset E2 := Finset.univ.image x with hSdef
  have hSrange : (S : Set E2) = Set.range x := by
    rw [hSdef, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hSset : (S : Set E2) = {x 0, x 1, x 2} := by
    rw [hSrange]; ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  have hdiam : 0 < Metric.diam (S : Set E2) := by
    have hb : Bornology.IsBounded (S : Set E2) := S.finite_toSet.isBounded
    have h01 : dist (x 0) (x 1) ≤ Metric.diam (S : Set E2) :=
      Metric.dist_le_diam_of_mem hb (by rw [hSset]; simp) (by rw [hSset]; simp)
    have hne : x 0 ≠ x 1 := fun h => absurd (hx h) (by decide)
    exact lt_of_lt_of_le (dist_pos.2 hne) h01
  have hWpos : 0 < halfPerim x := Euclid.halfPerim_pos (by rw [← hSrange]; exact hdiam)
  obtain ⟨FS, hFS⟩ := P.local_form S hdiam
  let y : Fin 3 → S := fun i => ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  have hy : Function.Bijective y := by
    refine ⟨fun i j h => hx (congrArg Subtype.val h), fun s => ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 s.2
    exact ⟨i, Subtype.ext hi⟩
  have hδ := hP S hdiam
  rw [hSset, meanWidthThreePoints_proof x] at hδ
  refine ⟨relabelPoint FS y hy, fun T hT => ?_⟩
  rw [relabelPoint_apply]
  have h1 : P.price T x = P.δ S * Real.logb 2 (FS (T.group y) : ℝ) := hFS (Fin 3) T y hT
  rw [h1, hδ]; field_simp

/-- Partition of `2m + 1` parties into three groups of sizes `m, m, 1`. -/
def splitMap (m : ℕ) (i : Fin (2 * m + 1)) : Fin 3 :=
  if i.val < m then 0 else if i.val < 2 * m then 1 else 2

theorem card_splitMap_fiber (m : ℕ) (j : Fin 3) :
    Fintype.card {i : Fin (2 * m + 1) // splitMap m i = j} = ![m, m, 1] j := by
  fin_cases j
  · -- `j = 0`: `{i | i.val < m}`
    have e : {i : Fin (2 * m + 1) // splitMap m i = 0} ≃ Fin m :=
      { toFun := fun i => ⟨i.1.val, by
          have h := i.2; unfold splitMap at h
          split_ifs at h with h1 h2
          · exact h1
          · exact absurd h (by decide)
          · exact absurd h (by decide)⟩
        invFun := fun a => ⟨⟨a.val, by omega⟩, by unfold splitMap; simp [a.isLt]⟩
        left_inv := fun i => Subtype.ext (Fin.ext rfl)
        right_inv := fun a => Fin.ext rfl }
    change Fintype.card {i : Fin (2 * m + 1) // splitMap m i = 0} = m
    rw [Fintype.card_congr e, Fintype.card_fin]
  · -- `j = 1`: `{i | m ≤ i.val ∧ i.val < 2 * m}`
    have e : {i : Fin (2 * m + 1) // splitMap m i = 1} ≃ Fin m :=
      { toFun := fun i => ⟨i.1.val - m, by
          have h := i.2; unfold splitMap at h
          split_ifs at h with h1 h2
          · exact absurd h (by decide)
          · omega
          · exact absurd h (by decide)⟩
        invFun := fun a => ⟨⟨a.val + m, by omega⟩, by
          unfold splitMap
          have h1 : ¬ a.val + m < m := by omega
          have h2 : a.val + m < 2 * m := by omega
          simp [h1, h2]⟩
        left_inv := fun i => by
          apply Subtype.ext; apply Fin.ext
          have h := i.2; unfold splitMap at h
          split_ifs at h with h1 h2
          · exact absurd h (by decide)
          · show i.1.val - m + m = i.1.val; omega
          · exact absurd h (by decide)
        right_inv := fun a => Fin.ext (by show a.val + m - m = a.val; omega) }
    change Fintype.card {i : Fin (2 * m + 1) // splitMap m i = 1} = m
    rw [Fintype.card_congr e, Fintype.card_fin]
  · -- `j = 2`: `{i | i.val = 2 * m}`
    have e : {i : Fin (2 * m + 1) // splitMap m i = 2} ≃ Fin 1 :=
      { toFun := fun _ => 0
        invFun := fun _ => ⟨⟨2 * m, by omega⟩, by unfold splitMap; simp [show ¬ 2 * m < m by omega]⟩
        left_inv := fun i => by
          apply Subtype.ext; apply Fin.ext
          have h := i.2; unfold splitMap at h
          split_ifs at h with h1 h2
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · show 2 * m = i.1.val; omega
        right_inv := fun a => by fin_cases a; rfl }
    change Fintype.card {i : Fin (2 * m + 1) // splitMap m i = 2} = 1
    rw [Fintype.card_congr e, Fintype.card_fin]

/-- **Corollary 7.5, lower bound** (Zhou [Zhou26b, Theorem 5.23], proved from Lemma 3.4):
assuming `(H1), (H4), (H5), (H6), (H7), (H11)`, for every `m ≥ 1`,
`m² / √(m² - 1/4) ≤ σ_{2m+1}(K)`. -/
theorem cor75_oddcubic_lower (K : Type u) [Field K] (hcalc : H_calc K) (hstar : H_star K)
    (hgeod : H_geod K) (hcat : H_cat K) (heuclid : H_euclid K) (hhull : H_hull K)
    (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℝ) ^ 2) / Real.sqrt ((m : ℝ) ^ 2 - 1 / 4) ≤ oddCubicExp K m := by
  classical
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set lam : ℝ := Real.sqrt ((m : ℝ) ^ 2 - 1 / 4) with hlamdef
  have hlam2 : lam ^ 2 = (m : ℝ) ^ 2 - 1 / 4 := Real.sq_sqrt (by nlinarith)
  have hlampos : 0 < lam := Real.sqrt_pos.2 (by nlinarith)
  set t : ℝ := 1 / (2 * lam) with htdef
  have htpos : 0 < t := by positivity
  have ht2 : t ^ 2 = 1 / (4 * lam ^ 2) := by rw [htdef]; field_simp; ring
  have h1t2_pos : 0 < 1 - t ^ 2 := by
    rw [ht2]; have : 3 / 4 ≤ lam ^ 2 := by nlinarith
    have : 1 / (4 * lam ^ 2) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  set h : ℝ := t / (1 - t ^ 2) with hhdef
  have hhpos : 0 < h := div_pos htpos h1t2_pos
  -- the Euclidean triangle `A = (-1/2, 0)`, `B = (1/2, 0)`, `C = (0, h)`
  set x : Fin 3 → E2 := ![toE2 ⟨-1 / 2, 0⟩, toE2 ⟨1 / 2, 0⟩, toE2 ⟨0, h⟩] with hxdef
  have hd01 : dist (x 0) (x 1) = 1 := by
    show dist (toE2 ⟨-1 / 2, 0⟩) (toE2 ⟨1 / 2, 0⟩) = 1
    rw [toE2_dist, cmk_sub, cnorm_mk]; norm_num
  have h14h2 : 1 + 4 * h ^ 2 = ((1 + t ^ 2) / (1 - t ^ 2)) ^ 2 := by
    rw [hhdef]; field_simp; ring
  have hd02 : dist (x 0) (x 2) = (1 + t ^ 2) / (2 * (1 - t ^ 2)) := by
    show dist (toE2 ⟨-1 / 2, 0⟩) (toE2 ⟨0, h⟩) = _
    rw [toE2_dist, cmk_sub, cnorm_mk]
    have hsq : (-1 / 2 - 0) ^ 2 + (0 - h) ^ 2 = ((1 + t ^ 2) / (2 * (1 - t ^ 2))) ^ 2 := by
      have : (-1 / 2 - 0) ^ 2 + (0 - h) ^ 2 = (1 + 4 * h ^ 2) / 4 := by ring
      rw [this, h14h2]; field_simp; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hd12 : dist (x 1) (x 2) = (1 + t ^ 2) / (2 * (1 - t ^ 2)) := by
    show dist (toE2 ⟨1 / 2, 0⟩) (toE2 ⟨0, h⟩) = _
    rw [toE2_dist, cmk_sub, cnorm_mk]
    have hsq : (1 / 2 - 0) ^ 2 + (0 - h) ^ 2 = ((1 + t ^ 2) / (2 * (1 - t ^ 2))) ^ 2 := by
      have : (1 / 2 - 0) ^ 2 + (0 - h) ^ 2 = (1 + 4 * h ^ 2) / 4 := by ring
      rw [this, h14h2]; field_simp; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hW : halfPerim x = 1 / (1 - t ^ 2) := by
    unfold halfPerim
    rw [hd01, hd12, hd02]
    field_simp; ring
  have hxinj : Function.Injective x := by
    intro i j hij
    have hne01 : x 0 ≠ x 1 := fun e => by rw [e, dist_self] at hd01; norm_num at hd01
    have hne02 : x 0 ≠ x 2 := fun e => by
      rw [e, dist_self] at hd02
      have : 0 < (1 + t ^ 2) / (2 * (1 - t ^ 2)) := by positivity
      linarith
    have hne12 : x 1 ≠ x 2 := fun e => by
      rw [e, dist_self] at hd12
      have : 0 < (1 + t ^ 2) / (2 * (1 - t ^ 2)) := by positivity
      linarith
    by_contra hne
    fin_cases i <;> fin_cases j <;> dsimp only at hij hne
    all_goals first | exact hne rfl | exact hne01 hij | exact hne01 hij.symm |
        exact hne02 hij | exact hne02 hij.symm | exact hne12 hij | exact hne12 hij.symm
  -- Fermat-Weber lower bound `FW_{(m, m, 1)}(x) ≥ λ + h` via dual unit vectors
  have hFW : lam + h ≤ FW (fun j : Fin 3 => (![m, m, 1] j : ℝ)) x := by
    apply le_ciInf
    intro y
    unfold fw
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Nat.cast_one, one_mul]
    set uA : E2 := toE2 ⟨-lam / (m : ℝ), -1 / (2 * (m : ℝ))⟩
    set uB : E2 := toE2 ⟨lam / (m : ℝ), -1 / (2 * (m : ℝ))⟩
    set uC : E2 := toE2 ⟨0, 1⟩
    have hnu : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ∀ z : E2, a * z 0 + b * z 1 ≤ ‖z‖ := by
      intro a b hab z
      have hsq : (a * z 0 + b * z 1) ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 := by
        nlinarith [sq_nonneg (a * z 1 - b * z 0)]
      have hnz : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      exact le_of_sq_le_sq' (norm_nonneg z) (by linarith)
    have h1 : (-lam / (m : ℝ)) ^ 2 + (-1 / (2 * (m : ℝ))) ^ 2 = 1 := by
      have hm0 : (m : ℝ) ≠ 0 := by linarith
      field_simp; linarith [hlam2]
    have h2 : (lam / (m : ℝ)) ^ 2 + (-1 / (2 * (m : ℝ))) ^ 2 = 1 := by
      have hm0 : (m : ℝ) ≠ 0 := by linarith
      field_simp; linarith [hlam2]
    have h3 : (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 1 := by norm_num
    have hdA : (-lam / (m : ℝ)) * (x 0 0 - y 0) + (-1 / (2 * (m : ℝ))) * (x 0 1 - y 1) ≤ dist y (x 0) := by
      rw [dist_comm, dist_eq_norm]; exact hnu _ _ h1 (x 0 - y)
    have hdB : (lam / (m : ℝ)) * (x 1 0 - y 0) + (-1 / (2 * (m : ℝ))) * (x 1 1 - y 1) ≤ dist y (x 1) := by
      rw [dist_comm, dist_eq_norm]; exact hnu _ _ h2 (x 1 - y)
    have hdC : (0 : ℝ) * (x 2 0 - y 0) + (1 : ℝ) * (x 2 1 - y 1) ≤ dist y (x 2) := by
      rw [dist_comm, dist_eq_norm]; exact hnu _ _ h3 (x 2 - y)
    have hx00 : x 0 0 = -1 / 2 := by simp [hxdef, toE2]
    have hx01 : x 0 1 = 0 := by simp [hxdef, toE2]
    have hx10 : x 1 0 = 1 / 2 := by simp [hxdef, toE2]
    have hx11 : x 1 1 = 0 := by simp [hxdef, toE2]
    have hx20 : x 2 0 = 0 := by simp [hxdef, toE2]
    have hx21 : x 2 1 = h := by simp [hxdef, toE2]
    rw [hx00, hx01] at hdA
    rw [hx10, hx11] at hdB
    rw [hx20, hx21] at hdC
    have hmA := mul_le_mul_of_nonneg_left hdA (by linarith : (0 : ℝ) ≤ (m : ℝ))
    have hmB := mul_le_mul_of_nonneg_left hdB (by linarith : (0 : ℝ) ≤ (m : ℝ))
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    have halg : (m : ℝ) * ((-lam / (m : ℝ)) * (-1 / 2 - y 0) + (-1 / (2 * (m : ℝ))) * (0 - y 1)) +
        (m : ℝ) * ((lam / (m : ℝ)) * (1 / 2 - y 0) + (-1 / (2 * (m : ℝ))) * (0 - y 1)) +
        (0 * (0 - y 0) + 1 * (h - y 1)) = lam + h := by
      field_simp; ring
    linarith
  have hratio : ((m : ℝ) ^ 2) / lam ≤ FW (fun j : Fin 3 => (![m, m, 1] j : ℝ)) x / halfPerim x := by
    rw [hW, show FW (fun j : Fin 3 => (![m, m, 1] j : ℝ)) x / (1 / (1 - t ^ 2)) =
      FW (fun j : Fin 3 => (![m, m, 1] j : ℝ)) x * (1 - t ^ 2) by field_simp]
    have hval : (lam + h) * (1 - t ^ 2) = ((m : ℝ) ^ 2) / lam := by
      rw [hhdef, add_mul, div_mul_cancel₀ _ h1t2_pos.ne', htdef]
      field_simp; linarith [hlam2]
    rw [← hval]
    exact mul_le_mul_of_nonneg_right hFW h1t2_pos.le
  -- Euclidean spectral point and Lemma 3.4
  obtain ⟨P, hP⟩ := heuclid
  obtain ⟨F, hF⟩ := euclid_point_3 P hP x hxinj
  have hdiam_r : 0 < Metric.diam (Set.range x) := by
    have hb : Bornology.IsBounded (Set.range x) := (Set.finite_range x).isBounded
    have := Metric.dist_le_diam_of_mem hb ⟨0, rfl⟩ ⟨1, rfl⟩
    linarith [hd01]
  have hgF : ((m : ℝ) ^ 2) / lam ≤ gF K F ![m, m, 1] :=
    hratio.trans (Euclid.lemma_3_4 K hcalc hstar hgeod hcat ⟨P, hP⟩ hhull P hP x hdiam_r F hF ![m, m, 1])
  -- upper bound on the set of `oddCubicExp K m` so `le_csSup` applies
  have hbdd_odd : BddAbove {r : ℝ | ∃ (n : ℕ), 2 ≤ n ∧ ∃ (d : Fin (2 * m + 1) → ℕ),
      (∀ i, d i ≤ n) ∧ ∃ c : ((i : Fin (2 * m + 1)) → Fin (d i)) → K,
        (Tensor.ofArray d c).Nonzero ∧
        r = Real.logb (n : ℝ) (Tensor.ofArray d c).asymptoticRank} := by
    refine ⟨(2 * m + 1 : ℝ), ?_⟩
    rintro _ ⟨n, hn, d, hd, c, hnz, rfl⟩
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hpos : 0 < (Tensor.ofArray d c).asymptoticRank :=
      lt_of_lt_of_le zero_lt_one (one_le_asymptoticRank hnz)
    -- trivial rank bound `R̃(T) ≤ rank(T) ≤ ∏ d_i ≤ n^{2m+1}`
    have hrk : (Tensor.ofArray d c).rank ≤ ∏ i : Fin (2 * m + 1), d i := by
      -- each standard basis tensor has rank 1, so sum over all `g` has rank ≤ card = ∏ d_i
      have hdecomp : HasDecomp (Tensor.ofArray d c) (∏ i : Fin (2 * m + 1), d i) := by
        let eG : ((i : Fin (2 * m + 1)) → Fin (d i)) ≃ Fin (∏ i, d i) :=
          Fintype.equivFinOfCardEq (by simp)
        let v : Fin (∏ i, d i) → (i : Fin (2 * m + 1)) → Fin (d i) → K :=
          fun s i a => if i = 0 then c (eG.symm s) * (if a = eG.symm s i then 1 else 0)
            else if a = eG.symm s i then 1 else 0
        refine ⟨v, fun (g : (i : Fin (2 * m + 1)) → Fin (d i)) => ?_⟩
        show c g = ∑ s : Fin (∏ i, d i), ∏ i : Fin (2 * m + 1), v s i (g i)
        rw [Finset.sum_eq_single (eG g)]
        · have hterm : ∀ i : Fin (2 * m + 1), v (eG g) i (g i) = if i = 0 then c g else 1 := by
            intro i; dsimp only [v]; rw [Equiv.symm_apply_apply]; simp
          rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_eq_single (0 : Fin (2 * m + 1))]
          · simp
          · intro i _ hi; simp [hi]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro s _ hsg
          have hne : eG.symm s ≠ g := fun h => hsg (by rw [← h, Equiv.apply_symm_apply])
          obtain ⟨i, hi⟩ : ∃ i, g i ≠ eG.symm s i := by
            by_contra hall; push Not at hall; exact hne (funext fun i => (hall i).symm)
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          dsimp only [v]; by_cases h0 : i = 0 <;> simp [h0, hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact rank_le_of_hasDecomp hdecomp
    have hprod : ∏ i : Fin (2 * m + 1), d i ≤ n ^ (2 * m + 1) := by
      calc ∏ i : Fin (2 * m + 1), d i ≤ ∏ _i : Fin (2 * m + 1), n :=
            Finset.prod_le_prod fun i _ => hd i
        _ = n ^ (2 * m + 1) := by rw [Finset.prod_const, Finset.card_fin]
    have hark : (Tensor.ofArray d c).asymptoticRank ≤ (n : ℝ) ^ (2 * m + 1 : ℕ) := by
      have h1 := asymptoticRank_le_rpow (Tensor.ofArray d c) (m := 1) one_ne_zero
      have ht1 : ((Tensor.ofArray d c).tpow 1).rank ≤ (Tensor.ofArray d c).rank := by
        refine rank_mono (le_of_maps (X := (Tensor.ofArray d c).tpow 1) (Y := Tensor.ofArray d c)
          (fun _ (a : Fin 1 → _) => a 0) (fun _ => by simp [Tensor.tpow]))
      have h2 : (((Tensor.ofArray d c).tpow 1).rank : ℝ) ^ ((1 : ℕ) : ℝ)⁻¹ =
          (((Tensor.ofArray d c).tpow 1).rank : ℝ) := by simp
      rw [h2] at h1
      have h3 : (((Tensor.ofArray d c).tpow 1).rank : ℝ) ≤ (n : ℝ) ^ (2 * m + 1 : ℕ) := by
        exact_mod_cast ht1.trans (hrk.trans hprod)
      exact h1.trans h3
    calc Real.logb (n : ℝ) (Tensor.ofArray d c).asymptoticRank
        ≤ Real.logb (n : ℝ) ((n : ℝ) ^ (2 * m + 1 : ℕ)) :=
          Real.logb_le_logb_of_le hn1 hpos hark
      _ = ((2 * m + 1 : ℕ) : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one hn1, mul_one]
      _ = (2 * m + 1 : ℝ) := by push_cast; ring
  -- approximate `gF` from below by `ε > 0`
  apply le_of_forall_pos_le_add'
  intro ε hε
  have hlt_gF : ((m : ℝ) ^ 2) / lam - ε < gF K F ![m, m, 1] := by linarith
  have hgF_ne : {r : ℝ | ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∃ c : ((j : Fin 3) → Fin (2 ^ (ℓ * ![m, m, 1] j))) → K,
      c ≠ 0 ∧ r = (1 / (ℓ : ℝ)) * F.price (Tensor.ofArray (fun j => 2 ^ (ℓ * ![m, m, 1] j)) c)}.Nonempty := by
    obtain ⟨c, hnz⟩ := exists_nonzero_ofArray K (n := fun j : Fin 3 => 2 ^ (1 * ![m, m, 1] j))
      (fun j => Nat.one_le_two_pow)
    have hc0 : c ≠ 0 := by
      intro h0; obtain ⟨i, hi⟩ := hnz; exact hi (by rw [h0]; rfl)
    exact ⟨_, 1, le_rfl, c, hc0, rfl⟩
  obtain ⟨r, ⟨ℓ, hℓ1, c, hc0, rfl⟩, hrgt⟩ := exists_lt_of_lt_csSup hgF_ne hlt_gF
  set n : ℕ := 2 ^ ℓ with hndef
  have hn2 : 2 ≤ n := by
    have : 2 ^ 1 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ1
    simpa [hndef] using this
  have hcard_eq : ∀ j : Fin 3,
      Fintype.card (Fin (2 ^ (ℓ * ![m, m, 1] j))) =
        Fintype.card ({i : Fin (2 * m + 1) // splitMap m i = j} → Fin n) := by
    intro j
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, card_splitMap_fiber m j, hndef,
      ← pow_mul]
  let e : ∀ j : Fin 3, Fin (2 ^ (ℓ * ![m, m, 1] j)) ≃
      ({i : Fin (2 * m + 1) // splitMap m i = j} → Fin n) :=
    fun j => Fintype.equivOfCardEq (hcard_eq j)
  let c' : (Fin (2 * m + 1) → Fin n) → K := fun g => c (fun j => (e j).symm (fun i => g i.1))
  set T : Tensor K (Fin 3) := Tensor.ofArray (fun j => 2 ^ (ℓ * ![m, m, 1] j)) c
  set T' : Tensor K (Fin (2 * m + 1)) := Tensor.ofArray (fun _ => n) c'
  have hT_le : T ≤ T'.group (splitMap m) := by
    refine le_of_maps (X := T) (Y := T'.group (splitMap m)) (fun j a => e j a) (fun a => ?_)
    show c a = c' (fun i => e (splitMap m i) (a (splitMap m i)) ⟨i, rfl⟩)
    dsimp only [c']
    congr 1; funext j
    have heq : (fun i : {i : Fin (2 * m + 1) // splitMap m i = j} =>
        e (splitMap m i.1) (a (splitMap m i.1)) ⟨i.1, rfl⟩) = e j (a j) := by
      funext ⟨i, hi⟩; subst hi; rfl
    rw [heq]; exact ((e j).symm_apply_apply (a j)).symm
  have hT'nz : T'.Nonzero := by
    have ⟨a, ha⟩ : ∃ a, c a ≠ 0 := by
      by_contra hall; push Not at hall; exact hc0 (funext hall)
    refine ⟨fun i => e (splitMap m i) (a (splitMap m i)) ⟨i, rfl⟩, ?_⟩
    show c' (fun i => e (splitMap m i) (a (splitMap m i)) ⟨i, rfl⟩) ≠ 0
    dsimp only [c']
    have heq : (fun j => (e j).symm (fun i : {i : Fin (2 * m + 1) // splitMap m i = j} =>
        e (splitMap m i.1) (a (splitMap m i.1)) ⟨i.1, rfl⟩)) = a := by
      funext j
      have h1 : (fun i : {i : Fin (2 * m + 1) // splitMap m i = j} =>
          e (splitMap m i.1) (a (splitMap m i.1)) ⟨i.1, rfl⟩) = e j (a j) := by
        funext ⟨i, hi⟩; subst hi; rfl
      rw [h1, Equiv.symm_apply_apply]
    rw [heq]; exact ha
  have hFT_le : (F T : ℝ) ≤ T'.asymptoticRank := by
    have h1 : (F T : ℝ) ≤ T.asymptoticRank :=
      (strassenDuality K (Fin 3) (by simp) T).2 ⟨F, rfl⟩
    have h2 : T.asymptoticRank ≤ (T'.group (splitMap m)).asymptoticRank := asymptoticRank_mono hT_le
    have h3 : (T'.group (splitMap m)).asymptoticRank ≤ T'.asymptoticRank :=
      asymptoticRank_group_le T' (splitMap m)
    exact h1.trans (h2.trans h3)
  have hgoal : (1 / (ℓ : ℝ)) * F.price T ≤ oddCubicExp K m := by
    have hmem : Real.logb (n : ℝ) T'.asymptoticRank ≤ oddCubicExp K m :=
      le_csSup hbdd_odd ⟨n, hn2, fun _ => n, fun _ => le_rfl, c', hT'nz, rfl⟩
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlog2n : Real.logb 2 (n : ℝ) = (ℓ : ℝ) := by
      rw [hndef, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
        mul_one]
    rcases eq_or_lt_of_le (NNReal.coe_nonneg (F T)) with h0 | hFT_pos
    · have hpr0 : F.price T = 0 := by unfold SpectralPoint.price; rw [← h0, Real.logb_zero]
      rw [hpr0, mul_zero]
      exact (Real.logb_nonneg hn1 (one_le_asymptoticRank hT'nz)).trans hmem
    · have h1 : (1 / (ℓ : ℝ)) * F.price T ≤ Real.logb (n : ℝ) T'.asymptoticRank := by
        rw [logb_change_base hn1, hlog2n, one_div_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact Real.logb_le_logb_of_le (by norm_num) hFT_pos hFT_le
      exact h1.trans hmem
  linarith

/-- **Corollary 7.5 (`cor:oddcubic`, combined)**: assuming `(H1)` (at `K` and `AlgebraicClosure K`),
`(H2)`, `(H3)`, `(H5)`, `(H6)`, `(H9)`, `(H10)` and `H_zhou K` (Theorem 8.3 / `(H14)`), upper bound
`σ_{2m+1}(K) ≤ m + 2/(g₀ m) < m + 3.1/m` for `m ≥ m₀`, and (with `(H4), (H7), (H11)`) Zhou's lower
bound `m² / √(m² - 1/4) ≤ σ_{2m+1}(K)` for every `m ≥ 1`. -/
theorem cor75_oddcubic :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K], H_calc K → H_calc (AlgebraicClosure K) → H_limits K →
      H_field K (AlgebraicClosure K) → H_geod K → H_cat K → H_patch K →
      H_tripod (AlgebraicClosure K) → H_zhou K →
      (∀ m : ℕ, m₀ ≤ m →
        oddCubicExp K m ≤ (m : ℝ) + 2 / (g0 * (m : ℝ)) ∧
          (m : ℝ) + 2 / (g0 * (m : ℝ)) < (m : ℝ) + 31 / (10 * (m : ℝ))) ∧
      (H_star K → H_euclid K → H_hull K → ∀ m : ℕ, 1 ≤ m →
        ((m : ℝ) ^ 2) / Real.sqrt ((m : ℝ) ^ 2 - 1 / 4) ≤ oddCubicExp K m) := by
  obtain ⟨m₀, hm₀⟩ := cor75_oddcubic_upper
  exact ⟨m₀, fun K _ hcalc hcalcK hlim hfield hgeod hcat hpatch htri hzhou =>
    ⟨hm₀ K hcalc hcalcK hlim hfield hgeod hcat hpatch htri hzhou,
     fun hstar heuclid hhull m hm =>
       cor75_oddcubic_lower K hcalc hstar hgeod hcat heuclid hhull m hm⟩⟩

end CapsetPaper.PartI.QH
