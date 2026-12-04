module

public import CapsetPaper.PartI.Euclid.Relabel
public import CapsetPaper.PartI.Euclid.Concise
public import CapsetPaper.PartI.Euclid.EuclidPoint
public import CapsetPaper.PartI.Euclid.FlatFail
public import CapsetPaper.PartI.Euclid.FlatIneq
public import CapsetPaper.Metric.Proof.MeanWidth3

/-!
# Proposition 1.1: outside the unit disk

Paper (§7.1): choose rationals `0 < a' ≤ a`, `0 < b' ≤ b` with `a'² + b'² > 1`, `a' = A/N`,
`b' = B/N`; Lemma 7.1 gives a planar triangle `x` with `FW_{(1,a',b')}(x) ≥ (1 + 2η) W(x)`; at the
Euclidean spectral point `F` of `x` (Lemma 3.4) `g_F(N, A, B) ≥ N(1 + 2η)`, so some `T₀` of format
`2^{hN} × 2^{hA} × 2^{hB}` has `log F(T₀) ≥ hN(1 + η)`; with `D = 2^{hN}`, `T₀` fits in the format
`D × ⌊D^a⌋ × ⌊D^b⌋` and `R̃(T₀) ≥ F(T₀) ≥ D^{1+η}`; tensor powers give infinitely many `D`; generic
tensors of the format are concise and (Lemma 3.5) have `R̃ > D^{1+η}`.

Lean:
* `exists_nat_approx` — `A = ⌊aN⌋`, `B = ⌊bN⌋` for `N` large;
* `injective_of_halfPerim_lt_FW` — a triangle with `W < FW_{(1,a,b)}` (`a, b ≤ 1`) has distinct
  vertices (if two coincide, a vertex is a Fermat point of value `≤ W`);
* `euclid_point` — the spectral point `F` of three distinct points of the plane, `log F(T) =
  H(T; x)/W(x)`, from (H7) by the local form on `{x₁, x₂, x₃}` (`δ = W` by 
  `meanWidthThreePoints_proof`) and `relabelPoint`;
* `exists_le_ofArray` — a tensor whose local bases are no larger than the format restricts to a
  tensor of the format (zero padding);
* tensor powers: `T₀^{⊗(m+1)}` has `R̃ = R̃(T₀)^{m+1}` (`asymptoticRank_tpow`), giving
  `D_m = 2^{hN(m+1)}` for every `m`;
* generic conciseness (`polyGeneric_localRank`, using `N ≤ A + B`) and Lemma 3.5, combined by
  `PolyGeneric.and` (`𝕜` infinite).
-/

@[expose] public section

namespace CapsetPaper.Tensor

universe u

theorem card_ofArray_idx {K : Type u} {J : Type} (n : J → ℕ) (c : ((j : J) → Fin (n j)) → K)
    (j : J) : Fintype.card ((Tensor.ofArray n c).idx j) = n j :=
  Fintype.card_fin (n j)

theorem card_tpow_idx {K : Type u} [CommMonoid K] {J : Type} (T : Tensor K J) (m : ℕ) (j : J) :
    Fintype.card ((T.tpow m).idx j) = Fintype.card (T.idx j) ^ m := by
  show Fintype.card (Fin m → T.idx j) = _
  rw [Fintype.card_fun, Fintype.card_fin]

variable {K : Type u} [CommSemiring K] {J : Type} [Fintype J] [DecidableEq J]

/-- A tensor whose local bases are no larger than `n` restricts to a tensor of format `n` (zero
padding). -/
theorem exists_le_ofArray (X : Tensor K J) (n : J → ℕ)
    (hn : ∀ j, Fintype.card (X.idx j) ≤ n j) :
    ∃ f : ((j : J) → Fin (n j)) → K, X ≤ Tensor.ofArray n f := by
  classical
  have e : ∀ j, X.idx j ↪ Fin (n j) := fun j =>
    Classical.choice (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hn j))
  refine ⟨fun i => if h : ∀ j, ∃ a, e j a = i j then X.coeff (fun j => (h j).choose) else 0, ?_⟩
  refine le_of_maps (X := X) (Y := Tensor.ofArray n _) (fun j a => e j a) (fun i => ?_)
  have h : ∀ j, ∃ a, e j a = e j (i j) := fun j => ⟨i j, rfl⟩
  show X.coeff i = if h : ∀ j, ∃ a, e j a = e j (i j) then X.coeff (fun j => (h j).choose) else 0
  rw [dite_eq_left h]
  congr 1
  funext j
  exact ((e j).injective (h j).choose_spec).symm

end CapsetPaper.Tensor

namespace CapsetPaper.PartI.Euclid

open Set CapsetPaper.Tensor CapsetPaper.Geom

universe u

/-! ### Fermat–Weber values -/

theorem fw_smul_weights {Y : Type} [MetricSpace Y] (c : ℝ) (w : Fin 3 → ℝ) (x : Fin 3 → Y)
    (p : Y) : fw (fun i => c * w i) x p = c * fw w x p := by
  simp only [fw, Finset.mul_sum, mul_assoc]

theorem FW_smul_weights {Y : Type} [MetricSpace Y] {c : ℝ} (hc : 0 ≤ c) (w : Fin 3 → ℝ)
    (x : Fin 3 → Y) : FW (fun i => c * w i) x = c * FW w x := by
  rw [FW, FW, Real.mul_iInf_of_nonneg hc]
  congr 1
  funext p
  exact fw_smul_weights c w x p

theorem FW_le_fw {Y : Type} [MetricSpace Y] {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i) (x : Fin 3 → Y)
    (p : Y) : FW w x ≤ fw w x p :=
  ciInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact fw_nonneg hw x q⟩ p

/-- A triangle with `W < FW_{(1,a,b)}`, `a, b ≤ 1`, has distinct vertices. -/
theorem injective_of_halfPerim_lt_FW {Y : Type} [MetricSpace Y] {a b : ℝ} (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) {x : Fin 3 → Y}
    (h : halfPerim x < FW ![1, a, b] x) : Function.Injective x := by
  have hw : ∀ i, 0 ≤ (![1, a, b] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp [ha, hb]
  have key : ∀ p, FW ![1, a, b] x ≤
      1 * dist p (x 0) + a * dist p (x 1) + b * dist p (x 2) := by
    intro p
    have := FW_le_fw hw x p
    simpa [fw, Fin.sum_univ_three] using this
  unfold halfPerim at h
  have h01 : x 0 ≠ x 1 := by
    intro he
    have k := key (x 0)
    rw [← he, dist_self] at h
    rw [← he] at k
    simp only [dist_self, mul_zero] at k
    have := mul_le_of_le_one_left (dist_nonneg (x := x 0) (y := x 2)) hb1
    linarith
  have h02 : x 0 ≠ x 2 := by
    intro he
    have k := key (x 0)
    rw [← he, dist_self] at h
    rw [← he] at k
    simp only [dist_self, mul_zero] at k
    have := mul_le_of_le_one_left (dist_nonneg (x := x 0) (y := x 1)) ha1
    rw [dist_comm (x 1) (x 0)] at h
    linarith
  have h12 : x 1 ≠ x 2 := by
    intro he
    have k := key (x 1)
    rw [← he, dist_self] at h
    rw [← he, dist_self] at k
    rw [dist_comm (x 1) (x 0)] at k
    linarith
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact absurd hij h01
    | exact absurd hij.symm h01
    | exact absurd hij h02
    | exact absurd hij.symm h02
    | exact absurd hij h12
    | exact absurd hij.symm h12

/-! ### Integer weights -/

/-- `A = ⌊aN⌋`, `B = ⌊bN⌋` for `N` large. -/
theorem exists_nat_approx {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 1 < a ^ 2 + b ^ 2) :
    ∃ N A B : ℕ, 0 < N ∧ 0 < A ∧ 0 < B ∧ (A : ℝ) / N ≤ a ∧ (B : ℝ) / N ≤ b ∧
      1 < ((A : ℝ) / N) ^ 2 + ((B : ℝ) / N) ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = a ^ 2 + b ^ 2 - 1 := ⟨_, rfl⟩
  have hspos : 0 < s := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (4 * (a + b) / s) (max (1 / a) (1 / b)))
  have hNa : 1 / a < N := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNb : 1 / b < N := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNs : 4 * (a + b) / s < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hNa
  have haN : 1 < a * N := by rw [div_lt_iff₀ ha] at hNa; linarith
  have hbN : 1 < b * N := by rw [div_lt_iff₀ hb] at hNb; linarith
  refine ⟨N, ⌊a * N⌋₊, ⌊b * N⌋₊, by exact_mod_cast hNpos, Nat.floor_pos.2 haN.le,
    Nat.floor_pos.2 hbN.le, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hNpos]; exact Nat.floor_le (by positivity)
  · rw [div_le_iff₀ hNpos]; exact Nat.floor_le (by positivity)
  · have hA := Nat.lt_floor_add_one (a * N)
    have hB := Nat.lt_floor_add_one (b * N)
    -- `A/N > a - 1/N ≥ 0`
    have hA' : a - 1 / N < (⌊a * N⌋₊ : ℝ) / N := by
      rw [lt_div_iff₀ hNpos, sub_mul, one_div, inv_mul_cancel₀ hNpos.ne']; linarith
    have hB' : b - 1 / N < (⌊b * N⌋₊ : ℝ) / N := by
      rw [lt_div_iff₀ hNpos, sub_mul, one_div, inv_mul_cancel₀ hNpos.ne']; linarith
    have ha0 : 0 ≤ a - 1 / N := by
      have : 1 / (N : ℝ) < a := by rw [div_lt_iff₀ hNpos]; linarith
      linarith
    have hb0 : 0 ≤ b - 1 / N := by
      have : 1 / (N : ℝ) < b := by rw [div_lt_iff₀ hNpos]; linarith
      linarith
    have hsq1 : (a - 1 / N) ^ 2 ≤ ((⌊a * N⌋₊ : ℝ) / N) ^ 2 := pow_le_pow_left₀ ha0 hA'.le 2
    have hsq2 : (b - 1 / N) ^ 2 ≤ ((⌊b * N⌋₊ : ℝ) / N) ^ 2 := pow_le_pow_left₀ hb0 hB'.le 2
    have hsmall : 2 * (a + b) * (1 / N) < s := by
      rw [div_lt_iff₀ hspos] at hNs
      rw [mul_one_div, div_lt_iff₀ hNpos]
      nlinarith
    have e1 : a ^ 2 - 2 * a * (1 / N) ≤ (a - 1 / N) ^ 2 := by nlinarith [sq_nonneg (1 / (N : ℝ))]
    have e2 : b ^ 2 - 2 * b * (1 / N) ≤ (b - 1 / N) ^ 2 := by nlinarith [sq_nonneg (1 / (N : ℝ))]
    nlinarith

/-- `2^{A h} ≤ ⌊(2^{N h})^a⌋` when `A/N ≤ a`. -/
theorem pow_le_floor_rpow {N A h : ℕ} (hN : 0 < N) {a : ℝ} (hAN : (A : ℝ) / N ≤ a) :
    2 ^ (A * h) ≤ ⌊((2 ^ (N * h) : ℕ) : ℝ) ^ a⌋₊ := by
  apply Nat.le_floor
  have h1 : (1 : ℝ) ≤ 2 ^ (N * h) := one_le_pow₀ (by norm_num)
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  calc ((2 : ℝ) ^ (A * h)) = ((2 : ℝ) ^ (N * h)) ^ ((A : ℝ) / N) := by
        rw [show ((2 : ℝ) ^ (N * h)) = (2 : ℝ) ^ (((N * h : ℕ)) : ℝ) from
            (Real.rpow_natCast _ _).symm,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show ((2 : ℝ) ^ (A * h)) = (2 : ℝ) ^ (((A * h : ℕ)) : ℝ) from
            (Real.rpow_natCast _ _).symm]
        congr 1
        push_cast
        field_simp
    _ ≤ ((2 : ℝ) ^ (N * h)) ^ a := Real.rpow_le_rpow_of_exponent_le h1 hAN

/-! ### The Euclidean spectral point of a triangle -/

/-- The spectral point of three distinct points of the plane: `log F(T) = H(T; x)/W(x)`. -/
theorem euclid_point {k : Type u} [Field k] (P : SpectralSpace k E2)
    (hP : ∀ S : Finset E2, 0 < Metric.diam (S : Set E2) → P.δ S = meanWidth (S : Set E2))
    (x : Fin 3 → E2) (hx : Function.Injective x) :
    ∃ F : SpectralPoint k (Fin 3), ∀ T : Tensor k (Fin 3), T.Nonzero →
      Real.logb 2 (F T : ℝ) = P.price T x / halfPerim x := by
  -- the decidable equality used by `local_form`
  let _ : DecidableEq E2 := fun a b => Classical.propDecidable (a = b)
  set S : Finset E2 := Finset.univ.image x with hSdef
  have hSrange : (S : Set E2) = Set.range x := by
    rw [hSdef, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hSset : (S : Set E2) = {x 0, x 1, x 2} := by
    rw [hSrange]
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  have hdiam : 0 < Metric.diam (S : Set E2) := by
    have hb : Bornology.IsBounded (S : Set E2) := S.finite_toSet.isBounded
    have h01 : dist (x 0) (x 1) ≤ Metric.diam (S : Set E2) :=
      Metric.dist_le_diam_of_mem hb (by rw [hSset]; simp) (by rw [hSset]; simp)
    have hne : x 0 ≠ x 1 := fun h => absurd (hx h) (by decide)
    exact lt_of_lt_of_le (dist_pos.2 hne) h01
  have hWpos : 0 < halfPerim x := halfPerim_pos (by rw [← hSrange]; exact hdiam)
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
  rw [h1, hδ]
  field_simp

/-! ### Products over the other two parties -/

theorem prod_erase_fin3_zero (n : Fin 3 → ℕ) :
    ∏ j' ∈ Finset.univ.erase (0 : Fin 3), n j' = n 1 * n 2 := by
  rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.prod_pair (by decide)]

theorem prod_erase_fin3_one (n : Fin 3 → ℕ) :
    ∏ j' ∈ Finset.univ.erase (1 : Fin 3), n j' = n 0 * n 2 := by
  rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide, Finset.prod_pair (by decide)]

theorem prod_erase_fin3_two (n : Fin 3 → ℕ) :
    ∏ j' ∈ Finset.univ.erase (2 : Fin 3), n j' = n 0 * n 1 := by
  rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.prod_pair (by decide)]

/-- **Proposition 1.1.** -/
theorem prop_1_1 : Prop1_1 := by
  intro k _ _ hcalc hstar hgeod hcat heuclid hzar hhull a b ha ha1 hb hb1 hab
  -- integer weights `(N, A, B)`
  obtain ⟨N, A, B, hN, hA, hB, hAN, hBN, hAB2⟩ := exists_nat_approx ha hb hab
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have ha'pos : (0 : ℝ) < (A : ℝ) / N := div_pos (by exact_mod_cast hA) hNr
  have hb'pos : (0 : ℝ) < (B : ℝ) / N := div_pos (by exact_mod_cast hB) hNr
  have ha'1 : (A : ℝ) / N ≤ 1 := hAN.trans ha1
  have hb'1 : (B : ℝ) / N ≤ 1 := hBN.trans hb1
  -- `N ≤ A + B`, since `a' + b' ≥ a'² + b'² > 1`
  have hNAB : N ≤ A + B := by
    have h1 : ((A : ℝ) / N) ^ 2 ≤ (A : ℝ) / N := by nlinarith
    have h2 : ((B : ℝ) / N) ^ 2 ≤ (B : ℝ) / N := by nlinarith
    have h3 : (1 : ℝ) < ((A : ℝ) + B) / N := by rw [add_div]; linarith
    rw [lt_div_iff₀ hNr, one_mul] at h3
    exact_mod_cast h3.le
  -- Lemma 7.1 at `(A/N, B/N)`
  obtain ⟨x, hx⟩ := lemma_7_1 _ _ ha'pos ha'1 hb'pos hb'1 hAB2
  have hxinj := injective_of_halfPerim_lt_FW ha'pos.le ha'1 hb'pos.le hb'1 hx
  -- the Euclidean spectral point of `x`
  obtain ⟨P, hP⟩ := heuclid
  obtain ⟨F, hF⟩ := euclid_point P hP x hxinj
  have hdiam : 0 < Metric.diam (Set.range x) := by
    have hb' : Bornology.IsBounded (Set.range x) := (Set.finite_range x).isBounded
    have h01 : dist (x 0) (x 1) ≤ Metric.diam (Set.range x) :=
      Metric.dist_le_diam_of_mem hb' ⟨0, rfl⟩ ⟨1, rfl⟩
    have hne : x 0 ≠ x 1 := fun h => absurd (hxinj h) (by decide)
    exact lt_of_lt_of_le (dist_pos.2 hne) h01
  have hWpos : 0 < halfPerim x := halfPerim_pos hdiam
  -- Lemma 3.4 at `w = (N, A, B)`
  have h34 := lemma_3_4 k hcalc hstar hgeod hcat ⟨P, hP⟩ hhull P hP x hdiam F hF ![N, A, B]
  have hFWw : FW (fun i => (((![N, A, B] : Fin 3 → ℕ) i : ℕ) : ℝ)) x =
      N * FW ![1, (A : ℝ) / N, (B : ℝ) / N] x := by
    rw [← FW_smul_weights hNr.le]
    congr 1
    funext i
    fin_cases i <;> simp <;> field_simp
  obtain ⟨η, hηdef⟩ :
      ∃ η : ℝ, η = (FW ![1, (A : ℝ) / N, (B : ℝ) / N] x / halfPerim x - 1) / 2 := ⟨_, rfl⟩
  have hη : 0 < η := by
    have : 1 < FW ![1, (A : ℝ) / N, (B : ℝ) / N] x / halfPerim x := by
      rw [lt_div_iff₀ hWpos]; linarith
    rw [hηdef]; linarith
  have hg : (N : ℝ) * (1 + 2 * η) ≤ gF k F ![N, A, B] := by
    refine le_trans (le_of_eq ?_) h34
    rw [hFWw, hηdef]
    field_simp
    ring
  -- a tensor `T₀` of format `2^{h(N, A, B)}` with `log F(T₀) > hN(1 + η)`
  rw [gF] at hg
  have hlt : (N : ℝ) * (1 + η) < N * (1 + 2 * η) := by nlinarith
  obtain ⟨r, ⟨h, hh, c, hc, rfl⟩, hr⟩ := exists_lt_of_lt_csSup
    (by exact ⟨_, 1, le_refl 1, fun _ => (1 : k), fun h0 => one_ne_zero
      (congrFun h0 (fun j => ⟨0, pow_pos (by norm_num) _⟩)), rfl⟩) (lt_of_lt_of_le hlt hg)
  set T₀ := Tensor.ofArray (fun j => 2 ^ (h * (![N, A, B] : Fin 3 → ℕ) j)) c with hT₀def
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hpr : (N : ℝ) * (1 + η) * h < Real.logb 2 (F T₀ : ℝ) := by
    have := hr
    rw [SpectralPoint.price, one_div, inv_mul_eq_div, lt_div_iff₀ hh'] at this
    exact this
  have hFpos : (0 : ℝ) < F T₀ := by
    rcases (NNReal.coe_nonneg (F T₀)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', Real.logb_zero] at hpr
      nlinarith
  have hT₀ : (2 : ℝ) ^ ((N : ℝ) * (1 + η) * h) < F T₀ :=
    (Real.lt_logb_iff_rpow_lt one_lt_two hFpos).1 hpr
  -- `R̃(T₀) ≥ F(T₀)`
  have hdual := CapsetPaper.strassenDuality k (Fin 3) (by simp)
  have hR₀ : (F T₀ : ℝ) ≤ T₀.asymptoticRank := (hdual T₀).2 ⟨F, rfl⟩
  -- every `D = 2^{hN(m+1)}` works
  have hmem : ∀ m : ℕ, 2 ^ (h * N * (m + 1)) ∈ {D : ℕ | GenericallyHolds (k := k) (formatDab D a b)
      fun T => T.localRank 0 = D ∧ T.localRank 1 = ⌊(D : ℝ) ^ a⌋₊ ∧
        T.localRank 2 = ⌊(D : ℝ) ^ b⌋₊ ∧ (D : ℝ) ^ (1 + η) ≤ T.asymptoticRank} := by
    intro m
    set D := 2 ^ (h * N * (m + 1)) with hD
    have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast Nat.one_le_two_pow
    -- `R̃(T₀^{⊗(m+1)}) > D^{1+η}`
    have hRm : (D : ℝ) ^ (1 + η) < (T₀.tpow (m + 1)).asymptoticRank := by
      rw [asymptoticRank_tpow T₀ (Nat.succ_pos m)]
      have e : ((D : ℕ) : ℝ) ^ (1 + η) = ((2 : ℝ) ^ ((N : ℝ) * (1 + η) * h)) ^ (m + 1) := by
        rw [hD, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ _),
          ← Real.rpow_mul (by norm_num)]
        congr 1
        push_cast
        ring
      rw [e]
      exact lt_of_lt_of_le (pow_lt_pow_left₀ hT₀ (by positivity) (Nat.succ_ne_zero m))
        (pow_le_pow_left₀ (NNReal.coe_nonneg _) hR₀ (m + 1))
    -- the bounds `2^{h(m+1)A} ≤ ⌊D^a⌋`, `2^{h(m+1)B} ≤ ⌊D^b⌋`
    have eA : 2 ^ (A * (h * (m + 1))) ≤ ⌊(D : ℝ) ^ a⌋₊ := by
      rw [hD, show h * N * (m + 1) = N * (h * (m + 1)) by ring]
      exact pow_le_floor_rpow hN hAN
    have eB : 2 ^ (B * (h * (m + 1))) ≤ ⌊(D : ℝ) ^ b⌋₊ := by
      rw [hD, show h * N * (m + 1) = N * (h * (m + 1)) by ring]
      exact pow_le_floor_rpow hN hBN
    have hfa : ⌊(D : ℝ) ^ a⌋₊ ≤ D := Nat.floor_le_of_le (by
      calc (D : ℝ) ^ a ≤ (D : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 ha1
        _ = D := Real.rpow_one _)
    have hfb : ⌊(D : ℝ) ^ b⌋₊ ≤ D := Nat.floor_le_of_le (by
      calc (D : ℝ) ^ b ≤ (D : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 hb1
        _ = D := Real.rpow_one _)
    have hfa1 : 1 ≤ ⌊(D : ℝ) ^ a⌋₊ := le_trans Nat.one_le_two_pow eA
    have hfb1 : 1 ≤ ⌊(D : ℝ) ^ b⌋₊ := le_trans Nat.one_le_two_pow eB
    -- `T₀^{⊗(m+1)}` fits in the format
    have hcard : ∀ j, Fintype.card ((T₀.tpow (m + 1)).idx j) ≤ formatDab D a b j := by
      intro j
      rw [card_tpow_idx, card_ofArray_idx, ← pow_mul]
      fin_cases j
      · show 2 ^ (h * N * (m + 1)) ≤ D
        exact le_refl _
      · show 2 ^ (h * A * (m + 1)) ≤ ⌊(D : ℝ) ^ a⌋₊
        rw [show h * A * (m + 1) = A * (h * (m + 1)) by ring]
        exact eA
      · show 2 ^ (h * B * (m + 1)) ≤ ⌊(D : ℝ) ^ b⌋₊
        rw [show h * B * (m + 1) = B * (h * (m + 1)) by ring]
        exact eB
    obtain ⟨f₀, hf₀⟩ := exists_le_ofArray (T₀.tpow (m + 1)) (formatDab D a b) hcard
    have hRf₀ : (D : ℝ) ^ (1 + η) < (Tensor.ofArray (formatDab D a b) f₀).asymptoticRank :=
      lt_of_lt_of_le hRm (asymptoticRank_mono hf₀)
    -- Lemma 3.5
    have h35 : GenericallyHolds (k := k) (formatDab D a b)
        (fun T => (D : ℝ) ^ (1 + η) < T.asymptoticRank) :=
      (lemma_3_5 k hcalc hzar (formatDab D a b) ((D : ℝ) ^ (1 + η)) (by positivity)).2 f₀ hRf₀
    -- generic conciseness
    have hyp0 : formatDab D a b 0 ≤ ∏ j' ∈ Finset.univ.erase 0, formatDab D a b j' := by
      rw [prod_erase_fin3_zero]
      show D ≤ ⌊(D : ℝ) ^ a⌋₊ * ⌊(D : ℝ) ^ b⌋₊
      calc D = 2 ^ (N * (h * (m + 1))) := by rw [hD]; ring_nf
        _ ≤ 2 ^ ((A + B) * (h * (m + 1))) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hNAB)
        _ = 2 ^ (A * (h * (m + 1))) * 2 ^ (B * (h * (m + 1))) := by rw [add_mul, pow_add]
        _ ≤ _ := Nat.mul_le_mul eA eB
    have hyp1 : formatDab D a b 1 ≤ ∏ j' ∈ Finset.univ.erase 1, formatDab D a b j' := by
      rw [prod_erase_fin3_one]
      show ⌊(D : ℝ) ^ a⌋₊ ≤ D * ⌊(D : ℝ) ^ b⌋₊
      calc ⌊(D : ℝ) ^ a⌋₊ ≤ D := hfa
        _ = D * 1 := (mul_one _).symm
        _ ≤ D * ⌊(D : ℝ) ^ b⌋₊ := Nat.mul_le_mul_left _ hfb1
    have hyp2 : formatDab D a b 2 ≤ ∏ j' ∈ Finset.univ.erase 2, formatDab D a b j' := by
      rw [prod_erase_fin3_two]
      show ⌊(D : ℝ) ^ b⌋₊ ≤ D * ⌊(D : ℝ) ^ a⌋₊
      calc ⌊(D : ℝ) ^ b⌋₊ ≤ D := hfb
        _ = D * 1 := (mul_one _).symm
        _ ≤ D * ⌊(D : ℝ) ^ a⌋₊ := Nat.mul_le_mul_left _ hfa1
    have hgen := (polyGeneric_localRank (k := k) _ 0 hyp0).and
      ((polyGeneric_localRank (k := k) _ 1 hyp1).and
        ((polyGeneric_localRank (k := k) _ 2 hyp2).and (GenericallyHolds.polyGeneric h35)))
    show GenericallyHolds (k := k) (formatDab D a b) (fun T => T.localRank 0 = D ∧
      T.localRank 1 = ⌊(D : ℝ) ^ a⌋₊ ∧ T.localRank 2 = ⌊(D : ℝ) ^ b⌋₊ ∧
        (D : ℝ) ^ (1 + η) ≤ T.asymptoticRank)
    exact (hgen.mono fun T hT => ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.le⟩).genericallyHolds
  have hinj : Function.Injective (fun m : ℕ => 2 ^ (h * N * (m + 1))) := by
    intro m m' e
    have e' := Nat.pow_right_injective (le_refl 2) e
    have := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hh hN) e'
    omega
  have hinf := Set.infinite_of_injective_forall_mem hinj hmem
  refine ⟨⟨η, hη, hinf⟩, fun hex => ?_⟩
  -- `(a, b) ∉ ℰ`: a generic tensor of a format with `D ≥ 2` violates `R̃ = r₁`
  obtain ⟨D, hD, hD2⟩ := hinf.exists_gt 1
  obtain ⟨Z, -, hZne, hQ⟩ := hD
  obtain ⟨f, hf⟩ : ∃ f, f ∉ Z := by
    by_contra h'
    push Not at h'
    exact hZne (Set.eq_univ_of_forall h')
  obtain ⟨h0, h1, h2, h3⟩ := hQ f hf
  have hDr : (1 : ℝ) < D := by exact_mod_cast hD2
  have hEx := hex.2.2 (Tensor.ofArray (formatDab D a b) f) (by rw [h0]; omega)
    (by rw [h1, h0]; exact Nat.floor_le (by positivity))
    (by rw [h2, h0]; exact Nat.floor_le (by positivity))
  rw [h0] at hEx
  have hlt' : (D : ℝ) < (D : ℝ) ^ (1 + η) := by
    calc (D : ℝ) = (D : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < (D : ℝ) ^ (1 + η) := Real.rpow_lt_rpow_of_exponent_lt hDr (by linarith)
  linarith

end CapsetPaper.PartI.Euclid

end
