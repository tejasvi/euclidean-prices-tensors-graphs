import CapsetPaper.PartI.QH.LiuAlt
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Geometric core for nearly balanced formats (proofs of Theorem 7.4, Corollary 7.5, Prop. 7.8, Remark 7.9)

Source: Paper II v7 (`FINAL_8`), §7.6 (proof of Theorem 7.4) and §7.7 (Proposition 7.8, Remark 7.9).

* `balance a`: the balance parameter `δ = min_{A ⊆ [k]} |1/2 - ∑_{i ∈ A} a_i|`; `subset_sum_le_K`,
  `balance_uniform_odd`.
* `one_dim_median`, `one_dim_count_gt` (`eq:count`), `one_dim_count_med` (`eq:countmed`): the
  one-dimensional weighted median and counting identities on `[0, D]`.
* `tight_excess`: `d ≤ |c - s| + y² / (2 gap)` whenever `d² ≤ (c - s)² + y²` and `gap ≤ |c - s|`.
* `balanced_geo_master`: the unified Case 1 / Case 2 reduction on a Hadamard spectral space with
  sites `x : Fin k → Y` (`d ≤ 1`, `δ3 ≤ 1`, quadratic mass inequality) and parameters `(κ, C₃, μ)`.
  Assuming `∀ y, K < H y` and the Case 1 condition, it produces the diameter `D = 1 - η`, a loose
  median site `i*` at `z* ∈ [(κ + μ) η, D/2]` with `h* ≤ z*`, both Lemma 7.3 and `eq:qhinf` height
  inequalities, and the upper bound `H(γ z*) - K ≤ a* h* - K₁ η - (a* - 2δ) z*` with
  `K₁ = K - C₃² / (2 μ)`.
* `balanced_case2_ge4` and `balanced_case2_lt4`: the two algebraic subcases (`a* ≥ 4δ` gives `≤ 0`;
  `a* < 4δ` gives `≤ a*² / (K₁ g₀)`).
-/

namespace CapsetPaper.PartI.QH

open Set Finset CapsetPaper.Geom CapsetPaper.PartI

universe u

/-! ### Balance parameter -/

/-- The balance parameter `δ = min_{A ⊆ [k]} |1/2 - ∑_{i ∈ A} a_i|` of weights `a : Fin k → ℝ`. -/
noncomputable def balance {k : ℕ} (a : Fin k → ℝ) : ℝ :=
  (Finset.univ : Finset (Finset (Fin k))).inf' Finset.univ_nonempty
    (fun A => |1 / 2 - ∑ i ∈ A, a i|)

theorem balance_le {k : ℕ} (a : Fin k → ℝ) (A : Finset (Fin k)) :
    balance a ≤ |1 / 2 - ∑ i ∈ A, a i| :=
  Finset.inf'_le (fun B => |1 / 2 - ∑ i ∈ B, a i|) (Finset.mem_univ A)

theorem balance_nonneg {k : ℕ} (a : Fin k → ℝ) : 0 ≤ balance a :=
  (Finset.le_inf'_iff _ _).2 fun _ _ => abs_nonneg _

theorem balance_le_half {k : ℕ} (a : Fin k → ℝ) : balance a ≤ 1 / 2 := by
  have h := balance_le a ∅
  simp only [Finset.sum_empty, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  exact h

/-- Every subset sum at most `1/2` is at most `K = 1/2 - δ`. -/
theorem subset_sum_le_K {k : ℕ} {a : Fin k → ℝ} {A : Finset (Fin k)}
    (h : ∑ i ∈ A, a i ≤ 1 / 2) : ∑ i ∈ A, a i ≤ 1 / 2 - balance a := by
  have hb := balance_le a A
  rw [abs_of_nonneg (by linarith)] at hb
  linarith

/-- For the uniform weights `1/(2m+1)` on `2m+1` parties, `δ = 1 / (2(2m+1))`. -/
theorem balance_uniform_odd (m : ℕ) :
    balance (fun _ : Fin (2 * m + 1) => (1 : ℝ) / (2 * m + 1 : ℕ)) =
      1 / (2 * ((2 * m + 1 : ℕ) : ℝ)) := by
  set k : ℕ := 2 * m + 1 with hkdef
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  apply le_antisymm
  · -- attained at `{i : i.val < m}` of cardinality `m`
    set A : Finset (Fin k) := Finset.univ.filter fun i => i.val < m
    have hcard : A.card = m := by
      have h1 : A = Finset.image (fun j : Fin m => (⟨j.val, by omega⟩ : Fin k)) Finset.univ := by
        ext i
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
        · rintro ⟨j, rfl⟩; exact j.isLt
      rw [h1, Finset.card_image_of_injective _ (fun a b h => Fin.ext (Fin.mk.inj h)),
        Finset.card_fin]
    have hle := balance_le (fun _ : Fin k => (1 : ℝ) / (k : ℝ)) A
    have hsum : ∑ _i ∈ A, (1 : ℝ) / (k : ℝ) = (m : ℝ) / (k : ℝ) := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
    rw [hsum] at hle
    have heq : 1 / 2 - (m : ℝ) / (k : ℝ) = 1 / (2 * (k : ℝ)) := by
      have hk : (k : ℝ) = 2 * (m : ℝ) + 1 := by rw [hkdef]; push_cast; ring
      field_simp; linarith
    rw [heq, abs_of_pos (by positivity)] at hle
    exact hle
  · apply (Finset.le_inf'_iff _ _).2
    intro A _
    have hsum : ∑ _i ∈ A, (1 : ℝ) / (k : ℝ) = (A.card : ℝ) / (k : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsum]
    have heq : 1 / 2 - (A.card : ℝ) / (k : ℝ) = ((k : ℝ) - 2 * (A.card : ℝ)) / (2 * (k : ℝ)) := by
      field_simp
    rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rcases le_or_gt (2 * A.card) k with hle | hgt
    · have hlt : 2 * A.card + 1 ≤ k := by omega
      have : (1 : ℝ) ≤ (k : ℝ) - 2 * (A.card : ℝ) := by
        have h' : ((2 * A.card + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlt
        push_cast at h'; linarith
      linarith [le_abs_self ((k : ℝ) - 2 * (A.card : ℝ))]
    · have hge : k + 1 ≤ 2 * A.card := by omega
      have : (1 : ℝ) ≤ 2 * (A.card : ℝ) - (k : ℝ) := by
        have h' : ((k + 1 : ℕ) : ℝ) ≤ ((2 * A.card : ℕ) : ℝ) := by exact_mod_cast hge
        push_cast at h'; linarith
      linarith [neg_le_abs ((k : ℝ) - 2 * (A.card : ℝ))]

/-! ### One-dimensional median and counting identities -/

/-- Weighted median of points `z : Fin k → [0, D]` with weights `a : Fin k → ℝ≥0`, `∑ a_i = 1`,
`K = 1/2 - balance a`: produces a median site `i*` and a partition `L' ∪ {i*} ∪ R'` with
`a(L') ≤ K`, `a(R') ≤ K`, `z_i ≤ z_{i*}` on `L'`, `z_{i*} ≤ z_i` on `R'`. -/
theorem one_dim_median {k : ℕ} [NeZero k] (z a : Fin k → ℝ)
    (hsum : ∑ i, a i = 1) :
    ∃ (iS : Fin k) (L' R' : Finset (Fin k)),
      Disjoint L' R' ∧ iS ∉ L' ∧ iS ∉ R' ∧
      L' ∪ insert iS R' = Finset.univ ∧
      (∀ i ∈ L', z i ≤ z iS) ∧ (∀ i ∈ R', z iS ≤ z i) ∧
      ∑ i ∈ L', a i ≤ 1 / 2 - balance a ∧ ∑ i ∈ R', a i ≤ 1 / 2 - balance a := by
  classical
  set σ : Equiv.Perm (Fin k) := Tuple.sort z with hσdef
  have hmono : Monotone (z ∘ σ) := Tuple.monotone_sort z
  set S : Finset (Fin k) :=
    Finset.univ.filter fun j : Fin k => 1 / 2 ≤ ∑ l ∈ Finset.univ.filter (· ≤ j), a (σ l)
  have hSne : S.Nonempty := by
    have hlast : (⟨k - 1, Nat.sub_lt (NeZero.pos k) zero_lt_one⟩ : Fin k) ∈ S := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hall : Finset.univ.filter (fun l : Fin k => l ≤ ⟨k - 1, Nat.sub_lt (NeZero.pos k) zero_lt_one⟩) =
          Finset.univ := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        show l.val ≤ k - 1; omega
      rw [hall, Equiv.sum_comp σ a, hsum]; norm_num
    exact ⟨_, hlast⟩
  set jS : Fin k := S.min' hSne with hjSdef
  have hjS_mem : jS ∈ S := Finset.min'_mem S hSne
  have hjS_le : ∀ j ∈ S, jS ≤ j := fun j hj => Finset.min'_le S j hj
  set iS : Fin k := σ jS with hiSdef
  set L' : Finset (Fin k) := Finset.univ.filter fun i => σ.symm i < jS with hL'def
  set R' : Finset (Fin k) := Finset.univ.filter fun i => jS < σ.symm i with hR'def
  have hdisj : Disjoint L' R' := by
    rw [Finset.disjoint_left]
    intro i hiL hiR
    rw [hL'def, Finset.mem_filter] at hiL
    rw [hR'def, Finset.mem_filter] at hiR
    exact lt_asymm hiL.2 hiR.2
  have hiL : iS ∉ L' := by
    rw [hL'def, Finset.mem_filter, hiSdef, Equiv.symm_apply_apply]
    exact fun h => lt_irrefl _ h.2
  have hiR : iS ∉ R' := by
    rw [hR'def, Finset.mem_filter, hiSdef, Equiv.symm_apply_apply]
    exact fun h => lt_irrefl _ h.2
  have huniv : L' ∪ insert iS R' = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_insert, hL'def, hR'def, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy (σ.symm i) jS with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [hiSdef, ← h, Equiv.apply_symm_apply]))
    · exact Or.inr (Or.inr h)
  have hzL : ∀ i ∈ L', z i ≤ z iS := by
    intro i hi
    rw [hL'def, Finset.mem_filter] at hi
    have h1 := hmono hi.2.le
    simpa [Function.comp, hiSdef] using h1
  have hzR : ∀ i ∈ R', z iS ≤ z i := by
    intro i hi
    rw [hR'def, Finset.mem_filter] at hi
    have h1 := hmono hi.2.le
    simpa [Function.comp, hiSdef] using h1
  -- `a(L') < 1/2`, hence `a(L') ≤ K`
  have haL_half : ∑ i ∈ L', a i ≤ 1 / 2 := by
    by_cases hLne : L'.Nonempty
    · have hlt_ne : (Finset.univ.filter fun l : Fin k => l < jS).Nonempty := by
        obtain ⟨i, hi⟩ := hLne
        rw [hL'def, Finset.mem_filter] at hi
        exact ⟨σ.symm i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.2⟩⟩
      set j1 := (Finset.univ.filter fun l : Fin k => l < jS).max' hlt_ne
      have hj1_lt : j1 < jS := (Finset.mem_filter.1 (Finset.max'_mem _ hlt_ne)).2
      have hj1_not : j1 ∉ S := fun h => not_le_of_gt hj1_lt (hjS_le j1 h)
      have hsub : ∑ i ∈ L', a i = ∑ l ∈ Finset.univ.filter (· ≤ j1), a (σ l) := by
        refine Finset.sum_nbij' (fun i => σ.symm i) (fun l => σ l) ?_ ?_ ?_ ?_ ?_
        · intro i hi
          rw [hL'def, Finset.mem_filter] at hi
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
            Finset.le_max' (Finset.univ.filter fun l : Fin k => l < jS) (σ.symm i)
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.2⟩)⟩
        · intro l hl
          rw [Finset.mem_filter] at hl
          rw [hL'def, Finset.mem_filter, Equiv.symm_apply_apply]
          exact ⟨Finset.mem_univ _, lt_of_le_of_lt hl.2 hj1_lt⟩
        · intro i _; exact Equiv.apply_symm_apply σ i
        · intro l _; exact Equiv.symm_apply_apply σ l
        · intro i _; simp
      rw [hsub]
      rw [Finset.mem_filter] at hj1_not
      push Not at hj1_not
      exact (hj1_not (Finset.mem_univ _)).le
    · rw [Finset.not_nonempty_iff_eq_empty.1 hLne, Finset.sum_empty]; norm_num
  -- `a(R') ≤ 1/2`, hence `a(R') ≤ K`
  have haR_half : ∑ i ∈ R', a i ≤ 1 / 2 := by
    have hle_sum : ∑ l ∈ Finset.univ.filter (· ≤ jS), a (σ l) = ∑ i ∈ L', a i + a iS := by
      have hbij : ∑ l ∈ Finset.univ.filter (· ≤ jS), a (σ l) =
          ∑ i ∈ insert iS L', a i := by
        refine Finset.sum_nbij' (fun l => σ l) (fun i => σ.symm i) ?_ ?_ ?_ ?_ ?_
        · intro l hl
          rw [Finset.mem_filter] at hl
          rw [Finset.mem_insert, hL'def, Finset.mem_filter, Equiv.symm_apply_apply]
          rcases eq_or_lt_of_le hl.2 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨Finset.mem_univ _, hlt⟩
        · intro i hi
          rw [Finset.mem_insert, hL'def, Finset.mem_filter] at hi
          rw [Finset.mem_filter]
          rcases hi with rfl | ⟨_, hlt⟩
          · exact ⟨Finset.mem_univ _, by rw [hiSdef, Equiv.symm_apply_apply]⟩
          · exact ⟨Finset.mem_univ _, hlt.le⟩
        · intro l _; exact Equiv.symm_apply_apply σ l
        · intro i _; exact Equiv.apply_symm_apply σ i
        · intro l _; rfl
      rw [hbij, Finset.sum_insert hiL, add_comm]
    have hpart : ∑ i ∈ L', a i + a iS + ∑ i ∈ R', a i = 1 := by
      have hdisj' : Disjoint L' (insert iS R') :=
        Finset.disjoint_insert_right.2 ⟨hiL, hdisj⟩
      rw [← hsum, ← huniv, Finset.sum_union hdisj', Finset.sum_insert hiR]
      ring
    have hge : 1 / 2 ≤ ∑ i ∈ L', a i + a iS := by
      rw [← hle_sum]; exact (Finset.mem_filter.1 hjS_mem).2
    linarith
  exact ⟨iS, L', R', hdisj, hiL, hiR, huniv, hzL, hzR,
    subset_sum_le_K haL_half, subset_sum_le_K haR_half⟩

/-- **Equation `eq:count`** for `z* < c ≤ D/2`: with `L = {i : z_i ≤ c}`, `R = {i : c < z_i}`,
`e_i(c) = z_i` on `L` and `D - z_i` on `R`,
`∑ a_i |c - z_i| ≤ K D + 2 δ c - ∑ a_i e_i(c)`. -/
theorem one_dim_count_gt {k : ℕ} {z a : Fin k → ℝ} {D c : ℝ} (hsum : ∑ i, a i = 1)
    {iS : Fin k} {L' R' : Finset (Fin k)} (hiL : iS ∉ L') (hiR : iS ∉ R')
    (huniv : L' ∪ insert iS R' = Finset.univ)
    (hzL : ∀ i ∈ L', z i ≤ z iS) (haR : ∑ i ∈ R', a i ≤ 1 / 2 - balance a)
    (ha : ∀ i, 0 ≤ a i) (hc1 : z iS < c) (hc2 : c ≤ D / 2) :
    let K := 1 / 2 - balance a
    let δ := balance a
    ∑ i, a i * |c - z i| ≤
      K * D + 2 * δ * c - ∑ i, a i * (if z i ≤ c then z i else D - z i) := by
  classical
  intro K δ
  set L : Finset (Fin k) := Finset.univ.filter fun i => z i ≤ c
  set R : Finset (Fin k) := Finset.univ.filter fun i => ¬ z i ≤ c
  have hRsub : R ⊆ R' := by
    intro i hi
    rw [Finset.mem_filter] at hi
    have hmem : i ∈ L' ∪ insert iS R' := by rw [huniv]; exact Finset.mem_univ i
    simp only [Finset.mem_union, Finset.mem_insert] at hmem
    rcases hmem with hL' | rfl | hR'
    · exfalso; exact hi.2 ((hzL i hL').trans hc1.le)
    · exfalso; exact hi.2 hc1.le
    · exact hR'
  have haRle : ∑ i ∈ R, a i ≤ K :=
    (Finset.sum_le_sum_of_subset_of_nonneg hRsub fun i _ _ => ha i).trans haR
  have hident : ∑ i, a i * |c - z i| + ∑ i, a i * (if z i ≤ c then z i else D - z i) =
      (∑ i ∈ R, a i) * (D - 2 * c) + c := by
    have hterm : ∀ i : Fin k, a i * |c - z i| + a i * (if z i ≤ c then z i else D - z i) =
        a i * c + (if ¬ z i ≤ c then a i * (D - 2 * c) else 0) := by
      intro i
      by_cases hle : z i ≤ c
      · rw [ite_eq_left hle, ite_eq_right (not_not.2 hle), abs_of_nonneg (by linarith)]; ring
      · rw [ite_eq_right hle, ite_eq_left hle, abs_of_neg (by linarith)]; ring
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hterm i,
      Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul, ← Finset.sum_filter,
      ← Finset.sum_mul, add_comm]
  have hD2c : 0 ≤ D - 2 * c := by linarith
  have hstep : (∑ i ∈ R, a i) * (D - 2 * c) + c ≤ K * (D - 2 * c) + c := by
    nlinarith [mul_le_mul_of_nonneg_right haRle hD2c]
  have hK : K * (D - 2 * c) + c = K * D + 2 * δ * c := by dsimp only [K, δ]; ring
  linarith

/-- **Equation `eq:countmed`** at `c = z* ≤ D/2`:
`∑ a_i |z* - z_i| ≤ K D - (a* - 2 δ) z* - ∑_{i ∈ L'} a_i z_i - ∑_{i ∈ R'} a_i (D - z_i)`. -/
theorem one_dim_count_med {k : ℕ} {z a : Fin k → ℝ} {D : ℝ} (hsum : ∑ i, a i = 1)
    {iS : Fin k} {L' R' : Finset (Fin k)} (hdisj : Disjoint L' R') (hiL : iS ∉ L') (hiR : iS ∉ R')
    (huniv : L' ∪ insert iS R' = Finset.univ)
    (hzL : ∀ i ∈ L', z i ≤ z iS) (hzR : ∀ i ∈ R', z iS ≤ z i)
    (haL : ∑ i ∈ L', a i ≤ 1 / 2 - balance a) (haR : ∑ i ∈ R', a i ≤ 1 / 2 - balance a)
    (hz_half : z iS ≤ D / 2) :
    let K := 1 / 2 - balance a
    let δ := balance a
    2 * δ ≤ a iS ∧
      ∑ i, a i * |z iS - z i| ≤
        K * D - (a iS - 2 * δ) * z iS - ∑ i ∈ L', a i * z i - ∑ i ∈ R', a i * (D - z i) := by
  intro K δ
  have hdisj' : Disjoint L' (insert iS R') := Finset.disjoint_insert_right.2 ⟨hiL, hdisj⟩
  have hpart : ∑ i ∈ L', a i + a iS + ∑ i ∈ R', a i = 1 := by
    rw [← hsum, ← huniv, Finset.sum_union hdisj', Finset.sum_insert hiR]; ring
  have hslack : (K - ∑ i ∈ L', a i) + (K - ∑ i ∈ R', a i) = a iS - 2 * δ := by
    dsimp only [K, δ]; linarith
  have haS_ge : 2 * δ ≤ a iS := by linarith [haL, haR]
  have hsplit : ∑ i, a i * |z iS - z i| =
      ∑ i ∈ L', a i * (z iS - z i) + ∑ i ∈ R', a i * (z i - z iS) := by
    rw [← huniv, Finset.sum_union hdisj', Finset.sum_insert hiR, sub_self, abs_zero, mul_zero,
      zero_add]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [abs_of_nonneg (by linarith [hzL i hi])]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [abs_of_nonpos (by linarith [hzR i hi])]; ring
  have hLsum : ∑ i ∈ L', a i * (z iS - z i) = (∑ i ∈ L', a i) * z iS - ∑ i ∈ L', a i * z i := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hRsum : ∑ i ∈ R', a i * (z i - z iS) =
      (∑ i ∈ R', a i) * (D - z iS) - ∑ i ∈ R', a i * (D - z i) := by
    have h1 : ∀ i ∈ R', a i * (z i - z iS) = a i * (D - z iS) - a i * (D - z i) := fun i _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hident : (∑ i ∈ L', a i) * z iS + (∑ i ∈ R', a i) * (D - z iS) =
      K * D - (K - ∑ i ∈ L', a i) * z iS - (K - ∑ i ∈ R', a i) * (D - z iS) := by ring
  have hineq : (a iS - 2 * δ) * z iS ≤
      (K - ∑ i ∈ L', a i) * z iS + (K - ∑ i ∈ R', a i) * (D - z iS) := by
    rw [← hslack]
    have hRnn : 0 ≤ K - ∑ i ∈ R', a i := by linarith
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : z iS ≤ D - z iS) hRnn]
  refine ⟨haS_ge, ?_⟩
  rw [hsplit, hLsum, hRsum]
  linarith

/-! ### Excess of a tight site -/

/-- For any `d ≥ 0` with `d² ≤ (c - s)² + y²` and `0 < gap ≤ |c - s|`,
`d ≤ |c - s| + y² / (2 gap)`. -/
theorem tight_excess {d c s y gap : ℝ} (hgap : 0 < gap) (hcs : gap ≤ |c - s|)
    (hsq : d ^ 2 ≤ (c - s) ^ 2 + y ^ 2) :
    d ≤ |c - s| + y ^ 2 / (2 * gap) := by
  have habs : 0 < |c - s| := lt_of_lt_of_le hgap hcs
  have h1 : d ≤ |c - s| + y ^ 2 / (2 * |c - s|) := by
    apply le_of_sq_le_sq' (by positivity)
    have hexp : (|c - s| + y ^ 2 / (2 * |c - s|)) ^ 2 =
        (c - s) ^ 2 + y ^ 2 + (y ^ 2 / (2 * |c - s|)) ^ 2 := by
      have habs0 : |c - s| ≠ 0 := habs.ne'
      have : |c - s| ^ 2 = (c - s) ^ 2 := sq_abs (c - s)
      field_simp; rw [this]; ring
    rw [hexp]; linarith [sq_nonneg (y ^ 2 / (2 * |c - s|))]
  have h2 : y ^ 2 / (2 * |c - s|) ≤ y ^ 2 / (2 * gap) :=
    div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by linarith)
  linarith

/-! ### Master geometric theorem (unifies Theorem 7.4, Corollary 7.5, Prop. 7.8, Remark 7.9) -/

set_option maxHeartbeats 1000000 in
/-- **Master geometric reduction** for nearly balanced formats.

Given `k ≥ 2` sites `x : Fin k → Y` in a Hadamard spectral space `(Y, P)` over `K_field` with
pairwise distances `≤ 1`, triple prices `δ(x_i, x_j, x_l) ≤ 1`, and the quadratic mass inequality,
and weights `a` with `∑ a_i = 1`, `δ = balance a > 0`, `K = 1/2 - δ`:
assuming `∀ y, K < H y` (where `H y = ∑ a_i d(x_i, y)`), we have `0 < η = 1 - D < 1 - 4 K²`
for a diameter pair `(A, B)`.  Given parameters `κ ≥ 32 / g₀`, `C₃ > 0`, `μ > 0` such that:
* `(κ + μ) η ≤ D / 2`,
* tight sites (`min(d(A, x_i), d(B, x_i)) ≤ κ η`) have comparison altitude `y_i² ≤ C₃² η²`,
* `K₁ := K - C₃² / (2 μ) > 0` and `2 δ (κ + μ) ≤ K₁` (which rules out Case 1),

there exist a loose median site `i*` at `z* ∈ [(κ + μ) η, D / 2]` with altitude `h* ≤ z*` such that:
* `2 δ ≤ a i*`,
* `(g₀ / 4) h*² / (z* + h*) ≤ η`,
* `(h*² / (5 + 2 h* / z*)) · (4 / (D + 2 h*)) ≤ η` (from `eq:qhinf`),
* `H(γ z*) - K ≤ a i* · h* - K₁ · η - (a i* - 2 δ) · z*`. -/
theorem balanced_geo_master {Kf : Type u} [Field Kf] (hcalc : H_calc Kf)
    (hcalcK : H_calc (AlgebraicClosure Kf)) (hlim : H_limits Kf)
    (hfield : H_field Kf (AlgebraicClosure Kf)) (hgeod : H_geod Kf) (hcat : H_cat Kf)
    (hpatch : H_patch Kf) (htri : H_tripod (AlgebraicClosure Kf))
    {Y : Type} [MetricSpace Y] (P : SpectralSpace Kf Y) (hHad : IsHadamard Y)
    {k : ℕ} [NeZero k] (x : Fin k → Y) (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1)
    (hδpos : 0 < balance a)
    (hd1 : ∀ i j, dist (x i) (x j) ≤ 1)
    (hδ3 : ∀ i j l, δ3 P ![x i, x j, x l] ≤ 1)
    (hqm : ∀ b : Fin k → ℝ, (∀ i, 0 ≤ b i) →
      ∑ i, ∑ j, b i * b j * dist (x i) (x j) ≤ (1 / 2) * (∑ i, b i) ^ 2)
    (hgt : ∀ y : Y, 1 / 2 - balance a < ∑ i, a i * dist (x i) y)
    -- parameters (can depend on `D, η` only via universal conditions on `η < 1 - 4 K²`)
    {κ C₃ μ : ℝ} (hκ : 32 / g0 ≤ κ) (hC₃ : 0 < C₃) (hμ : 0 < μ)
    (hDhalf : 1 / 2 ≤ 4 * (1 / 2 - balance a) ^ 2)
    (hc0_le : ∀ η : ℝ, 0 < η → η < 1 - 4 * (1 / 2 - balance a) ^ 2 → (κ + μ) * η ≤ (1 - η) / 2)
    (hcase1 : 2 * balance a * (κ + μ) ≤ (1 / 2 - balance a) - C₃ ^ 2 / (2 * μ))
    (htight : ∀ (iA iB i : Fin k),
      (∀ u v, dist (x u) (x v) ≤ dist (x iA) (x iB)) →
      1 / 2 ≤ dist (x iA) (x iB) → 0 < 1 - dist (x iA) (x iB) →
      1 - dist (x iA) (x iB) < 1 - 4 * (1 / 2 - balance a) ^ 2 →
      min (dist (x iA) (x i)) (dist (x iB) (x i)) ≤ κ * (1 - dist (x iA) (x iB)) →
      dist (x iA) (x i) ^ 2 -
        ((dist (x iA) (x iB) ^ 2 + dist (x iA) (x i) ^ 2 - dist (x iB) (x i) ^ 2) /
          (2 * dist (x iA) (x iB))) ^ 2 ≤ C₃ ^ 2 * (1 - dist (x iA) (x iB)) ^ 2) :
    let δ := balance a
    let K := 1 / 2 - δ
    let K₁ := K - C₃ ^ 2 / (2 * μ)
    ∃ (y : Y) (D η zS hS aS : ℝ),
      1 / 2 ≤ D ∧ D ≤ 1 ∧ η = 1 - D ∧ 0 < η ∧ η < 1 - 4 * K ^ 2 ∧
      (κ + μ) * η ≤ zS ∧ zS ≤ D / 2 ∧ 0 ≤ hS ∧ hS ≤ zS ∧ 2 * δ ≤ aS ∧
      (∃ i : Fin k, a i = aS) ∧
      (g0 / 4) * hS ^ 2 / (zS + hS) ≤ η ∧
      (hS ^ 2 / (5 + 2 * hS / zS)) * (4 / (D + 2 * hS)) ≤ η ∧
      (∑ i, a i * dist (x i) y) - K ≤ aS * hS - K₁ * η - (aS - 2 * δ) * zS := by
  classical
  intro δ K K₁
  have hY : IsCAT0 Y := hHad.1
  have hU := cat0_uniquelyGeodesic Y hY
  have hKeq : K = 1 / 2 - balance a := rfl
  have hδeq : δ = balance a := rfl
  have hK1eq : K₁ = K - C₃ ^ 2 / (2 * μ) := rfl
  rw [← hKeq] at hDhalf hc0_le hcase1 htight hgt
  rw [← hδeq] at hcase1
  rw [← hK1eq] at hcase1
  have hK0 : 0 ≤ K := by dsimp only [K, δ]; linarith [balance_le_half a]
  -- diameter pair `(iA0, iB0)`
  have hne2 : (Finset.univ : Finset (Fin k × Fin k)).Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  obtain ⟨⟨iA0, iB0⟩, -, hdiam0⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin k × Fin k)) (fun p => dist (x p.1) (x p.2)) hne2
  set D := dist (x iA0) (x iB0) with hDdef
  set η := 1 - D with hηdef
  have hD1 : D ≤ 1 := hd1 iA0 iB0
  have hη0 : 0 ≤ η := by linarith
  -- CAT(0) variance gives `K² < D / 4`, hence `η < 1 - 4 K²` and `D ≥ 1/2`
  have hK2D : K ^ 2 < D / 4 := by
    obtain ⟨yb, hcs, hvar⟩ := cat0_variance hHad x a ha hsum
    have hKb : K < ∑ i, a i * dist (x i) yb := hgt yb
    have hsq1 : K ^ 2 < (∑ i, a i * dist (x i) yb) ^ 2 := by nlinarith
    have hsum_le : ∑ i, ∑ j, a i * a j * dist (x i) (x j) ^ 2 ≤
        D * ∑ i, ∑ j, a i * a j * dist (x i) (x j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hdij : dist (x i) (x j) ≤ D := hdiam0 (i, j) (Finset.mem_univ _)
      have hnn : 0 ≤ a i * a j * dist (x i) (x j) := mul_nonneg (mul_nonneg (ha i) (ha j)) dist_nonneg
      have h1 : a i * a j * dist (x i) (x j) ^ 2 = (a i * a j * dist (x i) (x j)) * dist (x i) (x j) := by
        ring
      have h2 : D * (a i * a j * dist (x i) (x j)) = (a i * a j * dist (x i) (x j)) * D := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hdij hnn
    have hq := hqm a ha
    rw [hsum, one_pow, mul_one] at hq
    have hDpos0 : 0 ≤ D := dist_nonneg
    nlinarith
  have hη_lt : η < 1 - 4 * K ^ 2 := by linarith
  have hDlo : 1 / 2 ≤ D := by linarith [hDhalf]
  -- `η > 0` (otherwise `D = 1`, Lemma 7.3 forces every site onto `[A, B]` and median gives `H ≤ K`)
  have hηpos : 0 < η := by
    rcases eq_or_lt_of_le hη0 with h0 | hpos
    · exfalso
      have hD_eq1 : D = 1 := by linarith
      choose π hπseg hπnear using fun i => exists_nearest_on_geodSeg hHad (x iA0) (x iB0) (x i)
      have hzero : ∀ i, dist (π i) (x i) = 0 := by
        intro i
        have hqh := (quadratic_height hcalc hcalcK hlim hfield hgeod hcat hpatch htri P hHad
          ![x iA0, x iB0, x i] (hπseg i) (hπnear i))
        have h1 : D + g0 * dist (π i) (x i) ^ 2 / (D + 2 * dist (π i) (x i)) ≤ 1 :=
          (hqh.1.trans hqh.2).trans (hδ3 iA0 iB0 i)
        rw [hD_eq1] at h1
        have hden : 0 < 1 + 2 * dist (π i) (x i) := by linarith [dist_nonneg (x := π i) (y := x i)]
        have h2 : g0 * dist (π i) (x i) ^ 2 ≤ 0 := by
          have : g0 * dist (π i) (x i) ^ 2 / (1 + 2 * dist (π i) (x i)) ≤ 0 := by linarith
          rwa [div_le_iff₀ hden, zero_mul] at this
        have h3 : dist (π i) (x i) ^ 2 ≤ 0 := by nlinarith [g0_pos]
        exact sq_eq_zero_iff.1 (le_antisymm h3 (sq_nonneg _))
      set σ : Fin k → ℝ := fun i => dist (x iA0) (π i)
      obtain ⟨iS, L', R', hdisj, hiL, hiR, huniv, hzL, hzR, haL, haR⟩ := one_dim_median σ a hsum
      have hγ := geodPath_spec (hY.1 (x iA0) (x iB0))
      have hπeq : ∀ i, geodPath (x iA0) (x iB0) (σ i) = x i := fun i => by
        have h1 := eq_of_dist_add_eq hU hγ (dist_add_of_mem_geodSeg (hπseg i))
        have h2 : π i = x i := dist_eq_zero.1 (hzero i)
        show geodPath (x iA0) (x iB0) (dist (x iA0) (π i)) = x i
        rw [h1, h2]
      have hσI : ∀ i, σ i ∈ Icc (0 : ℝ) D := fun i =>
        ⟨dist_nonneg, by linarith [dist_add_of_mem_geodSeg (hπseg i), dist_nonneg (x := π i) (y := x iB0)]⟩
      have hdist_eq : ∀ i, dist (x i) (geodPath (x iA0) (x iB0) (σ iS)) = |σ iS - σ i| := fun i => by
        rw [← hπeq i, hγ.2.2 (σ i) (hσI i) (σ iS) (hσI iS), abs_sub_comm]
      have hHle : ∑ i, a i * dist (x i) (geodPath (x iA0) (x iB0) (σ iS)) ≤ K := by
        simp_rw [hdist_eq]
        rcases le_total (σ iS) (D / 2) with hle | hge
        · have hm := one_dim_count_med hsum hdisj hiL hiR huniv hzL hzR haL haR hle
          have hL0 : 0 ≤ ∑ i ∈ L', a i * σ i :=
            Finset.sum_nonneg fun i _ => mul_nonneg (ha i) dist_nonneg
          have hR0 : 0 ≤ ∑ i ∈ R', a i * (D - σ i) :=
            Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (by linarith [(hσI i).2])
          have hσ0 : 0 ≤ σ iS := dist_nonneg
          have h1 : 2 * δ ≤ a iS := hm.1
          have h2 : ∑ i, a i * |σ iS - σ i| ≤ K * D - (a iS - 2 * δ) * σ iS - ∑ i ∈ L', a i * σ i - ∑ i ∈ R', a i * (D - σ i) := hm.2
          nlinarith
        · -- reverse `z ↦ D - σ`
          set σ' : Fin k → ℝ := fun i => D - σ i
          have hm := one_dim_count_med (z := σ') (D := D) hsum hdisj.symm hiR hiL
            (by rw [← huniv]; ext i; simp [or_comm])
            (fun i hi => by dsimp only [σ']; linarith [hzR i hi])
            (fun i hi => by dsimp only [σ']; linarith [hzL i hi])
            haR haL (by dsimp only [σ']; linarith)
          have heq : ∑ i, a i * |σ iS - σ i| = ∑ i, a i * |σ' iS - σ' i| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [σ']; rw [show D - σ iS - (D - σ i) = -(σ iS - σ i) by ring, abs_neg]
          rw [heq]
          have hL0 : 0 ≤ ∑ i ∈ R', a i * σ' i :=
            Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (by dsimp only [σ']; linarith [(hσI i).2])
          have hR0 : 0 ≤ ∑ i ∈ L', a i * (D - σ' i) :=
            Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (by dsimp only [σ']; linarith [(hσI i).1])
          have hσ'0 : 0 ≤ σ' iS := by dsimp only [σ']; linarith [(hσI iS).2]
          have h1 : 2 * δ ≤ a iS := hm.1
          have h2 : ∑ i, a i * |σ' iS - σ' i| ≤ K * D - (a iS - 2 * δ) * σ' iS - ∑ i ∈ R', a i * σ' i - ∑ i ∈ L', a i * (D - σ' i) := hm.2
          nlinarith
      linarith [hgt (geodPath (x iA0) (x iB0) (σ iS))]
    · exact hpos
  -- orient `(iA, iB)` so that `z* ≤ D / 2`
  have hκpos : 0 < κ := lt_of_lt_of_le (by have := g0_pos; positivity) hκ
  set τ := κ * η with hτdef
  set c₀ := (κ + μ) * η with hc₀def
  have hc₀_leD : c₀ ≤ D / 2 := by have := hc0_le η hηpos hη_lt; linarith [hηdef]
  have hc₀pos : 0 < c₀ := mul_pos (by linarith) hηpos
  have hτ_lt_c₀ : τ < c₀ := by nlinarith
  -- build initial coordinates on `(iA0, iB0)` to choose orientation
  choose π0 hπ0seg hπ0near using fun i => exists_nearest_on_geodSeg hHad (x iA0) (x iB0) (x i)
  set t0 : Fin k → ℝ := fun i => min (dist (x iA0) (x i)) (dist (x iB0) (x i))
  set s0 : Fin k → ℝ := fun i =>
    (D ^ 2 + dist (x iA0) (x i) ^ 2 - dist (x iB0) (x i) ^ 2) / (2 * D)
  set z0 : Fin k → ℝ := fun i => if t0 i ≤ τ then s0 i else dist (x iA0) (π0 i)
  obtain ⟨iS0, L0, R0, hdisj0, hiL0, hiR0, huniv0, hzL0, hzR0, haL0, haR0⟩ :=
    one_dim_median z0 a hsum
  -- oriented diameter pair `(iA, iB)` with `z* ≤ D / 2`
  obtain ⟨iA, iB, hAB_dist, hdiam, π, hπseg, hπnear, iS, L', R', hdisj, hiL, hiR, huniv,
      hzL, hzR, haL, haR, hz_half⟩ :
      ∃ (iA iB : Fin k) (_ : dist (x iA) (x iB) = D)
        (_ : ∀ u v, dist (x u) (x v) ≤ D)
        (π : Fin k → Y) (_ : ∀ i, π i ∈ geodSeg (x iA) (x iB))
        (_ : ∀ i, ∀ w ∈ geodSeg (x iA) (x iB), dist (x i) (π i) ≤ dist (x i) w)
        (iS : Fin k) (L' R' : Finset (Fin k)),
        Disjoint L' R' ∧ iS ∉ L' ∧ iS ∉ R' ∧ L' ∪ insert iS R' = Finset.univ ∧
        (let t := fun i => min (dist (x iA) (x i)) (dist (x iB) (x i))
         let s := fun i => (D ^ 2 + dist (x iA) (x i) ^ 2 - dist (x iB) (x i) ^ 2) / (2 * D)
         let z := fun i => if t i ≤ τ then s i else dist (x iA) (π i)
         (∀ i ∈ L', z i ≤ z iS) ∧ (∀ i ∈ R', z iS ≤ z i) ∧
         ∑ i ∈ L', a i ≤ K ∧ ∑ i ∈ R', a i ≤ K ∧ z iS ≤ D / 2) := by
    rcases le_total (z0 iS0) (D / 2) with hle | hge
    · exact ⟨iA0, iB0, rfl, fun u v => hdiam0 (u, v) (Finset.mem_univ _),
        π0, hπ0seg, hπ0near, iS0, L0, R0, hdisj0, hiL0, hiR0, huniv0, hzL0, hzR0, haL0, haR0, hle⟩
    · -- swap `iA0` and `iB0`: `z_new = D - z0`, `L'_new = R0`, `R'_new = L0`
      have hswap_t : ∀ i, min (dist (x iB0) (x i)) (dist (x iA0) (x i)) = t0 i :=
        fun i => min_comm _ _
      have hswap_s : ∀ i,
          (D ^ 2 + dist (x iB0) (x i) ^ 2 - dist (x iA0) (x i) ^ 2) / (2 * D) = D - s0 i := by
        intro i; dsimp only [s0]; field_simp; ring
      have hswap_σ : ∀ i, dist (x iB0) (π0 i) = D - dist (x iA0) (π0 i) := fun i => by
        have := dist_add_of_mem_geodSeg (hπ0seg i); rw [dist_comm (x iB0) (π0 i)]; linarith
      have hswap_z : ∀ i,
          (if min (dist (x iB0) (x i)) (dist (x iA0) (x i)) ≤ τ then
            (D ^ 2 + dist (x iB0) (x i) ^ 2 - dist (x iA0) (x i) ^ 2) / (2 * D)
           else dist (x iB0) (π0 i)) = D - z0 i := fun i => by
        rw [hswap_t i, hswap_s i, hswap_σ i]
        dsimp only [z0]; split_ifs <;> rfl
      refine ⟨iB0, iA0, dist_comm _ _, fun u v => hdiam0 (u, v) (Finset.mem_univ _),
        π0, fun i => geodSeg_symm (hπ0seg i), fun i w hw => hπ0near i w (geodSeg_symm hw),
        iS0, R0, L0, hdisj0.symm, hiR0, hiL0,
        by rw [← huniv0]; ext i; simp [or_comm], ?_, ?_, haR0, haL0, ?_⟩
      · intro i hi; dsimp only; rw [hswap_z i, hswap_z iS0]; linarith [hzR0 i hi]
      · intro i hi; dsimp only; rw [hswap_z i, hswap_z iS0]; linarith [hzL0 i hi]
      · dsimp only; rw [hswap_z iS0]; linarith
  -- now work on the oriented diameter pair `(iA, iB)`
  set A := x iA with hAdef
  set B := x iB with hBdef
  have hγ : IsGeodesicPath (geodPath A B) A B := geodPath_spec (hY.1 A B)
  set t : Fin k → ℝ := fun i => min (dist A (x i)) (dist B (x i))
  set s : Fin k → ℝ := fun i => (D ^ 2 + dist A (x i) ^ 2 - dist B (x i) ^ 2) / (2 * D)
  set σ : Fin k → ℝ := fun i => dist A (π i)
  set h : Fin k → ℝ := fun i => dist (π i) (x i)
  set z : Fin k → ℝ := fun i => if t i ≤ τ then s i else σ i
  have hσ_add : ∀ i, σ i + dist (π i) B = D := fun i => by
    have := dist_add_of_mem_geodSeg (hπseg i); rw [hAB_dist] at this; exact this
  have hσ_le : ∀ i, σ i ≤ D := fun i => by linarith [hσ_add i, dist_nonneg (x := π i) (y := B)]
  have hπ_eq : ∀ i, geodPath A B (σ i) = π i := fun i =>
    eq_of_dist_add_eq hU hγ (dist_add_of_mem_geodSeg (hπseg i))
  -- site bounds: loose sites have `2 h_i ≤ t_i`; tight sites have excess `≤ C₃² η / (2 μ)` on `[c₀, D/2]`
  have hloose_2h : ∀ i, ¬ t i ≤ τ → 2 * h i ≤ t i := by
    intro i hnt
    push Not at hnt
    by_contra hbig
    push Not at hbig
    have hhpos : 0 < h i := by linarith [le_min (dist_nonneg (x := A) (y := x i)) (dist_nonneg (x := B) (y := x i))]
    have hqh := (quadratic_height hcalc hcalcK hlim hfield hgeod hcat hpatch htri P hHad
      ![A, B, x i] (hπseg i) (hπnear i)).2
    have hle1 : δ3 P ![A, B, x i] ≤ 1 := hδ3 iA iB i
    have hR1 : dist (π i) A = σ i := dist_comm _ _
    have hR2 : dist (π i) B = D - σ i := by linarith [hσ_add i]
    have hmin_σ : min (σ i) (D - σ i) ≤ t i + h i := by
      have h1 : σ i ≤ dist A (x i) + h i := by
        have := dist_triangle A (x i) (π i); rw [dist_comm (x i) (π i)] at this; exact this
      have h2 : D - σ i ≤ dist B (x i) + h i := by
        have := dist_triangle B (x i) (π i); rw [dist_comm B (π i), dist_comm (x i) (π i)] at this; linarith
      rcases le_total (dist A (x i)) (dist B (x i)) with hAB | hBA
      · calc min (σ i) (D - σ i) ≤ σ i := min_le_left _ _
          _ ≤ dist A (x i) + h i := h1
          _ = t i + h i := by dsimp only [t]; rw [min_eq_left hAB]
      · calc min (σ i) (D - σ i) ≤ D - σ i := min_le_right _ _
          _ ≤ dist B (x i) + h i := h2
          _ = t i + h i := by dsimp only [t]; rw [min_eq_right hBA]
    have hinv_ge : 1 / (t i + 2 * h i) ≤ 1 / (σ i + h i) + 1 / (D - σ i + h i) := by
      rcases le_total (σ i) (D - σ i) with hle | hge
      · have hm : σ i ≤ t i + h i := by rwa [min_eq_left hle] at hmin_σ
        have h1 : 1 / (t i + 2 * h i) ≤ 1 / (σ i + h i) :=
          one_div_le_one_div_of_le (by linarith [dist_nonneg (x := A) (y := π i)]) (by linarith)
        have h2 : 0 ≤ 1 / (D - σ i + h i) := by
          have : 0 ≤ D - σ i + h i := by linarith [hσ_le i]
          positivity
        linarith
      · have hm : D - σ i ≤ t i + h i := by rwa [min_eq_right hge] at hmin_σ
        have h1 : 1 / (t i + 2 * h i) ≤ 1 / (D - σ i + h i) :=
          one_div_le_one_div_of_le (by linarith [hσ_le i]) (by linarith)
        have h2 : 0 ≤ 1 / (σ i + h i) := by positivity
        linarith
    have hq2 : (g0 / 4) * h i ^ 2 / (t i + 2 * h i) ≤ η := by
      have h1 : (g0 / 4) * h i ^ 2 * (1 / (t i + 2 * h i)) ≤
          (g0 / 4) * h i ^ 2 * (1 / (σ i + h i) + 1 / (D - σ i + h i)) :=
        mul_le_mul_of_nonneg_left hinv_ge (by have := g0_pos; positivity)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hqh
      rw [hR1, hR2, hAB_dist] at hqh
      have h2 : (g0 / 4) * h i ^ 2 * (1 / (t i + 2 * h i)) = (g0 / 4) * h i ^ 2 / (t i + 2 * h i) := by ring
      linarith
    have h4h : (g0 / 4) * h i ^ 2 / (4 * h i) < (g0 / 4) * h i ^ 2 / (t i + 2 * h i) := by
      apply div_lt_div_of_pos_left (by have := g0_pos; positivity) (by positivity) (by linarith)
    have hlt_h : (g0 / 16) * h i < η := by
      have : (g0 / 4) * h i ^ 2 / (4 * h i) = (g0 / 16) * h i := by field_simp; ring
      linarith
    have ht_lt : t i < (32 / g0) * η := by
      have h1 : g0 * h i < 16 * η := by linarith
      have h2 : h i < 16 / g0 * η := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ g0_pos]; linarith
      have : (32 / g0) * η = 2 * (16 / g0 * η) := by ring
      linarith
    have : (32 / g0) * η ≤ τ := mul_le_mul_of_nonneg_right hκ hηpos.le
    linarith
  have hloose_dist : ∀ i, ∀ c ∈ Icc (0 : ℝ) D, dist (x i) (geodPath A B c) ≤ h i + |c - σ i| := by
    intro i c hc
    calc dist (x i) (geodPath A B c) ≤ dist (x i) (π i) + dist (π i) (geodPath A B c) :=
          dist_triangle _ _ _
      _ = h i + |c - σ i| := by
          have hσI' : σ i ∈ Icc (0 : ℝ) (dist A B) := ⟨dist_nonneg, by rw [hAB_dist]; exact hσ_le i⟩
          have hc' : c ∈ Icc (0 : ℝ) (dist A B) := by rw [hAB_dist]; exact hc
          have h2 : dist (π i) (geodPath A B c) = |c - σ i| := by
            rw [← hπ_eq i, hγ.2.2 (σ i) hσI' c hc', abs_sub_comm]
          rw [dist_comm (x i) (π i), h2]
  have hloose_e : ∀ i, t i - h i ≤ σ i ∧ t i - h i ≤ D - σ i := fun i => by
    have h1 : dist A (x i) ≤ σ i + h i := dist_triangle A (π i) (x i)
    have h2 : dist B (x i) ≤ (D - σ i) + h i := by
      have := dist_triangle B (π i) (x i); rw [dist_comm B (π i)] at this; linarith [hσ_add i]
    exact ⟨by linarith [min_le_left (dist A (x i)) (dist B (x i))],
           by linarith [min_le_right (dist A (x i)) (dist B (x i))]⟩
  have htight_exc : ∀ i, t i ≤ τ → ∀ c ∈ Icc c₀ (D / 2),
      dist (x i) (geodPath A B c) ≤ |c - z i| + C₃ ^ 2 * η / (2 * μ) := by
    intro i hti c hc
    have hq3 : ∀ wA wB wX : ℝ, 0 ≤ wA → 0 ≤ wB → 0 ≤ wX →
        wA * wB * dist A B + wA * wX * dist A (x i) + wB * wX * dist B (x i) ≤
          (1 / 4) * (wA + wB + wX) ^ 2 :=
      fun wA wB wX hA hB hX => quad_mass_three hqm iA iB i hA hB hX
    have hliu := liu_alt_explicit hY (by rw [hAB_dist]; exact hDlo)
      (by rw [hAB_dist]; exact hD1) (by rw [hAB_dist]; exact hdiam iA i)
      (by rw [hAB_dist]; exact hdiam iB i) hq3
    have hcI : c ∈ Icc (0 : ℝ) D := ⟨by linarith [hc.1, hc₀pos], by linarith [hc.2]⟩
    have hsq : dist (x i) (geodPath A B c) ^ 2 ≤ (c - s i) ^ 2 + (dist A (x i) ^ 2 - s i ^ 2) := by
      have h1 := hliu.2.2.2.1 c (by rw [hAB_dist]; exact hcI)
      have h2 := hliu.2.2.1
      rw [hAB_dist] at h1 h2
      rwa [Real.sq_sqrt h2] at h1
    have hysq_le : dist A (x i) ^ 2 - s i ^ 2 ≤ C₃ ^ 2 * η ^ 2 := by
      have h1 := htight iA iB i (fun u v => by rw [hAB_dist]; exact hdiam u v)
        (by rw [hAB_dist]; exact hDlo) (by rw [hAB_dist]; exact hηpos)
        (by rw [hAB_dist]; exact hη_lt) (by rw [hAB_dist]; exact hti)
      rwa [hAB_dist] at h1
    have hsq2 : dist (x i) (geodPath A B c) ^ 2 ≤ (c - s i) ^ 2 + (C₃ * η) ^ 2 := by
      nlinarith
    have hmins : min (s i) (D - s i) ≤ τ := by
      have h1 := hliu.2.1
      rw [hAB_dist] at h1
      exact h1.trans hti
    have hgap : μ * η ≤ |c - s i| := by
      rcases le_total (s i) (D - s i) with hle | hge
      · have hs_le : s i ≤ τ := by rwa [min_eq_left hle] at hmins
        have : μ * η ≤ c - s i := by linarith [hc.1, hc₀def, hτdef]
        exact this.trans (le_abs_self _)
      · have hs_ge : D - τ ≤ s i := by
          have : D - s i ≤ τ := by rwa [min_eq_right hge] at hmins
          linarith
        have : μ * η ≤ s i - c := by linarith [hc.2, hc₀_leD, hc₀def, hτdef]
        exact this.trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
    have hexc := tight_excess (mul_pos hμ hηpos) hgap hsq2
    have hzi : z i = s i := ite_eq_left hti
    rw [hzi]
    have halg : (C₃ * η) ^ 2 / (2 * (μ * η)) = C₃ ^ 2 * η / (2 * μ) := by field_simp
    rwa [halg] at hexc
  -- rule out Case 1 (`z iS < c₀`)
  have hzS_ge : c₀ ≤ z iS := by
    by_contra hlt
    push Not at hlt
    have hc₀I : c₀ ∈ Icc (0 : ℝ) D := ⟨hc₀pos.le, by linarith [hc₀_leD]⟩
    have hcnt := one_dim_count_gt hsum hiL hiR huniv hzL haR ha hlt hc₀_leD
    have hpt : ∀ i : Fin k, a i * dist (x i) (geodPath A B c₀) ≤
        a i * |c₀ - z i| + a i * (if z i ≤ c₀ then z i else D - z i) +
          a i * (C₃ ^ 2 * η / (2 * μ)) := by
      intro i
      by_cases hti : t i ≤ τ
      · have hexc := htight_exc i hti c₀ ⟨le_rfl, hc₀_leD⟩
        have hq3 : ∀ wA wB wX : ℝ, 0 ≤ wA → 0 ≤ wB → 0 ≤ wX →
            wA * wB * dist A B + wA * wX * dist A (x i) + wB * wX * dist B (x i) ≤
              (1 / 4) * (wA + wB + wX) ^ 2 :=
          fun wA wB wX hA hB hX => quad_mass_three hqm iA iB i hA hB hX
        have hliu := (liu_alt_explicit hY (by rw [hAB_dist]; exact hDlo)
          (by rw [hAB_dist]; exact hD1) (by rw [hAB_dist]; exact hdiam iA i)
          (by rw [hAB_dist]; exact hdiam iB i) hq3).1
        rw [hAB_dist] at hliu
        have hs_lo : 0 ≤ s i := hliu.1
        have hs_hi : s i ≤ D := hliu.2
        have he0 : 0 ≤ if z i ≤ c₀ then z i else D - z i := by
          have hzi : z i = s i := ite_eq_left hti
          rw [hzi]; split_ifs <;> linarith
        have h1 : a i * dist (x i) (geodPath A B c₀) ≤
            a i * (|c₀ - z i| + C₃ ^ 2 * η / (2 * μ)) :=
          mul_le_mul_of_nonneg_left hexc (ha i)
        have h2 : 0 ≤ a i * (if z i ≤ c₀ then z i else D - z i) := mul_nonneg (ha i) he0
        rw [mul_add] at h1; linarith
      · have h2h := hloose_2h i hti
        have hzi : z i = σ i := ite_eq_right hti
        have hdist := hloose_dist i c₀ hc₀I
        have he := hloose_e i
        have hle_e : h i ≤ if z i ≤ c₀ then z i else D - z i := by
          rw [hzi]; split_ifs <;> linarith [he.1, he.2]
        have h1 : dist (x i) (geodPath A B c₀) ≤
            |c₀ - z i| + (if z i ≤ c₀ then z i else D - z i) + C₃ ^ 2 * η / (2 * μ) := by
          rw [hzi] at hle_e ⊢
          have hnn : 0 ≤ C₃ ^ 2 * η / (2 * μ) := by positivity
          linarith [h2h, hdist, hle_e, hnn]
        have := mul_le_mul_of_nonneg_left h1 (ha i)
        rw [mul_add, mul_add] at this; linarith
    have hHle : ∑ i, a i * dist (x i) (geodPath A B c₀) ≤ K := by
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul] at h1
      have h2 : K * D + 2 * δ * c₀ + C₃ ^ 2 * η / (2 * μ) =
          K - η * (K₁ - 2 * δ * (κ + μ)) := by
        have hDη : D = 1 - η := by linarith
        rw [hDη]; dsimp only [K₁, c₀]; ring
      have h3 : 0 ≤ η * (K₁ - 2 * δ * (κ + μ)) := mul_nonneg hηpos.le (by linarith [hcase1])
      have hcnt' : ∑ i, a i * |c₀ - z i| ≤ K * D + 2 * δ * c₀ - ∑ i, a i * (if z i ≤ c₀ then z i else D - z i) := by
        convert hcnt using 3
      linarith
    linarith [hgt (geodPath A B c₀)]
  -- Case 2: `c₀ ≤ z iS ≤ D / 2`; `iS` is loose
  have hiS_loose : ¬ t iS ≤ τ := by
    intro hti
    have hq3 : ∀ wA wB wX : ℝ, 0 ≤ wA → 0 ≤ wB → 0 ≤ wX →
        wA * wB * dist A B + wA * wX * dist A (x iS) + wB * wX * dist B (x iS) ≤
          (1 / 4) * (wA + wB + wX) ^ 2 :=
      fun wA wB wX hA hB hX => quad_mass_three hqm iA iB iS hA hB hX
    have hmins := (liu_alt_explicit hY (by rw [hAB_dist]; exact hDlo)
      (by rw [hAB_dist]; exact hD1) (by rw [hAB_dist]; exact hdiam iA iS)
      (by rw [hAB_dist]; exact hdiam iB iS) hq3).2.1
    rw [hAB_dist] at hmins
    have hziS : z iS = s iS := ite_eq_left hti
    rw [hziS] at hzS_ge hz_half
    rcases le_total (s iS) (D - s iS) with hle | hge
    · have h1 : s iS ≤ t iS := by rwa [min_eq_left hle] at hmins
      linarith
    · have h1 : D - s iS ≤ t iS := by rwa [min_eq_right hge] at hmins
      linarith
  have hzS_eq : z iS = σ iS := ite_eq_right hiS_loose
  have hzS_I : z iS ∈ Icc (0 : ℝ) D := ⟨by linarith [hzS_ge, hc₀pos], by linarith [hz_half]⟩
  have hmed := one_dim_count_med hsum hdisj hiL hiR huniv hzL hzR haL haR hz_half
  -- height inequalities at `iS` from Lemma 7.3 and `eq:qhinf`
  have hqh_iS := (quadratic_height hcalc hcalcK hlim hfield hgeod hcat hpatch htri P hHad
    ![A, B, x iS] (hπseg iS) (hπnear iS)).2
  have hR1_iS : dist (π iS) A = z iS := by rw [dist_comm, hzS_eq]
  have hR2_iS : dist (π iS) B = D - z iS := by linarith [hσ_add iS, hzS_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hqh_iS
  rw [hR1_iS, hR2_iS, hAB_dist] at hqh_iS
  have hqh_zS : (g0 / 4) * h iS ^ 2 / (z iS + h iS) ≤ η := by
    have h1 : 0 ≤ 1 / (D - z iS + h iS) := by
      have : 0 ≤ D - z iS + h iS := by linarith [hz_half, dist_nonneg (x := π iS) (y := x iS)]
      positivity
    have h2 : (g0 / 4) * h iS ^ 2 * (1 / (z iS + h iS)) ≤
        (g0 / 4) * h iS ^ 2 * (1 / (z iS + h iS) + 1 / (D - z iS + h iS)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by have := g0_pos; positivity)
    have h3 : (g0 / 4) * h iS ^ 2 * (1 / (z iS + h iS)) = (g0 / 4) * h iS ^ 2 / (z iS + h iS) := by ring
    linarith [hδ3 iA iB iS]
  have hS_le_zS : h iS ≤ z iS := by
    by_contra hbig
    push Not at hbig
    have hhpos : 0 < h iS := by linarith [hzS_ge, hc₀pos]
    have hzS_nn : 0 < z iS := by linarith [hzS_ge, hc₀pos]
    have h1 : (g0 / 4) * h iS ^ 2 / (2 * h iS) < (g0 / 4) * h iS ^ 2 / (z iS + h iS) :=
      div_lt_div_of_pos_left (by have := g0_pos; positivity) (by linarith) (by linarith)
    have h2 : (g0 / 4) * h iS ^ 2 / (2 * h iS) = (g0 / 8) * h iS := by field_simp; ring
    have h3 : h iS < (8 / g0) * η := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ g0_pos]; linarith
    have h4 : (8 / g0) * η ≤ c₀ := by
      have h8 : 8 / g0 ≤ 32 / g0 := by
        have := g0_pos; rw [div_le_div_iff₀ this this]; linarith
      have : 8 / g0 ≤ κ + μ := by linarith
      exact mul_le_mul_of_nonneg_right this hηpos.le
    linarith
  have hzS_pos : 0 < z iS := by linarith [hzS_ge, hc₀pos]
  have hDzS_pos : 0 < D - z iS := by linarith [hz_half]
  have hqha_iS := quadratic_height_asymp hcalc hcalcK hlim hfield hgeod hcat hpatch htri P hHad
    ![A, B, x iS] (hπseg iS) (hπnear iS) (by show 0 < dist (π iS) A; rw [hR1_iS]; exact hzS_pos)
    (by show 0 < dist (π iS) B; rw [hR2_iS]; exact hDzS_pos)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hqha_iS
  rw [hR1_iS, hR2_iS, hAB_dist] at hqha_iS
  have hmin_zS : min (z iS) (D - z iS) = z iS := min_eq_left (by linarith [hz_half])
  rw [hmin_zS] at hqha_iS
  have hqha_zS : (h iS ^ 2 / (5 + 2 * h iS / z iS)) * (4 / (D + 2 * h iS)) ≤ η := by
    have ham := am_hm_two (by linarith [dist_nonneg (x := π iS) (y := x iS)] : 0 < z iS + h iS)
      (by linarith [dist_nonneg (x := π iS) (y := x iS)] : 0 < D - z iS + h iS)
    rw [show z iS + h iS + (D - z iS + h iS) = D + 2 * h iS by ring] at ham
    have hnn : 0 ≤ h iS ^ 2 / (5 + 2 * h iS / z iS) := by
      have : 0 ≤ h iS := dist_nonneg
      positivity
    have h1 := mul_le_mul_of_nonneg_left ham hnn
    linarith [hδ3 iA iB iS]
  -- evaluate `H(γ z*)`
  have hH_zS : ∑ i, a i * dist (x i) (geodPath A B (z iS)) - K ≤
      a iS * h iS - K₁ * η - (a iS - 2 * δ) * z iS := by
    have hdisj' : Disjoint L' (insert iS R') := Finset.disjoint_insert_right.2 ⟨hiL, hdisj⟩
    have hsplit_H : ∑ i, a i * dist (x i) (geodPath A B (z iS)) =
        ∑ i ∈ L', a i * dist (x i) (geodPath A B (z iS)) +
          a iS * h iS + ∑ i ∈ R', a i * dist (x i) (geodPath A B (z iS)) := by
      rw [← huniv, Finset.sum_union hdisj', Finset.sum_insert hiR]
      have hd_iS : dist (x iS) (geodPath A B (z iS)) = h iS := by
        rw [hzS_eq, hπ_eq iS, dist_comm]
      rw [hd_iS]; ring
    have hL_pt : ∀ i ∈ L', a i * dist (x i) (geodPath A B (z iS)) ≤
        a i * |z iS - z i| + a i * z i + a i * (C₃ ^ 2 * η / (2 * μ)) := by
      intro i hi
      by_cases hti : t i ≤ τ
      · have hexc := htight_exc i hti (z iS) ⟨hzS_ge, hz_half⟩
        have hq3 : ∀ wA wB wX : ℝ, 0 ≤ wA → 0 ≤ wB → 0 ≤ wX →
            wA * wB * dist A B + wA * wX * dist A (x i) + wB * wX * dist B (x i) ≤
              (1 / 4) * (wA + wB + wX) ^ 2 :=
          fun wA wB wX hA hB hX => quad_mass_three hqm iA iB i hA hB hX
        have hs0 := (liu_alt_explicit hY (by rw [hAB_dist]; exact hDlo)
          (by rw [hAB_dist]; exact hD1) (by rw [hAB_dist]; exact hdiam iA i)
          (by rw [hAB_dist]; exact hdiam iB i) hq3).1.1
        rw [hAB_dist] at hs0
        have hs0' : 0 ≤ s i := hs0
        have hz0 : 0 ≤ z i := by rw [show z i = s i from ite_eq_left hti]; exact hs0'
        have h1 := mul_le_mul_of_nonneg_left hexc (ha i)
        have h2 : 0 ≤ a i * z i := mul_nonneg (ha i) hz0
        rw [mul_add] at h1; linarith
      · have h2h := hloose_2h i hti
        have hzi : z i = σ i := ite_eq_right hti
        have hdist := hloose_dist i (z iS) hzS_I
        have he := (hloose_e i).1
        have h1 : dist (x i) (geodPath A B (z iS)) ≤ |z iS - z i| + z i + C₃ ^ 2 * η / (2 * μ) := by
          rw [hzi]
          have : 0 ≤ C₃ ^ 2 * η / (2 * μ) := by positivity
          linarith
        have := mul_le_mul_of_nonneg_left h1 (ha i)
        rw [mul_add, mul_add] at this; linarith
    have hR_pt : ∀ i ∈ R', a i * dist (x i) (geodPath A B (z iS)) ≤
        a i * |z iS - z i| + a i * (D - z i) + a i * (C₃ ^ 2 * η / (2 * μ)) := by
      intro i hi
      by_cases hti : t i ≤ τ
      · have hexc := htight_exc i hti (z iS) ⟨hzS_ge, hz_half⟩
        have hq3 : ∀ wA wB wX : ℝ, 0 ≤ wA → 0 ≤ wB → 0 ≤ wX →
            wA * wB * dist A B + wA * wX * dist A (x i) + wB * wX * dist B (x i) ≤
              (1 / 4) * (wA + wB + wX) ^ 2 :=
          fun wA wB wX hA hB hX => quad_mass_three hqm iA iB i hA hB hX
        have hsD := (liu_alt_explicit hY (by rw [hAB_dist]; exact hDlo)
          (by rw [hAB_dist]; exact hD1) (by rw [hAB_dist]; exact hdiam iA i)
          (by rw [hAB_dist]; exact hdiam iB i) hq3).1.2
        rw [hAB_dist] at hsD
        have hsD' : s i ≤ D := hsD
        have hzD : 0 ≤ D - z i := by rw [show z i = s i from ite_eq_left hti]; linarith
        have h1 := mul_le_mul_of_nonneg_left hexc (ha i)
        have h2 : 0 ≤ a i * (D - z i) := mul_nonneg (ha i) hzD
        rw [mul_add] at h1; linarith
      · have h2h := hloose_2h i hti
        have hzi : z i = σ i := ite_eq_right hti
        have hdist := hloose_dist i (z iS) hzS_I
        have he := (hloose_e i).2
        have h1 : dist (x i) (geodPath A B (z iS)) ≤
            |z iS - z i| + (D - z i) + C₃ ^ 2 * η / (2 * μ) := by
          rw [hzi]
          have : 0 ≤ C₃ ^ 2 * η / (2 * μ) := by positivity
          linarith
        have := mul_le_mul_of_nonneg_left h1 (ha i)
        rw [mul_add, mul_add] at this; linarith
    have hsumL := Finset.sum_le_sum hL_pt
    have hsumR := Finset.sum_le_sum hR_pt
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hsumL hsumR
    have hLR_abs : ∑ i ∈ L', a i * |z iS - z i| + ∑ i ∈ R', a i * |z iS - z i| =
        ∑ i, a i * |z iS - z i| := by
      rw [← huniv, Finset.sum_union hdisj', Finset.sum_insert hiR, sub_self, abs_zero, mul_zero,
        zero_add]
    have hLR_a : ∑ i ∈ L', a i + ∑ i ∈ R', a i ≤ 1 := by
      have : ∑ i ∈ L', a i + a iS + ∑ i ∈ R', a i = 1 := by
        rw [← hsum, ← huniv, Finset.sum_union hdisj', Finset.sum_insert hiR]; ring
      linarith [ha iS]
    have hexc_tot : (∑ i ∈ L', a i + ∑ i ∈ R', a i) * (C₃ ^ 2 * η / (2 * μ)) ≤
        C₃ ^ 2 * η / (2 * μ) := by
      have hnn : 0 ≤ C₃ ^ 2 * η / (2 * μ) := by positivity
      nlinarith
    have hKD : K * D + C₃ ^ 2 * η / (2 * μ) = K - K₁ * η := by
      have hDη : D = 1 - η := by linarith
      rw [hDη]; dsimp only [K₁]; ring
    rw [add_mul] at hexc_tot
    have hmed2 : ∑ i, a i * |z iS - z i| ≤
        K * D - (a iS - 2 * δ) * z iS - ∑ i ∈ L', a i * z i - ∑ i ∈ R', a i * (D - z i) := hmed.2
    linarith
  exact ⟨geodPath A B (z iS), D, η, z iS, h iS, a iS, hDlo, hD1, rfl, hηpos, hη_lt,
    hzS_ge, hz_half, dist_nonneg, hS_le_zS, hmed.1, ⟨iS, rfl⟩, hqh_zS, hqha_zS, hH_zS⟩

/-! ### Case 2 algebraic subcases -/

/-- Case 2a (`a* ≥ 4 δ` and `16 δ ≤ K₁ g₀`): `a* h* - K₁ η - (a* - 2δ) z* ≤ 0`. -/
theorem balanced_case2_ge4 {δ K₁ η zS hS aS : ℝ} (hδ : 0 < δ) (hK₁ : 0 < K₁) (hzS : 0 < zS)
    (hh0 : 0 ≤ hS) (hhz : hS ≤ zS) (ha4 : 4 * δ ≤ aS) (h16 : 16 * δ ≤ K₁ * g0)
    (hqh : (g0 / 4) * hS ^ 2 / (zS + hS) ≤ η) :
    aS * hS - K₁ * η - (aS - 2 * δ) * zS ≤ 0 := by
  have hη_ge : (g0 / 8) * hS ^ 2 / zS ≤ η := by
    have h1 : (g0 / 4) * hS ^ 2 / (2 * zS) ≤ (g0 / 4) * hS ^ 2 / (zS + hS) :=
      div_le_div_of_nonneg_left (by have := g0_pos; positivity) (by linarith) (by linarith)
    have h2 : (g0 / 4) * hS ^ 2 / (2 * zS) = (g0 / 8) * hS ^ 2 / zS := by ring
    linarith
  have hstep : aS * hS - K₁ * η - (aS - 2 * δ) * zS ≤
      aS * hS - (K₁ * g0 / 8) * hS ^ 2 / zS - (aS - 2 * δ) * zS := by
    have h1 : K₁ * ((g0 / 8) * hS ^ 2 / zS) ≤ K₁ * η := mul_le_mul_of_nonneg_left hη_ge hK₁.le
    have h2 : K₁ * ((g0 / 8) * hS ^ 2 / zS) = (K₁ * g0 / 8) * hS ^ 2 / zS := by ring
    linarith
  refine hstep.trans ?_
  rcases le_total aS (K₁ * g0 / 4) with hsmall | hlarge
  · -- complete the square: `a* h* - (K₁ g₀ / 8) h*² / z* ≤ 2 a*² z* / (K₁ g₀)`
    have hKg : 0 < K₁ * g0 := mul_pos hK₁ g0_pos
    have hcsq : aS * hS - (K₁ * g0 / 8) * hS ^ 2 / zS ≤ 2 * aS ^ 2 * zS / (K₁ * g0) := by
      have hK10 : K₁ ≠ 0 := hK₁.ne'
      have hg00 : g0 ≠ 0 := g0_pos.ne'
      have hzS0 : zS ≠ 0 := hzS.ne'
      have hid : 2 * aS ^ 2 * zS / (K₁ * g0) - (aS * hS - (K₁ * g0 / 8) * hS ^ 2 / zS) =
          (K₁ * g0 / (8 * zS)) * (hS - 4 * aS * zS / (K₁ * g0)) ^ 2 := by
        field_simp; ring
      have hnn : 0 ≤ (K₁ * g0 / (8 * zS)) * (hS - 4 * aS * zS / (K₁ * g0)) ^ 2 := by positivity
      linarith
    have hquad : 2 * aS ^ 2 * zS / (K₁ * g0) ≤ (aS / 2) * zS := by
      rw [div_le_iff₀ hKg]
      have ha0 : 0 ≤ aS := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hsmall (mul_nonneg ha0 hzS.le)]
    nlinarith
  · -- increasing on `[0, z*]`, maximized at `h* = z*`
    have hmono : aS * hS - (K₁ * g0 / 8) * hS ^ 2 / zS ≤ aS * zS - (K₁ * g0 / 8) * zS := by
      have hzS0 : zS ≠ 0 := hzS.ne'
      have hid : (aS * zS - (K₁ * g0 / 8) * zS) - (aS * hS - (K₁ * g0 / 8) * hS ^ 2 / zS) =
          (zS - hS) * (aS - (K₁ * g0 / 8) * (1 + hS / zS)) := by
        field_simp; ring
      have h1 : hS / zS ≤ 1 := (div_le_one hzS).2 hhz
      have h2 : 0 ≤ aS - (K₁ * g0 / 8) * (1 + hS / zS) := by nlinarith [hK₁, g0_pos]
      have h3 : 0 ≤ (zS - hS) * (aS - (K₁ * g0 / 8) * (1 + hS / zS)) :=
        mul_nonneg (by linarith) h2
      linarith
    nlinarith

/-- Case 2b (`2 δ ≤ a*`, `h* ≤ z* ≤ 1/2`): `a* h* - K₁ η - (a* - 2δ) z* ≤ a*² / (K₁ g₀)`. -/
theorem balanced_case2_lt4 {δ K₁ η zS hS aS : ℝ} (hK₁ : 0 < K₁) (hη : 0 < η) (hzS0 : 0 ≤ zS)
    (hzS_half : zS ≤ 1 / 2) (hh0 : 0 ≤ hS) (hhz : hS ≤ zS) (ha2 : 2 * δ ≤ aS)
    (hqh : (g0 / 4) * hS ^ 2 / (zS + hS) ≤ η) :
    aS * hS - K₁ * η - (aS - 2 * δ) * zS ≤ aS ^ 2 / (K₁ * g0) := by
  have hdrop : 0 ≤ (aS - 2 * δ) * zS := mul_nonneg (by linarith) hzS0
  have hzh1 : zS + hS ≤ 1 := by linarith
  have hsq : (g0 / 4) * hS ^ 2 ≤ η := by
    rcases eq_or_lt_of_le hh0 with hh0' | hhpos
    · rw [← hh0']; norm_num; exact hη.le
    · have h1 : (g0 / 4) * hS ^ 2 / 1 ≤ (g0 / 4) * hS ^ 2 / (zS + hS) :=
        div_le_div_of_nonneg_left (by have := g0_pos; positivity) (by linarith) hzh1
      rw [div_one] at h1; exact h1.trans hqh
  have hKg : 0 < K₁ * g0 := mul_pos hK₁ g0_pos
  have hmax : aS * hS - K₁ * ((g0 / 4) * hS ^ 2) ≤ aS ^ 2 / (K₁ * g0) := by
    have hK10 : K₁ ≠ 0 := hK₁.ne'
    have hg00 : g0 ≠ 0 := g0_pos.ne'
    have hid : aS ^ 2 / (K₁ * g0) - (aS * hS - K₁ * ((g0 / 4) * hS ^ 2)) =
        (K₁ * g0 / 4) * (hS - 2 * aS / (K₁ * g0)) ^ 2 := by
      field_simp; ring
    have hnn : 0 ≤ (K₁ * g0 / 4) * (hS - 2 * aS / (K₁ * g0)) ^ 2 := by positivity
    linarith
  have hKη : K₁ * ((g0 / 4) * hS ^ 2) ≤ K₁ * η := mul_le_mul_of_nonneg_left hsq hK₁.le
  linarith

end CapsetPaper.PartI.QH
