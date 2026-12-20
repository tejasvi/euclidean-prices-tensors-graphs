module

public import CapsetPaper.PartII.Zhou.Entropy

/-!
# Appendix C (`app:zhou`), Part 3: Symmetrized profile, concavity, tripling, and `thm:H14-main`

Formalizes §§C.7–C.11 of Paper II v7 (`FINAL_8`, lines 2794–3188):
* `avgEdgeExp`, `sum_perm_d_sep` (**Lemma `lem:H14-average`**), `profile`, and
  `profile_ge_one`, `profile_comp_perm`, `profile_single`, `profile_le_polyDim`
  (**Lemma `lem:H14-profile`**).
* `two_block_entropy_bound` and `profile_concave` (**Lemmas `lem:H14-two-block`, `lem:H14-concavity`**):
  explicit coordinate change-of-basis matrices on legs `n - 1, n` (no polynomial-ring overhead),
  weight degeneration, and Corollary `cor:H14-entropy`.
* `three_sector_entropy_bound` and `profile_tripling` (**Lemmas `lem:H14-three-sector`, `lem:H14-tripling`**).
* `diagonal_growth` (**Lemma `lem:H14-growth`**): Zhou's path argument and elementary integer
  quadratic Bernoulli inequality.
* `thm_H14_main_infinite` (**Theorem `thm:H14-main`**): over every infinite field `K`, for every
  `n ≥ 2` and every spectral point `F` on `Fin n`,
  `∑_{i, j} d_F(i, j) ≤ n² / 2` (equivalently `∑_{i < j} d_F(i, j) ≤ n² / 4`).
-/

@[expose] public section

namespace CapsetPaper.PartII.Zhou

open CapsetPaper CapsetPaper.Tensor Finset NNReal

universe u

/-! ### Symmetrized profile (`def:H14-profile`, `lem:H14-average`, `lem:H14-profile`) -/

section RealProdHelpers

theorem real_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      refine mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

theorem real_one_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using real_prod_le_prod s (f := fun _ => (1 : ℝ)) (g := f) (fun _ _ => zero_le_one) hf

theorem polyDim_snoc {l : ℕ} (a' : Fin l → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    polyDim (Fin.snoc a' m) = (∑ j : Fin l, (a' j - 1)) + m := by
  unfold polyDim
  rw [Fin.sum_univ_castSucc]
  have h1 : ∑ j : Fin l, (Fin.snoc (α := fun _ => ℕ) a' m j.castSucc - 1) = ∑ j : Fin l, (a' j - 1) :=
    Finset.sum_congr rfl fun j _ => by simp
  have h2 : Fin.snoc (α := fun _ => ℕ) a' m (Fin.last l) = m := by simp
  rw [h1, h2]
  omega

theorem polyDimAt_snoc_lt {l : ℕ} (a' : Fin l → ℕ) (m : ℕ) {i : Fin (l + 2)} (hlt : i.val < l) :
    polyDimAt (Fin.snoc a' m) i = a' ⟨i.val, hlt⟩ := by
  have hlt1 : i.val < l + 1 := by omega
  unfold polyDimAt
  rw [dite_eq_left hlt1]
  have h1 : (⟨i.val, hlt1⟩ : Fin (l + 1)) = (⟨i.val, hlt⟩ : Fin l).castSucc := Fin.ext rfl
  rw [h1]
  exact Fin.snoc_castSucc (α := fun _ => ℕ) m a' ⟨i.val, hlt⟩

end RealProdHelpers

section ProfileDefs

variable {K : Type u} [Field K]

/-- Average edge exponent `t(F) = (∑_{i < j} d_F(i, j)) / binom(n, 2) = (∑_{i, j} d_F(i, j)) / (n (n - 1))`
for `n = l + 2` parties. -/
noncomputable def avgEdgeExp {l : ℕ} (F : SpectralPoint K (Fin (l + 2))) : ℝ :=
  (∑ i : Fin (l + 2), ∑ j : Fin (l + 2), F.d i j) / (((l + 2 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ))

theorem avgEdgeExp_pos {l : ℕ} (F : SpectralPoint K (Fin (l + 2))) :
    0 < avgEdgeExp F := by
  unfold avgEdgeExp
  have h2 := sum_d_ge_two (show 2 ≤ l + 2 by omega) F
  positivity

/-- For any two pairs of distinct elements `(a, b)` and `(c, d)` in a finite type with decidable
equality, there exists a permutation sending `a ↦ c` and `b ↦ d`. -/
theorem exists_perm_pair {α : Type*} [DecidableEq α] {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ τ : Equiv.Perm α, τ a = c ∧ τ b = d := by
  let τ₁ : Equiv.Perm α := Equiv.swap a c
  have h1 : τ₁ a = c := Equiv.swap_apply_left a c
  have hne : τ₁ b ≠ c := fun h => hab (τ₁.injective (h1.trans h.symm))
  let τ₂ : Equiv.Perm α := Equiv.swap (τ₁ b) d
  refine ⟨τ₂ * τ₁, ?_, ?_⟩
  · change τ₂ (τ₁ a) = c
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hne.symm hcd
  · change τ₂ (τ₁ b) = d
    exact Equiv.swap_apply_left _ _

/-- **Lemma `lem:H14-average`**: `∑_{π ∈ S_{l+2}} d_{F^π}(l, l+1) = (l + 2)! · t(F)`. -/
theorem sum_perm_d_sep {l : ℕ} (F : SpectralPoint K (Fin (l + 2))) :
    ∑ π : Equiv.Perm (Fin (l + 2)), (comapPerm F π).d (sepLegY l) (sepLegZ l) =
      (((l + 2).factorial : ℕ) : ℝ) * avgEdgeExp F := by
  classical
  have hyz : sepLegY l ≠ sepLegZ l := fun h => by
    have := congrArg Fin.val h; simp [sepLegY_val, sepLegZ_val] at this
  simp_rw [comapPerm_d]
  -- Group `π` by `(π (sepLegY l), π (sepLegZ l))` over off-diagonal pairs `P = {(u, v) | u ≠ v}`:
  let P : Finset (Fin (l + 2) × Fin (l + 2)) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (l + 2)))),
      (π (sepLegY l), π (sepLegZ l)) ∈ P := fun π _ => by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h => hyz (π.injective h)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  -- Every fiber over `p ∈ P` has the same cardinality `C`:
  let fib : Fin (l + 2) × Fin (l + 2) → Finset (Equiv.Perm (Fin (l + 2))) :=
    fun p => Finset.univ.filter (fun π => (π (sepLegY l), π (sepLegZ l)) = p)
  let p₀ : Fin (l + 2) × Fin (l + 2) := (sepLegY l, sepLegZ l)
  have hfib_eq : ∀ p ∈ P, (fib p).card = (fib p₀).card := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨τ, hτ1, hτ2⟩ := exists_perm_pair hyz hp
    refine Finset.card_bij (fun π _ => τ⁻¹ * π) ?_ ?_ ?_
    · intro π hπ
      simp only [fib, p₀, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have hπ1 : π (sepLegY l) = p.1 := congrArg Prod.fst hπ
      have hπ2 : π (sepLegZ l) = p.2 := congrArg Prod.snd hπ
      exact Prod.ext
        (by change τ.symm (π (sepLegY l)) = sepLegY l; rw [hπ1, ← hτ1, τ.symm_apply_apply])
        (by change τ.symm (π (sepLegZ l)) = sepLegZ l; rw [hπ2, ← hτ2, τ.symm_apply_apply])
    · intro π₁ _ π₂ _ h; exact mul_left_cancel h
    · intro σ hσ
      simp only [fib, p₀, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hσ1 : σ (sepLegY l) = sepLegY l := congrArg Prod.fst hσ
      have hσ2 : σ (sepLegZ l) = sepLegZ l := congrArg Prod.snd hσ
      refine ⟨τ * σ, ?_, by simp⟩
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Prod.ext
        (by change τ (σ (sepLegY l)) = p.1; rw [hσ1, hτ1])
        (by change τ (σ (sepLegZ l)) = p.2; rw [hσ2, hτ2])
  have hP_card : P.card = (l + 2) * (l + 1) := by
    have hdiag : (Finset.univ.filter (fun p : Fin (l + 2) × Fin (l + 2) => p.1 = p.2)).card = l + 2 := by
      have heq : Finset.univ.filter (fun p : Fin (l + 2) × Fin (l + 2) => p.1 = p.2) =
          Finset.univ.image (fun x : Fin (l + 2) => (x, x)) := by
        ext ⟨u, v⟩; simp [eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (l + 2) × Fin (l + 2))))
      (p := fun p => p.1 = p.2)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag] at hadd
    have hP_eq : P.card = (Finset.univ.filter (fun p : Fin (l + 2) × Fin (l + 2) => ¬ p.1 = p.2)).card := rfl
    have hmul : (l + 2) + (l + 2) * (l + 1) = (l + 2) * (l + 2) := by ring
    omega
  have hC_mul : ((l + 2) * (l + 1)) * (fib p₀).card = (l + 2).factorial := by
    have htot := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at htot
    have hsum : ∑ p ∈ P, (fib p).card = P.card * (fib p₀).card := by
      rw [Finset.sum_congr rfl hfib_eq, Finset.sum_const, smul_eq_mul]
    rw [hP_card] at hsum
    exact hsum.symm.trans htot.symm
  have hterm : ∀ p ∈ P,
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (l + 2)) => (π (sepLegY l), π (sepLegZ l)) = p),
        F.d (π (sepLegY l)) (π (sepLegZ l)) = ((fib p₀).card : ℝ) * F.d p.1 p.2 := by
    intro p hp
    have h1 : ∀ π ∈ fib p, F.d (π (sepLegY l)) (π (sepLegZ l)) = F.d p.1 p.2 := fun π hπ => by
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      exact congrArg₂ F.d (congrArg Prod.fst hπ) (congrArg Prod.snd hπ)
    change ∑ π ∈ fib p, _ = _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hfib_eq p hp]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsumP : ∑ p ∈ P, F.d p.1 p.2 = ∑ i : Fin (l + 2), ∑ j : Fin (l + 2), F.d i j := by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_subset (Finset.subset_univ P) fun ⟨u, v⟩ _ hnot => ?_
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    rw [hnot, sp_d_self]
  rw [hsumP]
  unfold avgEdgeExp
  have hC_R : (((l + 2 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ)) * ((fib p₀).card : ℝ) =
      (((l + 2).factorial : ℕ) : ℝ) := by exact_mod_cast hC_mul
  have hden_pos : (0 : ℝ) < ((l + 2 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ) := by positivity
  rw [← hC_R]
  field_simp [hden_pos.ne']

/-- **Symmetrized profile** `P_F(a)` (`def:H14-profile`) on `l + 2` parties. -/
noncomputable def profile {l : ℕ} (F : SpectralPoint K (Fin (l + 2))) (a : Fin (l + 1) → ℕ) : ℝ :=
  (∏ π : Equiv.Perm (Fin (l + 2)), (F (permTensor π (polyMul K a)) : ℝ)) ^
    (((((l + 2).factorial : ℕ) : ℝ) * avgEdgeExp F)⁻¹)

theorem profile_ge_one {l : ℕ} (F : SpectralPoint K (Fin (l + 2)))
    (a : Fin (l + 1) → ℕ) (ha : ∀ j, 1 ≤ a j) : 1 ≤ profile F a := by
  unfold profile
  have hfac : ∀ π : Equiv.Perm (Fin (l + 2)), (1 : ℝ) ≤ (F (permTensor π (polyMul K a)) : ℝ) := fun π => by
    have hnz : (permTensor π (polyMul K a)).Nonzero := by
      obtain ⟨g, hg⟩ := polyMul_nonzero K a ha
      refine ⟨fun j => g (π.symm j), ?_⟩
      rwa [permTensor_coeff_pull]
    exact_mod_cast sp_one_le_of_nonzero F hnz
  have hprod : (1 : ℝ) ≤ ∏ π : Equiv.Perm (Fin (l + 2)), (F (permTensor π (polyMul K a)) : ℝ) :=
    real_one_le_prod Finset.univ fun π _ => hfac π
  have hexp : 0 ≤ ((((l + 2).factorial : ℕ) : ℝ) * avgEdgeExp F)⁻¹ :=
    inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) (avgEdgeExp_pos F).le)
  exact Real.one_le_rpow hprod hexp

/-- **Lemma `lem:H14-profile`(b)**: `P_F(a ∘ κ) = P_F(a)` for every permutation `κ` of `Fin (l+1)`. -/
theorem profile_comp_perm {l : ℕ} (F : SpectralPoint K (Fin (l + 2)))
    (a : Fin (l + 1) → ℕ) (κ : Equiv.Perm (Fin (l + 1))) :
    profile F (a ∘ κ) = profile F a := by
  unfold profile
  congr 1
  have hterm : ∀ π : Equiv.Perm (Fin (l + 2)),
      (F (permTensor π (polyMul K (a ∘ κ))) : ℝ) =
      (F (permTensor (π * extendPerm κ.symm) (polyMul K a)) : ℝ) := fun π => by
    congr 1
    have h1 := polyMul_comp_perm K a κ
    have h2 : RestrEq (permTensor π (polyMul K (a ∘ κ)))
        (permTensor π (permTensor (extendPerm κ.symm) (polyMul K a))) :=
      ⟨permTensor_mono π h1.1, permTensor_mono π h1.2⟩
    exact sp_eq_of_restrEq F (h2.trans (permTensor_comp π (extendPerm κ.symm) (polyMul K a)).symm)
  simp_rw [hterm]
  exact Equiv.prod_comp (Equiv.mulRight (extendPerm κ.symm))
    (fun σ => (F (permTensor σ (polyMul K a)) : ℝ))

/-- **Lemma `lem:H14-profile`(c)**: `P_F(1, …, 1, b) = b` for `b ≥ 1`. -/
theorem profile_single {l : ℕ} (F : SpectralPoint K (Fin (l + 2))) {b : ℕ} (hb : 1 ≤ b) :
    profile F (Fin.snoc (fun _ : Fin l => 1) b) = (b : ℝ) := by
  unfold profile
  have hterm : ∀ π : Equiv.Perm (Fin (l + 2)),
      (F (permTensor π (polyMul K (Fin.snoc (fun _ : Fin l => 1) b))) : ℝ) =
      (b : ℝ) ^ ((comapPerm F π).d (sepLegY l) (sepLegZ l)) := fun π => by
    have h1 : (F (permTensor π (polyMul K (Fin.snoc (fun _ : Fin l => 1) b))) : ℝ) =
        ((comapPerm F π) (polyMul K (Fin.snoc (fun _ : Fin l => 1) b)) : ℝ) := rfl
    rw [h1, sp_eq_of_restrEq (comapPerm F π) (polyMul_single_restrEq_wire K hb)]
    exact sp_map_wire_eq_rpow (comapPerm F π) (sepLegY l) (sepLegZ l) hb
  simp_rw [hterm]
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  rw [← Real.rpow_sum_of_pos hb_pos, sum_perm_d_sep F, ← Real.rpow_mul hb_pos.le]
  have hne : (((l + 2).factorial : ℕ) : ℝ) * avgEdgeExp F ≠ 0 :=
    (mul_pos (by exact_mod_cast Nat.factorial_pos (l + 2)) (avgEdgeExp_pos F)).ne'
  rw [mul_inv_cancel₀ hne, Real.rpow_one]

/-- **Lemma `lem:H14-profile`(d)**: over an infinite field `K`, `P_F(a) ≤ D(a)^{1/t(F)}`. -/
theorem profile_le_polyDim [Infinite K] {l : ℕ} (F : SpectralPoint K (Fin (l + 2)))
    (a : Fin (l + 1) → ℕ) (ha : ∀ j, 1 ≤ a j) :
    profile F a ≤ (polyDim a : ℝ) ^ (avgEdgeExp F)⁻¹ := by
  unfold profile
  have hfac : ∀ π : Equiv.Perm (Fin (l + 2)),
      (F (permTensor π (polyMul K a)) : ℝ) ≤ (polyDim a : ℝ) := fun π => by
    have hle : permTensor π (polyMul K a) ≤ Tensor.unit (polyDim a) :=
      Tensor.le_trans' (permTensor_mono π (polyMul_le_unit K a ha)) (permTensor_unit π (polyDim a)).1
    have hF := F.mono' _ _ hle
    rw [F.map_unit' (polyDim a)] at hF
    exact_mod_cast hF
  have hprod : ∏ π : Equiv.Perm (Fin (l + 2)), (F (permTensor π (polyMul K a)) : ℝ) ≤
      (polyDim a : ℝ) ^ (l + 2).factorial := by
    calc ∏ π : Equiv.Perm (Fin (l + 2)), (F (permTensor π (polyMul K a)) : ℝ)
        ≤ ∏ _π : Equiv.Perm (Fin (l + 2)), (polyDim a : ℝ) :=
          real_prod_le_prod Finset.univ (fun _ _ => NNReal.coe_nonneg _) (fun π _ => hfac π)
      _ = (polyDim a : ℝ) ^ (l + 2).factorial := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hfact_pos : (0 : ℝ) < (((l + 2).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (l + 2)
  have ht_pos : 0 < avgEdgeExp F := avgEdgeExp_pos F
  have hexp_nn : 0 ≤ ((((l + 2).factorial : ℕ) : ℝ) * avgEdgeExp F)⁻¹ := by positivity
  calc (∏ π : Equiv.Perm (Fin (l + 2)), (F (permTensor π (polyMul K a)) : ℝ)) ^
          (((((l + 2).factorial : ℕ) : ℝ) * avgEdgeExp F)⁻¹)
      ≤ ((polyDim a : ℝ) ^ (l + 2).factorial) ^
          (((((l + 2).factorial : ℕ) : ℝ) * avgEdgeExp F)⁻¹) :=
        Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ => NNReal.coe_nonneg _) hprod hexp_nn
    _ = (polyDim a : ℝ) ^ (avgEdgeExp F)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1
        field_simp [hfact_pos.ne', ht_pos.ne']

end ProfileDefs

/-! ### Two-block degeneration (`lem:H14-two-block`) & Discrete concavity (`lem:H14-concavity`) -/

section TwoBlockConcavity

variable {K : Type u} [Field K]

/-- **Lemma `lem:H14-two-block` + `lem:H14-concavity`** (single-spectral-point inequality):
for `b ≥ 2`, `a' : Fin l → ℕ` (`a'_j ≥ 1`), and any `θ ∈ [0, 1]`, over an infinite field `K`:
`exp(d_F(l, l+1) · H(θ, 1 - θ)) · F(C(a', b+1))^θ · F(C(a', b-1))^{1-θ} ≤ 2^{d_F(l, l+1)} · F(C(a', b))`. -/
theorem two_block_entropy_bound [Infinite K] {l : ℕ} (a' : Fin l → ℕ) (ha' : ∀ j, 1 ≤ a' j)
    {b : ℕ} (hb : 2 ≤ b) (F : SpectralPoint K (Fin (l + 2)))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let p := F.d (sepLegY l) (sepLegZ l)
    Real.exp (p * shannonEntropy ![θ, 1 - θ]) *
        (F (polyMul K (Fin.snoc a' (b + 1))) : ℝ) ^ θ *
        (F (polyMul K (Fin.snoc a' (b - 1))) : ℝ) ^ (1 - θ) ≤
      (2 : ℝ) ^ p * (F (polyMul K (Fin.snoc a' b)) : ℝ) := by
  classical
  intro p
  let eYZ : Sym2 (Fin (l + 2)) := s(sepLegY l, sepLegZ l)
  set S : ℕ := ∑ j : Fin l, (a' j - 1)
  have hD_b : polyDim (Fin.snoc a' b) = S + b := polyDim_snoc a' (by omega)
  have hD_bp : polyDim (Fin.snoc a' (b + 1)) = S + b + 1 := by rw [polyDim_snoc a' (by omega)]; omega
  have hD_bm : polyDim (Fin.snoc a' (b - 1)) = S + b - 1 := by rw [polyDim_snoc a' (by omega)]; omega
  -- Define `T'` in the adapted basis `(Fin (b+1) ⊕ Fin (b-1))` on leg `l` and
  -- `(Fin (S+b+1) ⊕ Fin (S+b-1))` on leg `l+1`.
  let X' : Fin l → Type := fun j => Fin (a' j)
  let Y' : Type := Fin (b + 1) ⊕ Fin (b - 1)
  let Z' : Type := Fin (S + b + 1) ⊕ Fin (S + b - 1)
  let T' : Tensor K (Fin (l + 2)) :=
    { idx := matchedIdx X' Y' Z'
      coeff := fun g =>
        let nu := ∑ j : Fin l, (matchedGetX g j).val
        match matchedGetY g, matchedGetZ g with
        | Sum.inl i, Sum.inl r => if nu + i.val = r.val then 1 else 0
        | Sum.inr j, Sum.inr r => if nu + j.val = r.val then 1 else 0
        | Sum.inl i, Sum.inr r => if nu < S ∧ i.val = b ∧ nu + b - 1 = r.val then 1 else 0
        | Sum.inr _, Sum.inl _ => 0 }
  -- Step 1: `T' ≤ (polyMul K (Fin.snoc a' b)).tmul (Tensor.wire eYZ 2)` via explicit local matrices!
  let Cab : Tensor K (Fin (l + 2)) := polyMul K (Fin.snoc a' b)
  let W2 : Tensor K (Fin (l + 2)) := Tensor.wire eYZ 2
  have hT'_le : T' ≤ Cab.tmul W2 := by
    let Ain : Y' → Fin b × Fin 2 → K := fun y' p =>
      match y' with
      | Sum.inl i =>
          if i.val < b then (if p.1.val = i.val ∧ p.2.val = 0 then 1 else 0)
          else (if p.1.val = b - 1 ∧ p.2.val = 1 then 1 else 0)
      | Sum.inr j =>
          (if p.1.val = j.val ∧ p.2.val = 1 then 1 else 0) -
          (if p.1.val = j.val + 1 ∧ p.2.val = 0 then 1 else 0)
    let Aout : Z' → Fin (S + b) × Fin 2 → K := fun z' p =>
      match z' with
      | Sum.inl r' =>
          if p.2.val = 0 then (if r'.val = p.1.val then 1 else 0)
          else (if r'.val = p.1.val + 1 then 1 else 0)
      | Sum.inr r' =>
          if p.2.val = 0 then 0
          else (if p.1.val < S + b - 1 ∧ r'.val = p.1.val then 1 else 0)
    -- Package `Ain`, `Aout`, and identity on shared legs into `A : ∀ i, Matrix (T'.idx i) ((Cab.tmul W2).idx i) K`:
    let A : ∀ i : Fin (l + 2), Matrix (T'.idx i) ((Cab.tmul W2).idx i) K := fun i a c =>
      if hlt : i.val < l then
        let x : Fin (a' ⟨i.val, hlt⟩) := cast (matchedIdx_eq_X hlt) a
        if x.val = (c.1 : Fin _).val then 1 else 0
      else if heq : i.val = l then
        let y' : Y' := cast (matchedIdx_eq_Y hlt heq) a
        let x0 : Fin b := Fin.cast (by
          have hi : i = sepLegY l := Fin.ext heq
          rw [hi]; exact (polyDimAt_castSucc (Fin.snoc a' b) (Fin.last l)).trans (by simp)) c.1
        let α0 : Fin 2 := Fin.cast (by
          have hi : i = sepLegY l := Fin.ext heq
          rw [hi]; exact ite_eq_left (Sym2.mem_mk_left _ _)) c.2
        Ain y' (x0, α0)
      else
        let z' : Z' := cast (matchedIdx_eq_Z hlt heq) a
        let r0 : Fin (S + b) := Fin.cast (by
          have hi : i = sepLegZ l := Fin.ext (by have := i.isLt; simp [sepLegZ_val]; omega)
          rw [hi]; exact (polyDimAt_last (Fin.snoc a' b)).trans hD_b) c.1
        let β0 : Fin 2 := Fin.cast (by
          have hi : i = sepLegZ l := Fin.ext (by have := i.isLt; simp [sepLegZ_val]; omega)
          rw [hi]; exact ite_eq_left (Sym2.mem_mk_right _ _)) c.2
        Aout z' (r0, β0)
    refine ⟨A, fun g => ?_⟩
    set x := matchedGetX g
    set y' := matchedGetY g
    set z' := matchedGetZ g
    set nu : ℕ := ∑ j : Fin l, (x j).val
    have hnu_le : nu ≤ S := Finset.sum_le_sum fun j _ => by
      have := (x j).isLt; have := ha' j; omega
    -- Equiv between `((i : Fin (l+2)) → (Cab.tmul W2).idx i)` and
    -- `(((j : Fin l) → Fin (a' j)) × (Fin b × Fin 2) × (Fin (S + b) × Fin 2))`:
    let dom := ((j : Fin l) → Fin (a' j)) × (Fin b × Fin 2) × (Fin (S + b) × Fin 2)
    have hdim_shared : ∀ j : Fin l, polyDimAt (Fin.snoc a' b) (sharedLeg j) = a' j := fun j =>
      (polyDimAt_castSucc (Fin.snoc a' b) j.castSucc).trans (by simp)
    have hdim_Y : polyDimAt (Fin.snoc a' b) (sepLegY l) = b :=
      (polyDimAt_castSucc (Fin.snoc a' b) (Fin.last l)).trans (by simp)
    have hdim_Z : polyDimAt (Fin.snoc a' b) (sepLegZ l) = S + b :=
      (polyDimAt_last (Fin.snoc a' b)).trans hD_b
    have hW_shared : ∀ j : Fin l, (if sharedLeg j ∈ eYZ then 2 else 1) = 1 := fun j => by
      rw [ite_eq_right]
      intro hm; rcases Sym2.mem_iff.1 hm with h | h <;>
        { have := congrArg Fin.val h; simp [sharedLeg_val, sepLegY_val, sepLegZ_val] at this; omega }
    have hW_Y : (if sepLegY l ∈ eYZ then 2 else 1) = 2 := ite_eq_left (Sym2.mem_mk_left _ _)
    have hW_Z : (if sepLegZ l ∈ eYZ then 2 else 1) = 2 := ite_eq_left (Sym2.mem_mk_right _ _)
    let DomIdx : Fin (l + 2) → Type := fun i => Fin (polyDimAt (Fin.snoc a' b) i) × Fin (if i ∈ eYZ then 2 else 1)
    let toDom : ((i : Fin (l + 2)) → DomIdx i) → dom := fun c =>
      (fun j => Fin.cast (hdim_shared j) (c (sharedLeg j)).1,
       (Fin.cast hdim_Y (c (sepLegY l)).1, Fin.cast hW_Y (c (sepLegY l)).2),
       (Fin.cast hdim_Z (c (sepLegZ l)).1, Fin.cast hW_Z (c (sepLegZ l)).2))
    let fromDom : dom → ((i : Fin (l + 2)) → DomIdx i) := fun ⟨xs, ⟨xb, α⟩, ⟨zr, β⟩⟩ i =>
      if hlt : i.val < l then
        have hi : i = sharedLeg ⟨i.val, hlt⟩ := Fin.ext rfl
        have hdim_i : polyDimAt (Fin.snoc a' b) i = a' ⟨i.val, hlt⟩ := polyDimAt_snoc_lt a' b hlt
        have hW_i : (if i ∈ eYZ then 2 else 1) = 1 := by rw [hi]; exact hW_shared ⟨i.val, hlt⟩
        (Fin.cast hdim_i.symm (xs ⟨i.val, hlt⟩), ⟨0, by rw [hW_i]; norm_num⟩)
      else if heq : i.val = l then
        have hi : i = sepLegY l := Fin.ext heq
        (Fin.cast (by rw [hi]; exact hdim_Y.symm) xb, Fin.cast (by rw [hi]; exact hW_Y.symm) α)
      else
        have hi : i = sepLegZ l := Fin.ext (by have := i.isLt; simp [sepLegZ_val]; omega)
        (Fin.cast (by rw [hi]; exact hdim_Z.symm) zr, Fin.cast (by rw [hi]; exact hW_Z.symm) β)
    let eDom : ((i : Fin (l + 2)) → DomIdx i) ≃ dom :=
      { toFun := toDom
        invFun := fromDom
        left_inv := fun c => by
          funext i
          dsimp only [fromDom, toDom]
          by_cases hlt : i.val < l
          · rw [dite_eq_left hlt]
            have hi : i = sharedLeg ⟨i.val, hlt⟩ := Fin.ext rfl
            apply Prod.ext
            · apply Fin.ext; simp only [Fin.val_cast]; exact congrArg (fun k => (c k).1.val) hi.symm
            · apply Fin.ext
              have hW_i : (if i ∈ eYZ then 2 else 1) = 1 := by rw [hi]; exact hW_shared ⟨i.val, hlt⟩
              have h2 : (c i).2.val < 1 := lt_of_lt_of_eq (c i).2.isLt hW_i
              omega
          · rw [dite_eq_right hlt]
            by_cases heq : i.val = l
            · rw [dite_eq_left heq]
              have hi : i = sepLegY l := Fin.ext heq
              apply Prod.ext
              · apply Fin.ext; simp only [Fin.val_cast]; exact congrArg (fun k => (c k).1.val) hi.symm
              · apply Fin.ext; simp only [Fin.val_cast]; exact congrArg (fun k => (c k).2.val) hi.symm
            · rw [dite_eq_right heq]
              have hi : i = sepLegZ l := Fin.ext (by have := i.isLt; simp [sepLegZ_val]; omega)
              apply Prod.ext
              · apply Fin.ext; simp only [Fin.val_cast]; exact congrArg (fun k => (c k).1.val) hi.symm
              · apply Fin.ext; simp only [Fin.val_cast]; exact congrArg (fun k => (c k).2.val) hi.symm
        right_inv := fun ⟨xs, ⟨xb, α⟩, ⟨zr, β⟩⟩ => by
          dsimp only [toDom, fromDom]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · funext j; apply Fin.ext
            rw [Fin.val_cast, dite_eq_left (show (sharedLeg j).val < l from j.isLt)]; simp; rfl
          · apply Prod.ext <;> {
              apply Fin.ext
              rw [Fin.val_cast, dite_eq_right (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l),
                dite_eq_left (show (sepLegY l).val = l from rfl)]; simp }
          · apply Prod.ext <;> {
              apply Fin.ext
              rw [Fin.val_cast, dite_eq_right (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val]),
                dite_eq_right (show (sepLegZ l).val ≠ l by simp [sepLegZ_val])]; simp } }
    -- Reindex the RHS sum via `eDom.symm`:
    show T'.coeff g = ∑ c : (i : Fin (l + 2)) → DomIdx i, (∏ i, A i (g i) (c i)) * (Cab.tmul W2).coeff c
    rw [← Equiv.sum_comp eDom.symm]
    -- Evaluate each term of the reindexed sum:
    have hterm : ∀ d : dom,
        (∏ i : Fin (l + 2), A i (g i) (eDom.symm d i)) * (Cab.tmul W2).coeff (eDom.symm d) =
        (if d.1 = x then 1 else 0) * Ain y' d.2.1 * Aout z' d.2.2 *
          (if (∑ j : Fin l, (d.1 j).val) + d.2.1.1.val = d.2.2.1.val then 1 else 0) *
          (if d.2.1.2 = d.2.2.2 then 1 else 0) := by
      rintro ⟨xs, ⟨xb, α⟩, ⟨zr, β⟩⟩
      set c := fromDom (xs, (xb, α), (zr, β))
      have hcX : ∀ j : Fin l, (c (sharedLeg j)).1.val = (xs j).val := fun j => by
        dsimp only [c, fromDom]; rw [dite_eq_left (show (sharedLeg j).val < l from j.isLt)]; simp; rfl
      have hcY1 : (c (sepLegY l)).1.val = xb.val := by
        dsimp only [c, fromDom]
        rw [dite_eq_right (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l),
          dite_eq_left (show (sepLegY l).val = l from rfl)]; simp
      have hcY2 : (c (sepLegY l)).2.val = α.val := by
        dsimp only [c, fromDom]
        rw [dite_eq_right (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l),
          dite_eq_left (show (sepLegY l).val = l from rfl)]; simp
      have hcZ1 : (c (sepLegZ l)).1.val = zr.val := by
        dsimp only [c, fromDom]
        rw [dite_eq_right (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val]),
          dite_eq_right (show (sepLegZ l).val ≠ l by simp [sepLegZ_val])]; simp
      have hcZ2 : (c (sepLegZ l)).2.val = β.val := by
        dsimp only [c, fromDom]
        rw [dite_eq_right (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val]),
          dite_eq_right (show (sepLegZ l).val ≠ l by simp [sepLegZ_val])]; simp
      have hprodA : ∏ i : Fin (l + 2), A i (g i) (c i) =
          (if xs = x then 1 else 0) * Ain y' (xb, α) * Aout z' (zr, β) := by
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        have hA_X : ∀ j : Fin l, A (sharedLeg j) (g (sharedLeg j)) (c (sharedLeg j)) =
            if (x j).val = (xs j).val then 1 else 0 := fun j => by
          dsimp only [A]; rw [dite_eq_left (show (sharedLeg j).val < l from j.isLt), hcX j]; rfl
        have hA_Y : A (sepLegY l) (g (sepLegY l)) (c (sepLegY l)) = Ain y' (xb, α) := by
          dsimp only [A]
          rw [dite_eq_right (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l),
            dite_eq_left (show (sepLegY l).val = l from rfl)]
          congr 1; apply Prod.ext <;> apply Fin.ext <;> [exact hcY1; exact hcY2]
        have hA_Z : A (sepLegZ l) (g (sepLegZ l)) (c (sepLegZ l)) = Aout z' (zr, β) := by
          dsimp only [A]
          rw [dite_eq_right (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val]),
            dite_eq_right (show (sepLegZ l).val ≠ l by simp [sepLegZ_val])]
          congr 1; apply Prod.ext <;> apply Fin.ext <;> [exact hcZ1; exact hcZ2]
        change (∏ j : Fin l, A (sharedLeg j) (g (sharedLeg j)) (c (sharedLeg j))) *
            A (sepLegY l) (g (sepLegY l)) (c (sepLegY l)) *
            A (sepLegZ l) (g (sepLegZ l)) (c (sepLegZ l)) = _
        simp_rw [hA_X, hA_Y, hA_Z]
        congr 2
        by_cases hxs : xs = x
        · rw [ite_eq_left hxs]
          exact Finset.prod_eq_one fun j _ => by rw [hxs, ite_eq_left rfl]
        · rw [ite_eq_right hxs]
          have hex : ∃ j : Fin l, (x j).val ≠ (xs j).val := by
            by_contra hall; push Not at hall
            exact hxs (funext fun j => Fin.ext (hall j).symm)
          obtain ⟨j, hj⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
      have hCab_c : Cab.coeff (fun i => (c i).1) =
          if (∑ j : Fin l, (xs j).val) + xb.val = zr.val then 1 else 0 := by
        show (if (∑ j : Fin (l + 1), (c j.castSucc).1.val) = (c (Fin.last (l + 1))).1.val then (1 : K) else 0) = _
        rw [Fin.sum_univ_castSucc]
        change (if (∑ j : Fin l, (c (sharedLeg j)).1.val) + (c (sepLegY l)).1.val = (c (sepLegZ l)).1.val
            then (1 : K) else 0) = _
        simp_rw [hcX, hcY1, hcZ1]
      have hW2_c : W2.coeff (fun i => (c i).2) = if α = β then 1 else 0 := by
        have hW := wire_coeff (K := K) eYZ 2 (fun i => (c i).2)
        refine hW.trans ?_
        congr 1; apply propext
        constructor
        · intro H
          have := H (sepLegY l) (sepLegZ l) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
          rw [hcY2, hcZ2] at this; exact Fin.ext this
        · intro h v w hv hw
          rcases Sym2.mem_iff.1 hv with rfl | rfl <;> rcases Sym2.mem_iff.1 hw with rfl | rfl
          · rfl
          · rw [hcY2, hcZ2, h]
          · rw [hcY2, hcZ2, h]
          · rfl
      change (∏ i, A i (g i) (c i)) * (Cab.coeff (fun i => (c i).1) * W2.coeff (fun i => (c i).2)) = _
      rw [hprodA, hCab_c, hW2_c]
      ring
    simp_rw [hterm]
    -- Collapse the `xs` sum to `xs = x`, then collapse `(zr, β)` to `(nu + xb, α)`:
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp only [ite_true, one_mul]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      -- For each `(xb, α)`, only `zr = ⟨nu + xb.val, _⟩` and `β = α` survive!
      have hinner : ∀ (xb : Fin b) (α : Fin 2),
          ∑ zr : Fin (S + b), ∑ β : Fin 2,
            Ain y' (xb, α) * Aout z' (zr, β) *
              (if nu + xb.val = zr.val then (1 : K) else 0) * (if α = β then 1 else 0) =
          Ain y' (xb, α) * Aout z' (⟨nu + xb.val, by have := xb.isLt; omega⟩, α) := by
        intro xb α
        rw [Finset.sum_eq_single (⟨nu + xb.val, by have := xb.isLt; omega⟩ : Fin (S + b))]
        · rw [Finset.sum_eq_single α]
          · simp
          · intro β _ hne; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro zr _ hne
          have hval : nu + xb.val ≠ zr.val := fun h => hne (Fin.ext h.symm)
          simp [hval]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hsum_red : ∑ p : Fin b × Fin 2, ∑ q : Fin (S + b) × Fin 2,
            Ain y' p * Aout z' q * (if nu + p.1.val = q.1.val then (1 : K) else 0) *
              (if p.2 = q.2 then 1 else 0) =
          ∑ xb : Fin b, ∑ α : Fin 2,
            Ain y' (xb, α) * Aout z' (⟨nu + xb.val, by have := xb.isLt; omega⟩, α) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun xb _ => Finset.sum_congr rfl fun α _ => ?_
        rw [Fintype.sum_prod_type]
        exact hinner xb α
      -- Match the goal's double sum with `hsum_red`:
      have hrew : (∑ xb : Fin b, ∑ α : Fin 2, ∑ q : Fin (S + b) × Fin 2,
            Ain y' (xb, α) * Aout z' q * (if nu + xb.val = q.1.val then (1 : K) else 0) *
              (if α = q.2 then 1 else 0)) =
          ∑ xb : Fin b, ∑ α : Fin 2,
            Ain y' (xb, α) * Aout z' (⟨nu + xb.val, by have := xb.isLt; omega⟩, α) := by
        rw [← Fintype.sum_prod_type']; exact hsum_red
      rw [hrew]
      -- Now evaluate the tiny `(xb, α)` sum for each of the 4 cases of `(y', z')`!
      show (match y', z' with
        | Sum.inl i, Sum.inl r => if nu + i.val = r.val then (1 : K) else 0
        | Sum.inr j, Sum.inr r => if nu + j.val = r.val then 1 else 0
        | Sum.inl i, Sum.inr r => if nu < S ∧ i.val = b ∧ nu + b - 1 = r.val then 1 else 0
        | Sum.inr _, Sum.inl _ => 0) = _
      cases y' with
      | inl i =>
        by_cases hib : i.val < b
        · -- Only `xb = ⟨i.val, hib⟩`, `α = 0` survives!
          rw [Finset.sum_eq_single (⟨i.val, hib⟩ : Fin b)]
          · rw [Fin.sum_univ_two]
            simp only [Ain, hib, ite_true, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, and_false,
              and_true, ite_false, zero_mul, add_zero, one_mul]
            cases z' with
            | inl r' =>
                dsimp only [Aout]
                simp [eq_comm]
            | inr r' =>
                dsimp only [Aout]
                have hne : i.val ≠ b := by omega
                simp [hne]
          · intro xb _ hne
            have hval : xb.val ≠ i.val := fun h => hne (Fin.ext h)
            refine Finset.sum_eq_zero fun α _ => ?_
            simp [Ain, hib, hval]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · -- `i.val = b`: only `xb = ⟨b - 1, _⟩`, `α = 1` survives!
          have hi_eq : i.val = b := by have := i.isLt; omega
          rw [Finset.sum_eq_single (⟨b - 1, by omega⟩ : Fin b)]
          · rw [Fin.sum_univ_two]
            simp only [Ain, hib, ite_false, Fin.val_zero, Fin.val_one, Nat.zero_ne_one, and_false,
              and_true, ite_true, zero_mul, zero_add, one_mul]
            cases z' with
            | inl r' =>
                dsimp only [Aout]
                have h1 : nu + (b - 1) + 1 = nu + b := by omega
                simp only [Fin.val_one, Nat.one_ne_zero, ite_false, hi_eq, h1]
                exact if_congr eq_comm rfl rfl
            | inr r' =>
                dsimp only [Aout]
                have h1 : nu + (b - 1) = nu + b - 1 := by omega
                simp only [Fin.val_one, Nat.one_ne_zero, ite_false, hi_eq, h1, true_and]
                exact if_congr ⟨fun ⟨h, he⟩ => ⟨by omega, he.symm⟩, fun ⟨h, he⟩ => ⟨by omega, he.symm⟩⟩ rfl rfl
          · intro xb _ hne
            have hval : xb.val ≠ b - 1 := fun h => hne (Fin.ext h)
            refine Finset.sum_eq_zero fun α _ => ?_
            simp [Ain, hib, hval]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      | inr j =>
        -- Two terms: `(xb = ⟨j.val, _⟩, α = 1)` with `+1` and `(xb = ⟨j.val + 1, _⟩, α = 0)` with `-1`!
        have hj1 : j.val < b := by have := j.isLt; omega
        have hj2 : j.val + 1 < b := by have := j.isLt; omega
        have hsum_split : ∑ xb : Fin b, ∑ α : Fin 2,
              Ain (Sum.inr j) (xb, α) * Aout z' (⟨nu + xb.val, by have := xb.isLt; omega⟩, α) =
            Aout z' (⟨nu + j.val, by omega⟩, 1) - Aout z' (⟨nu + (j.val + 1), by omega⟩, 0) := by
          simp_rw [Fin.sum_univ_two]
          simp only [Ain, Fin.val_zero, Fin.val_one, Nat.zero_ne_one, Nat.one_ne_zero, and_false,
            and_true, ite_false, zero_sub, sub_zero, neg_mul]
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
          have hS0 : ∑ xb : Fin b, (if xb.val = j.val + 1 then (1 : K) else 0) *
              Aout z' (⟨nu + xb.val, by have := xb.isLt; omega⟩, 0) =
              Aout z' (⟨nu + (j.val + 1), by omega⟩, 0) := by
            rw [Finset.sum_eq_single (⟨j.val + 1, hj2⟩ : Fin b)]
            · simp
            · intro xb _ hne; have : xb.val ≠ j.val + 1 := fun h => hne (Fin.ext h); simp [this]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          have hS1 : ∑ xb : Fin b, (if xb.val = j.val then (1 : K) else 0) *
              Aout z' (⟨nu + xb.val, by have := xb.isLt; omega⟩, 1) =
              Aout z' (⟨nu + j.val, by omega⟩, 1) := by
            rw [Finset.sum_eq_single (⟨j.val, hj1⟩ : Fin b)]
            · simp
            · intro xb _ hne; have : xb.val ≠ j.val := fun h => hne (Fin.ext h); simp [this]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [hS0, hS1]; ring
        rw [hsum_split]
        cases z' with
        | inl r' =>
            dsimp only [Aout]
            have h1 : nu + j.val + 1 = nu + (j.val + 1) := by omega
            simp [h1]
        | inr r' =>
            dsimp only [Aout]
            have hlt : nu + j.val < S + b - 1 := by have := j.isLt; omega
            simp [hlt, eq_comm]
    · intro xs _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Step 2: weight degeneration `T' ⇝ T'_0` with weights `0` on shared & `.inl`, `-1` on `.inr` at `l`, `+1` on `.inr` at `l+1`.
  let wt : (i : Fin (l + 2)) → T'.idx i → ℤ := fun i a =>
    if hlt : i.val < l then 0
    else if heq : i.val = l then
      match (cast (matchedIdx_eq_Y hlt heq) a : Y') with
      | Sum.inl _ => 0
      | Sum.inr _ => -1
    else
      match (cast (matchedIdx_eq_Z hlt heq) a : Z') with
      | Sum.inl _ => 0
      | Sum.inr _ => 1
  have hwt_eval : ∀ g : (i : Fin (l + 2)) → T'.idx i,
      (∑ i : Fin (l + 2), wt i (g i)) =
        (match matchedGetY g with | Sum.inl _ => (0 : ℤ) | Sum.inr _ => -1) +
        (match matchedGetZ g with | Sum.inl _ => (0 : ℤ) | Sum.inr _ => 1) := fun g => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hX : ∑ j : Fin l, wt (sharedLeg j) (g (sharedLeg j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by dsimp only [wt]; rw [dite_eq_left (show (sharedLeg j).val < l from j.isLt)]
    have hY : wt (sepLegY l) (g (sepLegY l)) =
        match matchedGetY g with | Sum.inl _ => 0 | Sum.inr _ => -1 := by
      dsimp only [wt]
      rw [dite_eq_right (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l),
        dite_eq_left (show (sepLegY l).val = l from rfl)]
      rfl
    have hZ : wt (sepLegZ l) (g (sepLegZ l)) =
        match matchedGetZ g with | Sum.inl _ => 0 | Sum.inr _ => 1 := by
      dsimp only [wt]
      rw [dite_eq_right (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val]),
        dite_eq_right (show (sepLegZ l).val ≠ l by simp [sepLegZ_val])]
      rfl
    change (∑ j : Fin l, wt (sharedLeg j) (g (sharedLeg j))) +
        wt (sepLegY l) (g (sepLegY l)) + wt (sepLegZ l) (g (sepLegZ l)) = _
    rw [hX, zero_add, hY, hZ]
  have hwt_nn : ∀ g, T'.coeff g ≠ 0 → 0 ≤ ∑ i : Fin (l + 2), wt i (g i) := fun g hg => by
    rw [hwt_eval g]
    rcases hy : matchedGetY g with i | j <;> rcases hz : matchedGetZ g with r | r
    · norm_num
    · norm_num
    · exfalso; apply hg
      change (match matchedGetY g, matchedGetZ g with
        | Sum.inl i, Sum.inl r => if (∑ j, (matchedGetX g j).val) + i.val = r.val then (1 : K) else 0
        | Sum.inr j, Sum.inr r => if (∑ j, (matchedGetX g j).val) + j.val = r.val then 1 else 0
        | Sum.inl i, Sum.inr r => if (∑ j, (matchedGetX g j).val) < S ∧ i.val = b ∧ (∑ j, (matchedGetX g j).val) + b - 1 = r.val then 1 else 0
        | Sum.inr _, Sum.inl _ => 0) = 0
      rw [hy, hz]
    · norm_num
  -- Step 3: construct `MB : MatchedBlocks K l (Fin 2)` with blocks `C(a', b+1)` and `C(a', b-1)`,
  -- and show `MB.total ≤ weightZero T' wt`!
  let MB : MatchedBlocks K l (Fin 2) :=
    { X := X'
      Y := fun h => Fin (match h with | 0 => b + 1 | 1 => b - 1)
      Z := fun h => Fin (match h with | 0 => S + b + 1 | 1 => S + b - 1)
      blockCoeff := fun h x y z =>
        let nu := ∑ j : Fin l, (x j).val
        if nu + y.val = z.val then 1 else 0 }
  have hMB_le : MB.total ≤ weightZero T' wt := by
    let fY : (Σ h : Fin 2, MB.Y h) → Y' := fun ⟨h, y⟩ => match h with
      | 0 => Sum.inl y
      | 1 => Sum.inr y
    let fZ : (Σ h : Fin 2, MB.Z h) → Z' := fun ⟨h, z⟩ => match h with
      | 0 => Sum.inl z
      | 1 => Sum.inr z
    refine le_of_maps (X := MB.total) (Y := weightZero T' wt) (matchedMapYZ fY fZ) (fun g => ?_)
    rw [← matchedMk_get g]
    set x := matchedGetX g
    set y := matchedGetY g
    set z := matchedGetZ g
    rw [MatchedBlocks.total_coeff_mk MB x y.1 z.1 y.2 z.2, matchedMapYZ_mk]
    show _ = if ∑ i, wt i (matchedMk x (fY y) (fZ z) i) = 0 then T'.coeff (matchedMk x (fY y) (fZ z)) else 0
    rw [hwt_eval, matchedGetY_mk, matchedGetZ_mk]
    rcases y with ⟨hy, yv⟩; rcases z with ⟨hz, zv⟩
    fin_cases hy <;> fin_cases hz
    · -- `(0, 0)`
      rw [dite_eq_left rfl]
      simp only [fY, fZ, add_zero, ite_true]
      have hT0 : T'.coeff (matchedMk x (Sum.inl yv : Y') (Sum.inl zv : Z')) =
          if (∑ j, (x j).val) + yv.val = zv.val then (1 : K) else 0 := by
        dsimp only [T']
        rw [matchedGetY_mk, matchedGetZ_mk]
        simp only [matchedGetX_mk]
      exact hT0.symm
    · -- `(0, 1)`
      change (if h : (0 : Fin 2) = 1 then _ else 0) = _
      rw [dite_eq_right (by decide)]
      simp [fY, fZ]
    · -- `(1, 0)`
      change (if h : (1 : Fin 2) = 0 then _ else 0) = _
      rw [dite_eq_right (by decide)]
      simp [fY, fZ]
    · -- `(1, 1)`
      rw [dite_eq_left rfl]
      simp only [fY, fZ, neg_add_cancel, ite_true]
      have hT1 : T'.coeff (matchedMk x (Sum.inr yv : Y') (Sum.inr zv : Z')) =
          if (∑ j, (x j).val) + yv.val = zv.val then (1 : K) else 0 := by
        dsimp only [T']
        rw [matchedGetY_mk, matchedGetZ_mk]
        simp only [matchedGetX_mk]
      exact hT1.symm
  -- Identify `MB.block 0 ~ polyMul K (Fin.snoc a' (b + 1))` and `MB.block 1 ~ polyMul K (Fin.snoc a' (b - 1))`:
  have hblk0 : RestrEq (MB.block 0) (polyMul K (Fin.snoc a' (b + 1))) := by
    let eqv : ∀ i : Fin (l + 2), matchedIdx X' (Fin (b + 1)) (Fin (S + b + 1)) i ≃
        Fin (polyDimAt (Fin.snoc a' (b + 1)) i) := fun i =>
      if hlt : i.val < l then
        (Equiv.cast (matchedIdx_eq_X hlt)).trans
          (finCongr (by
            exact (polyDimAt_snoc_lt a' (b + 1) hlt).symm))
      else if heq : i.val = l then
        (Equiv.cast (matchedIdx_eq_Y hlt heq)).trans
          (finCongr (by
            have hi : i = sepLegY l := Fin.ext heq
            have h1 : polyDimAt (Fin.snoc a' (b + 1)) i = b + 1 := by
              rw [hi]; exact (polyDimAt_castSucc _ _).trans (by simp)
            exact h1.symm))
      else
        (Equiv.cast (matchedIdx_eq_Z hlt heq)).trans
          (finCongr (by
            have hi : i = sepLegZ l := Fin.ext (by have := i.isLt; simp [sepLegZ_val]; omega)
            have h1 : polyDimAt (Fin.snoc a' (b + 1)) i = S + b + 1 := by
              rw [hi]; exact (polyDimAt_last _).trans hD_bp
            exact h1.symm))
    refine restrEq_of_equivs eqv (fun (g : (i : Fin (l + 2)) → matchedIdx X' (Fin (b + 1)) (Fin (S + b + 1)) i) => ?_)
    rw [← matchedMk_get g, MatchedBlocks.block_coeff_mk]
    show (if (∑ j : Fin l, (matchedGetX g j).val) + (matchedGetY g).val = (matchedGetZ g).val then (1 : K) else 0) =
      if (∑ j : Fin (l + 1), (eqv j.castSucc _).val) = (eqv (Fin.last (l + 1)) _).val then 1 else 0
    rw [Fin.sum_univ_castSucc]
    have hX : ∀ j : Fin l, (eqv (sharedLeg j) (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) (sharedLeg j))).val =
        (matchedGetX g j).val := fun j => by
      dsimp only [eqv, matchedMk]
      rw [dite_eq_left (show (sharedLeg j).val < l from j.isLt),
        dite_eq_left (show (sharedLeg j).val < l from j.isLt)]
      simp [Equiv.cast_apply]; rfl
    have hY : (eqv (sepLegY l) (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) (sepLegY l))).val =
        (matchedGetY g).val := by
      dsimp only [eqv, matchedMk]
      rw [dite_eq_right (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l),
        dite_eq_right (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l),
        dite_eq_left (show (sepLegY l).val = l from rfl),
        dite_eq_left (show (sepLegY l).val = l from rfl)]
      simp [Equiv.cast_apply]
    have hZ : (eqv (sepLegZ l) (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) (sepLegZ l))).val =
        (matchedGetZ g).val := by
      dsimp only [eqv, matchedMk]
      rw [dite_eq_right (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val]),
        dite_eq_right (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val]),
        dite_eq_right (show (sepLegZ l).val ≠ l by simp [sepLegZ_val]),
        dite_eq_right (show (sepLegZ l).val ≠ l by simp [sepLegZ_val])]
      simp [Equiv.cast_apply]
    have hsumX : ∑ j : Fin l, (eqv (sharedLeg j) (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) (sharedLeg j))).val =
        ∑ j : Fin l, (matchedGetX g j).val := Finset.sum_congr rfl fun j _ => hX j
    change (if (∑ j : Fin l, (matchedGetX g j).val) + (matchedGetY g).val = (matchedGetZ g).val then (1 : K) else 0) =
      if (∑ j : Fin l, (eqv (sharedLeg j) (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) (sharedLeg j))).val) +
        (eqv (sepLegY l) (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) (sepLegY l))).val =
        (eqv (sepLegZ l) (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) (sepLegZ l))).val
      then 1 else 0
    rw [hsumX, hY, hZ]
  have hblk1 : RestrEq (MB.block 1) (polyMul K (Fin.snoc a' (b - 1))) := by
    let eqv : ∀ i : Fin (l + 2), matchedIdx X' (Fin (b - 1)) (Fin (S + b - 1)) i ≃
        Fin (polyDimAt (Fin.snoc a' (b - 1)) i) := fun i =>
      if hlt : i.val < l then
        (Equiv.cast (matchedIdx_eq_X hlt)).trans
          (finCongr (by
            exact (polyDimAt_snoc_lt a' (b - 1) hlt).symm))
      else if heq : i.val = l then
        (Equiv.cast (matchedIdx_eq_Y hlt heq)).trans
          (finCongr (by
            have hi : i = sepLegY l := Fin.ext heq
            have h1 : polyDimAt (Fin.snoc a' (b - 1)) i = b - 1 := by
              rw [hi]; exact (polyDimAt_castSucc _ _).trans (by simp)
            exact h1.symm))
      else
        (Equiv.cast (matchedIdx_eq_Z hlt heq)).trans
          (finCongr (by
            have hi : i = sepLegZ l := Fin.ext (by have := i.isLt; simp [sepLegZ_val]; omega)
            have h1 : polyDimAt (Fin.snoc a' (b - 1)) i = S + b - 1 := by
              rw [hi]; exact (polyDimAt_last _).trans hD_bm
            exact h1.symm))
    refine restrEq_of_equivs eqv (fun (g : (i : Fin (l + 2)) → matchedIdx X' (Fin (b - 1)) (Fin (S + b - 1)) i) => ?_)
    rw [← matchedMk_get g, MatchedBlocks.block_coeff_mk]
    show (if (∑ j : Fin l, (matchedGetX g j).val) + (matchedGetY g).val = (matchedGetZ g).val then (1 : K) else 0) =
      if (∑ j : Fin (l + 1), (eqv j.castSucc _).val) = (eqv (Fin.last (l + 1)) _).val then 1 else 0
    rw [Fin.sum_univ_castSucc]
    have hX : ∀ j : Fin l, (eqv (sharedLeg j) (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) (sharedLeg j))).val =
        (matchedGetX g j).val := fun j => by
      dsimp only [eqv, matchedMk]
      rw [dite_eq_left (show (sharedLeg j).val < l from j.isLt),
        dite_eq_left (show (sharedLeg j).val < l from j.isLt)]
      simp [Equiv.cast_apply]; rfl
    have hY : (eqv (sepLegY l) (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) (sepLegY l))).val =
        (matchedGetY g).val := by
      dsimp only [eqv, matchedMk]
      rw [dite_eq_right (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l),
        dite_eq_right (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l),
        dite_eq_left (show (sepLegY l).val = l from rfl),
        dite_eq_left (show (sepLegY l).val = l from rfl)]
      simp [Equiv.cast_apply]
    have hZ : (eqv (sepLegZ l) (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) (sepLegZ l))).val =
        (matchedGetZ g).val := by
      dsimp only [eqv, matchedMk]
      rw [dite_eq_right (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val]),
        dite_eq_right (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val]),
        dite_eq_right (show (sepLegZ l).val ≠ l by simp [sepLegZ_val]),
        dite_eq_right (show (sepLegZ l).val ≠ l by simp [sepLegZ_val])]
      simp [Equiv.cast_apply]
    have hsumX : ∑ j : Fin l, (eqv (sharedLeg j) (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) (sharedLeg j))).val =
        ∑ j : Fin l, (matchedGetX g j).val := Finset.sum_congr rfl fun j _ => hX j
    change (if (∑ j : Fin l, (matchedGetX g j).val) + (matchedGetY g).val = (matchedGetZ g).val then (1 : K) else 0) =
      if (∑ j : Fin l, (eqv (sharedLeg j) (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) (sharedLeg j))).val) +
        (eqv (sepLegY l) (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) (sepLegY l))).val =
        (eqv (sepLegZ l) (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) (sepLegZ l))).val
      then 1 else 0
    rw [hsumX, hY, hZ]
  -- Nonzero blocks:
  have hnz : ∀ i : Fin 2, (MB.block i).Nonzero := by
    intro i; fin_cases i
    · have h1 : (polyMul K (Fin.snoc a' (b + 1))).Nonzero := polyMul_nonzero K _ (fun j =>
        Fin.lastCases (by simp) (fun r => by simp [ha' r]) j)
      by_contra h0
      have hle0 := Tensor.le_trans' hblk0.2 (le_unit_zero_of_not_nonzero h0)
      have h10 := Tensor.le_trans' (unit_one_le h1) hle0
      have hF := F.mono' _ _ h10
      rw [sp_map_unit_one, sp_map_unit_zero] at hF
      exact absurd hF (by norm_num)
    · have h1 : (polyMul K (Fin.snoc a' (b - 1))).Nonzero := polyMul_nonzero K _ (fun j =>
        Fin.lastCases (by simp; omega) (fun r => by simp [ha' r]) j)
      by_contra h0
      have hle0 := Tensor.le_trans' hblk1.2 (le_unit_zero_of_not_nonzero h0)
      have h10 := Tensor.le_trans' (unit_one_le h1) hle0
      have hF := F.mono' _ _ h10
      rw [sp_map_unit_one, sp_map_unit_zero] at hF
      exact absurd hF (by norm_num)
  -- Apply `shared_leg_entropy` to `MB` with `![θ, 1 - θ]`:
  have hent := shared_leg_entropy MB hnz F ![θ, 1 - θ]
    (fun i => by fin_cases i <;> [simpa using hθ0; simpa using sub_nonneg.2 hθ1])
    (by rw [Fin.sum_univ_two]; simp)
  rw [Fin.prod_univ_two] at hent
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hent
  rw [sp_eq_of_restrEq F hblk0, sp_eq_of_restrEq F hblk1] at hent
  have hchain : (F MB.total : ℝ) ≤ (2 : ℝ) ^ p * (F Cab : ℝ) := by
    have h1 : F MB.total ≤ F (weightZero T' wt) := F.mono' _ _ hMB_le
    have h2 : F (weightZero T' wt) ≤ F T' := sp_weightZero_le F T' wt hwt_nn
    have h3 : F T' ≤ F (Cab.tmul W2) := F.mono' _ _ hT'_le
    have h13 : (F MB.total : ℝ) ≤ (F (Cab.tmul W2) : ℝ) := by
      exact_mod_cast (h1.trans h2).trans h3
    rw [F.map_tmul', NNReal.coe_mul, sp_map_wire_eq_rpow F (sepLegY l) (sepLegZ l) (by omega),
      mul_comm] at h13
    exact h13
  rw [mul_assoc]
  exact hent.trans hchain

/-- **Lemma `lem:H14-concavity`**: discrete concavity of the symmetrized profile `P_F`. -/
theorem profile_concave [Infinite K] {l : ℕ} (F : SpectralPoint K (Fin (l + 2)))
    (a' : Fin l → ℕ) (ha' : ∀ j, 1 ≤ a' j) {b : ℕ} (hb : 2 ≤ b) :
    profile F (Fin.snoc a' (b + 1)) + profile F (Fin.snoc a' (b - 1)) ≤
      2 * profile F (Fin.snoc a' b) := by
  set A := profile F (Fin.snoc a' (b + 1))
  set B := profile F (Fin.snoc a' (b - 1))
  have hA_ge : 1 ≤ A := profile_ge_one F _ (fun j => Fin.lastCases (by simp) (fun r => by simp [ha' r]) j)
  have hB_ge : 1 ≤ B := profile_ge_one F _ (fun j => Fin.lastCases (by simp; omega) (fun r => by simp [ha' r]) j)
  have hA_pos : 0 < A := lt_of_lt_of_le one_pos hA_ge
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos hB_ge
  set θ : ℝ := A / (A + B)
  have hθ0 : 0 < θ := div_pos hA_pos (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h1θ : 1 - θ = B / (A + B) := by dsimp only [θ]; field_simp; ring
  -- Multiply `two_block_entropy_bound` over all `π : Equiv.Perm (Fin (l + 2))`!
  have hper : ∀ π : Equiv.Perm (Fin (l + 2)),
      Real.exp ((comapPerm F π).d (sepLegY l) (sepLegZ l) * shannonEntropy ![θ, 1 - θ]) *
        (F (permTensor π (polyMul K (Fin.snoc a' (b + 1)))) : ℝ) ^ θ *
        (F (permTensor π (polyMul K (Fin.snoc a' (b - 1)))) : ℝ) ^ (1 - θ) ≤
      (2 : ℝ) ^ ((comapPerm F π).d (sepLegY l) (sepLegZ l)) *
        (F (permTensor π (polyMul K (Fin.snoc a' b))) : ℝ) := fun π =>
    two_block_entropy_bound a' ha' hb (comapPerm F π) hθ0.le hθ1.le
  have hprod := real_prod_le_prod (Finset.univ : Finset (Equiv.Perm (Fin (l + 2))))
    (fun π _ => by positivity) (fun π _ => hper π)
  simp_rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_mul,
    ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), sum_perm_d_sep F] at hprod
  have hP1 : (∏ π : Equiv.Perm (Fin (l + 2)), (F (permTensor π (polyMul K (Fin.snoc a' (b + 1)))) : ℝ) ^ θ) =
      (∏ π : Equiv.Perm (Fin (l + 2)), (F (permTensor π (polyMul K (Fin.snoc a' (b + 1)))) : ℝ)) ^ θ :=
    Real.finsetProd_rpow Finset.univ _ (fun _ _ => NNReal.coe_nonneg _) θ
  have hP2 : (∏ π : Equiv.Perm (Fin (l + 2)), (F (permTensor π (polyMul K (Fin.snoc a' (b - 1)))) : ℝ) ^ (1 - θ)) =
      (∏ π : Equiv.Perm (Fin (l + 2)), (F (permTensor π (polyMul K (Fin.snoc a' (b - 1)))) : ℝ)) ^ (1 - θ) :=
    Real.finsetProd_rpow Finset.univ _ (fun _ _ => NNReal.coe_nonneg _) (1 - θ)
  rw [hP1, hP2] at hprod
  set E : ℝ := (((l + 2).factorial : ℕ) : ℝ) * avgEdgeExp F
  have hE_pos : 0 < E := mul_pos (by exact_mod_cast Nat.factorial_pos (l + 2)) (avgEdgeExp_pos F)
  have hrpow := Real.rpow_le_rpow (by positivity) hprod (inv_nonneg.2 hE_pos.le)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.exp_mul, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul (Finset.prod_nonneg fun _ _ => NNReal.coe_nonneg _),
    ← Real.rpow_mul (Finset.prod_nonneg fun _ _ => NNReal.coe_nonneg _)] at hrpow
  have hEinv : E * E⁻¹ = 1 := mul_inv_cancel₀ hE_pos.ne'
  have hE1 : E * shannonEntropy ![θ, 1 - θ] * E⁻¹ = shannonEntropy ![θ, 1 - θ] := by
    rw [mul_comm E, mul_assoc, hEinv, mul_one]
  rw [hE1, hEinv, Real.rpow_one] at hrpow
  -- Recognize `A^θ`, `B^{1-θ}`, and `profile F (Fin.snoc a' b)`:
  have hA_rpow : (∏ π : Equiv.Perm (Fin (l + 2)),
      (F (permTensor π (polyMul K (Fin.snoc a' (b + 1)))) : ℝ)) ^ (θ * E⁻¹) = A ^ θ := by
    dsimp only [A, profile, E]
    rw [← Real.rpow_mul (Finset.prod_nonneg fun _ _ => NNReal.coe_nonneg _), mul_comm]
  have hB_rpow : (∏ π : Equiv.Perm (Fin (l + 2)),
      (F (permTensor π (polyMul K (Fin.snoc a' (b - 1)))) : ℝ)) ^ ((1 - θ) * E⁻¹) = B ^ (1 - θ) := by
    dsimp only [B, profile, E]
    rw [← Real.rpow_mul (Finset.prod_nonneg fun _ _ => NNReal.coe_nonneg _), mul_comm]
  rw [hA_rpow, hB_rpow] at hrpow
  -- Simplify `exp(H(θ, 1 - θ)) * A^θ * B^{1-θ} = A + B`!
  have hH_eq : Real.exp (shannonEntropy ![θ, 1 - θ]) * A ^ θ * B ^ (1 - θ) = A + B := by
    unfold shannonEntropy
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.rpow_def_of_pos hA_pos, Real.rpow_def_of_pos hB_pos, ← Real.exp_add, ← Real.exp_add]
    have hlog : -(θ * Real.log θ + (1 - θ) * Real.log (1 - θ)) + Real.log A * θ + Real.log B * (1 - θ) =
        Real.log (A + B) := by
      have h1 : Real.log θ = Real.log A - Real.log (A + B) :=
        Real.log_div hA_pos.ne' (by linarith)
      have h2 : Real.log (1 - θ) = Real.log B - Real.log (A + B) := by
        rw [h1θ]; exact Real.log_div hB_pos.ne' (by linarith)
      rw [h1, h2]; ring
    rw [hlog, Real.exp_log (by linarith)]
  rw [hH_eq] at hrpow
  exact hrpow

end TwoBlockConcavity

/-! ### Three-sector degeneration (`lem:H14-three-sector`) & Shifted tripling (`lem:H14-tripling`) -/

section ThreeSectorTripling

variable {K : Type u} [Field K]

/-- **Lemma `lem:H14-three-sector` + `lem:H14-tripling`** (single-spectral-point inequality):
with `σ = Equiv.swap (sepLegY l) (sepLegZ l)`, `S = ∑ (a'_j - 1)`, `B = 3h + S`, `C = C(a', h)`:
`3^{d_F(l, l+1)} · F(C)^{2/3} · F(σ · C)^{1/3} ≤ F(C(a', 3h + S))`. -/
theorem three_sector_entropy_bound [Infinite K] {l : ℕ} (a' : Fin l → ℕ) (ha' : ∀ j, 1 ≤ a' j)
    {h : ℕ} (hh : 1 ≤ h) (F : SpectralPoint K (Fin (l + 2))) :
    let S := ∑ j : Fin l, (a' j - 1)
    let p := F.d (sepLegY l) (sepLegZ l)
    let σ : Equiv.Perm (Fin (l + 2)) := Equiv.swap (sepLegY l) (sepLegZ l)
    (3 : ℝ) ^ p * (F (polyMul K (Fin.snoc a' h)) : ℝ) ^ ((2 : ℝ) / 3) *
        (F (permTensor σ (polyMul K (Fin.snoc a' h))) : ℝ) ^ ((1 : ℝ) / 3) ≤
      (F (polyMul K (Fin.snoc a' (3 * h + S))) : ℝ) := by
  classical
  intro S p σ
  set B : ℕ := 3 * h + S
  have hD_B : polyDim (Fin.snoc a' B) = B + S := by rw [polyDim_snoc a' (by omega)]; omega
  have hD_h : polyDim (Fin.snoc a' h) = h + S := by rw [polyDim_snoc a' hh]; omega
  let TB : Tensor K (Fin (l + 2)) := polyMul K (Fin.snoc a' B)
  -- Integer weights on `TB`: `0` on shared legs, `+1` on `y ∈ [h, 2h+S-1]`, `-1` on `z ∈ [h+S, 2h+S-1]`.
  let wt : (i : Fin (l + 2)) → TB.idx i → ℤ := fun i x =>
    if i.val < l then 0
    else if i.val = l then (if h ≤ x.val ∧ x.val < 2 * h + S then 1 else 0)
    else (if h + S ≤ x.val ∧ x.val < 2 * h + S then -1 else 0)
  have hwt_eval : ∀ g : (i : Fin (l + 2)) → TB.idx i,
      (∑ i : Fin (l + 2), wt i (g i)) =
        (if h ≤ (g (sepLegY l)).val ∧ (g (sepLegY l)).val < 2 * h + S then (1 : ℤ) else 0) +
        (if h + S ≤ (g (sepLegZ l)).val ∧ (g (sepLegZ l)).val < 2 * h + S then (-1 : ℤ) else 0) := fun g => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hX : ∑ j : Fin l, wt (sharedLeg j) (g (sharedLeg j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by dsimp only [wt]; rw [ite_eq_left (show (sharedLeg j).val < l from j.isLt)]
    have hY : wt (sepLegY l) (g (sepLegY l)) =
        if h ≤ (g (sepLegY l)).val ∧ (g (sepLegY l)).val < 2 * h + S then 1 else 0 := by
      dsimp only [wt]
      rw [ite_eq_right (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l),
        ite_eq_left (show (sepLegY l).val = l from rfl)]
    have hZ : wt (sepLegZ l) (g (sepLegZ l)) =
        if h + S ≤ (g (sepLegZ l)).val ∧ (g (sepLegZ l)).val < 2 * h + S then -1 else 0 := by
      dsimp only [wt]
      rw [ite_eq_right (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val]),
        ite_eq_right (show (sepLegZ l).val ≠ l by simp [sepLegZ_val])]
    change (∑ j : Fin l, wt (sharedLeg j) (g (sharedLeg j))) +
        wt (sepLegY l) (g (sepLegY l)) + wt (sepLegZ l) (g (sepLegZ l)) = _
    rw [hX, zero_add, hY, hZ]
  have hwt_nn : ∀ g, TB.coeff g ≠ 0 → 0 ≤ ∑ i : Fin (l + 2), wt i (g i) := fun g hg => by
    have hsum : (∑ j : Fin l, (g (sharedLeg j)).val) + (g (sepLegY l)).val = (g (sepLegZ l)).val := by
      by_contra hne; apply hg
      show (if (∑ j : Fin (l + 1), (g j.castSucc).val) = (g (Fin.last (l + 1))).val then (1 : K) else 0) = 0
      rw [Fin.sum_univ_castSucc]
      exact ite_eq_right hne
    have hnu_le : ∑ j : Fin l, (g (sharedLeg j)).val ≤ S := Finset.sum_le_sum fun j _ => by
      have hlt : (g (sharedLeg j)).val < a' j :=
        lt_of_lt_of_eq (g (sharedLeg j)).isLt
          ((polyDimAt_castSucc _ j.castSucc).trans (by simp))
      have := ha' j; omega
    rw [hwt_eval g]
    by_cases hz : h + S ≤ (g (sepLegZ l)).val ∧ (g (sepLegZ l)).val < 2 * h + S
    · have hy : h ≤ (g (sepLegY l)).val ∧ (g (sepLegY l)).val < 2 * h + S := by omega
      rw [ite_eq_left hy, ite_eq_left hz]; norm_num
    · rw [ite_eq_right hz]; split_ifs <;> norm_num
  -- Build `MB : MatchedBlocks K l (Fin 3)` with blocks `A_0 ~ C`, `A_1 ~ σ · C`, `A_2 ~ C`:
  let X' : Fin l → Type := fun j => Fin (a' j)
  let MB : MatchedBlocks K l (Fin 3) :=
    { X := X'
      Y := fun r => Fin (match r with | 0 => h | 1 => h + S | 2 => h)
      Z := fun r => Fin (match r with | 0 => h + S | 1 => h | 2 => h + S)
      blockCoeff := fun r x y z =>
        let nu := ∑ j : Fin l, (x j).val
        match r with
        | 0 => if nu + y.val = z.val then 1 else 0
        | 1 => if nu + y.val = S + z.val then 1 else 0
        | 2 => if nu + y.val = z.val then 1 else 0 }
  -- `MB.total ≤ weightZero TB wt` via coordinate embedding into `Fin B` and `Fin (B + S)`:
  have hMB_le : MB.total ≤ weightZero TB wt := by
    let mapIdx : ∀ i : Fin (l + 2), matchedIdx X' (Σ r, MB.Y r) (Σ r, MB.Z r) i →
        Fin (polyDimAt (Fin.snoc a' B) i) := fun i a =>
      if hlt : i.val < l then
        Fin.cast (polyDimAt_snoc_lt a' B hlt).symm (cast (matchedIdx_eq_X hlt) a)
      else if heq : i.val = l then
        have hi : i = sepLegY l := Fin.ext heq
        have hdim : polyDimAt (Fin.snoc a' B) i = B := by
          rw [hi]; exact (polyDimAt_castSucc _ _).trans (by simp)
        let p : Σ r : Fin 3, MB.Y r := cast (matchedIdx_eq_Y hlt heq) a
        Fin.cast hdim.symm
          (match p with
           | ⟨0, y⟩ => ⟨y.val, by have hy : y.val < h := y.isLt; omega⟩
           | ⟨1, y⟩ => ⟨h + y.val, by have hy : y.val < h + S := y.isLt; omega⟩
           | ⟨2, y⟩ => ⟨2 * h + S + y.val, by have hy : y.val < h := y.isLt; omega⟩ : Fin B)
      else
        have hi : i = sepLegZ l := Fin.ext (by have := i.isLt; simp [sepLegZ_val]; omega)
        have hdim : polyDimAt (Fin.snoc a' B) i = B + S := by
          rw [hi]; exact (polyDimAt_last _).trans hD_B
        let p : Σ r : Fin 3, MB.Z r := cast (matchedIdx_eq_Z hlt heq) a
        Fin.cast hdim.symm
          (match p with
           | ⟨0, z⟩ => ⟨z.val, by have hz : z.val < h + S := z.isLt; omega⟩
           | ⟨1, z⟩ => ⟨h + S + z.val, by have hz : z.val < h := z.isLt; omega⟩
           | ⟨2, z⟩ => ⟨2 * h + S + z.val, by have hz : z.val < h + S := z.isLt; omega⟩ : Fin (B + S))
    refine le_of_maps (X := MB.total) (Y := weightZero TB wt) mapIdx (fun g => ?_)
    rw [← matchedMk_get g]
    set x := matchedGetX g
    set y := matchedGetY g
    set z := matchedGetZ g
    set nu := ∑ j : Fin l, (x j).val
    have hnu_le : nu ≤ S := Finset.sum_le_sum fun j _ => by
      have := (x j).isLt; have := ha' j; omega
    rw [MatchedBlocks.total_coeff_mk MB x y.1 z.1 y.2 z.2]
    set f : (i : Fin (l + 2)) → Fin (polyDimAt (Fin.snoc a' B) i) := fun i => mapIdx i (matchedMk x y z i)
    have hfX : ∀ j : Fin l, (f (sharedLeg j)).val = (x j).val := fun j => by
      dsimp only [f, mapIdx, matchedMk]
      rw [dite_eq_left (show (sharedLeg j).val < l from j.isLt),
        dite_eq_left (show (sharedLeg j).val < l from j.isLt), Fin.val_cast, cast_cast_symm]; rfl
    have hfY : (f (sepLegY l)).val = match y with
        | ⟨0, yv⟩ => yv.val
        | ⟨1, yv⟩ => h + yv.val
        | ⟨2, yv⟩ => 2 * h + S + yv.val := by
      dsimp only [f, mapIdx, matchedMk]
      rw [dite_eq_right (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l),
        dite_eq_right (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l),
        dite_eq_left (show (sepLegY l).val = l from rfl),
        dite_eq_left (show (sepLegY l).val = l from rfl), Fin.val_cast, cast_cast_symm]
      rcases y with ⟨r, yv⟩; fin_cases r <;> rfl
    have hfZ : (f (sepLegZ l)).val = match z with
        | ⟨0, zv⟩ => zv.val
        | ⟨1, zv⟩ => h + S + zv.val
        | ⟨2, zv⟩ => 2 * h + S + zv.val := by
      dsimp only [f, mapIdx, matchedMk]
      rw [dite_eq_right (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val]),
        dite_eq_right (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val]),
        dite_eq_right (show (sepLegZ l).val ≠ l by simp [sepLegZ_val]),
        dite_eq_right (show (sepLegZ l).val ≠ l by simp [sepLegZ_val]), Fin.val_cast, cast_cast_symm]
      rcases z with ⟨r, zv⟩; fin_cases r <;> rfl
    show _ = if ∑ i, wt i (f i) = 0 then TB.coeff f else 0
    have hTBf : TB.coeff f = if nu + (f (sepLegY l)).val = (f (sepLegZ l)).val then 1 else 0 := by
      show (if (∑ j : Fin (l + 1), (f j.castSucc).val) = (f (Fin.last (l + 1))).val then (1 : K) else 0) = _
      rw [Fin.sum_univ_castSucc]
      change (if (∑ j : Fin l, (f (sharedLeg j)).val) + (f (sepLegY l)).val = (f (sepLegZ l)).val
          then (1 : K) else 0) = _
      simp_rw [hfX]; rfl
    rw [hwt_eval f, hTBf, hfY, hfZ]
    rcases y with ⟨ry, yv⟩; rcases z with ⟨rz, zv⟩
    fin_cases ry <;> fin_cases rz
    · dsimp only; rw [dite_eq_left rfl]
      have hy : yv.val < h := yv.isLt; have hz : zv.val < h + S := zv.isLt
      have hy0 : ¬ (h ≤ yv.val ∧ yv.val < 2 * h + S) := by omega
      have hz0 : ¬ (h + S ≤ zv.val ∧ zv.val < 2 * h + S) := by omega
      rw [ite_eq_right hy0, ite_eq_right hz0]; simp [MB, nu]
    · change (if h : (0 : Fin 3) = 1 then _ else 0) = _
      rw [dite_eq_right (by decide)]
      have hy : yv.val < h := yv.isLt; have hz : zv.val < h := zv.isLt
      have hy0 : ¬ (h ≤ yv.val ∧ yv.val < 2 * h + S) := by omega
      have hz1 : h + S ≤ h + S + zv.val ∧ h + S + zv.val < 2 * h + S := by omega
      rw [ite_eq_right hy0, ite_eq_left hz1]; norm_num
    · change (if h : (0 : Fin 3) = 2 then _ else 0) = _
      rw [dite_eq_right (by decide)]
      have hy : yv.val < h := yv.isLt
      have hne : nu + yv.val ≠ 2 * h + S + zv.val := by omega
      rw [ite_eq_right hne]; split_ifs <;> rfl
    · change (if h : (1 : Fin 3) = 0 then _ else 0) = _
      rw [dite_eq_right (by decide)]
      have hy : yv.val < h + S := yv.isLt; have hz : zv.val < h + S := zv.isLt
      have hy1 : h ≤ h + yv.val ∧ h + yv.val < 2 * h + S := by omega
      have hz0 : ¬ (h + S ≤ zv.val ∧ zv.val < 2 * h + S) := by omega
      rw [ite_eq_left hy1, ite_eq_right hz0]; norm_num
    · dsimp only; rw [dite_eq_left rfl]
      have hy : yv.val < h + S := yv.isLt; have hz : zv.val < h := zv.isLt
      have hy1 : h ≤ h + yv.val ∧ h + yv.val < 2 * h + S := by omega
      have hz1 : h + S ≤ h + S + zv.val ∧ h + S + zv.val < 2 * h + S := by omega
      rw [ite_eq_left hy1, ite_eq_left hz1, add_neg_cancel, ite_eq_left rfl]
      show (if nu + yv.val = S + zv.val then (1 : K) else 0) =
        if nu + (h + yv.val) = h + S + zv.val then 1 else 0
      congr 1; exact propext (by omega)
    · change (if h : (1 : Fin 3) = 2 then _ else 0) = _
      rw [dite_eq_right (by decide)]
      have hy : yv.val < h + S := yv.isLt
      have hy1 : h ≤ h + yv.val ∧ h + yv.val < 2 * h + S := by omega
      have hz2 : ¬ (h + S ≤ 2 * h + S + zv.val ∧ 2 * h + S + zv.val < 2 * h + S) := by omega
      rw [ite_eq_left hy1, ite_eq_right hz2]; norm_num
    · change (if h : (2 : Fin 3) = 0 then _ else 0) = _
      rw [dite_eq_right (by decide)]
      have hz : zv.val < h + S := zv.isLt
      have hne : nu + (2 * h + S + yv.val) ≠ zv.val := by omega
      rw [ite_eq_right hne]; split_ifs <;> rfl
    · change (if h : (2 : Fin 3) = 1 then _ else 0) = _
      rw [dite_eq_right (by decide)]
      have hz : zv.val < h := zv.isLt
      have hne : nu + (2 * h + S + yv.val) ≠ h + S + zv.val := by omega
      rw [ite_eq_right hne]; split_ifs <;> rfl
    · dsimp only; rw [dite_eq_left rfl]
      have hy2 : ¬ (h ≤ 2 * h + S + yv.val ∧ 2 * h + S + yv.val < 2 * h + S) := by omega
      have hz2 : ¬ (h + S ≤ 2 * h + S + zv.val ∧ 2 * h + S + zv.val < 2 * h + S) := by omega
      rw [ite_eq_right hy2, ite_eq_right hz2, add_zero, ite_eq_left rfl]
      show (if nu + yv.val = zv.val then (1 : K) else 0) =
        if nu + (2 * h + S + yv.val) = 2 * h + S + zv.val then 1 else 0
      congr 1; exact propext (by omega)
  -- Identify `MB.block 0 ~ C`, `MB.block 2 ~ C`, and `MB.block 1 ~ σ · C`!
  let Ch : Tensor K (Fin (l + 2)) := polyMul K (Fin.snoc a' h)
  have hblk0 : RestrEq (MB.block 0) Ch := by
    let eqv : ∀ i : Fin (l + 2), matchedIdx X' (Fin h) (Fin (h + S)) i ≃
        Fin (polyDimAt (Fin.snoc a' h) i) := fun i =>
      if hlt : i.val < l then
        (Equiv.cast (matchedIdx_eq_X hlt)).trans
          (finCongr (by
            exact (polyDimAt_snoc_lt a' h hlt).symm))
      else if heq : i.val = l then
        (Equiv.cast (matchedIdx_eq_Y hlt heq)).trans
          (finCongr (by
            have hi : i = sepLegY l := Fin.ext heq
            have h1 : polyDimAt (Fin.snoc a' h) i = h := by
              rw [hi]; exact (polyDimAt_castSucc _ _).trans (by simp)
            exact h1.symm))
      else
        (Equiv.cast (matchedIdx_eq_Z hlt heq)).trans
          (finCongr (by
            have hi : i = sepLegZ l := Fin.ext (by have := i.isLt; simp [sepLegZ_val]; omega)
            have h1 : polyDimAt (Fin.snoc a' h) i = h + S := by
              rw [hi]; exact (polyDimAt_last _).trans hD_h
            exact h1.symm))
    refine restrEq_of_equivs eqv (fun (g : (i : Fin (l + 2)) → matchedIdx X' (Fin h) (Fin (h + S)) i) => ?_)
    rw [← matchedMk_get g, MatchedBlocks.block_coeff_mk]
    show (if (∑ j : Fin l, (matchedGetX g j).val) + (matchedGetY g).val = (matchedGetZ g).val then (1 : K) else 0) =
      if (∑ j : Fin (l + 1), (eqv j.castSucc _).val) = (eqv (Fin.last (l + 1)) _).val then 1 else 0
    rw [Fin.sum_univ_castSucc]
    have hX : ∀ j : Fin l, (eqv (sharedLeg j) (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) (sharedLeg j))).val =
        (matchedGetX g j).val := fun j => by
      dsimp only [eqv, matchedMk]
      rw [dite_eq_left (show (sharedLeg j).val < l from j.isLt),
        dite_eq_left (show (sharedLeg j).val < l from j.isLt)]
      simp [Equiv.cast_apply]; rfl
    have hY : (eqv (sepLegY l) (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) (sepLegY l))).val =
        (matchedGetY g).val := by
      dsimp only [eqv, matchedMk]
      rw [dite_eq_right (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l),
        dite_eq_right (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l),
        dite_eq_left (show (sepLegY l).val = l from rfl),
        dite_eq_left (show (sepLegY l).val = l from rfl)]
      simp [Equiv.cast_apply]
    have hZ : (eqv (sepLegZ l) (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) (sepLegZ l))).val =
        (matchedGetZ g).val := by
      dsimp only [eqv, matchedMk]
      rw [dite_eq_right (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val]),
        dite_eq_right (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val]),
        dite_eq_right (show (sepLegZ l).val ≠ l by simp [sepLegZ_val]),
        dite_eq_right (show (sepLegZ l).val ≠ l by simp [sepLegZ_val])]
      simp [Equiv.cast_apply]
    have hsumX : ∑ j : Fin l, (eqv (sharedLeg j) (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) (sharedLeg j))).val =
        ∑ j : Fin l, (matchedGetX g j).val := Finset.sum_congr rfl fun j _ => hX j
    change (if (∑ j : Fin l, (matchedGetX g j).val) + (matchedGetY g).val = (matchedGetZ g).val then (1 : K) else 0) =
      if (∑ j : Fin l, (eqv (sharedLeg j) (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) (sharedLeg j))).val) +
        (eqv (sepLegY l) (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) (sepLegY l))).val =
        (eqv (sepLegZ l) (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) (sepLegZ l))).val
      then 1 else 0
    rw [hsumX, hY, hZ]
  have hblk2 : RestrEq (MB.block 2) (MB.block 0) :=
    restrEq_of_equivs (fun _ => Equiv.refl _) (fun g => rfl)
  have hblk1 : RestrEq (MB.block 1) (permTensor σ Ch) := by
    have hσ_shared : ∀ j : Fin l, σ.symm (sharedLeg j) = sharedLeg j := fun j => by
      dsimp only [σ]
      rw [Equiv.symm_swap]
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
        { intro heq; have := congrArg Fin.val heq; simp [sharedLeg_val, sepLegY_val, sepLegZ_val] at this; omega }
    have hσ_Y : σ.symm (sepLegY l) = sepLegZ l := by
      dsimp only [σ]; rw [Equiv.symm_swap, Equiv.swap_apply_left]
    have hσ_Z : σ.symm (sepLegZ l) = sepLegY l := by
      dsimp only [σ]; rw [Equiv.symm_swap, Equiv.swap_apply_right]
    -- Reversal involution on `Fin m`: `Fin.rev`!
    let eqv : ∀ i : Fin (l + 2), matchedIdx X' (Fin (h + S)) (Fin h) i ≃
        Fin (polyDimAt (Fin.snoc a' h) (σ.symm i)) := fun i =>
      if hlt : i.val < l then
        (Equiv.cast (matchedIdx_eq_X hlt)).trans
          (Fin.revPerm.trans (finCongr (by
            have hi : i = sharedLeg ⟨i.val, hlt⟩ := Fin.ext rfl
            have hσi : σ.symm i = i := by rw [hi, hσ_shared]
            rw [hσi]; exact (polyDimAt_snoc_lt a' h hlt).symm)))
      else if heq : i.val = l then
        (Equiv.cast (matchedIdx_eq_Y hlt heq)).trans
          (finCongr (by
            have hi : i = sepLegY l := Fin.ext heq
            have h1 : polyDimAt (Fin.snoc a' h) (σ.symm i) = h + S := by
              rw [hi, hσ_Y]; exact (polyDimAt_last _).trans hD_h
            exact h1.symm))
      else
        (Equiv.cast (matchedIdx_eq_Z hlt heq)).trans
          (finCongr (by
            have hi : i = sepLegZ l := Fin.ext (by have := i.isLt; simp [sepLegZ_val]; omega)
            have h1 : polyDimAt (Fin.snoc a' h) (σ.symm i) = h := by
              rw [hi, hσ_Z]; exact (polyDimAt_castSucc _ _).trans (by simp)
            exact h1.symm))
    refine restrEq_of_equivs eqv (fun g => ?_)
    rw [← matchedMk_get g, MatchedBlocks.block_coeff_mk]
    set x := matchedGetX g
    set y := matchedGetY g
    set z := matchedGetZ g
    let f : (i : Fin (l + 2)) → Fin (polyDimAt (Fin.snoc a' h) i) := fun i =>
      Fin.cast (by rw [Equiv.symm_apply_apply]) (eqv (σ i) (matchedMk x y z (σ i)))
    have hf_eq : (fun j => eqv j (matchedMk x y z j)) = fun j => f (σ.symm j) := by
      funext j; apply Fin.ext
      have hj : σ (σ.symm j) = j := σ.apply_symm_apply j
      dsimp only [f]; rw [Fin.val_cast]
      exact (congrArg (fun k => (eqv k (matchedMk x y z k)).val) hj).symm
    refine Eq.trans ?_ ((permTensor_coeff_pull σ Ch f).symm.trans
      (congrArg (permTensor σ Ch).coeff hf_eq.symm))
    show (if (∑ j : Fin l, (x j).val) + y.val = S + z.val then (1 : K) else 0) =
      if (∑ j : Fin (l + 1), (f j.castSucc).val) = (f (Fin.last (l + 1))).val then 1 else 0
    rw [Fin.sum_univ_castSucc]
    have hfX : ∀ j : Fin l, (f (sharedLeg j)).val = a' j - 1 - (x j).val := fun j => by
      have h1 : σ (sharedLeg j) = sharedLeg j := by
        dsimp only [σ]
        refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
          { intro heq; have := congrArg Fin.val heq; simp [sharedLeg_val, sepLegY_val, sepLegZ_val] at this; omega }
      dsimp only [f]; rw [Fin.val_cast]
      have h2 : (eqv (σ (sharedLeg j)) (matchedMk x y z (σ (sharedLeg j)))).val =
          (eqv (sharedLeg j) (matchedMk x y z (sharedLeg j))).val :=
        congrArg (fun k => (eqv k (matchedMk x y z k)).val) h1
      rw [h2]
      dsimp only [eqv, matchedMk]
      rw [dite_eq_left (show (sharedLeg j).val < l from j.isLt),
        dite_eq_left (show (sharedLeg j).val < l from j.isLt)]
      simp only [Equiv.trans_apply, Equiv.cast_apply, cast_cast_symm, finCongr_apply, Fin.val_cast]
      exact (Fin.val_rev (x j)).trans (by omega)
    have hfY : (f (sepLegY l)).val = z.val := by
      have h1 : σ (sepLegY l) = sepLegZ l := Equiv.swap_apply_left _ _
      dsimp only [f]; rw [Fin.val_cast]
      have h2 : (eqv (σ (sepLegY l)) (matchedMk x y z (σ (sepLegY l)))).val =
          (eqv (sepLegZ l) (matchedMk x y z (sepLegZ l))).val :=
        congrArg (fun k => (eqv k (matchedMk x y z k)).val) h1
      rw [h2]
      dsimp only [eqv, matchedMk]
      rw [dite_eq_right (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val]),
        dite_eq_right (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val]),
        dite_eq_right (show (sepLegZ l).val ≠ l by simp [sepLegZ_val]),
        dite_eq_right (show (sepLegZ l).val ≠ l by simp [sepLegZ_val])]
      simp [Equiv.cast_apply]
    have hfZ : (f (sepLegZ l)).val = y.val := by
      have h1 : σ (sepLegZ l) = sepLegY l := Equiv.swap_apply_right _ _
      dsimp only [f]; rw [Fin.val_cast]
      have h2 : (eqv (σ (sepLegZ l)) (matchedMk x y z (σ (sepLegZ l)))).val =
          (eqv (sepLegY l) (matchedMk x y z (sepLegY l))).val :=
        congrArg (fun k => (eqv k (matchedMk x y z k)).val) h1
      rw [h2]
      dsimp only [eqv, matchedMk]
      rw [dite_eq_right (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l),
        dite_eq_right (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l),
        dite_eq_left (show (sepLegY l).val = l from rfl),
        dite_eq_left (show (sepLegY l).val = l from rfl)]
      simp [Equiv.cast_apply]
    change _ = if (∑ j : Fin l, (f (sharedLeg j)).val) + (f (sepLegY l)).val = (f (sepLegZ l)).val
        then (1 : K) else 0
    simp_rw [hfX, hfY, hfZ]
    have hsum_rev : (∑ j : Fin l, (a' j - 1 - (x j).val)) + (∑ j : Fin l, (x j).val) = S := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlt := (x j).isLt; have := ha' j; omega
    congr 1; exact propext (by omega)
  -- Nonzero blocks:
  have hCh_nz : Ch.Nonzero :=
    polyMul_nonzero K _ (fun j => Fin.lastCases (by simp; omega) (fun r => by simp [ha' r]) j)
  have hnz : ∀ r : Fin 3, (MB.block r).Nonzero := by
    intro r
    have hnot0 : ∀ T : Tensor K (Fin (l + 2)), (1 : ℝ≥0) ≤ F T → T.Nonzero := fun T hF => by
      by_contra h0
      have hle := F.mono' _ _ (le_unit_zero_of_not_nonzero h0)
      rw [sp_map_unit_zero] at hle
      exact absurd (hF.trans hle) (by norm_num)
    fin_cases r
    · change (MB.block 0).Nonzero
      exact hnot0 _ (by rw [sp_eq_of_restrEq F hblk0]; exact sp_one_le_of_nonzero F hCh_nz)
    · change (MB.block 1).Nonzero
      have hσ_nz : (permTensor σ Ch).Nonzero := by
        obtain ⟨g, hg⟩ := hCh_nz
        refine ⟨fun j => g (σ.symm j), ?_⟩
        rwa [permTensor_coeff_pull]
      exact hnot0 _ (by rw [sp_eq_of_restrEq F hblk1]; exact sp_one_le_of_nonzero F hσ_nz)
    · change (MB.block 2).Nonzero
      exact hnot0 _ (by rw [sp_eq_of_restrEq F (hblk2.trans hblk0)]; exact sp_one_le_of_nonzero F hCh_nz)
  -- Apply `shared_leg_entropy` to `MB` with `θ = ![1/3, 1/3, 1/3]`:
  have hent := shared_leg_entropy MB hnz F ![(1 : ℝ) / 3, 1 / 3, 1 / 3]
    (fun i => by fin_cases i <;> norm_num)
    (by rw [Fin.sum_univ_three]; norm_num)
  rw [Fin.prod_univ_three] at hent
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hent
  rw [sp_eq_of_restrEq F hblk0, sp_eq_of_restrEq F hblk1,
    sp_eq_of_restrEq F (hblk2.trans hblk0)] at hent
  -- Simplify `exp(p * H(1/3, 1/3, 1/3)) = 3^p` and `F(C)^{1/3} * F(σ · C)^{1/3} * F(C)^{1/3} = F(C)^{2/3} * F(σ · C)^{1/3}`:
  have hH3 : shannonEntropy ![(1 : ℝ) / 3, 1 / 3, 1 / 3] = Real.log 3 := by
    unfold shannonEntropy
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [one_div, Real.log_inv]
    ring
  have hexp3 : Real.exp (p * shannonEntropy ![(1 : ℝ) / 3, 1 / 3, 1 / 3]) = (3 : ℝ) ^ p := by
    rw [hH3, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
  have hpow23 : (F Ch : ℝ) ^ ((1 : ℝ) / 3) * (F (permTensor σ Ch) : ℝ) ^ ((1 : ℝ) / 3) *
      (F Ch : ℝ) ^ ((1 : ℝ) / 3) =
      (F Ch : ℝ) ^ ((2 : ℝ) / 3) * (F (permTensor σ Ch) : ℝ) ^ ((1 : ℝ) / 3) := by
    have hCh_pos : (0 : ℝ) < (F Ch : ℝ) :=
      lt_of_lt_of_le one_pos (by exact_mod_cast sp_one_le_of_nonzero F hCh_nz)
    calc (F Ch : ℝ) ^ ((1 : ℝ) / 3) * (F (permTensor σ Ch) : ℝ) ^ ((1 : ℝ) / 3) *
          (F Ch : ℝ) ^ ((1 : ℝ) / 3)
        = ((F Ch : ℝ) ^ ((1 : ℝ) / 3) * (F Ch : ℝ) ^ ((1 : ℝ) / 3)) *
          (F (permTensor σ Ch) : ℝ) ^ ((1 : ℝ) / 3) := by ring
      _ = (F Ch : ℝ) ^ ((1 : ℝ) / 3 + (1 : ℝ) / 3) * (F (permTensor σ Ch) : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_add hCh_pos]
      _ = _ := by norm_num
  have hMB_F : (F MB.total : ℝ) ≤ (F TB : ℝ) := by
    have h1 := (F.mono' _ _ hMB_le).trans (sp_weightZero_le F TB wt hwt_nn)
    exact_mod_cast h1
  rw [hexp3, hpow23] at hent
  linarith [hent.trans hMB_F]

/-- **Lemma `lem:H14-tripling`**: shifted tripling `3 * P_F(a', h) ≤ P_F(a', 3h + S)` for the
symmetrized profile. -/
theorem profile_tripling [Infinite K] {l : ℕ} (F : SpectralPoint K (Fin (l + 2)))
    (a' : Fin l → ℕ) (ha' : ∀ j, 1 ≤ a' j) {h : ℕ} (hh : 1 ≤ h) :
    3 * profile F (Fin.snoc a' h) ≤
      profile F (Fin.snoc a' (3 * h + ∑ j : Fin l, (a' j - 1))) := by
  set S := ∑ j : Fin l, (a' j - 1)
  let σ : Equiv.Perm (Fin (l + 2)) := Equiv.swap (sepLegY l) (sepLegZ l)
  have hper : ∀ π : Equiv.Perm (Fin (l + 2)),
      (3 : ℝ) ^ ((comapPerm F π).d (sepLegY l) (sepLegZ l)) *
        (F (permTensor π (polyMul K (Fin.snoc a' h))) : ℝ) ^ ((2 : ℝ) / 3) *
        (F (permTensor (π * σ) (polyMul K (Fin.snoc a' h))) : ℝ) ^ ((1 : ℝ) / 3) ≤
      (F (permTensor π (polyMul K (Fin.snoc a' (3 * h + S)))) : ℝ) := fun π => by
    have h1 := three_sector_entropy_bound a' ha' hh (comapPerm F π)
    have hcomp : F (permTensor π (permTensor σ (polyMul K (Fin.snoc a' h)))) =
        F (permTensor (π * σ) (polyMul K (Fin.snoc a' h))) :=
      sp_eq_of_restrEq F (permTensor_comp π σ _).symm
    change (3 : ℝ) ^ _ * _ * (F (permTensor π (permTensor σ _)) : ℝ) ^ _ ≤ _ at h1
    rwa [hcomp] at h1
  have hprod := real_prod_le_prod (Finset.univ : Finset (Equiv.Perm (Fin (l + 2))))
    (fun π _ => by positivity) (fun π _ => hper π)
  simp_rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 3),
    sum_perm_d_sep F] at hprod
  have hP1 : (∏ π : Equiv.Perm (Fin (l + 2)), (F (permTensor π (polyMul K (Fin.snoc a' h))) : ℝ) ^ ((2 : ℝ) / 3)) =
      (∏ π : Equiv.Perm (Fin (l + 2)), (F (permTensor π (polyMul K (Fin.snoc a' h))) : ℝ)) ^ ((2 : ℝ) / 3) :=
    Real.finsetProd_rpow Finset.univ _ (fun _ _ => NNReal.coe_nonneg _) ((2 : ℝ) / 3)
  have hP2 : (∏ π : Equiv.Perm (Fin (l + 2)), (F (permTensor (π * σ) (polyMul K (Fin.snoc a' h))) : ℝ) ^ ((1 : ℝ) / 3)) =
      (∏ π : Equiv.Perm (Fin (l + 2)), (F (permTensor (π * σ) (polyMul K (Fin.snoc a' h))) : ℝ)) ^ ((1 : ℝ) / 3) :=
    Real.finsetProd_rpow Finset.univ _ (fun _ _ => NNReal.coe_nonneg _) ((1 : ℝ) / 3)
  rw [hP1, hP2] at hprod
  have hperm_eq : ∏ π : Equiv.Perm (Fin (l + 2)),
        (F (permTensor (π * σ) (polyMul K (Fin.snoc a' h))) : ℝ) =
      ∏ π : Equiv.Perm (Fin (l + 2)), (F (permTensor π (polyMul K (Fin.snoc a' h))) : ℝ) :=
    Equiv.prod_comp (Equiv.mulRight σ) (fun τ => (F (permTensor τ (polyMul K (Fin.snoc a' h))) : ℝ))
  rw [hperm_eq] at hprod
  set P := ∏ π : Equiv.Perm (Fin (l + 2)), (F (permTensor π (polyMul K (Fin.snoc a' h))) : ℝ)
  have hP_pos : 0 < P := Finset.prod_pos fun π _ => by
    have hnz : (permTensor π (polyMul K (Fin.snoc a' h))).Nonzero := by
      obtain ⟨g, hg⟩ := polyMul_nonzero K (Fin.snoc a' h)
        (fun j => Fin.lastCases (by simp; omega) (fun r => by simp [ha' r]) j)
      refine ⟨fun j => g (π.symm j), ?_⟩
      rwa [permTensor_coeff_pull]
    exact lt_of_lt_of_le one_pos (by exact_mod_cast sp_one_le_of_nonzero F hnz)
  have hP_combine : P ^ ((2 : ℝ) / 3) * P ^ ((1 : ℝ) / 3) = P := by
    rw [← Real.rpow_add hP_pos]; norm_num
  rw [mul_assoc, hP_combine] at hprod
  set E : ℝ := (((l + 2).factorial : ℕ) : ℝ) * avgEdgeExp F
  have hE_pos : 0 < E := mul_pos (by exact_mod_cast Nat.factorial_pos (l + 2)) (avgEdgeExp_pos F)
  have hrpow := Real.rpow_le_rpow (by positivity) hprod (inv_nonneg.2 hE_pos.le)
  rw [Real.mul_rpow (by positivity) hP_pos.le,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_inv_cancel₀ hE_pos.ne', Real.rpow_one] at hrpow
  exact hrpow

end ThreeSectorTripling

/-! ### Diagonal growth (`lem:H14-growth`) and Theorem `thm:H14-main` -/

section MainTheorem

/-- Elementary quadratic Bernoulli step: for `n ≥ 2` and `a ≥ 1`,
`(1 + 1 / a)² ≤ (1 + 2 / (n a))^n`, hence `((a + 1) / a)^{2(n-1)/n} ≤ (1 + 2 / (n a))^{n - 1}`. -/
theorem bernoulli_growth_step {n a : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a) :
    (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ ((2 * ((n : ℝ) - 1)) / (n : ℝ)) ≤
      (1 + 2 / ((n : ℝ) * (a : ℝ))) ^ (n - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  set x : ℝ := 2 / ((n : ℝ) * (a : ℝ))
  have hx_pos : 0 < x := by positivity
  -- Quadratic lower bound `1 + k x + k (k - 1) / 2 · x² ≤ (1 + x)^k` for all `k : ℕ`:
  have hquad : ∀ k : ℕ, 1 + (k : ℝ) * x + (k : ℝ) * ((k : ℝ) - 1) / 2 * x ^ 2 ≤ (1 + x) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hlin : 1 + (k : ℝ) * x ≤ (1 + x) ^ k := by
        have hsq : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * x ^ 2 := by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp
          · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have : 0 ≤ (k : ℝ) - 1 := by linarith
            positivity
        linarith
      rw [pow_succ (1 + x) k]; push_cast
      have hmul : (1 + (k : ℝ) * x + (k : ℝ) * ((k : ℝ) - 1) / 2 * x ^ 2) * (1 + x) ≤
          (1 + x) ^ k * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith)
      have hcube : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * x ^ 3 := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have : 0 ≤ (k : ℝ) - 1 := by linarith
          positivity
      have hexp : 1 + ((k : ℝ) + 1) * x + ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2 * x ^ 2 +
            (k : ℝ) * ((k : ℝ) - 1) / 2 * x ^ 3 =
          (1 + (k : ℝ) * x + (k : ℝ) * ((k : ℝ) - 1) / 2 * x ^ 2) * (1 + x) := by ring
      linarith
  have hq := hquad n
  have hsq_le : (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ 2 ≤ (1 + x) ^ n := by
    have h1 : (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ 2 = 1 + 2 / (a : ℝ) + 1 / (a : ℝ) ^ 2 := by
      push_cast; field_simp; ring
    have h2 : (n : ℝ) * x = 2 / (a : ℝ) := by dsimp only [x]; field_simp
    have h3 : 1 / (a : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * x ^ 2 := by
      have hval : (n : ℝ) * ((n : ℝ) - 1) / 2 * x ^ 2 = 2 * ((n : ℝ) - 1) / (n : ℝ) * (1 / (a : ℝ) ^ 2) := by
        dsimp only [x]; field_simp
      rw [hval]
      have hge1 : (1 : ℝ) ≤ 2 * ((n : ℝ) - 1) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      nlinarith [show (0 : ℝ) ≤ 1 / (a : ℝ) ^ 2 by positivity]
    linarith
  -- Raise both sides to the positive power `(n - 1) / n`:
  have hexp_nn : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    exact div_nonneg (by linarith) hn_pos.le
  have hrpow := Real.rpow_le_rpow (sq_nonneg _) hsq_le hexp_nn
  rw [← Real.rpow_natCast (((a + 1 : ℕ) : ℝ) / (a : ℝ)) 2,
    ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast (1 + x) n,
    ← Real.rpow_mul (by linarith)] at hrpow
  have hL : (2 : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) = 2 * ((n : ℝ) - 1) / (n : ℝ) := by ring
  have hR : (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) = ((n - 1 : ℕ) : ℝ) := by
    rw [mul_div_cancel₀ _ hn_pos.ne', Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  rw [Nat.cast_ofNat, hL, hR, Real.rpow_natCast] at hrpow
  exact hrpow

/-- **Lemma `lem:H14-growth`** (Zhou's diagonal growth lemma): for `l ≥ 1` (`n = l + 2 ≥ 3`), any
positive function `F : (Fin (l + 1) → ℕ) → ℝ` invariant under permutations with `F(1,…,1) = 1`,
discrete concavity, and shifted tripling satisfies `a^{2(l+1)/(l+2)} ≤ F(a,…,a)` for all `a ≥ 1`. -/
theorem diagonal_growth {l : ℕ} (hl : 1 ≤ l) (F : (Fin (l + 1) → ℕ) → ℝ)
    (hpos : ∀ a : Fin (l + 1) → ℕ, (∀ j, 1 ≤ a j) → 0 < F a)
    (hperm : ∀ (a : Fin (l + 1) → ℕ) (κ : Equiv.Perm (Fin (l + 1))), F (a ∘ κ) = F a)
    (hone : F (fun _ => 1) = 1)
    (hconc : ∀ (c : Fin l → ℕ), (∀ j, 1 ≤ c j) → ∀ b : ℕ, 2 ≤ b →
      F (Fin.snoc c (b + 1)) + F (Fin.snoc c (b - 1)) ≤ 2 * F (Fin.snoc c b))
    (htrip : ∀ (c : Fin l → ℕ), (∀ j, 1 ≤ c j) → ∀ h : ℕ, 1 ≤ h →
      3 * F (Fin.snoc c h) ≤ F (Fin.snoc c (3 * h + ∑ j : Fin l, (c j - 1)))) :
    ∀ a : ℕ, 1 ≤ a →
      ((a : ℝ) ^ ((2 * ((l + 1 : ℕ) : ℝ)) / ((l + 2 : ℕ) : ℝ))) ≤ F (fun _ => a) := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => simp [hone]
  | succ a ha ih =>
    -- Build intermediate tuples `c_j : Fin l → ℕ` with `j` entries `a + 1` and `l - j` entries `a`
    -- for `0 ≤ j ≤ l` (`j = 0` has `0` entries `a + 1`, `j = l` has `l` entries `a + 1`).
    let cj : ℕ → Fin l → ℕ := fun j i => if i.val < j then a + 1 else a
    have hcj_pos : ∀ j (i : Fin l), 1 ≤ cj j i := fun j i => by dsimp only [cj]; split_ifs <;> omega
    have hS_le : ∀ j, j ≤ l → ∑ i : Fin l, (cj j i - 1) ≤ l * a := fun j _ => by
      calc ∑ i : Fin l, (cj j i - 1)
          ≤ ∑ _i : Fin l, a := Finset.sum_le_sum fun i _ => by dsimp only [cj]; split_ifs <;> omega
        _ = l * a := by simp
    -- One-step ratio bound `(1 + 2 / ((l + 2) * a)) * F(cj j, a) ≤ F(cj j, a + 1)` for `j ≤ l`:
    have hstep : ∀ j, j ≤ l →
        (1 + 2 / (((l + 2 : ℕ) : ℝ) * (a : ℝ))) * F (Fin.snoc (cj j) a) ≤
          F (Fin.snoc (cj j) (a + 1)) := by
      intro j hj
      set Sj := ∑ i : Fin l, (cj j i - 1)
      let g : ℕ → ℝ := fun b => F (Fin.snoc (cj j) b)
      let Δ : ℕ → ℝ := fun b => g (b + 1) - g b
      -- Concavity gives `Δ(b + 1) ≤ Δ(b)` for all `b ≥ 1`, hence `Δ(a + k) ≤ Δ(a)` for all `k`.
      have hΔ_mono : ∀ k : ℕ, Δ (a + k) ≤ Δ a := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          have h1 := hconc (cj j) (hcj_pos j) (a + k + 1) (by omega)
          have hsub : a + k + 1 - 1 = a + k := by omega
          rw [hsub] at h1
          have hstep' : Δ (a + (k + 1)) ≤ Δ (a + k) := by
            dsimp only [Δ, g]
            have : a + (k + 1) = a + k + 1 := by omega
            rw [this]
            linarith
          exact hstep'.trans ihk
      -- Telescope `g(3a + Sj) - g(a) = ∑_{k < 2a + Sj} Δ(a + k) ≤ (2a + Sj) * Δ(a)`:
      have htele : ∀ m : ℕ, g (a + m) - g a = ∑ k : Fin m, Δ (a + k.val) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Fin.sum_univ_castSucc]
          change g (a + (m + 1)) - g a = (∑ k : Fin m, Δ (a + k.val)) + Δ (a + m)
          rw [← ihm]
          dsimp only [Δ]
          have : a + (m + 1) = a + m + 1 := by omega
          rw [this]; ring
      have h3a : a + (2 * a + Sj) = 3 * a + Sj := by omega
      have hdiff : 2 * g a ≤ ((2 * a + Sj : ℕ) : ℝ) * Δ a := by
        have htr : 3 * g a ≤ g (3 * a + Sj) := htrip (cj j) (hcj_pos j) a ha
        have htel := htele (2 * a + Sj)
        rw [h3a] at htel
        have hsum_le : ∑ k : Fin (2 * a + Sj), Δ (a + k.val) ≤
            ∑ _k : Fin (2 * a + Sj), Δ a := Finset.sum_le_sum fun k _ => hΔ_mono k.val
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
        linarith
      have hga_pos : 0 < g a := hpos _ (fun i => Fin.lastCases (by simp; omega) (fun r => by simp [hcj_pos j r]) i)
      have hlen_le : ((2 * a + Sj : ℕ) : ℝ) ≤ ((l + 2 : ℕ) : ℝ) * (a : ℝ) := by
        have h1 : 2 * a + Sj ≤ (l + 2) * a := by
          have := hS_le j hj
          have h2 : (l + 2) * a = 2 * a + l * a := by ring
          omega
        exact_mod_cast h1
      have hlen_pos : (0 : ℝ) < ((2 * a + Sj : ℕ) : ℝ) := by positivity
      have hΔ_pos : 0 ≤ Δ a := by
        by_contra hneg; rw [not_le] at hneg
        have : ((2 * a + Sj : ℕ) : ℝ) * Δ a < 0 := mul_neg_of_pos_of_neg hlen_pos hneg
        linarith
      have hmul : 2 * g a ≤ (((l + 2 : ℕ) : ℝ) * (a : ℝ)) * Δ a :=
        hdiff.trans (mul_le_mul_of_nonneg_right hlen_le hΔ_pos)
      have hden_pos : (0 : ℝ) < ((l + 2 : ℕ) : ℝ) * (a : ℝ) := by positivity
      have hdiv : 2 / (((l + 2 : ℕ) : ℝ) * (a : ℝ)) * g a ≤ Δ a := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
        linarith
      dsimp only [Δ, g] at hdiv
      linarith
    -- Permutation bridge `F(cj j, a + 1) = F(cj (j + 1), a)` for `j < l` (swap position `j` and `Fin.last l`!):
    have hbridge : ∀ j, j < l → F (Fin.snoc (cj j) (a + 1)) = F (Fin.snoc (cj (j + 1)) a) := by
      intro j hj
      let κ : Equiv.Perm (Fin (l + 1)) := Equiv.swap (⟨j, hj⟩ : Fin l).castSucc (Fin.last l)
      have hcomp : Fin.snoc (cj (j + 1)) a ∘ κ = Fin.snoc (cj j) (a + 1) := by
        funext i
        refine Fin.lastCases ?_ (fun r => ?_) i
        · simp only [Function.comp_apply, κ, Equiv.swap_apply_right, Fin.snoc_castSucc, Fin.snoc_last, cj]
          simp
        · simp only [Function.comp_apply, Fin.snoc_castSucc]
          by_cases hrj : r.val = j
          · have hr : r = ⟨j, hj⟩ := Fin.ext hrj
            rw [hr]; simp only [κ, Equiv.swap_apply_left, Fin.snoc_last, cj]; simp
          · have hne1 : r.castSucc ≠ (⟨j, hj⟩ : Fin l).castSucc := fun h => hrj (congrArg Fin.val h)
            have hne2 : r.castSucc ≠ Fin.last l := Fin.castSucc_ne_last r
            simp only [κ, Equiv.swap_apply_of_ne_of_ne hne1 hne2, Fin.snoc_castSucc, cj]
            have hiff : (r.val < j + 1) ↔ (r.val < j) := by omega
            simp [hiff]
      rw [← hcomp, hperm]
    -- Chain `j = 0, …, l`:
    have hchain : ∀ m, m ≤ l + 1 →
        (1 + 2 / (((l + 2 : ℕ) : ℝ) * (a : ℝ))) ^ m * F (fun _ => a) ≤
          if hm : m ≤ l then F (Fin.snoc (cj m) a) else F (fun _ => a + 1) := by
      intro m hm
      induction m with
      | zero =>
        rw [pow_zero, one_mul, dite_eq_left (Nat.zero_le l)]
        have heq : Fin.snoc (cj 0) a = fun _ => a := by
          funext i; refine Fin.lastCases (by simp) (fun r => by simp [cj]) i
        rw [heq]
      | succ m ihm =>
        have hm_le : m ≤ l := by omega
        have hprev := ihm (by omega)
        rw [dite_eq_left hm_le] at hprev
        have hst := hstep m hm_le
        have hmul := mul_le_mul_of_nonneg_left hprev (by positivity : (0 : ℝ) ≤ 1 + 2 / (((l + 2 : ℕ) : ℝ) * (a : ℝ)))
        have hcomb : (1 + 2 / (((l + 2 : ℕ) : ℝ) * (a : ℝ))) ^ (m + 1) * F (fun _ => a) ≤
            F (Fin.snoc (cj m) (a + 1)) := by
          rw [pow_succ', mul_assoc]
          calc (1 + 2 / (((l + 2 : ℕ) : ℝ) * (a : ℝ))) *
                ((1 + 2 / (((l + 2 : ℕ) : ℝ) * (a : ℝ))) ^ m * F (fun _ => a))
              ≤ (1 + 2 / (((l + 2 : ℕ) : ℝ) * (a : ℝ))) * F (Fin.snoc (cj m) a) := hmul
            _ ≤ F (Fin.snoc (cj m) (a + 1)) := hst
        by_cases hml : m + 1 ≤ l
        · rw [dite_eq_left hml, ← hbridge m (by omega)]
          exact hcomb
        · rw [dite_eq_right hml]
          have hm_eq : m = l := by omega
          have heq : Fin.snoc (cj m) (a + 1) = fun _ => a + 1 := by
            rw [hm_eq]; funext i; refine Fin.lastCases (by simp) (fun r => by simp [cj]) i
          rwa [heq] at hcomb
    have hfull := hchain (l + 1) le_rfl
    rw [dite_eq_right (by omega : ¬ l + 1 ≤ l)] at hfull
    -- Combine with `bernoulli_growth_step` (`n = l + 2`) and IH!
    have hbern := bernoulli_growth_step (n := l + 2) (a := a) (by omega) ha
    have hsub : l + 2 - 1 = l + 1 := by omega
    rw [hsub] at hbern
    have hexp_eq : (2 * (((l + 2 : ℕ) : ℝ) - 1)) / ((l + 2 : ℕ) : ℝ) =
        (2 * ((l + 1 : ℕ) : ℝ)) / ((l + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp_eq] at hbern
    have hha_pos : (0 : ℝ) < (a : ℝ) := by positivity
    calc (((a + 1 : ℕ) : ℝ)) ^ ((2 * ((l + 1 : ℕ) : ℝ)) / ((l + 2 : ℕ) : ℝ))
        = ((((a + 1 : ℕ) : ℝ) / (a : ℝ)) * (a : ℝ)) ^
            ((2 * ((l + 1 : ℕ) : ℝ)) / ((l + 2 : ℕ) : ℝ)) := by
          congr 1; field_simp [hha_pos.ne']
      _ = (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ ((2 * ((l + 1 : ℕ) : ℝ)) / ((l + 2 : ℕ) : ℝ)) *
            (a : ℝ) ^ ((2 * ((l + 1 : ℕ) : ℝ)) / ((l + 2 : ℕ) : ℝ)) :=
          Real.mul_rpow (by positivity) hha_pos.le
      _ ≤ (1 + 2 / (((l + 2 : ℕ) : ℝ) * (a : ℝ))) ^ (l + 1) * F (fun _ => a) :=
          mul_le_mul hbern ih (by positivity) (by positivity)
      _ ≤ F (fun _ => a + 1) := hfull

/-- **Theorem `thm:H14-main`** (over every infinite field `K`): for every `n ≥ 2` and every spectral
point `F` on `Fin n`, `∑_{i, j} d_F(i, j) ≤ n² / 2` (equivalently `∑_{i < j} d_F(i, j) ≤ n² / 4`). -/
theorem thm_H14_main_infinite {K : Type u} [Field K] [Infinite K]
    {n : ℕ} (hn : 2 ≤ n) (F : SpectralPoint K (Fin n)) :
    ∑ i : Fin n, ∑ j : Fin n, F.d i j ≤ (n : ℝ) ^ 2 / 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · -- `n = 2`: `d(0,0) + d(0,1) + d(1,0) + d(1,1) = 2 d(0,1) ≤ 2 = 2² / 2`.
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      sp_d_self F 0, sp_d_self F 1, sp_d_comm F 1 0]
    have hle := sp_d_le_one F 0 1
    norm_num; linarith
  · -- `n ≥ 3`: write `n = l + 2` with `l ≥ 1`.
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = l + 2 := ⟨n - 2, by omega⟩
    have hl : 1 ≤ l := by omega
    have hdiag := diagonal_growth hl (profile F)
      (fun a ha => lt_of_lt_of_le one_pos (profile_ge_one F a ha))
      (fun a κ => profile_comp_perm F a κ)
      (by
        have h1 : (fun _ : Fin (l + 1) => 1) = Fin.snoc (fun _ : Fin l => 1) 1 := by
          funext i; refine Fin.lastCases (by simp) (fun r => by simp) i
        rw [h1, profile_single F le_rfl]; norm_num)
      (fun c hc b hb => profile_concave F c hc hb)
      (fun c hc h hh => profile_tripling F c hc hh)
    set t := avgEdgeExp F
    have ht_pos : 0 < t := avgEdgeExp_pos F
    -- For every `a ≥ 2`: `2(l+1)/(l+2) ≤ t⁻¹ * (1 + ln(l+1) / ln a)`.
    have hbound : ∀ a : ℕ, 2 ≤ a →
        (2 * ((l + 1 : ℕ) : ℝ)) / ((l + 2 : ℕ) : ℝ) ≤
          t⁻¹ * (1 + Real.log ((l + 1 : ℕ) : ℝ) / Real.log (a : ℝ)) := by
      intro a ha
      have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
      have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
      have h1 := hdiag a (by omega)
      have h2 := profile_le_polyDim F (fun _ => a) (fun _ => by omega)
      have hD_le : (polyDim (fun _ : Fin (l + 1) => a) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) * (a : ℝ) := by
        have hD : polyDim (fun _ : Fin (l + 1) => a) = 1 + (l + 1) * (a - 1) := by
          simp [polyDim]
        have hnat : 1 + (l + 1) * (a - 1) ≤ (l + 1) * a := by
          have : (l + 1) * a = (l + 1) * (a - 1) + (l + 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ a by omega)]
            ring
          omega
        rw [hD]; exact_mod_cast hnat
      have h3 : (a : ℝ) ^ ((2 * ((l + 1 : ℕ) : ℝ)) / ((l + 2 : ℕ) : ℝ)) ≤
          (((l + 1 : ℕ) : ℝ) * (a : ℝ)) ^ t⁻¹ :=
        (h1.trans h2).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hD_le (inv_nonneg.2 ht_pos.le))
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos ha_pos _) h3
      rw [Real.log_rpow ha_pos, Real.log_rpow (by positivity),
        Real.log_mul (by positivity) ha_pos.ne'] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hloga_pos.le
      have hL : (2 * ((l + 1 : ℕ) : ℝ)) / ((l + 2 : ℕ) : ℝ) * Real.log (a : ℝ) / Real.log (a : ℝ) =
          (2 * ((l + 1 : ℕ) : ℝ)) / ((l + 2 : ℕ) : ℝ) := mul_div_cancel_right₀ _ hloga_pos.ne'
      have hR : t⁻¹ * (Real.log ((l + 1 : ℕ) : ℝ) + Real.log (a : ℝ)) / Real.log (a : ℝ) =
          t⁻¹ * (1 + Real.log ((l + 1 : ℕ) : ℝ) / Real.log (a : ℝ)) := by
        field_simp [hloga_pos.ne']; ring
      linarith
    -- Deduce `2(l+1)/(l+2) ≤ t⁻¹`:
    have ht_inv : (2 * ((l + 1 : ℕ) : ℝ)) / ((l + 2 : ℕ) : ℝ) ≤ t⁻¹ := by
      by_contra hlt
      rw [not_le] at hlt
      set ε := (2 * ((l + 1 : ℕ) : ℝ)) / ((l + 2 : ℕ) : ℝ) - t⁻¹
      have hε : 0 < ε := by linarith
      obtain ⟨a, ha⟩ := exists_nat_gt (max 2 (Real.exp (t⁻¹ * Real.log ((l + 1 : ℕ) : ℝ) / ε)))
      have ha2 : 2 ≤ a := by
        have : (2 : ℝ) < (a : ℝ) := lt_of_le_of_lt (le_max_left _ _) ha
        exact_mod_cast this.le
      have hlog_gt : t⁻¹ * Real.log ((l + 1 : ℕ) : ℝ) / ε < Real.log (a : ℝ) := by
        have hexp_lt : Real.exp (t⁻¹ * Real.log ((l + 1 : ℕ) : ℝ) / ε) < (a : ℝ) :=
          lt_of_le_of_lt (le_max_right _ _) ha
        have := Real.log_lt_log (Real.exp_pos _) hexp_lt
        rwa [Real.log_exp] at this
      have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
      have hsmall : t⁻¹ * (Real.log ((l + 1 : ℕ) : ℝ) / Real.log (a : ℝ)) < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ hloga_pos]
        have := (div_lt_iff₀ hε).1 hlog_gt
        linarith
      have hbd := hbound a ha2
      rw [mul_add, mul_one] at hbd
      linarith
    -- Unfold `t = (∑ i, ∑ j, F.d i j) / ((l + 2) * (l + 1))`:
    have ht_le : t ≤ ((l + 2 : ℕ) : ℝ) / (2 * ((l + 1 : ℕ) : ℝ)) := by
      have h1 : t * ((2 * ((l + 1 : ℕ) : ℝ)) / ((l + 2 : ℕ) : ℝ)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left ht_inv ht_pos.le
        rwa [mul_inv_cancel₀ ht_pos.ne'] at this
      rw [le_div_iff₀ (by positivity)]
      have hpos1 : (0 : ℝ) < ((l + 2 : ℕ) : ℝ) := by positivity
      have h2 : t * (2 * ((l + 1 : ℕ) : ℝ)) / ((l + 2 : ℕ) : ℝ) ≤ 1 := by rwa [← mul_div_assoc] at h1
      have h3 := (div_le_iff₀ hpos1).1 h2
      linarith
    have hsum_eq : ∑ i : Fin (l + 2), ∑ j : Fin (l + 2), F.d i j =
        t * (((l + 2 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ)) := by
      dsimp only [t, avgEdgeExp]
      rw [div_mul_cancel₀ _ (by positivity)]
    rw [hsum_eq]
    calc t * (((l + 2 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ))
        ≤ (((l + 2 : ℕ) : ℝ) / (2 * ((l + 1 : ℕ) : ℝ))) *
            (((l + 2 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right ht_le (by positivity)
      _ = ((l + 2 : ℕ) : ℝ) ^ 2 / 2 := by
          field_simp

end MainTheorem

end CapsetPaper.PartII.Zhou

end
