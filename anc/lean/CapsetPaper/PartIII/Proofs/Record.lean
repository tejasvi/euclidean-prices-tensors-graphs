module

public import CapsetPaper.PartIII.Proofs.Basic

/-!
# Part III proofs: the record for `C̄₇` (Theorem 9.1, Main Theorem D, Remark 9.8)

The 35-point set `P = R + C ⊆ Z_7^5` is independent in `C̄₇^{⊠5}`: the paper's finite check of the
differences `(r - r') + k g` (`5 · 5 · 7` vectors) is done by `decide`.
-/

@[expose] public section

namespace CapsetPaper.Shannon

open SimpleGraph Finset

/-- The five coset representatives as a function `Fin 5 → Z_7^5`. -/
def rVec : Fin 5 → Fin 5 → ZMod 7 :=
  ![![0, 0, 0, 0, 0], ![0, 0, 1, 0, 3], ![0, 0, 3, 1, 0], ![0, 3, 0, 0, 1], ![0, 3, 2, 1, 5]]

lemma RRec_eq : RRec = univ.image rVec := by decide

/-- The paper's finite check: for `(a, k) ≠ (b, k')`, the difference `(r_a - r_b) + (k - k') g` has
an entry `±3`.  Here `m = k - k'`. -/
lemma record_check : ∀ a b : Fin 5, ∀ m : ZMod 7, (a ≠ b ∨ m ≠ 0) →
    ∃ i : Fin 5, SepR (rVec a i - rVec b i + m * gRec i) 0 := by
  unfold SepR half
  decide

/-- The 35 points `r_a + k g`. -/
def pRecF : Finset (Fin 5 → ZMod 7) :=
  (univ : Finset (Fin 5 × ZMod 7)).image fun p => rVec p.1 + p.2 • gRec

lemma sep_of_ne {a b : Fin 5} {k k' : ZMod 7} (h : (a, k) ≠ (b, k')) :
    ∃ i, Separates i (rVec a + k • gRec) (rVec b + k' • gRec) := by
  have hab : a ≠ b ∨ k - k' ≠ 0 := by
    by_cases hab : a = b
    · right; intro hk; apply h; rw [hab, sub_eq_zero.1 hk]
    · left; exact hab
  obtain ⟨i, hi⟩ := record_check a b (k - k') hab
  refine ⟨i, ?_⟩
  rw [separates_iff_sepR]
  unfold SepR at hi ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_zero] at hi ⊢
  have e : rVec a i + k * gRec i - (rVec b i + k' * gRec i) =
      rVec a i - rVec b i + (k - k') * gRec i := by ring
  rwa [e]

lemma pRecF_map_injective : Function.Injective fun p : Fin 5 × ZMod 7 => rVec p.1 + p.2 • gRec := by
  rintro ⟨a, k⟩ ⟨b, k'⟩ h
  by_contra hne
  obtain ⟨i, hi⟩ := sep_of_ne hne
  have h' : rVec a + k • gRec = rVec b + k' • gRec := h
  rw [h'] at hi
  exact ne_of_sepR (by decide) hi rfl

lemma pRecF_card : pRecF.card = 35 := by
  unfold pRecF
  rw [card_image_of_injective _ pRecF_map_injective]
  rfl

lemma pRecF_indep : (strongPow (Cbar 7) 5).IsIndepSet (pRecF : Set (Fin 5 → ZMod 7)) := by
  rw [isIndepSet_strongPow_Cbar_iff (by decide)]
  intro x hx y hy hxy
  simp only [pRecF, coe_image, coe_univ, Set.image_univ, Set.mem_range] at hx hy
  obtain ⟨⟨a, k⟩, rfl⟩ := hx
  obtain ⟨⟨b, k'⟩, rfl⟩ := hy
  exact sep_of_ne fun h => hxy (by rw [h])

lemma le_indepNum_C7_pow5 : 35 ≤ (strongPow (Cbar 7) 5).indepNum := by
  have := pRecF_indep.card_le_indepNum
  rwa [pRecF_card] at this

lemma mem_CRec_iff {c : Fin 5 → ZMod 7} : c ∈ CRec ↔ ∃ k : ZMod 7, c = k • gRec := by
  unfold CRec
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨(z : ZMod 7), ?_⟩
    funext i
    simp [zsmul_eq_mul]
  · rintro ⟨k, rfl⟩
    refine ⟨(k.val : ℤ), ?_⟩
    funext i
    simp [zsmul_eq_mul]

lemma PRec_eq : PRec = (pRecF : Set (Fin 5 → ZMod 7)) := by
  ext x
  simp only [PRec, Set.mem_add, mem_coe, RRec_eq, mem_image, mem_univ, true_and, pRecF,
    Prod.exists]
  constructor
  · rintro ⟨r, ⟨a, rfl⟩, c, hc, rfl⟩
    obtain ⟨k, rfl⟩ := mem_CRec_iff.1 hc
    exact ⟨a, k, rfl⟩
  · rintro ⟨a, k, rfl⟩
    exact ⟨rVec a, ⟨a, rfl⟩, k • gRec, mem_CRec_iff.2 ⟨k, rfl⟩, rfl⟩

theorem fact_PRec : Fact_PRec := by
  refine ⟨?_, ?_⟩
  · rw [PRec_eq, Set.ncard_coe_finset, pRecF_card]
  · rw [PRec_eq]; exact pRecF_indep

/-! ## The decimal expansions -/

lemma rpow_fifth_bounds :
    (2.03616 : ℝ) ≤ (35 : ℝ) ^ ((1 : ℝ) / 5) ∧ (35 : ℝ) ^ ((1 : ℝ) / 5) < 2.03617 := by
  rw [one_div]
  constructor
  · rw [Real.le_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num),
      show ((5 : ℝ)) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  · rw [Real.rpow_inv_lt_iff_of_pos (by norm_num) (by norm_num) (by norm_num),
      show ((5 : ℝ)) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num

lemma rpow_fifth_bounds' :
    (2.0361 : ℝ) ≤ (35 : ℝ) ^ ((1 : ℝ) / 5) ∧ (35 : ℝ) ^ ((1 : ℝ) / 5) < 2.0362 := by
  obtain ⟨h1, h2⟩ := rpow_fifth_bounds
  constructor <;> linarith

lemma rpow_fourth_bounds :
    (2.03054 : ℝ) ≤ (17 : ℝ) ^ ((1 : ℝ) / 4) ∧ (17 : ℝ) ^ ((1 : ℝ) / 4) < 2.03055 := by
  rw [one_div]
  constructor
  · rw [Real.le_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num),
      show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  · rw [Real.rpow_inv_lt_iff_of_pos (by norm_num) (by norm_num) (by norm_num),
      show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num

/-! ## Theorem 9.1 and Main Theorem D -/

theorem thm_9_1 : Thm_9_1 := by
  have hα := le_indepNum_C7_pow5
  have hΘ : (35 : ℝ) ^ ((1 : ℝ) / 5) ≤ shannonCapacity (Cbar 7) := by
    have := le_shannonCapacity_of_le_indepNum (Cbar 7) (d := 5) (by norm_num) hα
    simpa using this
  obtain ⟨h1, h2⟩ := rpow_fifth_bounds
  obtain ⟨h3, h4⟩ := rpow_fourth_bounds
  exact ⟨hα, hΘ, ⟨h1, h2⟩, ⟨h3, h4⟩, by linarith⟩

/-- An isomorphism of graphs induces one of their complements. -/
def isoCompl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    change Hᶜ.Adj (e a) (e b) ↔ Gᶜ.Adj a b
    rw [compl_adj, compl_adj, e.map_adj_iff, Ne, Ne, e.injective.eq_iff]

/-- The standard `C̄₇` is isomorphic to `Cbar 7` (paper's labeling). -/
lemma cycleGraph7_compl_iso : Nonempty ((cycleGraph 7)ᶜ ≃g Cbar 7) := by
  obtain ⟨e⟩ := fact_Cq_labeling 3 (by norm_num)
  exact ⟨isoCompl e⟩

theorem mainThm_D : MainThm_D := by
  obtain ⟨e⟩ := cycleGraph7_compl_iso
  obtain ⟨hα, hΘ, -, -, -⟩ := thm_9_1
  refine ⟨?_, ?_, rpow_fifth_bounds'⟩
  · rw [indepNum_eq_of_iso (strongPowIso e 5)]; exact hα
  · rw [shannonCapacity_eq_of_iso e]; exact hΘ

/-! ## Remark 9.8 -/

lemma CRec_separating : ∀ c ∈ CRec, c ≠ 0 → ∃ i, c i = 3 ∨ c i = -3 := by
  intro c hc hc0
  obtain ⟨k, rfl⟩ := mem_CRec_iff.1 hc
  have hk : k ≠ 0 := by rintro rfl; exact hc0 (zero_smul _ _)
  have key : ∀ k : ZMod 7, k ≠ 0 → ∃ i : Fin 5, k * gRec i = 3 ∨ k * gRec i = -3 := by decide
  obtain ⟨i, hi⟩ := key k hk
  exact ⟨i, by simpa [Pi.smul_apply, smul_eq_mul] using hi⟩

lemma separating_iff_three_classes (C' : AddSubgroup (Fin 5 → ZMod 7)) :
    (∀ c ∈ C', c ≠ 0 → ∃ i, c i = 3 ∨ c i = -3) ↔
      (∀ c ∈ C', c ≠ 0 →
        (∃ i, c i = 1 ∨ c i = -1) ∧ (∃ i, c i = 2 ∨ c i = -2) ∧ (∃ i, c i = 3 ∨ c i = -3)) := by
  constructor
  · intro h c hc hc0
    have h2 : (2 : ℕ) • c ∈ C' := C'.nsmul_mem hc 2
    have h4 : (4 : ℕ) • c ∈ C' := C'.nsmul_mem hc 4
    have inv2 : ∀ x : ZMod 7, (4 : ZMod 7) * (2 * x) = x := by decide
    have h20 : (2 : ℕ) • c ≠ 0 := by
      intro h0; apply hc0; funext i
      have := congrFun h0 i
      simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Pi.zero_apply] at this
      rw [← inv2 (c i), this, mul_zero]; rfl
    have h40 : (4 : ℕ) • c ≠ 0 := by
      intro h0; apply hc0; funext i
      have := congrFun h0 i
      simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Pi.zero_apply] at this
      have e : ∀ x : ZMod 7, x = 2 * (4 * x) := by decide
      rw [e (c i), this, mul_zero]; rfl
    obtain ⟨i2, hi2⟩ := h _ h2 h20
    obtain ⟨i4, hi4⟩ := h _ h4 h40
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at hi2 hi4
    have k2 : ∀ x : ZMod 7, (2 * x = 3 ∨ 2 * x = -3) → (x = 2 ∨ x = -2) := by decide
    have k4 : ∀ x : ZMod 7, (4 * x = 3 ∨ 4 * x = -3) → (x = 1 ∨ x = -1) := by decide
    exact ⟨⟨i4, k4 _ hi4⟩, ⟨i2, k2 _ hi2⟩, h c hc hc0⟩
  · intro h c hc hc0
    exact (h c hc hc0).2.2

theorem remark_9_8 : Remark_9_8 := by
  refine ⟨?_, CRec_separating, separating_iff_three_classes, by decide⟩
  intro v
  rw [isIndepSet_strongPow_Cbar_iff (by decide)]
  rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ hne
  have hcc : c - c' ≠ 0 := fun h => hne (by rw [sub_eq_zero.1 h])
  obtain ⟨i, hi⟩ := CRec_separating (c - c') (CRec.sub_mem hc hc') hcc
  refine ⟨i, ?_⟩
  rw [separates_iff_sepR]
  unfold SepR
  simp only [Pi.sub_apply] at hi
  have e : (v + c) i - (v + c') i = c i - c' i := by simp only [Pi.add_apply]; ring
  have h3 : ((half 7 : ℕ) : ZMod 7) = 3 := by decide
  rw [e, h3]
  exact hi

end CapsetPaper.Shannon
