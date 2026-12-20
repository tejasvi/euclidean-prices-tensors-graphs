module

public import CapsetPaper.PartIII.Stars.Lemma

/-!
# Small cases for Corollary 9.18: `C̄_3`, `C̄_5` (Lovász) and `C̄_7`

* `theta_cbar3`: `Θ(C̄_3) = 3` (`C̄_3` has no edges, so `α(C̄_3^{⊠d}) = 3^d`).
* `theta_cbar5`: `Θ(C̄_5) = √5`. The lower bound comes from `{(t, 2t) : t ∈ Z_5}` in `C̄_5^{⊠2}`.
  The upper bound (`alphaPow 5 d ≤ (√5)^d`) is Lovász's umbrella bound, written in `ℚ(√5)` without
  trigonometry: a positive-weight Gram identity on `Option (ZMod 5)` gives `⟨v_a, v_a⟩_w = 1` and
  `⟨v_a, v_b⟩_w = 0` for non-adjacent `a, b`, and its `d`-th tensor power yields
  `(√5 / 5)^d |S|^2 ≤ |S|` for every independent set `S` of `C̄_5^{⊠d}`.
* `theta_cbar7_ge`: `35^{1/5} ≤ Θ(C̄_7)`, from the 35-word set `RRec + CRec` of `Defs.lean`.
-/

@[expose] public section

namespace CapsetPaper.Shannon

open SimpleGraph Finset

/-! ## `n = 1`: `Θ(C̄_3) = 3` -/

theorem sepL_three : ∀ a b : ZMod 3, a ≠ b → SepL a b := by
  unfold SepL
  decide

theorem alphaPow_three (d : ℕ) : alphaPow 3 d = 3 ^ d := by
  refine le_antisymm (alphaPow_le_card 3 d) ?_
  have hind : (strongPow (Cbar 3) d).IsIndepSet
      ((Finset.univ : Finset (Fin d → ZMod 3)) : Set (Fin d → ZMod 3)) := by
    rw [strongPow_eq_spow, spow_indep_iff (n := 1) (le_refl 1)]
    intro u _ v _ huv
    have hex : ∃ i, u i ≠ v i := by
      by_contra h
      push Not at h
      exact huv (funext h)
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, sepL_three _ _ hi⟩
  have h := hind.card_le_indepNum
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  exact h

/-- `Θ(C̄_3) = 3`. -/
theorem theta_cbar3 : shannonCapacity (Cbar 3) = 3 := by
  unfold shannonCapacity
  have hval : ∀ d : ℕ+,
      ((strongPow (Cbar 3) (d : ℕ)).indepNum : ℝ) ^ ((1 : ℝ) / ((d : ℕ) : ℝ)) = 3 := by
    intro d
    change (alphaPow 3 (d : ℕ) : ℝ) ^ ((1 : ℝ) / ((d : ℕ) : ℝ)) = 3
    rw [alphaPow_three, Nat.cast_pow, Nat.cast_ofNat, one_div]
    exact Real.pow_rpow_inv_natCast (by norm_num) d.ne_zero
  simp_rw [hval]
  exact ciSup_const

/-! ## `n = 2`: `Θ(C̄_5) = √5` (Lovász's umbrella in `ℚ(√5)`) -/

/-- The positive weights on `Option (ZMod 5)`: `√5 / 5` on `none`, `(5 + √5) / 200` on `some r`. -/
noncomputable def lovW : Option (ZMod 5) → ℝ
  | none => Real.sqrt 5 / 5
  | some _ => (5 + Real.sqrt 5) / 200

/-- The circulant entries for the orthogonal complement of `1` in Lovász's Gram matrix for `C̄_5`. -/
noncomputable def lovK (d : ZMod 5) : ℝ :=
  if d = 0 then 2 * Real.sqrt 5 - 2
  else if d = 1 ∨ d = -1 then 3 - Real.sqrt 5
  else -2

/-- The vector `v_a` on `Option (ZMod 5)`. -/
noncomputable def lovV (a : ZMod 5) : Option (ZMod 5) → ℝ
  | none => 1
  | some r => lovK (a - r)

theorem lovW_nonneg (k : Option (ZMod 5)) : 0 ≤ lovW k := by
  cases k with
  | none =>
    unfold lovW
    have := Real.sqrt_nonneg 5
    linarith
  | some _ =>
    unfold lovW
    have := Real.sqrt_nonneg 5
    linarith

theorem lovK_val :
    lovK 0 = 2 * Real.sqrt 5 - 2 ∧ lovK 1 = 3 - Real.sqrt 5 ∧ lovK 2 = -2 ∧
      lovK 3 = -2 ∧ lovK 4 = 3 - Real.sqrt 5 := by
  unfold lovK
  have h10 : (1 : ZMod 5) ≠ 0 := by decide
  have h20 : (2 : ZMod 5) ≠ 0 := by decide
  have h21 : ¬ ((2 : ZMod 5) = 1 ∨ (2 : ZMod 5) = -1) := by decide
  have h30 : (3 : ZMod 5) ≠ 0 := by decide
  have h31 : ¬ ((3 : ZMod 5) = 1 ∨ (3 : ZMod 5) = -1) := by decide
  have h40 : (4 : ZMod 5) ≠ 0 := by decide
  have h41 : (4 : ZMod 5) = 1 ∨ (4 : ZMod 5) = -1 := by decide
  refine ⟨ite_eq_left rfl, ?_, ?_, ?_, ?_⟩
  · rw [ite_eq_right h10, ite_eq_left (Or.inl rfl)]
  · rw [ite_eq_right h20, ite_eq_right h21]
  · rw [ite_eq_right h30, ite_eq_right h31]
  · rw [ite_eq_right h40, ite_eq_left h41]

theorem sum_zmod5 (f : ZMod 5 → ℝ) :
    ∑ d : ZMod 5, f d = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have hu : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [hu]
  simp only [Finset.sum_insert (by decide : (0 : ZMod 5) ∉ ({1, 2, 3, 4} : Finset (ZMod 5))),
    Finset.sum_insert (by decide : (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5))),
    Finset.sum_insert (by decide : (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5))),
    Finset.sum_insert (by decide : (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5))),
    Finset.sum_singleton]
  ring

theorem lov_sum_shift (a b : ZMod 5) :
    ∑ r : ZMod 5, lovK (a - r) * lovK (b - r) = ∑ d : ZMod 5, lovK d * lovK (d + (b - a)) := by
  refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun r => ?_
  simp only [Equiv.subLeft_apply]
  congr 2
  ring

theorem lov_gram_diag (a : ZMod 5) :
    ∑ k : Option (ZMod 5), lovW k * lovV a k * lovV a k = 1 := by
  rw [Fintype.sum_option]
  simp only [lovW, lovV, mul_one, mul_assoc, ← Finset.mul_sum]
  rw [lov_sum_shift, sub_self, sum_zmod5]
  simp only [add_zero]
  obtain ⟨h0, h1, h2, h3, h4⟩ := lovK_val
  rw [h0, h1, h2, h3, h4]
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hs]
  ring_nf
  rw [hs, hs3]
  ring

theorem lov_gram_sep {a b : ZMod 5} (h : SepL a b) :
    ∑ k : Option (ZMod 5), lovW k * lovV a k * lovV b k = 0 := by
  rw [Fintype.sum_option]
  simp only [lovW, lovV, mul_one, mul_assoc, ← Finset.mul_sum]
  rw [lov_sum_shift, sum_zmod5]
  have hba : b - a = 2 ∨ b - a = 3 := by
    have h1 : a - b = 2 ∨ a - b = 3 := by
      rcases h with h | h
      · left
        rw [h]
        decide
      · right
        rw [h]
        decide
    rcases h1 with h1 | h1
    · right
      calc b - a = -(a - b) := by ring
        _ = -(2 : ZMod 5) := by rw [h1]
        _ = 3 := by decide
    · left
      calc b - a = -(a - b) := by ring
        _ = -(3 : ZMod 5) := by rw [h1]
        _ = 2 := by decide
  obtain ⟨h0, h1, h2, h3, h4⟩ := lovK_val
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hs]
  rcases hba with hba | hba
  · rw [hba]
    have e0 : (0 : ZMod 5) + 2 = 2 := by decide
    have e1 : (1 : ZMod 5) + 2 = 3 := by decide
    have e2 : (2 : ZMod 5) + 2 = 4 := by decide
    have e3 : (3 : ZMod 5) + 2 = 0 := by decide
    have e4 : (4 : ZMod 5) + 2 = 1 := by decide
    rw [e0, e1, e2, e3, e4, h0, h1, h2, h3, h4]
    ring_nf
    rw [hs, hs3]
    ring
  · rw [hba]
    have e0 : (0 : ZMod 5) + 3 = 3 := by decide
    have e1 : (1 : ZMod 5) + 3 = 4 := by decide
    have e2 : (2 : ZMod 5) + 3 = 0 := by decide
    have e3 : (3 : ZMod 5) + 3 = 1 := by decide
    have e4 : (4 : ZMod 5) + 3 = 2 := by decide
    rw [e0, e1, e2, e3, e4, h0, h1, h2, h3, h4]
    ring_nf
    rw [hs, hs3]
    ring

/-- Lovász's umbrella bound for `C̄_5`: `α(C̄_5^{⊠d}) ≤ (√5)^d`. -/
theorem alphaPow_five_le (d : ℕ) : (alphaPow 5 d : ℝ) ≤ (Real.sqrt 5) ^ d := by
  classical
  obtain ⟨S, hS⟩ := (strongPow (Cbar 5) d).exists_isNIndepSet_indepNum
  have hcard : S.card = alphaPow 5 d := hS.card_eq
  have hpos : (0 : ℝ) < (S.card : ℝ) := by
    have := one_le_alphaPow 5 d
    rw [← hcard] at this
    exact_mod_cast (by omega : 0 < S.card)
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i, SepL (x i) (y i) := by
    have hi := hS.isIndepSet
    rw [strongPow_eq_spow, spow_indep_iff (n := 2) (by norm_num)] at hi
    exact fun x hx y hy hxy => hi x hx y hy hxy
  let W : (Fin d → Option (ZMod 5)) → ℝ := fun f => ∏ i, lovW (f i)
  let V : (Fin d → ZMod 5) → (Fin d → Option (ZMod 5)) → ℝ := fun x f => ∏ i, lovV (x i) (f i)
  have hW_nonneg : ∀ f, 0 ≤ W f := fun f => Finset.prod_nonneg fun i _ => lovW_nonneg _
  have hpair : ∀ x y : Fin d → ZMod 5,
      ∑ f, W f * V x f * V y f = ∏ i, ∑ k, lovW k * lovV (x i) k * lovV (y i) k := by
    intro x y
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [W, V, ← Finset.prod_mul_distrib]
  have hdiag : ∀ x : Fin d → ZMod 5, ∑ f, W f * V x f * V x f = 1 := by
    intro x
    rw [hpair]
    exact Finset.prod_eq_one fun i _ => lov_gram_diag (x i)
  have hoff : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∑ f, W f * V x f * V y f = 0 := by
    intro x hx y hy hxy
    rw [hpair]
    obtain ⟨i, hi⟩ := hsep x hx y hy hxy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (lov_gram_sep hi)
  have htot : ∑ f, W f * (∑ x ∈ S, V x f) ^ 2 = (S.card : ℝ) := by
    have e1 : ∀ f, W f * (∑ x ∈ S, V x f) ^ 2 =
        ∑ x ∈ S, ∑ y ∈ S, W f * V x f * V y f := by
      intro f
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    simp_rw [e1]
    rw [Finset.sum_comm]
    trans ∑ x ∈ S, ∑ y ∈ S, ∑ f, W f * V x f * V y f
    · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    · trans ∑ x ∈ S, (1 : ℝ)
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.sum_eq_single x]
        · exact hdiag x
        · intro y hy hyx
          exact hoff x hx y hy hyx.symm
        · intro hnx
          exact absurd hx hnx
      · simp
  let f0 : Fin d → Option (ZMod 5) := fun _ => none
  have hterm : W f0 * (∑ x ∈ S, V x f0) ^ 2 ≤ ∑ f, W f * (∑ x ∈ S, V x f) ^ 2 :=
    Finset.single_le_sum (f := fun f => W f * (∑ x ∈ S, V x f) ^ 2)
      (fun f _ => mul_nonneg (hW_nonneg f) (sq_nonneg _)) (Finset.mem_univ f0)
  have hWf0 : W f0 = (Real.sqrt 5 / 5) ^ d := by
    simp [W, f0, lovW, div_pow]
  have hVf0 : ∑ x ∈ S, V x f0 = (S.card : ℝ) := by
    have : ∀ x, V x f0 = 1 := fun x => Finset.prod_eq_one fun i _ => rfl
    simp [this]
  rw [hWf0, hVf0, htot] at hterm
  have hinv : (Real.sqrt 5 / 5) ^ d * (Real.sqrt 5) ^ d = 1 := by
    rw [← mul_pow]
    have h1 : Real.sqrt 5 / 5 * Real.sqrt 5 = 1 := by
      have hs : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
      linarith [show Real.sqrt 5 / 5 * Real.sqrt 5 = (Real.sqrt 5 * Real.sqrt 5) / 5 by ring]
    rw [h1, one_pow]
  have hs5 : 0 < (Real.sqrt 5) ^ d := pow_pos (Real.sqrt_pos.mpr (by norm_num)) d
  have hstep : (S.card : ℝ) ^ 2 ≤ (Real.sqrt 5) ^ d * (S.card : ℝ) := by
    have := mul_le_mul_of_nonneg_right hterm hs5.le
    calc (S.card : ℝ) ^ 2 = ((Real.sqrt 5 / 5) ^ d * (Real.sqrt 5) ^ d) * (S.card : ℝ) ^ 2 := by
          rw [hinv, one_mul]
      _ = (Real.sqrt 5 / 5) ^ d * (S.card : ℝ) ^ 2 * (Real.sqrt 5) ^ d := by ring
      _ ≤ (S.card : ℝ) * (Real.sqrt 5) ^ d := this
      _ = (Real.sqrt 5) ^ d * (S.card : ℝ) := by ring
  rw [← hcard]
  nlinarith

theorem c5_pair_sep : ∀ a b : ZMod 5, a ≠ b →
    SepL a b ∨ SepL (2 * a) (2 * b) := by
  unfold SepL
  decide

/-- `Θ(C̄_5) = √5` (Lovász). -/
theorem theta_cbar5 : shannonCapacity (Cbar 5) = Real.sqrt 5 := by
  apply le_antisymm
  · refine ciSup_le fun d => ?_
    change (alphaPow 5 (d : ℕ) : ℝ) ^ ((1 : ℝ) / ((d : ℕ) : ℝ)) ≤ Real.sqrt 5
    have h := alphaPow_five_le (d : ℕ)
    calc (alphaPow 5 (d : ℕ) : ℝ) ^ ((1 : ℝ) / ((d : ℕ) : ℝ))
        ≤ ((Real.sqrt 5) ^ (d : ℕ)) ^ ((1 : ℝ) / ((d : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h (by positivity)
      _ = Real.sqrt 5 := by
          rw [one_div]
          exact Real.pow_rpow_inv_natCast (Real.sqrt_nonneg 5) d.ne_zero
  · -- 5-element independent set `{(t, 2t)}` in `C̄_5^{⊠2}`
    let g : ZMod 5 → (Fin 2 → ZMod 5) := fun t => ![t, 2 * t]
    have hginj : Function.Injective g := fun a b h => congrFun h 0
    have hind : (strongPow (Cbar 5) 2).IsIndepSet
        ((Finset.univ.image g : Finset (Fin 2 → ZMod 5)) : Set (Fin 2 → ZMod 5)) := by
      rw [strongPow_eq_spow, spow_indep_iff (n := 2) (by norm_num)]
      intro u hu v hv huv
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hu hv
      obtain ⟨a, rfl⟩ := hu
      obtain ⟨b, rfl⟩ := hv
      have hab : a ≠ b := fun e => huv (e ▸ rfl)
      rcases c5_pair_sep a b hab with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    have h5 : 5 ≤ alphaPow 5 2 := by
      have h := hind.card_le_indepNum
      rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, ZMod.card] at h
      exact h
    have hle : ((alphaPow 5 2 : ℝ)) ^ ((1 : ℝ) / 2) ≤ shannonCapacity (Cbar 5) := by
      unfold shannonCapacity
      exact le_ciSup (theta_bdd 5) ⟨2, by norm_num⟩
    calc Real.sqrt 5 = (5 : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow 5
      _ ≤ (alphaPow 5 2 : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (by norm_num) (by exact_mod_cast h5) (by norm_num)
      _ ≤ shannonCapacity (Cbar 5) := hle

/-! ## `n = 3`: `Θ(C̄_7) ≥ 35^{1/5}` (from the 5 cosets of `⟨(3, 2, 2, 1, 1)⟩` in `Z_7^5`) -/

def sep7B (a b : ℕ) : Bool := (a + 7 - b) % 7 == 3 || (a + 7 - b) % 7 == 4

def rrec7 : List (List ℕ) :=
  [[0, 0, 0, 0, 0], [0, 0, 1, 0, 3], [0, 0, 3, 1, 0], [0, 3, 0, 0, 1], [0, 3, 2, 1, 5]]

def grec7 : List ℕ := [3, 2, 2, 1, 1]

def prec7OK : Bool :=
  (List.finRange 5).all fun a =>
    (List.finRange 5).all fun b =>
      (List.finRange 7).all fun d =>
        (a == b && d.1 == 0) ||
          (List.finRange 5).any fun i =>
            sep7B (((rrec7.getD a []).getD i 0 + d.1 * grec7.getD i 0) % 7)
              ((rrec7.getD b []).getD i 0 % 7)

theorem prec7OK_true : prec7OK = true := by decide

theorem sep7B_sound : ∀ a < 7, ∀ b < 7, sep7B a b = true →
    SepL (a : ZMod 7) (b : ZMod 7) := by
  unfold SepL
  decide

/-- A list-indexed parametrization of the 35 words of `R + C ⊆ Z_7^5` (Theorem 9.1 / Theorem D). -/
def precWord (p : Fin 5 × ZMod 7) : Fin 5 → ZMod 7 :=
  fun i => (((rrec7.getD p.1 []).getD i 0 : ℕ) : ZMod 7) +
    p.2 * ((grec7.getD i 0 : ℕ) : ZMod 7)

theorem precWord_sep {p q : Fin 5 × ZMod 7} (hpq : p ≠ q) :
    ∃ i : Fin 5, SepL (precWord p i) (precWord q i) := by
  let d : Fin 7 := ⟨(p.2 - q.2).val, ZMod.val_lt _⟩
  have hnot : ¬ (p.1 = q.1 ∧ d.1 = 0) := by
    rintro ⟨h1, h2⟩
    have hsub : p.2 - q.2 = 0 := by
      rw [← ZMod.natCast_zmod_val (p.2 - q.2)]
      change ((d.1 : ℕ) : ZMod 7) = 0
      rw [h2]
      rfl
    exact hpq (Prod.ext h1 (sub_eq_zero.mp hsub))
  have h1 := (List.all_eq_true.mp prec7OK_true) p.1 (List.mem_finRange _)
  have h2 := (List.all_eq_true.mp h1) q.1 (List.mem_finRange _)
  have h3 := (List.all_eq_true.mp h2) d (List.mem_finRange _)
  have hf : (p.1 == q.1 && d.1 == 0) = false := by
    cases h : (p.1 == q.1 && d.1 == 0)
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact absurd h hnot
  rw [hf, Bool.false_or] at h3
  obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h3
  have hsep := sep7B_sound _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) hi
  refine ⟨i, ?_⟩
  have cast_mod : ∀ m : ℕ, ((m % 7 : ℕ) : ZMod 7) = (m : ZMod 7) := fun m => by
    rw [ZMod.natCast_mod]
  rw [cast_mod, cast_mod] at hsep
  have hd : ((d.1 : ℕ) : ZMod 7) = p.2 - q.2 := ZMod.natCast_zmod_val (p.2 - q.2)
  unfold SepL at hsep ⊢
  unfold precWord
  have eqdiff : (((rrec7.getD p.1 []).getD i 0 : ℕ) : ZMod 7) + p.2 * (grec7.getD i 0 : ZMod 7) -
      ((((rrec7.getD q.1 []).getD i 0 : ℕ) : ZMod 7) + q.2 * (grec7.getD i 0 : ZMod 7)) =
      (((rrec7.getD p.1 []).getD i 0 + d.1 * grec7.getD i 0 : ℕ) : ZMod 7) -
        ((rrec7.getD q.1 []).getD i 0 : ZMod 7) := by
    push_cast
    rw [hd]
    ring
  rw [eqdiff]
  exact hsep

/-- `Θ(C̄_7) ≥ 35^{1/5}` (Theorem 9.1 / Theorem D). -/
theorem theta_cbar7_ge : (35 : ℝ) ^ ((1 : ℝ) / 5) ≤ shannonCapacity (Cbar 7) := by
  have hinj : Function.Injective precWord := by
    intro p q h
    by_contra hne
    obtain ⟨i, hi⟩ := precWord_sep hne
    exact SepL.ne (n := 3) (by norm_num) hi (congrFun h i)
  have hind : (strongPow (Cbar 7) 5).IsIndepSet
      ((Finset.univ.image precWord : Finset (Fin 5 → ZMod 7)) : Set (Fin 5 → ZMod 7)) := by
    rw [strongPow_eq_spow, spow_indep_iff (n := 3) (by norm_num)]
    intro u hu v hv huv
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hu hv
    obtain ⟨p, rfl⟩ := hu
    obtain ⟨q, rfl⟩ := hv
    exact precWord_sep (fun e => huv (e ▸ rfl))
  have h35 : 35 ≤ alphaPow 7 5 := by
    have h := hind.card_le_indepNum
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, ZMod.card] at h
    exact h
  have hle : ((alphaPow 7 5 : ℝ)) ^ ((1 : ℝ) / 5) ≤ shannonCapacity (Cbar 7) := by
    unfold shannonCapacity
    exact le_ciSup (theta_bdd 7) ⟨5, by norm_num⟩
  calc (35 : ℝ) ^ ((1 : ℝ) / 5)
      ≤ (alphaPow 7 5 : ℝ) ^ ((1 : ℝ) / 5) :=
        Real.rpow_le_rpow (by norm_num) (by exact_mod_cast h35) (by norm_num)
    _ ≤ shannonCapacity (Cbar 7) := hle

end CapsetPaper.Shannon
