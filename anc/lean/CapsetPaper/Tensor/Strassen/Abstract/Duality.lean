module

public import CapsetPaper.Tensor.Strassen.Abstract.Total
public import CapsetPaper.Tensor.Strassen.Abstract.Extension

/-!
# Rank duality for Strassen preorders

For a Strassen preorder `P` on a commutative semiring `S` and `a ∈ S`:

* `monHom_le_ark` — every monotone semiring homomorphism `f : S → ℝ≥0` has `f(a) ≤ ark P a`;
* `exists_monHom_ark` — some monotone semiring homomorphism attains `f(a) = ark P a`.

So `ark P a = max_f f(a)` (Strassen 1988; this is the form of the spectral theorem used for tensors).

Proof of attainment for `c = ark P a > 1`: by Zorn's lemma there is a maximal good relation `Q`
(`Extension.lean`); by the extension lemma it is total; a total good relation is a Strassen
preorder, so `φ_Q` is a monotone homomorphism (`Total.lean`), and totality gives `φ_Q(a) ≥ c`.
The cases `ark P a ≤ 1` follow from the existence of one monotone homomorphism.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace CapsetPaper.Strassen

open NNReal

universe v

variable {S : Type v} [CommSemiring S] {P : S → S → Prop}

theorem good_self (hP : IsStrassen P) (a : S) : Good P a (ark P a) P :=
  ⟨hP.toIsCompat, fun _ _ h => h, fun _ _ hk h => ark_pow_le hk h⟩

/-- Zorn: a maximal good relation exists. -/
theorem exists_maximal_good {a : S} {c : ℝ} (hg : Good P a c P) :
    ∃ Q, Good P a c Q ∧ ∀ Q', Good P a c Q' → Q ≤ Q' → Q' ≤ Q := by
  have hchain : ∀ C ⊆ {Q : S → S → Prop | Good P a c Q}, IsChain (· ≤ ·) C →
      ∀ Q₀ ∈ C, ∃ ub ∈ {Q : S → S → Prop | Good P a c Q}, ∀ Q ∈ C, Q ≤ ub := by
    intro C hC hch Q₀ hQ₀
    refine ⟨fun u v => ∃ Q ∈ C, Q u v, ⟨⟨fun u => ⟨Q₀, hQ₀, (hC hQ₀).compat.refl u⟩, ?_, ?_, ?_⟩,
      fun u v h => ⟨Q₀, hQ₀, (hC hQ₀).le u v h⟩, ?_⟩, fun Q hQ u v h => ⟨Q, hQ, h⟩⟩
    · rintro u v w ⟨Q₁, h₁, huv⟩ ⟨Q₂, h₂, hvw⟩
      rcases hch.total h₁ h₂ with h12 | h21
      · exact ⟨Q₂, h₂, (hC h₂).compat.trans _ _ _ (h12 _ _ huv) hvw⟩
      · exact ⟨Q₁, h₁, (hC h₁).compat.trans _ _ _ huv (h21 _ _ hvw)⟩
    · rintro u v z ⟨Q, hQ, h⟩
      exact ⟨Q, hQ, (hC hQ).compat.add_right _ _ _ h⟩
    · rintro u v z ⟨Q, hQ, h⟩
      exact ⟨Q, hQ, (hC hQ).compat.mul_right _ _ _ h⟩
    · rintro k N hk ⟨Q, hQ, h⟩
      exact (hC hQ).bound k N hk h
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ {Q : S → S → Prop | Good P a c Q} hchain P hg
  exact ⟨m, hm.prop, fun Q' hQ' hle => hm.2 hQ' hle⟩

/-- A maximal good relation is total. -/
theorem total_of_maximal (hP : IsStrassen P) {a : S} {c : ℝ} (hc : 1 < c) {Q : S → S → Prop}
    (hQ : Good P a c Q) (hmax : ∀ Q', Good P a c Q' → Q ≤ Q' → Q' ≤ Q) :
    ∀ x y, Q x y ∨ Q y x := by
  intro x y
  rcases good_ext hP hc hQ x y with h | h
  · exact Or.inr (hmax _ h (fun u v huv => hQ.compat.le_ext huv) y x (hQ.compat.ext_swap x y))
  · exact Or.inl (hmax _ h (fun u v huv => hQ.compat.le_ext huv) x y (hQ.compat.ext_swap y x))

/-- A good relation (for `c > 1`) is a Strassen preorder. -/
theorem isStrassen_of_good (hP : IsStrassen P) {a : S} {c : ℝ} (hc : 1 < c) {Q : S → S → Prop}
    (hQ : Good P a c Q) : IsStrassen Q where
  toIsCompat := hQ.compat
  nonneg x := hQ.le _ _ (hP.nonneg x)
  one_le x hx := hQ.le _ _ (hP.one_le x hx)
  le_nat x := let ⟨n, hn⟩ := hP.le_nat x; ⟨n, hQ.le _ _ hn⟩
  nat_strict n hn := by
    have hc' := hQ.compat
    have hnn : ∀ z, Q 0 z := fun z => hQ.le _ _ (hP.nonneg z)
    have hj : ∀ j : ℕ, Q ((n : S) + j) n := by
      intro j
      induction j with
      | zero => simpa using hc'.refl (n : S)
      | succ j ih =>
        have := hc'.add_right _ _ 1 ih
        push_cast
        exact hc'.trans _ _ _ (hc'.congr this (by ring) rfl) hn
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (n : ℝ) hc
    have hk1 : (n : ℝ) < c ^ (k + 1) :=
      lt_of_lt_of_le hk (pow_le_pow_right₀ hc.le (Nat.le_succ k))
    obtain ⟨R, hR⟩ := hP.le_nat (a ^ (k + 1))
    have h2 : Q (R : S) ((n : S) + R) :=
      hc'.congr (hc'.le_add_of_nonneg hnn (R : S) (n : S)) rfl (add_comm _ _)
    have h3 := hQ.bound (k + 1) n (by omega)
      (hc'.trans _ _ _ (hQ.le _ _ hR) (hc'.trans _ _ _ h2 (hj R)))
    linarith

/-- **Existence of a large monotone homomorphism.**  If `P` itself is good for `(a, c)` with
`c > 1`, some monotone semiring homomorphism `f : S → ℝ≥0` has `c ≤ f a`. -/
theorem exists_monHom_ge (hP : IsStrassen P) {a : S} {c : ℝ} (hc : 1 < c) (hg : Good P a c P) :
    ∃ f : S →+* ℝ≥0, (∀ x y, P x y → f x ≤ f y) ∧ c ≤ f a := by
  obtain ⟨Q, hQ, hmax⟩ := exists_maximal_good hg
  have hQS := isStrassen_of_good hP hc hQ
  have htot := total_of_maximal hP hc hQ hmax
  refine ⟨hQS.totalHom htot, fun x y h => hQS.totalHom_mono htot (hQ.le x y h), ?_⟩
  rw [IsStrassen.totalHom_coe]
  have ha : a ≠ 0 := by
    rintro rfl
    have := hg.bound 1 0 le_rfl (by simpa using hP.refl 0)
    simp at this
    linarith
  have h1a : 1 ≤ phi Q a := by
    have := hQS.phi_mono (hQS.one_le a ha)
    have e := hQS.phi_natCast 1
    rw [Nat.cast_one, Nat.cast_one] at e
    rwa [e] at this
  have hpow : ∀ k : ℕ, phi Q (a ^ k) = phi Q a ^ k := by
    intro k
    have h2 := congrArg (fun r : ℝ≥0 => (r : ℝ)) (map_pow (hQS.totalHom htot) a k)
    simp only [NNReal.coe_pow, IsStrassen.totalHom_coe] at h2
    exact h2
  by_contra hlt
  push Not at hlt
  have hbd : ∀ k : ℕ, c ^ k ≤ 2 * phi Q a ^ k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have hN : phi Q (a ^ k) < ((⌊phi Q a ^ k⌋₊ + 1 : ℕ) : ℝ) := by
        rw [hpow]
        push_cast
        exact Nat.lt_floor_add_one _
      have h1 := hQ.bound k _ hk (hQS.total_le_nat htot hN)
      have h2 : ((⌊phi Q a ^ k⌋₊ + 1 : ℕ) : ℝ) ≤ phi Q a ^ k + 1 := by
        push_cast
        linarith [Nat.floor_le (pow_nonneg (hQS.phi_nonneg a) k)]
      have h3 : 1 ≤ phi Q a ^ k := one_le_pow₀ h1a
      linarith
  have := le_of_pow_le_mul_pow (hQS.phi_nonneg a) hbd
  linarith

/-- **Upper bound**: `f(a) ≤ ark P a` for every monotone semiring homomorphism `f : S → ℝ≥0`. -/
theorem monHom_le_ark (hP : IsStrassen P) (f : S →+* ℝ≥0) (hf : ∀ x y, P x y → f x ≤ f y)
    (a : S) : (f a : ℝ) ≤ ark P a := by
  refine le_csInf ⟨_, 1, Set.mem_Ici.2 le_rfl, rfl⟩ ?_
  rintro _ ⟨m, hm, rfl⟩
  have hm0 : m ≠ 0 := by
    have : 1 ≤ m := hm
    omega
  have h1 : (f a : ℝ) ^ m ≤ (rk P (a ^ m) : ℝ) := by
    have := hf _ _ (hP.rk_spec (a ^ m))
    rw [map_pow, map_natCast] at this
    exact_mod_cast this
  calc (f a : ℝ) = ((f a : ℝ) ^ m) ^ ((m : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (NNReal.coe_nonneg _) hm0).symm
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg (NNReal.coe_nonneg _) _) h1
        (inv_nonneg.2 (Nat.cast_nonneg _))

/-- Some monotone semiring homomorphism `S → ℝ≥0` exists. -/
theorem exists_monHom (hP : IsStrassen P) :
    ∃ f : S →+* ℝ≥0, ∀ x y, P x y → f x ≤ f y := by
  obtain ⟨f, hf, -⟩ := exists_monHom_ge hP (a := (2 : S)) (c := 2) one_lt_two
    ⟨hP.toIsCompat, fun _ _ h => h, fun k N _ h => by
      have h' : P ((2 ^ k : ℕ) : S) (N : S) := by push_cast; exact h
      exact_mod_cast hP.nat_le h'⟩
  exact ⟨f, hf⟩

/-- **Attainment**: some monotone semiring homomorphism `f : S → ℝ≥0` has `f(a) = ark P a`. -/
theorem exists_monHom_ark (hP : IsStrassen P) (a : S) :
    ∃ f : S →+* ℝ≥0, (∀ x y, P x y → f x ≤ f y) ∧ (f a : ℝ) = ark P a := by
  by_cases hc : 1 < ark P a
  · obtain ⟨f, hf, hfa⟩ := exists_monHom_ge hP hc (good_self hP a)
    exact ⟨f, hf, le_antisymm (monHom_le_ark hP f hf a) hfa⟩
  · push Not at hc
    obtain ⟨f, hf⟩ := exists_monHom hP
    refine ⟨f, hf, le_antisymm (monHom_le_ark hP f hf a) ?_⟩
    by_cases ha : a = 0
    · subst ha
      have hrk : rk P ((0 : S) ^ 1) = 0 :=
        Nat.eq_zero_of_le_zero (rk_le (by simpa using hP.refl 0))
      have h0 := ark_le_rk_rpow P (0 : S) (m := 1) le_rfl
      rw [hrk] at h0
      simp only [map_zero, NNReal.coe_zero]
      simpa using h0
    · have h1 := hf _ _ (hP.one_le a ha)
      rw [map_one] at h1
      have h1' : (1 : ℝ) ≤ f a := by exact_mod_cast h1
      linarith

end CapsetPaper.Strassen

end
