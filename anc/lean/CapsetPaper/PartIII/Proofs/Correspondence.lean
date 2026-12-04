module

public import CapsetPaper.PartIII.Proofs.Boxes
public import CapsetPaper.PartIII.Proofs.Counting

/-!
# Part III proofs: skeletons, `μ`, and orthant-type sets (Section 9.5)

* A box `B(n^k)` is good iff some `μ` satisfies Zhu's conditions (i), (ii) (`ZhuMu`): the point of a
  skeleton in parity class `c` is `s_{c,i} = 2 μ_{c,i}` (`c_i = 0`) or `2n+1 - 2 μ_{c,i}` (`c_i = 1`).
* `Fact_orthant_iff_mu`, `Fact_orthant_iff_good`, `Thm_9_3_equiv`.
-/

@[expose] public section

namespace CapsetPaper.Shannon

open SimpleGraph Finset

/-! ## Skeletons and `μ` -/

/-- The parity class of a point of `ℤ^k`. -/
def parity {k : ℕ} (s : Fin k → ℤ) : Fin k → Fin 2 := fun i => if s i % 2 = 0 then 0 else 1

theorem zhuMu_of_good {n k : ℕ} (h : IsGoodBox (cubeSides n k)) : ∃ μ, ZhuMu n k μ := by
  classical
  obtain ⟨S, hcard, hbd, hadj⟩ := h
  have hinj : Set.InjOn parity (S : Set (Fin k → ℤ)) := by
    intro s hs t ht hst
    by_contra hne
    obtain ⟨i, hi⟩ := hadj s hs t ht hne
    have := congrFun hst i
    simp only [parity] at this
    rw [abs_eq (by norm_num)] at hi
    split_ifs at this with h1 h2 h2 <;> first | omega | exact absurd this (by decide)
  have himg : S.image parity = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hinj, hcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hsurj : ∀ c, ∃ s ∈ S, parity s = c := fun c => by
    have := mem_univ c; rw [← himg, mem_image] at this; exact this
  choose pt hpt hpar using hsurj
  have hbox : ∀ c i, 1 ≤ pt c i ∧ pt c i ≤ 2 * (n : ℤ) := fun c i => by
    have := ((hbd (pt c) (hpt c)).1 i); simpa [cubeSides] using this
  have hpi : ∀ c i, (c i = 0 ↔ pt c i % 2 = 0) := fun c i => by
    have := congrFun (hpar c) i
    simp only [parity] at this
    split_ifs at this with h
    · rw [← this]; simp [h]
    · rw [← this]; simp [h]
  have hcases : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  set μ : (Fin k → Fin 2) → Fin k → ℕ :=
    fun c i => if c i = 0 then (pt c i / 2).toNat else ((2 * n + 1 - pt c i) / 2).toNat with hμdef
  have hkey : ∀ c i, 1 ≤ μ c i ∧ μ c i ≤ n ∧
      ((c i = 0 ∧ pt c i = 2 * (μ c i : ℤ)) ∨ (c i = 1 ∧ pt c i = 2 * n + 1 - 2 * (μ c i : ℤ))) := by
    intro c i
    have hb := hbox c i
    have hp := hpi c i
    rcases hcases (c i) with h | h
    · have h2 := hp.1 h
      have e : μ c i = (pt c i / 2).toNat := by simp only [hμdef]; rw [if_pos h]
      have e2 : ((pt c i / 2).toNat : ℤ) = pt c i / 2 := Int.toNat_of_nonneg (by omega)
      refine ⟨?_, ?_, Or.inl ⟨h, ?_⟩⟩ <;> rw [e] <;> omega
    · have h2 : ¬ pt c i % 2 = 0 := fun h' => h10 (h ▸ hp.2 h')
      have e : μ c i = ((2 * n + 1 - pt c i) / 2).toNat := by
        simp only [hμdef]; rw [if_neg (by rw [h]; exact h10)]
      have e2 : (((2 * n + 1 - pt c i) / 2).toNat : ℤ) = (2 * n + 1 - pt c i) / 2 :=
        Int.toNat_of_nonneg (by omega)
      refine ⟨?_, ?_, Or.inr ⟨h, ?_⟩⟩ <;> rw [e] <;> omega
  refine ⟨μ, fun c i => ⟨(hkey c i).1, (hkey c i).2.1⟩, ?_, ?_⟩
  · intro c
    obtain ⟨-, i, hi⟩ := hbd (pt c) (hpt c)
    refine ⟨i, ?_⟩
    simp only [cubeSides] at hi
    obtain ⟨h1, h2, h3⟩ := hkey c i
    omega
  · intro c d hcd
    have hne : pt c ≠ pt d := fun h => hcd (by rw [← hpar c, ← hpar d, h])
    obtain ⟨i, hi⟩ := hadj _ (hpt c) _ (hpt d) hne
    rw [abs_eq (by norm_num)] at hi
    obtain ⟨hc1, hc2, hc3⟩ := hkey c i
    obtain ⟨hd1, hd2, hd3⟩ := hkey d i
    refine ⟨i, ?_, ?_⟩
    · intro h
      rcases hc3 with ⟨hc, hc'⟩ | ⟨hc, hc'⟩ <;> rcases hd3 with ⟨hd, hd'⟩ | ⟨hd, hd'⟩
      · omega
      · exact h10 (hd.symm.trans (h.symm.trans hc))
      · exact h10 (hc.symm.trans (h.trans hd))
      · omega
    · rcases hc3 with ⟨hc, hc'⟩ | ⟨hc, hc'⟩ <;> rcases hd3 with ⟨hd, hd'⟩ | ⟨hd, hd'⟩ <;> omega

/-- The point of class `c` built from `μ`. -/
def ptOfMu {n k : ℕ} (μ : (Fin k → Fin 2) → Fin k → ℕ) (c : Fin k → Fin 2) : Fin k → ℤ :=
  fun i => if c i = 0 then 2 * (μ c i : ℤ) else 2 * n + 1 - 2 * (μ c i : ℤ)

theorem good_of_zhuMu {n k : ℕ} {μ : (Fin k → Fin 2) → Fin k → ℕ} (h : ZhuMu n k μ) :
    IsGoodBox (cubeSides n k) := by
  classical
  obtain ⟨hr, hI, hII⟩ := h
  have hcases : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hinj : Function.Injective (ptOfMu (n := n) μ) := by
    intro c d hcd
    funext i
    have := congrFun hcd i
    simp only [ptOfMu] at this
    rcases hcases (c i) with h1 | h1 <;> rcases hcases (d i) with h2 | h2
    · rw [h1, h2]
    · simp only [h1, h2, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero] at this; omega
    · simp only [h1, h2, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero] at this; omega
    · rw [h1, h2]
  refine ⟨univ.image (ptOfMu (n := n) μ), ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
  · intro s hs
    obtain ⟨c, -, rfl⟩ := mem_image.1 hs
    refine ⟨fun i => ?_, ?_⟩
    · have := hr c i
      simp only [ptOfMu, cubeSides]
      split_ifs <;> constructor <;> omega
    · obtain ⟨i, hi⟩ := hI c
      refine ⟨i, ?_⟩
      simp only [ptOfMu, cubeSides, hi]
      split_ifs
      · right; ring
      · left; ring
  · intro s hs t ht hst
    obtain ⟨c, -, rfl⟩ := mem_image.1 hs
    obtain ⟨d, -, rfl⟩ := mem_image.1 ht
    have hcd : c ≠ d := fun h => hst (by rw [h])
    obtain ⟨i, hi, hsum⟩ := hII c d hcd
    refine ⟨i, ?_⟩
    rw [abs_eq (by norm_num)]
    simp only [ptOfMu]
    rcases hcases (c i) with h1 | h1 <;> rcases hcases (d i) with h2 | h2
    · exact absurd (h1.trans h2.symm) hi
    · simp only [h1, h2, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero]; omega
    · simp only [h1, h2, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero]; omega
    · exact absurd (h1.trans h2.symm) hi

theorem good_iff_zhuMu {n k : ℕ} : IsGoodBox (cubeSides n k) ↔ ∃ μ, ZhuMu n k μ :=
  ⟨zhuMu_of_good, fun ⟨_, h⟩ => good_of_zhuMu h⟩

/-! ## Orthant-type sets and `μ` -/

/-- The point `x_c` of an orthant-type set built from `μ`. -/
def xOfMu (n : ℕ) {k : ℕ} (μ : (Fin k → Fin 2) → Fin k → ℕ) (c : Fin k → Fin 2) :
    Fin k → ZMod (2 * n + 1) :=
  fun i => if c i = 0 then ((μ c i : ℕ) : ZMod (2 * n + 1)) else -((μ c i : ℕ) : ZMod (2 * n + 1))

lemma natCast_eq_iff_small {n a b : ℕ} (ha : a ≤ 2 * n) (hb : b ≤ 2 * n) :
    ((a : ℕ) : ZMod (2 * n + 1)) = ((b : ℕ) : ZMod (2 * n + 1)) ↔ a = b :=
  natCast_inj_of_lt (by omega) (by omega)

lemma neg_natCast_eq {n a : ℕ} (ha : a ≤ 2 * n + 1) :
    -((a : ℕ) : ZMod (2 * n + 1)) = ((2 * n + 1 - a : ℕ) : ZMod (2 * n + 1)) := by
  rw [Nat.cast_sub ha, ZMod.natCast_self, zero_sub]

/-- Separation of two residues `±a`, `±b` with `a, b ∈ [1, n]`. -/
lemma sepR_cases {n a b : ℕ} (hn : 1 ≤ n) (ha1 : 1 ≤ a) (ha : a ≤ n) (hb1 : 1 ≤ b) (hb : b ≤ n) :
    (SepR ((a : ℕ) : ZMod (2 * n + 1)) ((b : ℕ) : ZMod (2 * n + 1)) ↔ False) ∧
    (SepR (-((a : ℕ) : ZMod (2 * n + 1))) (-((b : ℕ) : ZMod (2 * n + 1))) ↔ False) ∧
    (SepR ((a : ℕ) : ZMod (2 * n + 1)) (-((b : ℕ) : ZMod (2 * n + 1))) ↔ (a + b = n ∨ a + b = n + 1)) ∧
    (SepR (-((a : ℕ) : ZMod (2 * n + 1))) ((b : ℕ) : ZMod (2 * n + 1)) ↔ (a + b = n ∨ a + b = n + 1)) ∧
    (SepR ((a : ℕ) : ZMod (2 * n + 1)) 0 ↔ a = n) ∧
    (SepR (-((a : ℕ) : ZMod (2 * n + 1))) 0 ↔ a = n) := by
  -- reduce everything to equalities of small natural numbers
  have key : ∀ x y : ℕ, x ≤ 2 * n → y ≤ 2 * n →
      (((x : ℕ) : ZMod (2 * n + 1)) - ((y : ℕ) : ZMod (2 * n + 1)) = (n : ZMod (2 * n + 1)) ↔
        x = y + n ∨ y = x + n + 1) := by
    intro x y hx hy
    constructor
    · intro h
      rw [sub_eq_iff_eq_add, ← Nat.cast_add] at h
      by_cases hle : n + y ≤ 2 * n
      · rw [natCast_eq_iff_small hx hle] at h; omega
      · have e : ((n + y : ℕ) : ZMod (2 * n + 1)) = ((n + y - (2 * n + 1) : ℕ) : ZMod (2 * n + 1)) := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero]
        rw [e, natCast_eq_iff_small hx (by omega)] at h; omega
    · rintro (h | h)
      · rw [h]; push_cast; ring
      · have e : ((x : ℕ) : ZMod (2 * n + 1)) - ((y : ℕ) : ZMod (2 * n + 1)) =
            (((x + 2 * n + 1) - y : ℕ) : ZMod (2 * n + 1)) := by
          have h0 : (2 * (n : ZMod (2 * n + 1)) + 1) = 0 := by
            have := ZMod.natCast_self (2 * n + 1); push_cast at this; exact this
          rw [Nat.cast_sub (by omega)]; push_cast
          linear_combination (-1 : ZMod (2 * n + 1)) * h0
        rw [e, show x + 2 * n + 1 - y = n by omega]
  have neg_n : -((n : ℕ) : ZMod (2 * n + 1)) = ((n + 1 : ℕ) : ZMod (2 * n + 1)) := by
    rw [neg_natCast_eq (by omega)]; congr 1; omega
  have key' : ∀ x y : ℕ, x ≤ 2 * n → y ≤ 2 * n →
      (SepR ((x : ℕ) : ZMod (2 * n + 1)) ((y : ℕ) : ZMod (2 * n + 1)) ↔
        x = y + n ∨ y = x + n + 1 ∨ y = x + n ∨ x = y + n + 1) := by
    intro x y hx hy
    rw [sepR_odd_iff, key x y hx hy]
    have : ((x : ℕ) : ZMod (2 * n + 1)) - ((y : ℕ) : ZMod (2 * n + 1)) = -(n : ZMod (2 * n + 1)) ↔
        ((y : ℕ) : ZMod (2 * n + 1)) - ((x : ℕ) : ZMod (2 * n + 1)) = (n : ZMod (2 * n + 1)) := by
      rw [← neg_sub, neg_inj]
    rw [this, key y x hy hx]
    tauto
  have hna : -((a : ℕ) : ZMod (2 * n + 1)) = ((2 * n + 1 - a : ℕ) : ZMod (2 * n + 1)) := neg_natCast_eq (by omega)
  have hnb : -((b : ℕ) : ZMod (2 * n + 1)) = ((2 * n + 1 - b : ℕ) : ZMod (2 * n + 1)) := neg_natCast_eq (by omega)
  have h0 : (0 : ZMod (2 * n + 1)) = ((0 : ℕ) : ZMod (2 * n + 1)) := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [key' a b (by omega) (by omega), iff_false]; omega
  · rw [hna, hnb, key' _ _ (by omega) (by omega), iff_false]; omega
  · rw [hnb, key' _ _ (by omega) (by omega)]; constructor <;> intro h <;> omega
  · rw [hna, key' _ _ (by omega) (by omega)]; constructor <;> intro h <;> omega
  · rw [h0, key' _ _ (by omega) (by omega)]; constructor <;> intro h <;> omega
  · rw [hna, h0, key' _ _ (by omega) (by omega)]; constructor <;> intro h <;> omega

theorem indep_xOfMu_iff {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (μ : (Fin k → Fin 2) → Fin k → ℕ)
    (hr : ∀ c i, 1 ≤ μ c i ∧ μ c i ≤ n) :
    (strongPow (Cbar (2 * n + 1)) k).IsIndepSet ({0} ∪ Set.range (xOfMu n μ)) ↔ ZhuMu n k μ := by
  have hq : ((half (2 * n + 1) : ℕ) : ZMod (2 * n + 1)) ≠ 0 := by
    rw [half_odd]; exact natCast_half_ne_zero hn
  rw [isIndepSet_strongPow_Cbar_iff hq]
  have hcases : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  -- separation in one coordinate
  have hsep : ∀ c d i, SepR (xOfMu n μ c i) (xOfMu n μ d i) ↔
      c i ≠ d i ∧ (μ c i + μ d i = n ∨ μ c i + μ d i = n + 1) := by
    intro c d i
    obtain ⟨h1, h2⟩ := hr c i
    obtain ⟨h3, h4⟩ := hr d i
    have S := sepR_cases hn h1 h2 h3 h4
    simp only [xOfMu]
    rcases hcases (c i) with hc | hc <;> rcases hcases (d i) with hd | hd <;>
      simp only [hc, hd, h10, h01, ↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false,
        S.1, S.2.1, S.2.2.1, S.2.2.2.1, not_false_eq_true, true_and]
  have hsep0 : ∀ c i, SepR (xOfMu n μ c i) 0 ↔ μ c i = n := by
    intro c i
    obtain ⟨h1, h2⟩ := hr c i
    have S := sepR_cases hn h1 h2 h1 h2
    simp only [xOfMu]
    rcases hcases (c i) with hc | hc <;> simp only [hc, h10, ↓reduceIte, S.2.2.2.2.1, S.2.2.2.2.2]
  have hz : ∀ a : ℕ, 1 ≤ a → a ≤ n → ((a : ℕ) : ZMod (2 * n + 1)) ≠ 0 := by
    intro a ha1 ha2 h
    have h' : ((a : ℕ) : ZMod (2 * n + 1)) = ((0 : ℕ) : ZMod (2 * n + 1)) := by rw [h]; simp
    rw [natCast_eq_iff_small (by omega) (by omega)] at h'
    omega
  have hne0 : ∀ c, xOfMu n μ c ≠ 0 := by
    intro c h
    obtain ⟨i0, -⟩ : ∃ i0 : Fin k, True := ⟨⟨0, hk⟩, trivial⟩
    have := congrFun h i0
    obtain ⟨h1, h2⟩ := hr c i0
    simp only [xOfMu, Pi.zero_apply] at this
    split_ifs at this
    · exact hz _ h1 h2 this
    · exact hz _ h1 h2 (neg_eq_zero.1 this)
  constructor
  · intro h
    refine ⟨fun c i => hr c i, fun c => ?_, fun c d hcd => ?_⟩
    · obtain ⟨i, hi⟩ := h (xOfMu n μ c) (Or.inr ⟨c, rfl⟩) 0 (Or.inl rfl) (hne0 c)
      exact ⟨i, (hsep0 c i).1 hi⟩
    · have hxne : xOfMu n μ c ≠ xOfMu n μ d := by
        intro hx
        apply hcd
        funext i
        have := congrFun hx i
        obtain ⟨h1, h2⟩ := hr c i
        obtain ⟨h3, h4⟩ := hr d i
        simp only [xOfMu] at this
        rcases hcases (c i) with hc | hc <;> rcases hcases (d i) with hd | hd
        · rw [hc, hd]
        · simp only [hc, hd, h10, ↓reduceIte] at this
          rw [neg_natCast_eq (by omega), natCast_eq_iff_small (by omega) (by omega)] at this; omega
        · simp only [hc, hd, h10, ↓reduceIte] at this
          rw [neg_natCast_eq (by omega), natCast_eq_iff_small (by omega) (by omega)] at this; omega
        · rw [hc, hd]
      obtain ⟨i, hi⟩ := h _ (Or.inr ⟨c, rfl⟩) _ (Or.inr ⟨d, rfl⟩) hxne
      exact ⟨i, (hsep c d i).1 hi⟩
  · rintro ⟨-, hI, hII⟩
    rintro x hx y hy hxy
    rcases hx with rfl | ⟨c, rfl⟩ <;> rcases hy with rfl | ⟨d, rfl⟩
    · exact absurd rfl hxy
    · obtain ⟨i, hi⟩ := hI d
      exact ⟨i, separates_comm.1 ((hsep0 d i).2 hi)⟩
    · obtain ⟨i, hi⟩ := hI c
      exact ⟨i, (hsep0 c i).2 hi⟩
    · have hcd : c ≠ d := fun h => hxy (by rw [h])
      obtain ⟨i, hi, hs⟩ := hII c d hcd
      exact ⟨i, (hsep c d i).2 ⟨hi, hs⟩⟩

theorem fact_orthant_iff_mu : Fact_orthant_iff_mu := by
  intro n k hn hk μ hr
  exact indep_xOfMu_iff (by omega) hk μ hr

lemma xOfMu_props {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (μ : (Fin k → Fin 2) → Fin k → ℕ)
    (hr : ∀ c i, 1 ≤ μ c i ∧ μ c i ≤ n) :
    Function.Injective (xOfMu n μ) ∧ (∀ c, xOfMu n μ c ≠ 0) ∧ ∀ c, xOfMu n μ c ∈ orthant (2 * n + 1) c := by
  have hcases : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hz : ∀ a : ℕ, 1 ≤ a → a ≤ n → ((a : ℕ) : ZMod (2 * n + 1)) ≠ 0 := by
    intro a ha1 ha2 h
    have h' : ((a : ℕ) : ZMod (2 * n + 1)) = ((0 : ℕ) : ZMod (2 * n + 1)) := by rw [h]; simp
    rw [natCast_eq_iff_small (by omega) (by omega)] at h'
    omega
  refine ⟨fun c d hx => ?_, fun c h => ?_, fun c i => ?_⟩
  · funext i
    have := congrFun hx i
    obtain ⟨h1, h2⟩ := hr c i
    obtain ⟨h3, h4⟩ := hr d i
    simp only [xOfMu] at this
    rcases hcases (c i) with hc | hc <;> rcases hcases (d i) with hd | hd
    · rw [hc, hd]
    · simp only [hc, hd, h10, ↓reduceIte] at this
      rw [neg_natCast_eq (by omega), natCast_eq_iff_small (by omega) (by omega)] at this; omega
    · simp only [hc, hd, h10, ↓reduceIte] at this
      rw [neg_natCast_eq (by omega), natCast_eq_iff_small (by omega) (by omega)] at this; omega
    · rw [hc, hd]
  · obtain ⟨i0, -⟩ : ∃ i0 : Fin k, True := ⟨⟨0, hk⟩, trivial⟩
    have := congrFun h i0
    obtain ⟨h1, h2⟩ := hr c i0
    simp only [xOfMu, Pi.zero_apply] at this
    split_ifs at this
    · exact hz _ h1 h2 this
    · exact hz _ h1 h2 (neg_eq_zero.1 this)
  · obtain ⟨h1, h2⟩ := hr c i
    rw [half_odd]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · simp only [xOfMu, hc, ↓reduceIte, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : μ c i < 2 * n + 1)]
      omega
    · simp only [xOfMu, hc, h10, ↓reduceIte]
      rw [neg_natCast_eq (by omega), ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega

/-- Orthant-type sets of size `2^k + 1` exist exactly when `B(n^k)` is good (`n ≥ 1`). -/
theorem orthant_iff_good {n k : ℕ} (hn : 1 ≤ n) :
    (∃ P : Finset (Fin k → ZMod (2 * n + 1)), P.card = 2 ^ k + 1 ∧ IsOrthantType (2 * n + 1) k P) ↔
      IsGoodBox (cubeSides n k) := by
  classical
  constructor
  · rintro ⟨P, hcard, hind, x, hxO, hPx⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exfalso
      have hsub : P ⊆ {0} := by
        intro y _; rw [mem_singleton]; funext i; exact i.elim0
      have := card_le_card hsub
      simp at this hcard; omega
    · set μ : (Fin k → Fin 2) → Fin k → ℕ := fun c i => if c i = 0 then (x c i).val else (-(x c i)).val
        with hμ
      have hcases : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hr : ∀ c i, 1 ≤ μ c i ∧ μ c i ≤ n := by
        intro c i
        obtain ⟨h0, h1⟩ := hxO c i
        rw [half_odd] at h0 h1
        rcases hcases (c i) with hc | hc
        · simp only [hμ, hc, ↓reduceIte]; exact h0 hc
        · simp only [hμ, hc, h10, ↓reduceIte]
          obtain ⟨h2, h3⟩ := h1 hc
          have hne : x c i ≠ 0 := by intro h; rw [h] at h2; simp at h2
          rw [ZMod.neg_val, if_neg hne]
          have := ZMod.val_lt (x c i)
          omega
      have hx : x = xOfMu n μ := by
        funext c i
        simp only [xOfMu, hμ]
        split_ifs
        · rw [ZMod.natCast_zmod_val]
        · rw [ZMod.natCast_zmod_val, neg_neg]
      rw [hx] at hPx
      have hind' := hind
      rw [hPx] at hind'
      exact good_of_zhuMu ((indep_xOfMu_iff hn hk μ hr).1 hind')
  · intro hg
    obtain ⟨μ, hμ⟩ := zhuMu_of_good hg
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exfalso
      obtain ⟨S, hS, hbd, -⟩ := hg
      obtain ⟨s, hs⟩ := card_pos.1 (by rw [hS]; norm_num)
      obtain ⟨-, i, -⟩ := hbd s hs
      exact i.elim0
    · obtain ⟨hinj, hne0, hO⟩ := xOfMu_props hn hk μ hμ.1
      refine ⟨insert 0 (univ.image (xOfMu n μ)), ?_, ?_, xOfMu n μ, hO, ?_⟩
      · rw [card_insert_of_notMem, card_image_of_injective _ hinj, card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin]
        intro h
        obtain ⟨c, -, hc⟩ := mem_image.1 h
        exact hne0 c hc
      · have : ((insert 0 (univ.image (xOfMu n μ)) : Finset _) : Set (Fin k → ZMod (2 * n + 1))) =
            {0} ∪ Set.range (xOfMu n μ) := by
          ext y; simp [Set.mem_insert_iff, eq_comm]
        rw [this]
        exact (indep_xOfMu_iff hn hk μ hμ.1).2 hμ
      · ext y; simp [Set.mem_insert_iff, eq_comm]

theorem fact_orthant_iff_good : Fact_orthant_iff_good := fun n k hn => orthant_iff_good (by omega)

theorem thm_9_3_equiv : Thm_9_3_equiv := orthant_iff_good (n := 4) (k := 5) (by norm_num)

end CapsetPaper.Shannon
