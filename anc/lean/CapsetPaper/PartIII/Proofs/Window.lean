module

public import CapsetPaper.PartIII.Proofs.Basic

/-!
# Part III proofs: windows, the window bound (Lemma 9.5), the pair count (Lemma 9.6), and the
profile formula for `F_i` (Section 9.2)

Throughout `q = 2n+1` with `n ≥ 1`.
-/

@[expose] public section

namespace CapsetPaper.Shannon

open SimpleGraph Finset

variable {n : ℕ}

/-! ## Residues -/

lemma natCast_inj_of_lt {q i j : ℕ} (hi : i < q) (hj : j < q) :
    ((i : ℕ) : ZMod q) = ((j : ℕ) : ZMod q) ↔ i = j := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

lemma sepR_odd_iff {a b : ZMod (2 * n + 1)} :
    SepR a b ↔ a - b = (n : ZMod (2 * n + 1)) ∨ a - b = -(n : ZMod (2 * n + 1)) := by
  unfold SepR; rw [half_odd]

/-- Two residues `t + i`, `t + j` with `i, j < n` are not separated. -/
lemma not_sepR_of_lt {t : ZMod (2 * n + 1)} {i j : ℕ} (hi : i < n) (hj : j < n) :
    ¬ SepR (t + (i : ZMod (2 * n + 1))) (t + (j : ZMod (2 * n + 1))) := by
  rw [sepR_odd_iff]
  have e : t + (i : ZMod (2 * n + 1)) - (t + (j : ZMod (2 * n + 1))) =
      (((i : ℤ) - (j : ℤ) : ℤ) : ZMod (2 * n + 1)) := by push_cast; ring
  rw [e]
  rintro (h | h)
  · have h' : ((((i : ℤ) - j - n : ℤ)) : ZMod (2 * n + 1)) = 0 := by
      push_cast; rw [sub_eq_zero]; exact_mod_cast h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
    have := Int.eq_zero_of_abs_lt_dvd h' (by rw [abs_lt]; push_cast; constructor <;> omega)
    omega
  · have h' : ((((i : ℤ) - j + n : ℤ)) : ZMod (2 * n + 1)) = 0 := by
      push_cast; rw [← sub_neg_eq_add, sub_eq_zero]; exact_mod_cast h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
    have := Int.eq_zero_of_abs_lt_dvd h' (by rw [abs_lt]; push_cast; constructor <;> omega)
    omega

/-! ## Windows -/

lemma window_odd (t : ZMod (2 * n + 1)) :
    window (2 * n + 1) t = (range n).image fun i : ℕ => t + (i : ZMod (2 * n + 1)) := by
  unfold window; rw [half_odd]

lemma window_inj (t : ZMod (2 * n + 1)) :
    Set.InjOn (fun i : ℕ => t + (i : ZMod (2 * n + 1))) (range n : Set ℕ) := by
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  simp only [add_right_inj] at h
  exact (natCast_inj_of_lt (by omega) (by omega)).1 h

lemma card_window (t : ZMod (2 * n + 1)) : (window (2 * n + 1) t).card = n := by
  rw [window_odd, card_image_of_injOn (window_inj t), card_range]

lemma sum_window (t : ZMod (2 * n + 1)) {M : Type*} [AddCommMonoid M] (f : ZMod (2 * n + 1) → M) :
    ∑ j ∈ window (2 * n + 1) t, f j = ∑ i ∈ range n, f (t + (i : ZMod (2 * n + 1))) := by
  rw [window_odd, sum_image (window_inj t)]

/-- Two residues of one window are not separated. -/
lemma not_sepR_of_mem_window {t a b : ZMod (2 * n + 1)} (ha : a ∈ window (2 * n + 1) t)
    (hb : b ∈ window (2 * n + 1) t) : ¬ SepR a b := by
  rw [window_odd, mem_image] at ha hb
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hb
  exact not_sepR_of_lt (mem_range.1 hi) (mem_range.1 hj)

/-- Summing over all residues, starting anywhere. -/
lemma sum_zmod_eq_sum_range (j : ZMod (2 * n + 1)) {M : Type*} [AddCommMonoid M]
    (f : ZMod (2 * n + 1) → M) :
    ∑ x, f x = ∑ i ∈ range (2 * n + 1), f (j + (i : ZMod (2 * n + 1))) := by
  have hinj : Set.InjOn (fun i : ℕ => j + (i : ZMod (2 * n + 1))) (range (2 * n + 1) : Set ℕ) := by
    intro a ha b hb h
    simp only [coe_range, Set.mem_Iio] at ha hb
    simp only [add_right_inj] at h
    exact (natCast_inj_of_lt ha hb).1 h
  rw [← sum_image hinj]
  congr 1
  symm
  apply eq_univ_of_card
  rw [card_image_of_injOn hinj, card_range, ZMod.card]

/-- Every residue lies in exactly `n` windows. -/
lemma sum_sum_window {M : Type*} [AddCommMonoid M] (f : ZMod (2 * n + 1) → M) :
    ∑ t, ∑ j ∈ window (2 * n + 1) t, f j = n • ∑ j, f j := by
  simp_rw [sum_window]
  rw [sum_comm]
  have : ∀ i : ℕ, ∑ t : ZMod (2 * n + 1), f (t + (i : ZMod (2 * n + 1))) = ∑ j, f j := fun i =>
    Fintype.sum_equiv (Equiv.addRight (i : ZMod (2 * n + 1))) _ _ (fun _ => rfl)
  simp_rw [this, sum_const, card_range]

/-- The complement of a residue `j` is the union of the two windows starting at `j+1` and
`j+n+1`. -/
lemma sum_eq_add_windows {M : Type*} [AddCommMonoid M] (f : ZMod (2 * n + 1) → M)
    (j : ZMod (2 * n + 1)) :
    ∑ x, f x = f j + ∑ x ∈ window (2 * n + 1) (j + 1), f x +
      ∑ x ∈ window (2 * n + 1) (j + 1 + (n : ZMod (2 * n + 1))), f x := by
  rw [sum_zmod_eq_sum_range j, sum_window, sum_window,
    show range (2 * n + 1) = range (n + n + 1) by congr 1; ring, sum_range_succ', sum_range_add]
  have h1 : ∑ x ∈ range n, f (j + ((x + 1 : ℕ) : ZMod (2 * n + 1))) =
      ∑ i ∈ range n, f (j + 1 + (i : ZMod (2 * n + 1))) :=
    sum_congr rfl fun i _ => by congr 1; push_cast; ring
  have h2 : ∑ x ∈ range n, f (j + ((n + x + 1 : ℕ) : ZMod (2 * n + 1))) =
      ∑ i ∈ range n, f (j + 1 + (n : ZMod (2 * n + 1)) + (i : ZMod (2 * n + 1))) :=
    sum_congr rfl fun i _ => by congr 1; push_cast; ring
  rw [h1, h2]
  simp only [Nat.cast_zero, add_zero]
  abel

/-! ## Profiles -/

lemma sum_profile {d : ℕ} (P : Finset (Fin d → ZMod (2 * n + 1))) (i : Fin d) :
    ∑ j, profile P i j = P.card := by
  unfold profile
  rw [card_eq_sum_card_fiberwise (f := fun x => x i) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]

lemma sum_profile_window {d : ℕ} (P : Finset (Fin d → ZMod (2 * n + 1))) (i : Fin d)
    (W : Finset (ZMod (2 * n + 1))) :
    ∑ j ∈ W, profile P i j = (P.filter fun x => x i ∈ W).card := by
  rw [card_eq_sum_card_fiberwise (f := fun x => x i) (t := W)]
  · apply sum_congr rfl
    intro j hj
    unfold profile
    congr 1
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, rfl⟩; exact ⟨⟨hx, hj⟩, rfl⟩
    · rintro ⟨⟨hx, -⟩, h⟩; exact ⟨hx, h⟩
  · intro x hx
    exact (mem_filter.1 (mem_coe.1 hx)).2

/-! ## Lemma 9.5 -/

/-- Lemma 9.5, main part, for any `n ≥ 1`. -/
theorem window_bound (hn : 1 ≤ n) {d : ℕ} (P : Finset (Fin d → ZMod (2 * n + 1)))
    (hP : (strongPow (Cbar (2 * n + 1)) d).IsIndepSet (P : Set (Fin d → ZMod (2 * n + 1))))
    (m : ℕ) (i : Fin m → Fin d) (W : Fin m → Finset (ZMod (2 * n + 1)))
    (hi : Function.Injective i) (hW : ∀ l, IsWindow (2 * n + 1) (W l)) :
    (P.filter fun x => ∀ l, x (i l) ∈ W l).card ≤
      (strongPow (Cbar (2 * n + 1)) (d - m)).indepNum := by
  have hq : ((half (2 * n + 1) : ℕ) : ZMod (2 * n + 1)) ≠ 0 := by
    rw [half_odd]; exact natCast_half_ne_zero hn
  rw [isIndepSet_strongPow_Cbar_iff hq] at hP
  set S := P.filter fun x => ∀ l, x (i l) ∈ W l with hS
  -- the remaining coordinates
  set K : Finset (Fin d) := univ \ univ.image i with hK
  have hKcard : K.card = d - m := by
    rw [hK, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_image_of_injective _ hi, card_univ, Fintype.card_fin]
  let e : K ≃ Fin (d - m) := K.equivFinOfCardEq hKcard
  let π : (Fin d → ZMod (2 * n + 1)) → (Fin (d - m) → ZMod (2 * n + 1)) :=
    fun x t => x (e.symm t).1
  -- two distinct points of `S` are separated in a remaining coordinate
  have key : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ t, SepR (π x t) (π y t) := by
    intro x hx y hy hxy
    rw [hS, mem_filter] at hx hy
    obtain ⟨k, hk⟩ := hP x (mem_coe.2 hx.1) y (mem_coe.2 hy.1) hxy
    have hkK : k ∈ K := by
      rw [hK, mem_sdiff]
      refine ⟨mem_univ _, ?_⟩
      intro hk'
      obtain ⟨l, -, rfl⟩ := mem_image.1 hk'
      obtain ⟨t, ht⟩ := hW l
      have h1 := hx.2 l
      have h2 := hy.2 l
      rw [ht] at h1 h2
      exact not_sepR_of_mem_window h1 h2 hk
    refine ⟨e ⟨k, hkK⟩, ?_⟩
    simp only [π, Equiv.symm_apply_apply]
    exact hk
  have hinj : Set.InjOn π (S : Set (Fin d → ZMod (2 * n + 1))) := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨t, ht⟩ := key x hx y hy hne
    rw [hxy] at ht
    exact ne_of_sepR hq ht rfl
  have hind : (strongPow (Cbar (2 * n + 1)) (d - m)).IsIndepSet
      ((S.image π : Finset _) : Set (Fin (d - m) → ZMod (2 * n + 1))) := by
    rw [isIndepSet_strongPow_Cbar_iff hq]
    intro u hu v hv huv
    simp only [coe_image, Set.mem_image, mem_coe] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    have hxy : x ≠ y := fun h => huv (by rw [h])
    exact key x hx y hy hxy
  have := hind.card_le_indepNum
  rwa [card_image_of_injOn hinj] at this

theorem lemma_9_5 : Lemma_9_5 := by
  intro n hn d
  refine ⟨fun P hP => ⟨fun m i W hi hW => window_bound (by omega) P hP m i W hi hW, ?_⟩, ?_⟩
  · intro i W hW
    rw [sum_profile_window]
    have := window_bound (by omega) P hP 1 (fun _ => i) (fun _ => W)
      (fun a b _ => Subsingleton.elim a b) (fun _ => hW)
    simpa using this
  · intro hd
    obtain ⟨P, hP⟩ := (strongPow (Cbar (2 * n + 1)) d).exists_isNIndepSet_indepNum
    set α := (strongPow (Cbar (2 * n + 1)) (d - 1)).indepNum
    have hwin : ∀ t, ∑ j ∈ window (2 * n + 1) t, profile P ⟨0, hd⟩ j ≤ α := by
      intro t
      rw [sum_profile_window]
      have := window_bound (by omega) P hP.isIndepSet 1 (fun _ => ⟨0, hd⟩)
        (fun _ => window (2 * n + 1) t) (fun a b _ => Subsingleton.elim a b) (fun _ => ⟨t, rfl⟩)
      simpa using this
    have htot := sum_sum_window (n := n) (profile P ⟨0, hd⟩)
    rw [sum_profile, hP.card_eq] at htot
    have hle : n * (strongPow (Cbar (2 * n + 1)) d).indepNum ≤ (2 * n + 1) * α := by
      have h1 : ∑ t : ZMod (2 * n + 1), ∑ j ∈ window (2 * n + 1) t, profile P ⟨0, hd⟩ j ≤
          ∑ _t : ZMod (2 * n + 1), α := sum_le_sum fun t _ => hwin t
      rw [htot, sum_const, card_univ, ZMod.card, smul_eq_mul, smul_eq_mul] at h1
      exact h1
    rw [Nat.le_div_iff_mul_le (by omega)]
    linarith

/-! ## Lemma 9.6 -/

/-- The 2-subsets of `P` separated by coordinate `i`, the set counted by `sepPairs`.  (Stated for
general `q`, so that the decidability instance is the one of the definition of `sepPairs`.) -/
def sepPairsSet {q d : ℕ} (P : Finset (Fin d → ZMod q)) (i : Fin d) :
    Finset (Finset (Fin d → ZMod q)) :=
  (P.powersetCard 2).filter fun s => ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Separates i x y

lemma sepPairs_eq_card {q d : ℕ} (P : Finset (Fin d → ZMod q)) (i : Fin d) :
    sepPairs P i = (sepPairsSet P i).card := rfl

lemma mem_sepPairsSet {q d : ℕ} {P : Finset (Fin d → ZMod q)} {i : Fin d}
    {s : Finset (Fin d → ZMod q)} :
    s ∈ sepPairsSet P i ↔ s ∈ P.powersetCard 2 ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Separates i x y :=
  mem_filter

lemma two_set_pred_iff {d : ℕ} {i : Fin d} {x y : Fin d → ZMod (2 * n + 1)} (hxy : x ≠ y) :
    (∀ a ∈ ({x, y} : Finset _), ∀ b ∈ ({x, y} : Finset _), a ≠ b → Separates i a b) ↔
      Separates i x y := by
  constructor
  · intro h; exact h x (by simp) y (by simp) hxy
  · intro h a ha b hb hab
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact h
    · exact separates_comm.1 h
    · exact absurd rfl hab

theorem lemma_9_6 : Lemma_9_6 := by
  intro n hn d P hP
  have hq : ((half (2 * n + 1) : ℕ) : ZMod (2 * n + 1)) ≠ 0 := by
    rw [half_odd]; exact natCast_half_ne_zero (by omega)
  rw [isIndepSet_strongPow_Cbar_iff hq] at hP
  rw [← card_powersetCard]
  simp_rw [sepPairs_eq_card]
  calc (P.powersetCard 2).card ≤ (univ.biUnion fun i => sepPairsSet P i).card := by
        apply card_le_card
        intro s hs
        obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 hs
        obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hcard
        obtain ⟨i, hi⟩ := hP x (mem_coe.2 (hsub (by simp))) y (mem_coe.2 (hsub (by simp))) hxy
        exact mem_biUnion.2 ⟨i, mem_univ _, mem_sepPairsSet.2 ⟨hs, (two_set_pred_iff hxy).2 hi⟩⟩
    _ ≤ ∑ i, (sepPairsSet P i).card := card_biUnion_le

/-! ## The profile formula for `F_i` -/

theorem fact_F_profile : Fact_F_profile := by
  intro n hn d P i
  have hn0 : (n : ZMod (2 * n + 1)) ≠ 0 := natCast_half_ne_zero (by omega)
  have h2n : (n : ZMod (2 * n + 1)) + n ≠ 0 := by
    intro h
    have h1 : ((2 * n + 1 : ℕ) : ZMod (2 * n + 1)) = 0 := ZMod.natCast_self _
    push_cast at h1
    have : (1 : ZMod (2 * n + 1)) = 0 := by linear_combination h1 - h
    have h2 : ((1 : ℕ) : ZMod (2 * n + 1)) = ((0 : ℕ) : ZMod (2 * n + 1)) := by simpa using this
    rw [natCast_inj_of_lt (by omega) (by omega)] at h2
    omega
  -- ordered pairs `(x, y)` with `y_i = x_i + n`
  set T := (P ×ˢ P).filter fun p => p.2 i = p.1 i + (n : ZMod (2 * n + 1)) with hT
  have hTcard : T.card = ∑ j, profile P i j * profile P i (j + (n : ZMod (2 * n + 1))) := by
    rw [card_eq_sum_card_fiberwise (f := fun p => p.1 i) (t := univ)
      (fun _ _ => mem_coe.2 (mem_univ _))]
    apply sum_congr rfl
    intro j _
    unfold profile
    rw [← card_product]
    congr 1
    ext ⟨x, y⟩
    simp only [hT, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, h⟩, rfl⟩; exact ⟨⟨hx, rfl⟩, hy, h⟩
    · rintro ⟨⟨hx, rfl⟩, hy, h⟩; exact ⟨⟨⟨hx, hy⟩, h⟩, rfl⟩
  rw [← hTcard, sepPairs_eq_card]
  symm
  apply card_bij (fun p _ => ({p.1, p.2} : Finset (Fin d → ZMod (2 * n + 1))))
  · rintro ⟨x, y⟩ hp
    simp only [hT, mem_filter, mem_product] at hp
    obtain ⟨⟨hx, hy⟩, h⟩ := hp
    have hxy : x ≠ y := by
      rintro rfl
      exact hn0 (by simpa using h)
    rw [mem_sepPairsSet, mem_powersetCard]
    refine ⟨⟨?_, card_pair hxy⟩, (two_set_pred_iff hxy).2 ?_⟩
    · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    · rw [separates_iff_sepR, sepR_odd_iff, h]; right; ring
  · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' heq
    simp only [hT, mem_filter, mem_product] at hp hp'
    simp only at heq
    have hx : x ∈ ({x', y'} : Finset _) := by rw [← heq]; simp
    have hy : y ∈ ({x', y'} : Finset _) := by rw [← heq]; simp
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · -- x = x', y = x' : then y = x, impossible
      exfalso; exact hn0 (by have := hp.2; simpa using this)
    · rfl
    · exfalso
      apply h2n
      have h1 := hp.2
      have h2 := hp'.2
      linear_combination -h1 - h2
    · exfalso; exact hn0 (by have := hp.2; simpa using this)
  · intro s hs
    rw [mem_sepPairsSet, mem_powersetCard] at hs
    obtain ⟨⟨hsub, hcard⟩, hsep⟩ := hs
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hcard
    have hsep' := (two_set_pred_iff hxy).1 hsep
    rw [separates_iff_sepR, sepR_odd_iff] at hsep'
    have hx : x ∈ P := hsub (by simp)
    have hy : y ∈ P := hsub (by simp)
    rcases hsep' with h | h
    · refine ⟨(y, x), ?_, ?_⟩
      · simp only [hT, mem_filter, mem_product]
        exact ⟨⟨hy, hx⟩, by linear_combination h⟩
      · simp only; exact pair_comm y x
    · refine ⟨(x, y), ?_, rfl⟩
      simp only [hT, mem_filter, mem_product]
      exact ⟨⟨hx, hy⟩, by linear_combination -h⟩

end CapsetPaper.Shannon
