module

public import CapsetPaper.PartIII.Stars.Chain
public import CapsetPaper.PartIII.Stars.ZhuDefs

/-!
# Zhu's chain: expanding every side below `n`, then reducing every side to `n`

Text before Theorem 9.17: "Zhu's construction expands every side `a < n` into the sides `a + 1`
and `2a` … and then reduces all sides to `n` (by the map `D`)." For a family whose members all
have the same star set (`chain_expand`), the result is a skeleton of `B(n^K)` with
`K = ∑_i f_n(n_i)`, a family whose star sets have `∑_{i ∈ J} f_n(n_i)` elements, and, with `K₀`
coordinates and `|J|` stars at the start, `|κ'| · 2^{K₀ - |J|} = |κ| · 2^{K - |J'|}`. Each
expansion of a coordinate outside `J` doubles the family, and each expansion of a coordinate in
`J` adds a star (Lemma 9.15 (a)); the reductions change neither (Lemma 9.15 (b)).
-/

@[expose] public section

namespace CapsetPaper.Shannon

open Finset

/-! ## `f_n` -/

theorem zhuF_of_le {n a : ℕ} (h : n ≤ a) : zhuF n a = 1 := by
  rw [zhuF, ite_eq_left h]

theorem zhuF_rec {n a : ℕ} (h1 : 1 ≤ a) (h2 : a < n) :
    zhuF n a = zhuF n (a + 1) + zhuF n (2 * a) := by
  rw [zhuF, ite_eq_right (by omega : ¬ n ≤ a), ite_eq_right (by omega : ¬ a = 0)]

theorem zhuF_pos (n : ℕ) : ∀ a, 1 ≤ a → 1 ≤ zhuF n a := by
  suffices h : ∀ k a, n - a = k → 1 ≤ a → 1 ≤ zhuF n a from fun a ha => h _ a rfl ha
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a hk ha
    by_cases hna : n ≤ a
    · rw [zhuF_of_le hna]
    · rw [zhuF_rec ha (by omega)]
      have := ih (n - (a + 1)) (by omega) (a + 1) rfl (by omega)
      omega

/-! ## Families -/

theorem IsCompatFamily.comp {ι κ κ' : Type} {ns : ι → ℕ} {S : Finset (ι → ℤ)}
    {P : κ → Finset (ι → ℤ)} {J : κ → Finset ι} (hF : IsCompatFamily ns S P J) (g : κ' → κ)
    (hg : Function.Injective g) : IsCompatFamily ns S (P ∘ g) (J ∘ g) :=
  ⟨fun k => hF.1 (g k), fun _ _ hkl => hF.2.1 _ _ (hg.ne hkl),
    fun _ _ hkl => hF.2.2 _ _ (hg.ne hkl)⟩

section Sums

variable {ι : Type} [DecidableEq ι]

theorem sum_expCoord [Fintype ι] (j : ι) (h : ExpCoord j → ℕ) :
    ∑ i₁, h i₁ = ∑ i : {i : ι // i ≠ j}, h (Sum.inl i) + h (Sum.inr 0) + h (Sum.inr 1) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  ring

theorem sum_expStars (j : ι) (J : Finset ι) (g : ι → ℕ) (h : ExpCoord j → ℕ)
    (hl : ∀ i : {i : ι // i ≠ j}, h (Sum.inl i) = g i) (hj : j ∈ J → h (Sum.inr 0) + h (Sum.inr 1) = g j) :
    ∑ i₁ ∈ expStars j J, h i₁ = ∑ i ∈ J, g i := by
  unfold expStars
  have hsub : ∑ i ∈ (J.subtype (· ≠ j)).map Function.Embedding.inl, h i =
      ∑ i ∈ J.filter (· ≠ j), g i := by
    rw [Finset.sum_map]
    trans ∑ i ∈ J.subtype (· ≠ j), g i.1
    · exact Finset.sum_congr rfl fun i _ => hl i
    · exact Finset.sum_subtype_eq_sum_filter (fun i => g i)
  split_ifs with hJ
  · rw [Finset.sum_union, hsub, Finset.sum_pair (by simp), hj hJ,
      Finset.filter_ne' J j, Finset.sum_erase_add _ _ hJ]
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
    simp at hz'
  · rw [Finset.union_empty, hsub]
    congr 1
    apply Finset.filter_true_of_mem
    intro x hx hxj
    exact hJ (hxj ▸ hx)

end Sums

/-! ## Reducing every side to `n` -/

theorem chain_reduce {n : ℕ} (hn : 1 ≤ n) : ∀ (μ : ℕ) {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (ns : ι → ℕ) (S : Finset (ι → ℤ)) (P : κ → Finset (ι → ℤ)) (J : κ → Finset ι),
    ∑ i, (ns i - n) = μ → (∀ i, n ≤ ns i) → IsSkelOn ns S → IsCompatFamily ns S P J →
    ∃ (S' : Finset (ι → ℤ)) (P' : κ → Finset (ι → ℤ)),
      IsSkelOn (fun _ => n) S' ∧ IsCompatFamily (fun _ => n) S' P' J := by
  intro μ
  induction μ with
  | zero =>
    intro ι κ _ _ ns S P J hμ hge hS hF
    have hns : ns = fun _ => n := by
      funext i
      have h0 := (Finset.sum_eq_zero_iff.mp hμ) i (Finset.mem_univ i)
      have := hge i
      omega
    subst hns
    exact ⟨S, P, hS, hF⟩
  | succ μ ih =>
    intro ι κ _ _ ns S P J hμ hge hS hF
    obtain ⟨j, hj⟩ : ∃ j, n < ns j := by
      by_contra hcon
      push Not at hcon
      have h0 : ∑ i, (ns i - n) = 0 :=
        Finset.sum_eq_zero (fun i _ => by have := hcon i; omega)
      omega
    have h2 : 2 ≤ ns j := by omega
    refine ih (redSides ns j) (S.image (redPt ns j)) (fun k => (P k).image (redPt ns j)) J ?_ ?_
      (redSet_isSkel h2 hS) (redFam_compat h2 hS hF)
    · have e1 := Fintype.sum_eq_add_sum_subtype_ne (fun i => ns i - n) j
      have e2 := Fintype.sum_eq_add_sum_subtype_ne (fun i => redSides ns j i - n) j
      have e3 : ∑ i : {i : ι // i ≠ j}, (redSides ns j i.1 - n) =
          ∑ i : {i : ι // i ≠ j}, (ns i.1 - n) :=
        Finset.sum_congr rfl (fun i _ => by rw [redSides_ne ns i.2])
      rw [redSides_self] at e2
      omega
    · intro i
      by_cases hij : i = j
      · rw [hij, redSides_self]
        omega
      · rw [redSides_ne ns hij]
        exact hge i

/-! ## Expanding every side below `n` -/

theorem chain_expand {n : ℕ} (hn : 1 ≤ n) : ∀ (μ : ℕ) {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (ns : ι → ℕ) (S : Finset (ι → ℤ)) (P : κ → Finset (ι → ℤ)) (J : Finset ι),
    ∑ i, (zhuF n (ns i) - 1) = μ → (∀ i, 1 ≤ ns i) → IsSkelOn ns S →
    IsCompatFamily ns S P (fun _ => J) →
    ∃ (ι' κ' : Type) (_ : Fintype ι') (_ : DecidableEq ι') (_ : Fintype κ')
      (S' : Finset (ι' → ℤ)) (P' : κ' → Finset (ι' → ℤ)) (J' : Finset ι'),
      IsSkelOn (fun _ => n) S' ∧ IsCompatFamily (fun _ => n) S' P' (fun _ => J') ∧
      Fintype.card ι' = ∑ i, zhuF n (ns i) ∧ J'.card = ∑ i ∈ J, zhuF n (ns i) ∧
      Fintype.card κ' * 2 ^ (Fintype.card ι - J.card) =
        Fintype.card κ * 2 ^ (Fintype.card ι' - J'.card) := by
  intro μ
  induction μ using Nat.strong_induction_on with
  | _ μ ih =>
    intro ι κ _ _ _ ns S P J hμ hpos hS hF
    by_cases hall : ∀ i, n ≤ ns i
    · -- every side is at least `n`: reduce
      obtain ⟨S', P', hS', hF'⟩ := chain_reduce hn _ ns S P (fun _ => J) rfl hall hS hF
      refine ⟨ι, κ, inferInstance, inferInstance, inferInstance, S', P', J, hS', hF', ?_, ?_, rfl⟩
      · rw [Finset.card_univ.symm, Finset.card_eq_sum_ones]
        exact Finset.sum_congr rfl fun i _ => (zhuF_of_le (hall i)).symm
      · rw [Finset.card_eq_sum_ones]
        exact Finset.sum_congr rfl fun i _ => (zhuF_of_le (hall i)).symm
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have ha1 := hpos j
      have hrec := zhuF_rec ha1 hj
      have hf1 := zhuF_pos n (ns j + 1) (by omega)
      have hf2 := zhuF_pos n (2 * ns j) (by omega)
      -- the new measure
      have e1 := Fintype.sum_eq_add_sum_subtype_ne (fun i => zhuF n (ns i) - 1) j
      have e2 := sum_expCoord j (fun i₁ => zhuF n (expSides ns j i₁) - 1)
      simp only [expSides_inl, expSides_inr0, expSides_inr1] at e1 e2
      have hμ' : ∑ i₁, (zhuF n (expSides ns j i₁) - 1) < μ := by omega
      have hpos' : ∀ i₁, 1 ≤ expSides ns j i₁ := by
        intro i₁
        rcases i₁ with i | s
        · exact hpos i
        · fin_cases s
          · show 1 ≤ ns j + 1
            omega
          · show 1 ≤ 2 * ns j
            omega
      -- the totals
      have tot := sum_expCoord j (fun i₁ => zhuF n (expSides ns j i₁))
      simp only [expSides_inl, expSides_inr0, expSides_inr1] at tot
      have tot0 := Fintype.sum_eq_add_sum_subtype_ne (fun i => zhuF n (ns i)) j
      have htot : ∑ i₁, zhuF n (expSides ns j i₁) = ∑ i, zhuF n (ns i) := by
        rw [tot, tot0, hrec]
        ring
      have hstar : ∑ i₁ ∈ expStars j J, zhuF n (expSides ns j i₁) = ∑ i ∈ J, zhuF n (ns i) :=
        sum_expStars j J (fun i => zhuF n (ns i)) _ (fun i => rfl)
          (fun _ => by rw [expSides_inr0, expSides_inr1, hrec])
      have hcardι := card_expCoord j
      have hJle : J.card ≤ Fintype.card ι := by
        rw [← Finset.card_univ]
        exact Finset.card_le_univ J
      by_cases hjJ : j ∈ J
      · -- `j` is a star coordinate: one image per pattern, one more star
        have hF1 : IsCompatFamily (expSides ns j) (expSet j S) (fun k => expSet j (P k))
            (fun _ => expStars j J) :=
          (expFam_compat j hF).comp (fun k : κ => (Sum.inr ⟨k, hjJ⟩ : ExpIdx (fun _ => J) j))
            (fun k l h => by simpa using h)
        obtain ⟨ι', κ', i1, i2, i3, S', P', J', hS', hF', hc1, hc2, hc3⟩ :=
          ih _ hμ' (expSides ns j) (expSet j S) (fun k => expSet j (P k)) (expStars j J) rfl
            hpos' (expSet_isSkel j hS) hF1
        refine ⟨ι', κ', i1, i2, i3, S', P', J', hS', hF', by rw [hc1, htot],
          by rw [hc2, hstar], ?_⟩
        rw [← hc3, hcardι, card_expStars_of_mem hjJ]
        congr 2
        omega
      · -- `j` is not a star coordinate: two images per pattern
        have hF1 : IsCompatFamily (expSides ns j) (expSet j S)
            (fun kb : κ × Bool => (P kb.1).image (expPt j kb.2)) (fun _ => expStars j J) :=
          (expFam_compat j hF).comp
            (fun kb : κ × Bool => (Sum.inl (⟨kb.1, hjJ⟩, kb.2) : ExpIdx (fun _ => J) j))
            (fun a b h => by
              simp only [Sum.inl.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
              exact Prod.ext h.1 h.2)
        obtain ⟨ι', κ', i1, i2, i3, S', P', J', hS', hF', hc1, hc2, hc3⟩ :=
          ih _ hμ' (expSides ns j) (expSet j S) (fun kb : κ × Bool => (P kb.1).image (expPt j kb.2))
            (expStars j J) rfl hpos' (expSet_isSkel j hS) hF1
        refine ⟨ι', κ', i1, i2, i3, S', P', J', hS', hF', by rw [hc1, htot],
          by rw [hc2, hstar], ?_⟩
        rw [hcardι, card_expStars_of_notMem hjJ, Fintype.card_prod, Fintype.card_bool] at hc3
        have e : Fintype.card ι + 1 - J.card = (Fintype.card ι - J.card) + 1 := by omega
        rw [e, pow_succ] at hc3
        have h2 : (0 : ℕ) < 2 := by norm_num
        nlinarith [hc3]

end CapsetPaper.Shannon
