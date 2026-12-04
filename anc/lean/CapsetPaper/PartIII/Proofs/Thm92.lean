module

public import CapsetPaper.PartIII.Proofs.Completion

/-!
# Part III proofs: Theorem 9.2 from `Search4D`

The normalization of Section 9.4 (Steps 1-4), proved for `q = 2n+1`, a list of profile
representatives and the parameters of the search; then `q = 7, N = 18` (`Search4D_q7`) and
`q = 9, N = 17` (`Search4D_q9`).
-/

@[expose] public section

namespace CapsetPaper.Shannon

open SimpleGraph Finset

variable {n : ℕ}

lemma hq_odd (hn : 1 ≤ n) : ((half (2 * n + 1) : ℕ) : ZMod (2 * n + 1)) ≠ 0 := by
  rw [half_odd]; exact natCast_half_ne_zero hn

/-- The profiles of an independent `N`-set are admissible. -/
lemma admissible_of_indep (hn : 3 ≤ n) {N : ℕ} (P : Finset (Fin 4 → ZMod (2 * n + 1)))
    (hP : (strongPow (Cbar (2 * n + 1)) 4).IsIndepSet (P : Set (Fin 4 → ZMod (2 * n + 1))))
    (hcard : P.card = N) (k : Fin 4) : IsAdmissibleProfile (2 * n + 1) N (profile P k) := by
  refine ⟨by rw [sum_profile, hcard], fun t => ?_⟩
  have := (lemma_9_5 n hn 4).1 P hP |>.2 k _ ⟨t, rfl⟩
  have hα3 : (strongPow (Cbar (2 * n + 1)) 3).indepNum = 8 := (fact_alpha_small n hn).2.2
  simpa [hα3] using this

lemma symm_fixes {q : ℕ} {a : ZMod q → ℕ} {σ : Equiv.Perm (ZMod q)} (h : FixesProfile a σ)
    (j : ZMod q) : a (σ.symm j) = a j := by
  have := h (σ.symm j); rw [Equiv.apply_symm_apply] at this; exact this.symm

/-- Steps 1-4 of Section 9.4: an independent set of `N` points of `C̄_q^{⊠4}` yields a canonical
count matrix (for a pair of representatives `i ≤ j`) with a normalized completion. -/
theorem normalize (hn : 3 ≤ n) {N Emax : ℕ} (reps : List (List ℕ))
    (hclass : ∀ a : ZMod (2 * n + 1) → ℕ, IsAdmissibleProfile (2 * n + 1) N a →
      ∃ (i : Fin reps.length) (f : Bool) (r : ZMod (2 * n + 1)),
        a = profileOfList (2 * n + 1) (reps.get i) ∘ dihedral f r)
    (hE : ∀ e1 e2 : ℕ, 2 * e1 + 2 * e2 ≤ N * N - N → e1 ≤ Emax ∨ e2 ≤ Emax)
    (P : Finset (Fin 4 → ZMod (2 * n + 1)))
    (hP : (strongPow (Cbar (2 * n + 1)) 4).IsIndepSet (P : Set (Fin 4 → ZMod (2 * n + 1))))
    (hcard : P.card = N) (hN : 0 < N) :
    ∃ (i j : Fin reps.length) (M : CountMat (2 * n + 1)), i ≤ j ∧
      IsCanonicalCountMatrix (2 * n + 1) (profileOfList (2 * n + 1) (reps.get i))
        (profileOfList (2 * n + 1) (reps.get j)) Emax M ∧
      HasNormalizedCompletion (2 * n + 1) M (N - 16) (8 - (n - 1) * (N - 16)) 8 := by
  have hq := hq_odd (n := n) (by omega)
  set rep : Fin reps.length → ZMod (2 * n + 1) → ℕ := fun i => profileOfList (2 * n + 1) (reps.get i)
    with hrep
  -- Step 1
  have hcl : ∀ k : Fin 4, ∃ (i : Fin reps.length) (f : Bool) (r : ZMod (2 * n + 1)),
      profile P k = rep i ∘ dihedral f r := fun k => hclass _ (admissible_of_indep hn P hP hcard k)
  choose c fk rk hck using hcl
  set φ : Fin 4 → Equiv.Perm (ZMod (2 * n + 1)) := fun k => dihedral (fk k) (rk k) with hφ
  set P1 := P.image (mapPt φ) with hP1
  have hP1ind := indep_image hq (mapPt φ)
    (sep_mapPt (fun i a b => sepR_dihedral (fk i) (rk i) a b)) P hP
  have hP1card : P1.card = N := by rw [hP1, card_image_of_injective _ (mapPt_injective φ), hcard]
  have hP1prof : ∀ k j, profile P1 k j = rep (c k) j := by
    intro k j
    rw [hP1, profile_image_mapPt, hck k]
    simp only [Function.comp, hφ, Equiv.apply_symm_apply]
  -- Step 2
  set π : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3 with hπ
  have hπv : π 0 = 2 ∧ π 1 = 3 ∧ π 2 = 0 ∧ π 3 = 1 := by decide
  have hE01 := two_E_eq_OP hq P1
  have hE23 : 2 * nearPairCount (countMatrix (P1.image (permPt π))) = OPnear 2 3 P1 := by
    rw [two_E_eq_OP hq, OPnear_image 0 1 (permPt π) (permPt_injective π) 2 3 _ P1]
    intro x y
    simp only [permPt, hπv]
  have hsum := OP01_add_OP23_le hq P1 hP1ind
  rw [hP1card] at hsum
  obtain ⟨P2, hP2ind, hP2card, c', hP2prof, hP2E⟩ : ∃ P2 : Finset (Fin 4 → ZMod (2 * n + 1)),
      (strongPow (Cbar (2 * n + 1)) 4).IsIndepSet (P2 : Set _) ∧ P2.card = N ∧
      ∃ c' : Fin 4 → Fin reps.length, (∀ k j, profile P2 k j = rep (c' k) j) ∧
        nearPairCount (countMatrix P2) ≤ Emax := by
    rcases hE (nearPairCount (countMatrix P1)) (nearPairCount (countMatrix (P1.image (permPt π))))
      (by omega) with h | h
    · exact ⟨P1, hP1ind, hP1card, c, hP1prof, h⟩
    · refine ⟨P1.image (permPt π), indep_image hq _ (sep_permPt π) P1 hP1ind,
        by rw [card_image_of_injective _ (permPt_injective π), hP1card], fun k => c (π k),
        fun k j => by rw [profile_image_permPt, hP1prof], h⟩
  -- Step 3: order the classes
  obtain ⟨P3, hP3ind, hP3card, i, j, hij, hP3a, hP3b, hP3E⟩ : ∃ P3 : Finset (Fin 4 → ZMod (2 * n + 1)),
      (strongPow (Cbar (2 * n + 1)) 4).IsIndepSet (P3 : Set _) ∧ P3.card = N ∧
      ∃ i j : Fin reps.length, i ≤ j ∧ (∀ x, profile P3 0 x = rep i x) ∧
        (∀ x, profile P3 1 x = rep j x) ∧ nearPairCount (countMatrix P3) ≤ Emax := by
    by_cases h : c' 0 ≤ c' 1
    · exact ⟨P2, hP2ind, hP2card, c' 0, c' 1, h, hP2prof 0, hP2prof 1, hP2E⟩
    · push Not at h
      refine ⟨P2.image (permPt (Equiv.swap 0 1)), indep_image hq _ (sep_permPt _) P2 hP2ind,
        by rw [card_image_of_injective _ (permPt_injective _), hP2card], c' 1, c' 0, h.le,
        fun x => by rw [profile_image_permPt]; exact hP2prof _ x,
        fun x => by rw [profile_image_permPt]; exact hP2prof _ x, ?_⟩
      have e : 2 * nearPairCount (countMatrix (P2.image (permPt (Equiv.swap 0 1)))) =
          2 * nearPairCount (countMatrix P2) := by
        rw [two_E_eq_OP hq, two_E_eq_OP hq,
          OPnear_image 0 1 (permPt (Equiv.swap 0 1)) (permPt_injective _) 0 1 _ P2]
        intro x y
        simp only [permPt, Equiv.swap_apply_left, Equiv.swap_apply_right]
        tauto
      omega
  -- lexicographic minimality
  set a := rep i with ha
  set b := rep j with hb
  obtain ⟨g, hg, hlex⟩ := exists_lexMin a b (countMatrix P3)
  obtain ⟨t, f, r, f', r'⟩ := g
  obtain ⟨ht, hσ, hτ⟩ := hg
  simp only at ht hσ hτ
  set σ := dihedral f r with hσdef
  set τ := dihedral f' r' with hτdef
  set ψ : Fin 4 → Equiv.Perm (ZMod (2 * n + 1)) := ![σ, τ, 1, 1] with hψ
  have hψsep : ∀ k a b, SepR (ψ k a) (ψ k b) ↔ SepR a b := by
    intro k a b
    fin_cases k
    · exact sepR_dihedral f r a b
    · exact sepR_dihedral f' r' a b
    · exact Iff.rfl
    · exact Iff.rfl
  set Q := P3.image (mapPt ψ) with hQ
  have hQind := indep_image hq (mapPt ψ) (sep_mapPt hψsep) P3 hP3ind
  have hQcard : Q.card = N := by rw [hQ, card_image_of_injective _ (mapPt_injective ψ), hP3card]
  have hQcount : ∀ x y, countMatrix Q x y = countMatrix P3 (σ.symm x) (τ.symm y) := fun x y => by
    rw [hQ, countMatrix_image_mapPt]; rfl
  have hQE : 2 * nearPairCount (countMatrix Q) = 2 * nearPairCount (countMatrix P3) := by
    rw [two_E_eq_OP hq, two_E_eq_OP hq, hQ, OPnear_image 0 1 (mapPt ψ) (mapPt_injective ψ) 0 1 _ P3]
    intro x y
    simp only [mapPt, hψ, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [nearR_dihedral, nearR_dihedral]
  have hQa : ∀ x, profile Q 0 x = a x := fun x => by
    rw [hQ, profile_image_mapPt, hP3a]; exact symm_fixes hσ x
  have hQb : ∀ x, profile Q 1 x = b x := fun x => by
    rw [hQ, profile_image_mapPt, hP3b]; exact symm_fixes hτ x
  obtain ⟨P4, hP4ind, hP4card, hP4count, hP4row, hP4col, hP4E⟩ :
      ∃ P4 : Finset (Fin 4 → ZMod (2 * n + 1)),
      (strongPow (Cbar (2 * n + 1)) 4).IsIndepSet (P4 : Set _) ∧ P4.card = N ∧
      countMatrix P4 = actG (t, f, r, f', r') (countMatrix P3) ∧
      (∀ x, profile P4 0 x = a x) ∧ (∀ x, profile P4 1 x = b x) ∧
      nearPairCount (countMatrix P4) ≤ Emax := by
    cases t
    · refine ⟨Q, hQind, hQcard, ?_, hQa, hQb, by omega⟩
      funext x y
      rw [hQcount]; rfl
    · have hab := ht rfl
      refine ⟨Q.image (permPt (Equiv.swap 0 1)), indep_image hq _ (sep_permPt _) Q hQind,
        by rw [card_image_of_injective _ (permPt_injective _), hQcard], ?_, ?_, ?_, ?_⟩
      · funext x y
        rw [countMatrix_image_permPt_swap, hQcount]; rfl
      · intro x; rw [profile_image_permPt]; simp only [Equiv.swap_apply_left]; rw [hQb, ← hab]
      · intro x; rw [profile_image_permPt]; simp only [Equiv.swap_apply_right]; rw [hQa, hab]
      · have e : 2 * nearPairCount (countMatrix (Q.image (permPt (Equiv.swap 0 1)))) =
            2 * nearPairCount (countMatrix Q) := by
          rw [two_E_eq_OP hq, two_E_eq_OP hq,
            OPnear_image 0 1 (permPt (Equiv.swap 0 1)) (permPt_injective _) 0 1 _ Q]
          intro x y
          simp only [permPt, Equiv.swap_apply_left, Equiv.swap_apply_right]
          tauto
        omega
  -- the canonical count matrix
  refine ⟨i, j, countMatrix P4, hij, ⟨fun x => ?_, fun y => ?_, matWindowSum_le hn P4 hP4ind,
    hP4E, ?_⟩, ?_⟩
  · rw [countMatrix_row_sum, hP4row]
  · rw [countMatrix_col_sum, hP4col]
  · rw [hP4count]; exact hlex
  -- Step 4
  have hne : P4.Nonempty := card_pos.1 (by omega)
  obtain ⟨ρ, hρ, hnorm⟩ := exists_step4 (by omega) P4 hP4ind hne
  refine ⟨completionOf (P4.image (liftVal ρ)), ?_, hnorm⟩
  have hc := isCompletion_of_indep hn (P4.image (liftVal ρ)) (indep_liftVal hq hρ P4 hP4ind)
    (by rw [card_image_of_injective _ (liftVal_injective hρ), hP4card])
  rwa [countMatrix_liftVal hρ] at hc

/-- The upper bound of Theorem 9.2 from the search hypothesis. -/
theorem alpha4_lt_of_search (hn : 3 ≤ n) {N Emax : ℕ} (reps : List (List ℕ))
    (hclass : ∀ a : ZMod (2 * n + 1) → ℕ, IsAdmissibleProfile (2 * n + 1) N a →
      ∃ (i : Fin reps.length) (f : Bool) (r : ZMod (2 * n + 1)),
        a = profileOfList (2 * n + 1) (reps.get i) ∘ dihedral f r)
    (hE : ∀ e1 e2 : ℕ, 2 * e1 + 2 * e2 ≤ N * N - N → e1 ≤ Emax ∨ e2 ≤ Emax) (hN : 0 < N)
    (hsearch : ∀ i j : Fin reps.length, i ≤ j → ∀ M : CountMat (2 * n + 1),
      IsCanonicalCountMatrix (2 * n + 1) (profileOfList (2 * n + 1) (reps.get i))
        (profileOfList (2 * n + 1) (reps.get j)) Emax M →
      ¬ HasNormalizedCompletion (2 * n + 1) M (N - 16) (8 - (n - 1) * (N - 16)) 8) :
    (strongPow (Cbar (2 * n + 1)) 4).indepNum < N := by
  by_contra hge
  push Not at hge
  obtain ⟨P, hP, hcard⟩ := exists_indep_card (G := strongPow (Cbar (2 * n + 1)) 4) hge
  obtain ⟨i, j, M, hij, hcan, hcomp⟩ := normalize hn reps hclass hE P hP hcard hN
  exact hsearch i j hij M hcan hcomp

theorem thm_9_2_q7 : Thm_9_2_q7 := by
  intro h
  apply le_antisymm _ thm_9_2_lower.1
  have := alpha4_lt_of_search (n := 3) (N := 18) (Emax := 76) le_rfl reps7
    (fun a ha => step1_classify_q7 a ha) (by intro e1 e2 h; omega) (by norm_num) h
  exact Nat.lt_succ_iff.1 this

theorem thm_9_2_q9 : Thm_9_2_q9 := by
  intro h
  apply le_antisymm _ (thm_9_2_lower.2 4 le_rfl)
  have := alpha4_lt_of_search (n := 4) (N := 17) (Emax := 68) (by norm_num) reps9
    (fun a ha => step1_classify_q9 a ha) (by intro e1 e2 h; omega) (by norm_num) h
  exact Nat.lt_succ_iff.1 this

theorem thm_9_2 : Thm_9_2 := by
  rintro ⟨h7, h9⟩
  refine ⟨thm_9_2_q7 h7, fun n hn => ?_⟩
  rcases (show n = 4 ∨ 5 ≤ n by omega) with rfl | h5
  · exact thm_9_2_q9 h9
  · exact prop_9_7 n h5

theorem fact_fifth_power_upper : Fact_fifth_power_upper := by
  intro h
  obtain ⟨h7, h9⟩ := thm_9_2 h
  have a7 := alpha_succ_le (n := 3) le_rfl 4
  have a9 := alpha_succ_le (n := 4) (by norm_num) 4
  rw [h7] at a7
  rw [h9 4 le_rfl] at a9
  exact ⟨by simpa using a7, by simpa using a9⟩

end CapsetPaper.Shannon
