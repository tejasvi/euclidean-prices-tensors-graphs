module

public import CapsetPaper.PartIII.Proofs.Window

/-!
# Part III proofs: small independence numbers, the counting proof of Proposition 9.7, and the
lower bounds of Theorem 9.2

* `α_d ≥ 2^d` (the product of pairs `{0, n}`), and from Lemma 9.5:
  `α_1 ≤ 2` (`n ≥ 2`), `α_2 ≤ 4` (`n ≥ 3`), `α_3 ≤ 8` (`n ≥ 5`), `α_4 ≤ 16` (`n ≥ 9`).
* The weighted Mantel inequality on the cycle `j ~ j + n` of `Z_{2n+1}` (the special case of the
  Motzkin-Straus theorem used in the paper), proved by Cauchy-Schwarz.
* Proposition 9.7 and `Thm_9_2_lower`.
-/

@[expose] public section

namespace CapsetPaper.Shannon

open SimpleGraph Finset

variable {n : ℕ}

/-! ## `α_d ≥ 2^d` -/

/-- The product set `{0, n}^d`. -/
def pairPow (n d : ℕ) : Finset (Fin d → ZMod (2 * n + 1)) :=
  (univ : Finset (Fin d → Fin 2)).image fun b i => if b i = 0 then 0 else (n : ZMod (2 * n + 1))

lemma pairPow_sep {d : ℕ} {b b' : Fin d → Fin 2} (h : b ≠ b') :
    ∃ i, SepR ((fun i => if b i = 0 then 0 else (n : ZMod (2 * n + 1))) i)
      ((fun i => if b' i = 0 then 0 else (n : ZMod (2 * n + 1))) i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine ⟨i, ?_⟩
  rw [sepR_odd_iff]
  have hb : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  rcases hb (b i) with h1 | h1 <;> rcases hb (b' i) with h2 | h2
  · exact absurd (h1.trans h2.symm) hi
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (h1.trans h2.symm) hi

lemma pairPow_card (hn : 1 ≤ n) (d : ℕ) : (pairPow n d).card = 2 ^ d := by
  unfold pairPow
  rw [card_image_of_injective, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  intro b b' hbb
  by_contra hne
  obtain ⟨i, hi⟩ := pairPow_sep hne
  exact ne_of_sepR (by rw [half_odd]; exact natCast_half_ne_zero hn) hi (congrFun hbb i)

lemma pairPow_indep (hn : 1 ≤ n) (d : ℕ) :
    (strongPow (Cbar (2 * n + 1)) d).IsIndepSet ((pairPow n d : Finset _) : Set _) := by
  rw [isIndepSet_strongPow_Cbar_iff (by rw [half_odd]; exact natCast_half_ne_zero hn)]
  intro x hx y hy hxy
  simp only [pairPow, coe_image, coe_univ, Set.image_univ, Set.mem_range] at hx hy
  obtain ⟨b, rfl⟩ := hx
  obtain ⟨b', rfl⟩ := hy
  exact pairPow_sep fun h => hxy (by rw [h])

theorem two_pow_le_alpha (hn : 1 ≤ n) (d : ℕ) :
    2 ^ d ≤ (strongPow (Cbar (2 * n + 1)) d).indepNum := by
  have := (pairPow_indep hn d).card_le_indepNum
  rwa [pairPow_card hn] at this

/-! ## Upper bounds from Lemma 9.5 -/

lemma alpha_zero_le (q : ℕ) : (strongPow (Cbar q) 0).indepNum ≤ 1 := by
  have := indepNum_le_natCard (strongPow (Cbar q) 0)
  simpa using this

lemma alpha_succ_le (hn : 3 ≤ n) (d : ℕ) :
    (strongPow (Cbar (2 * n + 1)) (d + 1)).indepNum ≤
      (strongPow (Cbar (2 * n + 1)) d).indepNum * (2 * n + 1) / n := by
  have := (lemma_9_5 n hn (d + 1)).2 (by omega)
  simpa using this

lemma div_le_of_lt_mul' {a c : ℕ} (hn : 0 < n) (h : a < (c + 1) * n) : a / n ≤ c :=
  Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hn).2 h)

lemma alpha1_le (hn : 3 ≤ n) : (strongPow (Cbar (2 * n + 1)) 1).indepNum ≤ 2 := by
  refine le_trans (alpha_succ_le hn 0) (div_le_of_lt_mul' (by omega) ?_)
  have := alpha_zero_le (2 * n + 1)
  nlinarith

lemma alpha2_le (hn : 3 ≤ n) : (strongPow (Cbar (2 * n + 1)) 2).indepNum ≤ 4 := by
  refine le_trans (alpha_succ_le hn 1) (div_le_of_lt_mul' (by omega) ?_)
  have := alpha1_le hn
  nlinarith

lemma alpha3_le (hn : 5 ≤ n) : (strongPow (Cbar (2 * n + 1)) 3).indepNum ≤ 8 := by
  refine le_trans (alpha_succ_le (by omega) 2) (div_le_of_lt_mul' (by omega) ?_)
  have := alpha2_le (n := n) (by omega)
  nlinarith

lemma alpha4_le (hn : 9 ≤ n) : (strongPow (Cbar (2 * n + 1)) 4).indepNum ≤ 16 := by
  refine le_trans (alpha_succ_le (by omega) 3) (div_le_of_lt_mul' (by omega) ?_)
  have := alpha3_le (n := n) (by omega)
  nlinarith

/-! ## The weighted Mantel inequality on the cycle `j ~ j + n` -/

/-- For `n ≥ 2` and nonnegative weights `e` on `Z_{2n+1}`:
`4 ∑_j e_j e_{j+n} ≤ (∑_j e_j)²`.  (The graph `j ~ j+n` is a cycle of length `2n+1 ≥ 5`, which
has no triangles; this is the case of the Motzkin-Straus theorem used in Proposition 9.7.) -/
theorem cycle_mantel (hn : 2 ≤ n) (e : ZMod (2 * n + 1) → ℝ) (he : ∀ j, 0 ≤ e j) :
    4 * ∑ j, e j * e (j + n) ≤ (∑ j, e j) ^ 2 := by
  set S := ∑ j, e j with hS
  set F := ∑ j, e j * e (j + n) with hF
  set N : ZMod (2 * n + 1) → ℝ := fun j => e (j + n) + e (j - n) with hN
  have hshift : ∀ g : ZMod (2 * n + 1) → ℝ, ∑ j, g (j + n) = ∑ j, g j := fun g =>
    Fintype.sum_equiv (Equiv.addRight (n : ZMod (2 * n + 1))) _ _ (fun _ => rfl)
  -- `∑ e_j N_j = 2F`
  have h1 : ∑ j, e j * N j = 2 * F := by
    have : ∑ j, e j * e (j - n) = F := by
      rw [← hshift (fun j => e j * e (j - n))]
      simp only [add_sub_cancel_right]
      rw [hF]; apply sum_congr rfl; intro j _; ring
    simp only [hN, mul_add, sum_add_distrib, this, hF]; ring
  -- `∑ e_j N_j² = ∑ e_j e_{j+n} (N_j + N_{j+n})`
  have h2 : ∑ j, e j * N j ^ 2 = ∑ j, e j * e (j + n) * (N j + N (j + n)) := by
    have : ∑ j, e j * N j * e (j - n) = ∑ j, e (j + n) * N (j + n) * e j := by
      rw [← hshift (fun j => e j * N j * e (j - n))]
      simp only [add_sub_cancel_right]
    calc ∑ j, e j * N j ^ 2 = ∑ j, e j * N j * e (j + n) + ∑ j, e j * N j * e (j - n) := by
          rw [← sum_add_distrib]; apply sum_congr rfl; intro j _; simp only [hN]; ring
      _ = ∑ j, e j * e (j + n) * (N j + N (j + n)) := by
          rw [this, ← sum_add_distrib]; apply sum_congr rfl; intro j _; ring
  -- `N_j + N_{j+n} ≤ S`: four distinct residues
  have hq : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * n → (k : ZMod (2 * n + 1)) ≠ 0 := by
    intro k hk1 hk2 h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by omega) h
    omega
  have h3n : (3 * n : ℕ) = (2 * n + 1 : ℕ) + (n - 1) := by omega
  have hNS : ∀ j, N j + N (j + n) ≤ S := by
    intro j
    set T : Finset (ZMod (2 * n + 1)) := {j - n, j, j + n, j + n + n} with hT
    have hsub : N j + N (j + n) = ∑ x ∈ T, e x := by
      have n1 : j - n ≠ j := by
        intro h; apply hq n (by omega) (by omega); linear_combination -h
      have n2 : j - n ≠ j + n := by
        intro h; apply hq (2 * n) (by omega) (by omega); push_cast; linear_combination -h
      have n3 : j - n ≠ j + n + n := by
        intro h
        apply hq (n - 1) (by omega) (by omega)
        have : ((3 * n : ℕ) : ZMod (2 * n + 1)) = 0 := by push_cast; linear_combination -h
        rw [h3n, Nat.cast_add, ZMod.natCast_self, zero_add] at this
        exact this
      have n4 : j ≠ j + n := by
        intro h; apply hq n (by omega) (by omega); linear_combination -h
      have n5 : j ≠ j + n + n := by
        intro h; apply hq (2 * n) (by omega) (by omega); push_cast; linear_combination -h
      have n6 : j + n ≠ j + n + n := by
        intro h; apply hq n (by omega) (by omega); linear_combination -h
      rw [hT, sum_insert (by simp [n1, n2, n3]), sum_insert (by simp [n4, n5]),
        sum_insert (by simp [n6]), sum_singleton]
      simp only [hN, add_sub_cancel_right]
      ring
    rw [hsub, hS]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => he x
  have hF0 : 0 ≤ F := sum_nonneg fun j _ => mul_nonneg (he j) (he _)
  have hS0 : 0 ≤ S := sum_nonneg fun j _ => he j
  have h2' : ∑ j, e j * N j ^ 2 ≤ S * F := by
    rw [h2, hF, mul_sum]
    apply sum_le_sum
    intro j _
    have := hNS j
    have hp : 0 ≤ e j * e (j + n) := mul_nonneg (he j) (he _)
    nlinarith
  -- Cauchy-Schwarz
  have hcs : (∑ j, e j * N j) ^ 2 ≤ (∑ j, e j) * ∑ j, e j * N j ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun j _ => he j)
      (fun j _ => mul_nonneg (he j) (sq_nonneg _)) (fun j _ => by ring_nf; rfl)
  rw [h1, ← hS] at hcs
  have h4 : 4 * F ^ 2 ≤ S ^ 2 * F := by nlinarith
  rcases hF0.lt_or_eq with hpos | hzero
  · have := le_of_mul_le_mul_right (a := F) (by nlinarith) hpos
    nlinarith
  · rw [← hzero]; nlinarith

/-! ## Proposition 9.7 -/

/-- A subset of an independent set is independent. -/
lemma indep_of_subset {V : Type*} {G : SimpleGraph V} {s t : Set V} (h : G.IsIndepSet t)
    (hst : s ⊆ t) : G.IsIndepSet s :=
  h.mono hst

/-- If `α(G) ≥ m` then there is an independent set with exactly `m` vertices. -/
lemma exists_indep_card {V : Type*} [Finite V] {G : SimpleGraph V} {m : ℕ}
    (hm : m ≤ G.indepNum) : ∃ P : Finset V, G.IsIndepSet (P : Set V) ∧ P.card = m := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨t, hts, htc⟩ := exists_subset_card_eq (hs.card_eq ▸ hm : m ≤ s.card)
  exact ⟨t, hs.isIndepSet.mono (coe_subset.2 hts), htc⟩

/-- For `5 ≤ n ≤ 8`, every coordinate of a 17-point independent set of `C̄_{2n+1}^{⊠4}` separates
at most 32 pairs. -/
lemma sepPairs_le_32 (hn5 : 5 ≤ n) (hn8 : n ≤ 8) (P : Finset (Fin 4 → ZMod (2 * n + 1)))
    (hP : (strongPow (Cbar (2 * n + 1)) 4).IsIndepSet (P : Set (Fin 4 → ZMod (2 * n + 1))))
    (hcard : P.card = 17) (i : Fin 4) : sepPairs P i ≤ 32 := by
  have hα3 := alpha3_le (n := n) hn5
  -- window sums at most 8
  have hwin : ∀ t, ∑ j ∈ window (2 * n + 1) t, profile P i j ≤ 8 := by
    intro t
    have := (lemma_9_5 n (by omega) 4).1 P hP |>.2 i _ ⟨t, rfl⟩
    exact le_trans this hα3
  -- every profile entry is at least 1
  have hge : ∀ j, 1 ≤ profile P i j := by
    intro j
    have h := sum_eq_add_windows (profile P i) j
    rw [sum_profile, hcard] at h
    have := hwin (j + 1)
    have := hwin (j + 1 + n)
    omega
  -- the real-valued computation
  set a : ZMod (2 * n + 1) → ℝ := fun j => (profile P i j : ℝ) with ha
  set e : ZMod (2 * n + 1) → ℝ := fun j => a j - 1 with he
  have he0 : ∀ j, 0 ≤ e j := by
    intro j; simp only [he, ha, sub_nonneg]; exact_mod_cast hge j
  have hsum_a : ∑ j, a j = 17 := by
    simp only [ha]; rw [← Nat.cast_sum, sum_profile, hcard]; norm_num
  have hsum_e : ∑ j, e j = 16 - 2 * n := by
    simp only [he, sum_sub_distrib, hsum_a, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    push_cast; ring
  have hshift : ∑ j, e (j + n) = ∑ j, e j :=
    Fintype.sum_equiv (Equiv.addRight (n : ZMod (2 * n + 1))) _ _ (fun _ => rfl)
  have hM := cycle_mantel (by omega) e he0
  have hF : (sepPairs P i : ℝ) = ∑ j, a j * a (j + n) := by
    rw [fact_F_profile n (by omega) 4 P i]; push_cast; rfl
  have hexp : ∑ j, a j * a (j + n) =
      (2 * n + 1 : ℝ) + ∑ j, e j + ∑ j, e (j + n) + ∑ j, e j * e (j + n) := by
    have : ∀ j, a j * a (j + n) = 1 + e j + e (j + n) + e j * e (j + n) := by
      intro j; simp only [he]; ring
    simp only [this, sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    push_cast; ring
  rw [hshift, hsum_e] at hexp
  rw [hsum_e] at hM
  have hn5' : (5 : ℝ) ≤ n := by exact_mod_cast hn5
  have hn8' : (n : ℝ) ≤ 8 := by exact_mod_cast hn8
  have key : (sepPairs P i : ℝ) ≤ 32 := by
    rw [hF, hexp]
    nlinarith
  exact_mod_cast key

theorem prop_9_7 : Prop_9_7 := by
  intro n hn
  apply le_antisymm _ (two_pow_le_alpha (by omega) 4)
  by_cases h9 : 9 ≤ n
  · exact alpha4_le h9
  · by_contra hlt
    push Not at hlt
    obtain ⟨P, hP, hcard⟩ := exists_indep_card (G := strongPow (Cbar (2 * n + 1)) 4) hlt
    have h6 := lemma_9_6 n (by omega) 4 P hP
    rw [hcard] at h6
    have hle : ∑ i : Fin 4, sepPairs P i ≤ ∑ _i : Fin 4, 32 :=
      sum_le_sum fun i _ => sepPairs_le_32 (by omega) (by omega) P hP hcard i
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle
    have h136 : (2 ^ 4).succ.choose 2 = 136 := by decide
    omega

/-! ## Lower bounds of Theorem 9.2 -/

/-- The 17-point independent set of `C̄₇^{⊠4}` of the ancillary file
`shannon/packings/c7bar_d4_17.txt` (paper's labeling). -/
def set17 : Fin 17 → Fin 4 → ZMod 7 :=
  ![![6, 5, 5, 4], ![1, 4, 6, 0], ![3, 0, 4, 1], ![3, 0, 4, 4], ![3, 0, 0, 4], ![6, 2, 5, 3],
    ![6, 2, 2, 2], ![4, 3, 6, 0], ![5, 6, 0, 1], ![5, 4, 2, 5], ![0, 1, 4, 6], ![0, 1, 1, 5],
    ![2, 4, 0, 4], ![2, 0, 0, 1], ![2, 4, 4, 4], ![0, 5, 3, 1], ![3, 3, 2, 1]]

lemma set17_check : ∀ a b : Fin 17, a ≠ b → ∃ i : Fin 4, SepR (set17 a i) (set17 b i) := by
  unfold SepR half
  decide

lemma le_alpha_C7_pow4 : 17 ≤ (strongPow (Cbar 7) 4).indepNum := by
  have hinj : Function.Injective set17 := by
    intro a b h
    by_contra hne
    obtain ⟨i, hi⟩ := set17_check a b hne
    rw [h] at hi
    exact ne_of_sepR (by decide) hi rfl
  have hind : (strongPow (Cbar 7) 4).IsIndepSet ((univ.image set17 : Finset _) : Set _) := by
    rw [isIndepSet_strongPow_Cbar_iff (by decide)]
    intro x hx y hy hxy
    simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact set17_check a b fun h => hxy (by rw [h])
  have := hind.card_le_indepNum
  rwa [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this

theorem thm_9_2_lower : Thm_9_2_lower :=
  ⟨le_alpha_C7_pow4, fun n hn => two_pow_le_alpha (by omega) 4⟩

/-! ## `α_3 = 8` for `q = 9` without the Lovász number, and the small values -/

/-- `α(C̄₉^{⊠3}) ≤ 8`: in a 9-point independent set every profile entry is forced to `1`
(`≥ 9 - 2·4` and `≤ 4 - 3·1`), so `F_i = 9` and `∑ F_i = 27 < 36 = C(9,2)`, contradicting
Lemma 9.6. -/
theorem alpha3_le_q9 : (strongPow (Cbar (2 * 4 + 1)) 3).indepNum ≤ 8 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨P, hP, hcard⟩ := exists_indep_card (G := strongPow (Cbar (2 * 4 + 1)) 3) hlt
  have hα2 := alpha2_le (n := 4) (by norm_num)
  have hF : ∀ i : Fin 3, sepPairs P i = 9 := by
    intro i
    have hwin : ∀ t, ∑ j ∈ window (2 * 4 + 1) t, profile P i j ≤ 4 := by
      intro t
      have := (lemma_9_5 4 (by norm_num) 3).1 P hP |>.2 i _ ⟨t, rfl⟩
      exact le_trans this hα2
    have hge : ∀ j, 1 ≤ profile P i j := by
      intro j
      have h := sum_eq_add_windows (profile P i) j
      rw [sum_profile, hcard] at h
      have := hwin (j + 1)
      have := hwin (j + 1 + (4 : ℕ))
      omega
    have hle : ∀ j, profile P i j ≤ 1 := by
      intro j
      have h := hwin j
      rw [sum_window, sum_range_succ'] at h
      have h3 : 3 ≤ ∑ x ∈ range 3, profile P i (j + ((x + 1 : ℕ) : ZMod (2 * 4 + 1))) := by
        calc 3 = ∑ _x ∈ range 3, 1 := by simp
          _ ≤ _ := sum_le_sum fun x _ => hge _
      simp only [Nat.cast_zero, add_zero] at h
      omega
    have hone : ∀ j, profile P i j = 1 := fun j => le_antisymm (hle j) (hge j)
    rw [fact_F_profile 4 (by norm_num) 3 P i]
    simp only [hone, mul_one, sum_const, card_univ, ZMod.card, smul_eq_mul]
  have h6 := lemma_9_6 4 (by norm_num) 3 P hP
  rw [hcard] at h6
  simp only [hF, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h6
  have : (Nat.succ 8).choose 2 = 36 := by decide
  omega

/-- `α_1 = 2`, `α_2 = 4` for `n ≥ 3`, and `α_3 = 8` for `n ≥ 4`. -/
theorem alpha_small_of_ge4 (hn : 4 ≤ n) :
    (strongPow (Cbar (2 * n + 1)) 1).indepNum = 2 ∧
    (strongPow (Cbar (2 * n + 1)) 2).indepNum = 4 ∧
    (strongPow (Cbar (2 * n + 1)) 3).indepNum = 8 := by
  refine ⟨le_antisymm (alpha1_le (by omega)) (two_pow_le_alpha (by omega) 1),
    le_antisymm (alpha2_le (by omega)) (two_pow_le_alpha (by omega) 2),
    le_antisymm ?_ (two_pow_le_alpha (by omega) 3)⟩
  rcases (show n = 4 ∨ 5 ≤ n by omega) with rfl | h5
  · exact alpha3_le_q9
  · exact alpha3_le h5

/-- `Fact_alpha_small` from `α(C̄₇^{⊠3}) = 8` (the only remaining case, `n = 3`). -/
theorem fact_alpha_small_of_C7 (h7 : Fact_alpha_C7_cube) : Fact_alpha_small := by
  intro n hn
  rcases (show n = 3 ∨ 4 ≤ n by omega) with rfl | h4
  · exact ⟨le_antisymm (alpha1_le le_rfl) (two_pow_le_alpha (by norm_num) 1),
      le_antisymm (alpha2_le le_rfl) (two_pow_le_alpha (by norm_num) 2), h7⟩
  · exact alpha_small_of_ge4 h4

end CapsetPaper.Shannon
