module

public import CapsetPaper.PartIII.Proofs.LexMin
public import CapsetPaper.PartIII.Proofs.Step1

/-!
# Part III proofs: completions and the symmetry breaking of Step 4

The completion of a point set `P ⊆ Z_q^4` lists, for each cell `(x_1, x_2)`, the values
`(x_3, x_4)` of its points.  For an independent set of `N` points it satisfies the conditions of
`IsCompletion` with `LB = N - 16`, `CAP = 8 - (n-1)(N-16)`, `WCAP = 8`.  Maps of the last two
coordinates that preserve separation (translations, reflections, the exchange of the two
coordinates) do not change the count matrix; with them the completion is brought into the form
of `IsStep4Normalized`.
-/

@[expose] public section

namespace CapsetPaper.Shannon

open SimpleGraph Finset

/-- The completion of `P`: the values `(x_3, x_4)` of the points in each cell. -/
def completionOf {q : ℕ} (P : Finset (Fin 4 → ZMod q)) (c : Cell q) : Finset (Val q) :=
  (P.filter fun x => x 0 = c.1 ∧ x 1 = c.2).image fun x => (x 2, x 3)

lemma pt_eq_of {q : ℕ} {x y : Fin 4 → ZMod q} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2)
    (h3 : x 3 = y 3) : x = y := by
  funext i; fin_cases i <;> assumption

lemma mem_completionOf {q : ℕ} {P : Finset (Fin 4 → ZMod q)} {c : Cell q} {v : Val q} :
    v ∈ completionOf P c ↔ ∃ x ∈ P, x 0 = c.1 ∧ x 1 = c.2 ∧ (x 2, x 3) = v := by
  unfold completionOf
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, h0, h1⟩, rfl⟩; exact ⟨x, hx, h0, h1, rfl⟩
  · rintro ⟨x, hx, h0, h1, rfl⟩; exact ⟨x, ⟨hx, h0, h1⟩, rfl⟩

lemma card_completionOf {q : ℕ} (P : Finset (Fin 4 → ZMod q)) (c : Cell q) :
    (completionOf P c).card = countMatrix P c.1 c.2 := by
  unfold completionOf countMatrix
  apply card_image_of_injOn
  intro x hx y hy h
  rw [mem_coe, mem_filter] at hx hy
  simp only [Prod.mk.injEq] at h
  exact pt_eq_of (hx.2.1.trans hy.2.1.symm) (hx.2.2.trans hy.2.2.symm) h.1 h.2

lemma count3_completionOf {q : ℕ} [NeZero q] (P : Finset (Fin 4 → ZMod q)) (t : ZMod q) :
    count3 (completionOf P) t = profile P 2 t := by
  unfold count3 profile
  rw [card_eq_sum_card_fiberwise (f := cellOf) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  apply sum_congr rfl
  intro c _
  unfold completionOf
  rw [filter_image]
  rw [card_image_of_injOn]
  · congr 1
    ext x
    simp only [mem_filter, cellOf, Prod.ext_iff]
    tauto
  · intro x hx y hy h
    rw [mem_coe, mem_filter, mem_filter] at hx hy
    simp only [Prod.mk.injEq] at h
    exact pt_eq_of (hx.1.2.1.trans hy.1.2.1.symm) (hx.1.2.2.trans hy.1.2.2.symm) h.1 h.2

lemma count4_completionOf {q : ℕ} [NeZero q] (P : Finset (Fin 4 → ZMod q)) (t : ZMod q) :
    count4 (completionOf P) t = profile P 3 t := by
  unfold count4 profile
  rw [card_eq_sum_card_fiberwise (f := cellOf) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  apply sum_congr rfl
  intro c _
  unfold completionOf
  rw [filter_image]
  rw [card_image_of_injOn]
  · congr 1
    ext x
    simp only [mem_filter, cellOf, Prod.ext_iff]
    tauto
  · intro x hx y hy h
    rw [mem_coe, mem_filter, mem_filter] at hx hy
    simp only [Prod.mk.injEq] at h
    exact pt_eq_of (hx.1.2.1.trans hy.1.2.1.symm) (hx.1.2.2.trans hy.1.2.2.symm) h.1 h.2

/-- An independent set of `N` points gives a completion of its count matrix. -/
theorem isCompletion_of_indep {n N : ℕ} (hn : 3 ≤ n) (P : Finset (Fin 4 → ZMod (2 * n + 1)))
    (hP : (strongPow (Cbar (2 * n + 1)) 4).IsIndepSet (P : Set (Fin 4 → ZMod (2 * n + 1))))
    (hcard : P.card = N) :
    IsCompletion (2 * n + 1) (countMatrix P) (N - 16) (8 - (n - 1) * (N - 16)) 8
      (completionOf P) := by
  have hq : ((half (2 * n + 1) : ℕ) : ZMod (2 * n + 1)) ≠ 0 := by
    rw [half_odd]; exact natCast_half_ne_zero (by omega)
  have hα3 : (strongPow (Cbar (2 * n + 1)) 3).indepNum = 8 := (fact_alpha_small n hn).2.2
  have hwin : ∀ i : Fin 4, ∀ t, ∑ j ∈ window (2 * n + 1) t, profile P i j ≤ 8 := fun i t => by
    have := (lemma_9_5 n hn 4).1 P hP |>.2 i _ ⟨t, rfl⟩
    simpa [hα3] using this
  have hsum : ∀ i : Fin 4, ∑ j, profile P i j = N := fun i => by rw [sum_profile, hcard]
  have hb : ∀ i : Fin 4, ∀ t, N - 16 ≤ profile P i t ∧ profile P i t ≤ 8 - (n - 1) * (N - 16) :=
    fun i t => by
      have := admissible_bounds (n := n) (by omega) (profile P i) (hsum i) (hwin i) t
      omega
  rw [isIndepSet_strongPow_Cbar_iff hq] at hP
  refine ⟨fun c => card_completionOf P c, ?_, ?_, ?_, ?_, ?_⟩
  · intro c c' hcc v hv w hw hne
    obtain ⟨x, hx, hx0, hx1, rfl⟩ := mem_completionOf.1 hv
    obtain ⟨y, hy, hy0, hy1, rfl⟩ := mem_completionOf.1 hw
    have hxy : x ≠ y := by
      rintro rfl
      apply hne
      have hc : c = c' := Prod.ext (hx0.symm.trans hy0) (hx1.symm.trans hy1)
      rw [hc]
    obtain ⟨i, hi⟩ := hP x (mem_coe.2 hx) y (mem_coe.2 hy) hxy
    rw [separates_iff_sepR] at hi
    obtain ⟨hc1, hc2⟩ := hcc
    fin_cases i
    · exact absurd (show SepR c.1 c'.1 by rw [← hx0, ← hy0]; exact hi) hc1
    · exact absurd (show SepR c.2 c'.2 by rw [← hx1, ← hy1]; exact hi) hc2
    · exact Or.inl hi
    · exact Or.inr hi
  · intro t; rw [count3_completionOf]; exact hb 2 t
  · intro t; rw [count4_completionOf]; exact hb 3 t
  · intro w
    simp_rw [count3_completionOf]
    exact hwin 2 w
  · intro w
    simp_rw [count4_completionOf]
    exact hwin 3 w

/-! ## Maps of the last two coordinates -/

/-- Apply `ρ` to the last two coordinates. -/
def liftVal {q : ℕ} (ρ : Val q → Val q) (x : Fin 4 → ZMod q) : Fin 4 → ZMod q :=
  ![x 0, x 1, (ρ (x 2, x 3)).1, (ρ (x 2, x 3)).2]

@[simp] lemma liftVal_0 {q : ℕ} (ρ : Val q → Val q) (x : Fin 4 → ZMod q) : liftVal ρ x 0 = x 0 := rfl
@[simp] lemma liftVal_1 {q : ℕ} (ρ : Val q → Val q) (x : Fin 4 → ZMod q) : liftVal ρ x 1 = x 1 := rfl
@[simp] lemma liftVal_2 {q : ℕ} (ρ : Val q → Val q) (x : Fin 4 → ZMod q) :
    liftVal ρ x 2 = (ρ (x 2, x 3)).1 := rfl
@[simp] lemma liftVal_3 {q : ℕ} (ρ : Val q → Val q) (x : Fin 4 → ZMod q) :
    liftVal ρ x 3 = (ρ (x 2, x 3)).2 := rfl

/-- A separation-preserving injection of `Z_q × Z_q`. -/
structure GoodVal {q : ℕ} (ρ : Val q → Val q) : Prop where
  inj : Function.Injective ρ
  sep : ∀ v w, SepVal (ρ v) (ρ w) ↔ SepVal v w

lemma liftVal_injective {q : ℕ} {ρ : Val q → Val q} (hρ : GoodVal ρ) :
    Function.Injective (liftVal ρ) := by
  intro x y h
  have h0 := congrFun h 0; have h1 := congrFun h 1
  have h2 := congrFun h 2; have h3 := congrFun h 3
  simp only [liftVal_0, liftVal_1, liftVal_2, liftVal_3] at h0 h1 h2 h3
  have := hρ.inj (Prod.ext h2 h3)
  simp only [Prod.mk.injEq] at this
  exact pt_eq_of h0 h1 this.1 this.2

lemma countMatrix_liftVal {q : ℕ} {ρ : Val q → Val q} (hρ : GoodVal ρ)
    (P : Finset (Fin 4 → ZMod q)) : countMatrix (P.image (liftVal ρ)) = countMatrix P := by
  funext j k
  unfold countMatrix
  rw [filter_image, card_image_of_injective _ (liftVal_injective hρ)]
  rfl

lemma indep_liftVal {q : ℕ} (hq : ((half q : ℕ) : ZMod q) ≠ 0) {ρ : Val q → Val q}
    (hρ : GoodVal ρ) (P : Finset (Fin 4 → ZMod q))
    (hP : (strongPow (Cbar q) 4).IsIndepSet (P : Set (Fin 4 → ZMod q))) :
    (strongPow (Cbar q) 4).IsIndepSet ((P.image (liftVal ρ) : Finset _) : Set (Fin 4 → ZMod q)) := by
  apply indep_image hq _ _ P hP
  rintro x y ⟨i, hi⟩
  rw [separates_iff_sepR] at hi
  fin_cases i
  · exact ⟨0, hi⟩
  · exact ⟨1, hi⟩
  · have : SepVal (ρ (x 2, x 3)) (ρ (y 2, y 3)) := (hρ.sep _ _).2 (Or.inl hi)
    rcases this with h | h
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  · have : SepVal (ρ (x 2, x 3)) (ρ (y 2, y 3)) := (hρ.sep _ _).2 (Or.inr hi)
    rcases this with h | h
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩

lemma completionOf_liftVal {q : ℕ} {ρ : Val q → Val q} (hρ : GoodVal ρ)
    (P : Finset (Fin 4 → ZMod q)) (c : Cell q) :
    completionOf (P.image (liftVal ρ)) c = (completionOf P c).image ρ := by
  ext v
  simp only [mem_completionOf, mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h0, h1, rfl⟩
    exact ⟨(x 2, x 3), ⟨x, hx, h0, h1, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, h0, h1, rfl⟩, rfl⟩
    exact ⟨liftVal ρ x, ⟨x, hx, rfl⟩, h0, h1, rfl⟩

lemma goodVal_comp {q : ℕ} {ρ ρ' : Val q → Val q} (h : GoodVal ρ) (h' : GoodVal ρ') :
    GoodVal (ρ' ∘ ρ) :=
  ⟨h'.inj.comp h.inj, fun v w => by simp only [Function.comp, h'.sep, h.sep]⟩

lemma goodVal_translate {q : ℕ} (u : Val q) : GoodVal (fun v : Val q => (v.1 - u.1, v.2 - u.2)) := by
  refine ⟨fun v w h => ?_, fun v w => ?_⟩
  · simp only [Prod.mk.injEq, sub_left_inj] at h; exact Prod.ext h.1 h.2
  · unfold SepVal SepR
    simp only [sub_sub_sub_cancel_right]

lemma goodVal_neg1 {q : ℕ} : GoodVal (fun v : Val q => (-v.1, v.2)) := by
  refine ⟨fun v w h => ?_, fun v w => ?_⟩
  · simp only [Prod.mk.injEq, neg_inj] at h; exact Prod.ext h.1 h.2
  · unfold SepVal
    rw [show SepR (-v.1) (-w.1) ↔ SepR v.1 w.1 by
      rw [sepR_comm]; unfold SepR; rw [show -w.1 - -v.1 = v.1 - w.1 by ring]]

lemma goodVal_neg2 {q : ℕ} : GoodVal (fun v : Val q => (v.1, -v.2)) := by
  refine ⟨fun v w h => ?_, fun v w => ?_⟩
  · simp only [Prod.mk.injEq, neg_inj] at h; exact Prod.ext h.1 h.2
  · unfold SepVal
    rw [show SepR (-v.2) (-w.2) ↔ SepR v.2 w.2 by
      rw [sepR_comm]; unfold SepR; rw [show -w.2 - -v.2 = v.2 - w.2 by ring]]

lemma goodVal_swap {q : ℕ} : GoodVal (fun v : Val q => (v.2, v.1)) := by
  refine ⟨fun v w h => ?_, fun v w => ?_⟩
  · simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · unfold SepVal; tauto

lemma goodVal_id {q : ℕ} : GoodVal (fun v : Val q => v) := ⟨fun _ _ h => h, fun _ _ => Iff.rfl⟩

/-! ## Step 4 -/

lemma firstNonempty_unique {q : ℕ} [NeZero q] {M : CountMat q} {c c' : Cell q}
    (h : IsFirstNonemptyCell M c) (h' : IsFirstNonemptyCell M c') : c = c' :=
  cellIdx_injective (le_antisymm (h.2 c' h'.1) (h'.2 c h.1))

lemma firstSingleton_unique {q : ℕ} [NeZero q] {M : CountMat q} {c0 c c' : Cell q}
    (h : IsFirstSingletonNear M c0 c) (h' : IsFirstSingletonNear M c0 c') : c = c' :=
  cellIdx_injective (le_antisymm (h.2.2.2 c' h'.1 h'.2.1 h'.2.2.1)
    (h'.2.2.2 c h.1 h.2.1 h.2.2.1))

lemma exists_firstNonempty {q : ℕ} [NeZero q] (M : CountMat q) (h : ∃ c : Cell q, 0 < M c.1 c.2) :
    ∃ c0, IsFirstNonemptyCell M c0 := by
  classical
  have hne : (univ.filter fun c : Cell q => 0 < M c.1 c.2).Nonempty := by
    obtain ⟨c, hc⟩ := h; exact ⟨c, mem_filter.2 ⟨mem_univ _, hc⟩⟩
  obtain ⟨c0, hc0, hmin⟩ := exists_min_image _ cellIdx hne
  exact ⟨c0, (mem_filter.1 hc0).2, fun c hc => hmin c (mem_filter.2 ⟨mem_univ _, hc⟩)⟩

lemma exists_firstSingleton_or {q : ℕ} [NeZero q] (M : CountMat q) (c0 : Cell q) :
    (∃ c1, IsFirstSingletonNear M c0 c1) ∨
      ∀ c, M c.1 c.2 = 1 → c ≠ c0 → ¬ CellNear c0 c := by
  classical
  by_cases h : (univ.filter fun c : Cell q => M c.1 c.2 = 1 ∧ c ≠ c0 ∧ CellNear c0 c).Nonempty
  · obtain ⟨c1, hc1, hmin⟩ := exists_min_image _ cellIdx h
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hc1
    exact Or.inl ⟨c1, h1, h2, h3, fun c hc hc' hc'' =>
      hmin c (mem_filter.2 ⟨mem_univ _, hc, hc', hc''⟩)⟩
  · right
    intro c hc hc' hc''
    exact h ⟨c, mem_filter.2 ⟨mem_univ _, hc, hc', hc''⟩⟩

lemma val_neg_le {n : ℕ} (x : ZMod (2 * n + 1)) (hx : n < x.val) : (-x).val ≤ n := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  rw [ZMod.neg_val, if_neg hx0]
  have := ZMod.val_lt x
  omega

/-- Step 4: a translation, reflections and possibly the exchange of the last two coordinates
bring the completion into normalized form, without changing the count matrix. -/
theorem exists_step4 {n : ℕ} (hn : 1 ≤ n) (P : Finset (Fin 4 → ZMod (2 * n + 1)))
    (hP : (strongPow (Cbar (2 * n + 1)) 4).IsIndepSet (P : Set (Fin 4 → ZMod (2 * n + 1))))
    (hne : P.Nonempty) :
    ∃ ρ : Val (2 * n + 1) → Val (2 * n + 1), GoodVal ρ ∧
      IsStep4Normalized (2 * n + 1) (countMatrix P) (completionOf (P.image (liftVal ρ))) := by
  have hq : ((half (2 * n + 1) : ℕ) : ZMod (2 * n + 1)) ≠ 0 := by
    rw [half_odd]; exact natCast_half_ne_zero hn
  set M := countMatrix P with hM
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨c0, hc0⟩ := exists_firstNonempty M ⟨cellOf x0, by
    rw [hM, ← card_completionOf]
    exact card_pos.2 ⟨(x0 2, x0 3), mem_completionOf.2 ⟨x0, hx0, rfl, rfl, rfl⟩⟩⟩
  -- a point `v` in the first nonempty cell
  obtain ⟨vv, hvv⟩ := card_pos.1 (show 0 < (completionOf P c0).card by
    rw [card_completionOf]; exact hc0.1)
  obtain ⟨v, hv, hv0, hv1, hvval⟩ := mem_completionOf.1 hvv
  set τ : Val (2 * n + 1) → Val (2 * n + 1) := fun w => (w.1 - v 2, w.2 - v 3) with hτ
  have hτgood : GoodVal τ := goodVal_translate (v 2, v 3)
  have hfirst : ∀ ρ' : Val (2 * n + 1) → Val (2 * n + 1), ρ' (0, 0) = (0, 0) →
      ∀ c, IsFirstNonemptyCell M c → ((0 : ZMod (2 * n + 1)), (0 : ZMod (2 * n + 1))) ∈
        completionOf (P.image (liftVal (ρ' ∘ τ))) c := by
    intro ρ' hρ' c hc
    rw [firstNonempty_unique hc hc0]
    rw [mem_completionOf]
    refine ⟨liftVal (ρ' ∘ τ) v, mem_image_of_mem _ hv, hv0, hv1, ?_⟩
    simp only [liftVal_2, liftVal_3, Function.comp, hτ, sub_self, hρ']
  rcases exists_firstSingleton_or M c0 with ⟨c1, hc1⟩ | hnone
  · -- the point of `c1`
    obtain ⟨uu, huu⟩ := card_eq_one.1 (show (completionOf P c1).card = 1 by
      rw [card_completionOf]; exact hc1.1)
    have huu_mem : uu ∈ completionOf P c1 := by rw [huu]; simp
    obtain ⟨u, hu, hu0, hu1, huval⟩ := mem_completionOf.1 huu_mem
    -- `u` is separated from `v` in coordinate 3 or 4
    have huv : u ≠ v := by
      intro h
      apply hc1.2.1
      rw [Prod.ext_iff, ← hu0, ← hu1, ← hv0, ← hv1, h]
      exact ⟨rfl, rfl⟩
    rw [isIndepSet_strongPow_Cbar_iff hq] at hP
    obtain ⟨i, hi⟩ := hP u (mem_coe.2 hu) v (mem_coe.2 hv) huv
    rw [separates_iff_sepR] at hi
    obtain ⟨hn1, hn2⟩ := hc1.2.2.1
    have hsep : SepR (u 2 - v 2) 0 ∨ SepR (u 3 - v 3) 0 := by
      fin_cases i
      · exact absurd (sepR_comm.1 (show SepR c1.1 c0.1 by rw [← hu0, ← hv0]; exact hi)) hn1
      · exact absurd (sepR_comm.1 (show SepR c1.2 c0.2 by rw [← hu1, ← hv1]; exact hi)) hn2
      · left; unfold SepR at hi ⊢; simpa using hi
      · right; unfold SepR at hi ⊢; simpa using hi
    -- normalize `w = τ(u)` to `(n, t)` with `t ≤ n`
    set w : Val (2 * n + 1) := τ (u 2, u 3) with hw
    have hw' : SepR w.1 0 ∨ SepR w.2 0 := hsep
    -- first make the first entry separated from 0
    obtain ⟨σ1, hσ1good, hσ1fix, hσ1w⟩ : ∃ σ1 : Val (2 * n + 1) → Val (2 * n + 1), GoodVal σ1 ∧
        σ1 (0, 0) = (0, 0) ∧ SepR (σ1 w).1 0 := by
      by_cases h1 : SepR w.1 0
      · exact ⟨fun v => v, goodVal_id, rfl, h1⟩
      · have h2 : SepR w.2 0 := hw'.resolve_left h1
        exact ⟨fun v => (v.2, v.1), goodVal_swap, rfl, h2⟩
    -- then make it equal to `n`
    obtain ⟨σ2, hσ2good, hσ2fix, hσ2w⟩ : ∃ σ2 : Val (2 * n + 1) → Val (2 * n + 1), GoodVal σ2 ∧
        σ2 (0, 0) = (0, 0) ∧ (σ2 (σ1 w)).1 = (n : ZMod (2 * n + 1)) ∧ (σ2 (σ1 w)).2 = (σ1 w).2 := by
      have h := hσ1w
      rw [sepR_odd_iff, sub_zero] at h
      rcases h with h | h
      · exact ⟨fun v => v, goodVal_id, rfl, h, rfl⟩
      · refine ⟨fun v => (-v.1, v.2), goodVal_neg1, by simp, by simp [h], rfl⟩
    -- then make the second entry at most `n`
    obtain ⟨σ3, hσ3good, hσ3fix, hσ3w⟩ : ∃ σ3 : Val (2 * n + 1) → Val (2 * n + 1), GoodVal σ3 ∧
        σ3 (0, 0) = (0, 0) ∧ (σ3 (σ2 (σ1 w))).1 = (n : ZMod (2 * n + 1)) ∧
          (σ3 (σ2 (σ1 w))).2.val ≤ n := by
      by_cases h : (σ2 (σ1 w)).2.val ≤ n
      · exact ⟨fun v => v, goodVal_id, rfl, hσ2w.1, h⟩
      · push Not at h
        exact ⟨fun v => (v.1, -v.2), goodVal_neg2, by simp, hσ2w.1, val_neg_le _ h⟩
    set ρ' : Val (2 * n + 1) → Val (2 * n + 1) := σ3 ∘ σ2 ∘ σ1 with hρ'
    have hρ'good : GoodVal ρ' := goodVal_comp (goodVal_comp hσ1good hσ2good) hσ3good
    have hρ'fix : ρ' (0, 0) = (0, 0) := by simp only [hρ', Function.comp, hσ1fix, hσ2fix, hσ3fix]
    refine ⟨ρ' ∘ τ, goodVal_comp hτgood hρ'good, hfirst ρ' hρ'fix, ?_⟩
    intro c0' c1' hc0' hc1'
    rw [firstNonempty_unique hc0' hc0] at hc1'
    rw [firstSingleton_unique hc1' hc1]
    intro z hz
    rw [completionOf_liftVal (goodVal_comp hτgood hρ'good), huu, image_singleton,
      mem_singleton] at hz
    rw [hz, ← huval, half_odd]
    exact hσ3w
  · refine ⟨id ∘ τ, goodVal_comp hτgood goodVal_id, hfirst id rfl, ?_⟩
    intro c0' c1' hc0' hc1'
    rw [firstNonempty_unique hc0' hc0] at hc1'
    exact absurd hc1'.2.2.1 (hnone c1' hc1'.1 hc1'.2.1)

end CapsetPaper.Shannon
