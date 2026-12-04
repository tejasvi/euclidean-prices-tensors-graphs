module

public import CapsetPaper.PartI.Proof.Lemma2_1

/-!
# Pulling spectral points back along surjective placements

For a surjection `x : ι → J` of parties, `T ↦ F(T grouped along x)` is a spectral point on `ι`
(`pullbackPoint`;  `relabelPoint` is the bijective case).  New ingredients:
* `group_dsum_le_of_surj`: `(T ⊕ T')` grouped `≤` `T` grouped `⊕ T'` grouped (local maps keep the
  fiberwise all-left and all-right index tuples and kill the mixed ones);
* `unit_le_group_unit_of_surj`: `⟨r⟩_J ≤ ⟨r⟩_ι` grouped along `x`.
-/

@[expose] public section

namespace CapsetPaper.PartI

open CapsetPaper.Tensor

universe u

section Dsum

variable {K : Type u} [CommSemiring K] {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
  [DecidableEq J]

/-- For a surjective placement, `(T ⊕ T')` grouped restricts to `T` grouped `⊕ T'` grouped. -/
theorem group_dsum_le_of_surj [Nonempty ι] (T T' : Tensor K ι) {x : ι → J}
    (hx : Function.Surjective x) :
    (T.dsum T').group x ≤ (T.group x).dsum (T'.group x) := by
  classical
  have : Nonempty J := ⟨x (Classical.arbitrary ι)⟩
  let A : (j : J) → ((l : {l : ι // x l = j}) → T.idx l.1 ⊕ T'.idx l.1) →
      ((T.group x).dsum (T'.group x)).idx j → K :=
    fun j g t =>
      if h : ∀ l, (g l).isLeft then
        (if t = (Sum.inl (fun l => (g l).getLeft (h l)) : (T.group x).idx j ⊕ (T'.group x).idx j)
          then 1 else 0)
      else if h' : ∀ l, (g l).isRight then
        (if t = (Sum.inr (fun l => (g l).getRight (h' l)) : (T.group x).idx j ⊕ (T'.group x).idx j)
          then 1 else 0)
      else 0
  refine ⟨A, fun (G : (j : J) → (l : {l : ι // x l = j}) → T.idx l.1 ⊕ T'.idx l.1) => ?_⟩
  -- the product of local maps collapses onto one index tuple `t₀`
  have hcollapse : ∀ t₀ : (j : J) → ((T.group x).dsum (T'.group x)).idx j,
      (∏ j, A j (G j) (t₀ j)) = 1 → (∀ t, t ≠ t₀ → (∏ j, A j (G j) (t j)) = 0) →
      (∑ t, (∏ j, A j (G j) (t j)) * ((T.group x).dsum (T'.group x)).coeff t) =
        ((T.group x).dsum (T'.group x)).coeff t₀ := by
    intro t₀ h1 h0
    rw [Finset.sum_eq_single t₀]
    · rw [h1, one_mul]
    · intro t _ hne; rw [h0 t hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  by_cases hL : ∀ j, ∀ l, (G j l).isLeft
  · let a₀ : (j : J) → (T.group x).idx j := fun j l => (G j l).getLeft (hL j l)
    let t₀ : (j : J) → ((T.group x).dsum (T'.group x)).idx j :=
      fun j => (Sum.inl (a₀ j) : (T.group x).idx j ⊕ (T'.group x).idx j)
    have e : ∀ t : (j : J) → ((T.group x).dsum (T'.group x)).idx j, ∀ j,
        A j (G j) (t j) = if t j = t₀ j then 1 else 0 := by
      intro t j
      show (if h : ∀ l, (G j l).isLeft then
        (if t j = (Sum.inl (fun l => (G j l).getLeft (h l)) :
          (T.group x).idx j ⊕ (T'.group x).idx j) then (1 : K) else 0)
        else if h' : ∀ l, (G j l).isRight then
        (if t j = (Sum.inr (fun l => (G j l).getRight (h' l)) :
          (T.group x).idx j ⊕ (T'.group x).idx j) then (1 : K) else 0) else (0 : K)) = _
      rw [dite_eq_left (hL j)]
    have hR := hcollapse t₀
      (Finset.prod_eq_one fun j _ => by rw [e t₀ j, ite_eq_left rfl])
      (fun t hne => by
        obtain ⟨j, hj⟩ : ∃ j, t j ≠ t₀ j := by
          by_contra h; push Not at h; exact hne (funext h)
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [e t j, ite_eq_right hj]))
    have hfull : (((T.dsum T').group x).coeff G) = T.coeff (fun l => a₀ (x l) ⟨l, rfl⟩) := by
      show (T.dsum T').coeff (fun l => G (x l) ⟨l, rfl⟩) = _
      have : (fun l => G (x l) ⟨l, rfl⟩) =
          fun l => (Sum.inl (a₀ (x l) ⟨l, rfl⟩) : T.idx l ⊕ T'.idx l) :=
        funext fun l => (Sum.inl_getLeft _ _).symm
      rw [this, dsum_inl]
    rw [hfull, hR]
    exact (dsum_inl (T.group x) (T'.group x) a₀).symm
  by_cases hR : ∀ j, ∀ l, (G j l).isRight
  · have hnL : ∀ j, ¬ ∀ l : {l : ι // x l = j}, (G j l).isLeft := by
      intro j h
      obtain ⟨l, hl⟩ := hx j
      have h1 := h ⟨l, hl⟩
      have h2 := hR j ⟨l, hl⟩
      rw [← Sum.not_isLeft] at h2
      exact h2 h1
    let b₀ : (j : J) → (T'.group x).idx j := fun j l => (G j l).getRight (hR j l)
    let t₀ : (j : J) → ((T.group x).dsum (T'.group x)).idx j :=
      fun j => (Sum.inr (b₀ j) : (T.group x).idx j ⊕ (T'.group x).idx j)
    have e : ∀ t : (j : J) → ((T.group x).dsum (T'.group x)).idx j, ∀ j,
        A j (G j) (t j) = if t j = t₀ j then 1 else 0 := by
      intro t j
      show (if h : ∀ l, (G j l).isLeft then
        (if t j = (Sum.inl (fun l => (G j l).getLeft (h l)) :
          (T.group x).idx j ⊕ (T'.group x).idx j) then (1 : K) else 0)
        else if h' : ∀ l, (G j l).isRight then
        (if t j = (Sum.inr (fun l => (G j l).getRight (h' l)) :
          (T.group x).idx j ⊕ (T'.group x).idx j) then (1 : K) else 0) else (0 : K)) = _
      rw [dite_eq_right (hnL j), dite_eq_left (hR j)]
    have hR' := hcollapse t₀
      (Finset.prod_eq_one fun j _ => by rw [e t₀ j, ite_eq_left rfl])
      (fun t hne => by
        obtain ⟨j, hj⟩ : ∃ j, t j ≠ t₀ j := by
          by_contra h; push Not at h; exact hne (funext h)
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [e t j, ite_eq_right hj]))
    have hfull : (((T.dsum T').group x).coeff G) = T'.coeff (fun l => b₀ (x l) ⟨l, rfl⟩) := by
      show (T.dsum T').coeff (fun l => G (x l) ⟨l, rfl⟩) = _
      have : (fun l => G (x l) ⟨l, rfl⟩) =
          fun l => (Sum.inr (b₀ (x l) ⟨l, rfl⟩) : T.idx l ⊕ T'.idx l) :=
        funext fun l => (Sum.inr_getRight _ _).symm
      rw [this, dsum_inr]
    rw [hfull, hR']
    exact (dsum_inr (T.group x) (T'.group x) b₀).symm
  -- mixed
  have hLHS : ((T.dsum T').group x).coeff G = 0 := by
    show (T.dsum T').coeff (fun l => G (x l) ⟨l, rfl⟩) = 0
    apply dsum_mixed
    · intro h; apply hL; intro j l; obtain ⟨l, rfl⟩ := l; exact h l
    · intro h; apply hR; intro j l; obtain ⟨l, rfl⟩ := l; exact h l
  rw [hLHS]
  symm
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases hprod : (∏ j, A j (G j) (t j)) = 0
  · rw [hprod, zero_mul]
  have hfac : ∀ j, A j (G j) (t j) ≠ 0 := fun j h =>
    hprod (Finset.prod_eq_zero (Finset.mem_univ j) h)
  obtain ⟨j₁, l₁, hl₁⟩ : ∃ j l, ¬ (G j l).isLeft := by
    by_contra h; push Not at h; exact hL h
  obtain ⟨j₂, l₂, hl₂⟩ : ∃ j l, ¬ (G j l).isRight := by
    by_contra h; push Not at h; exact hR h
  have hz : ((T.group x).dsum (T'.group x)).coeff t = 0 := by
    apply dsum_mixed
    · -- at `j₁` the factor forces `t j₁ = inr _`
      intro h
      have hf := hfac j₁
      have hn1 : ¬ ∀ l : {l : ι // x l = j₁}, (G j₁ l).isLeft := fun h' => hl₁ (h' l₁)
      change (if h : ∀ l, (G j₁ l).isLeft then
          (if t j₁ = (Sum.inl (fun l => (G j₁ l).getLeft (h l)) :
          (T.group x).idx j₁ ⊕ (T'.group x).idx j₁) then (1 : K) else 0)
          else if h' : ∀ l, (G j₁ l).isRight then
          (if t j₁ = (Sum.inr (fun l => (G j₁ l).getRight (h' l)) :
          (T.group x).idx j₁ ⊕ (T'.group x).idx j₁) then (1 : K) else 0)
          else (0 : K)) ≠ 0 at hf
      rw [dite_eq_right hn1] at hf
      by_cases hr1 : ∀ l : {l : ι // x l = j₁}, (G j₁ l).isRight
      · rw [dite_eq_left hr1] at hf
        by_cases ht : t j₁ = (Sum.inr (fun l => (G j₁ l).getRight (hr1 l)) :
            (T.group x).idx j₁ ⊕ (T'.group x).idx j₁)
        · have := h j₁
          rw [ht] at this
          exact Bool.false_ne_true this
        · exact hf (ite_eq_right ht)
      · exact hf (dite_eq_right hr1)
    · -- at `j₂` the factor forces `t j₂ = inl _`
      intro h
      have hf := hfac j₂
      have hn2 : ¬ ∀ l : {l : ι // x l = j₂}, (G j₂ l).isRight := fun h' => hl₂ (h' l₂)
      change (if h : ∀ l, (G j₂ l).isLeft then
          (if t j₂ = (Sum.inl (fun l => (G j₂ l).getLeft (h l)) :
          (T.group x).idx j₂ ⊕ (T'.group x).idx j₂) then (1 : K) else 0)
          else if h' : ∀ l, (G j₂ l).isRight then
          (if t j₂ = (Sum.inr (fun l => (G j₂ l).getRight (h' l)) :
          (T.group x).idx j₂ ⊕ (T'.group x).idx j₂) then (1 : K) else 0)
          else (0 : K)) ≠ 0 at hf
      by_cases hl2 : ∀ l : {l : ι // x l = j₂}, (G j₂ l).isLeft
      · rw [dite_eq_left hl2] at hf
        by_cases ht : t j₂ = (Sum.inl (fun l => (G j₂ l).getLeft (hl2 l)) :
            (T.group x).idx j₂ ⊕ (T'.group x).idx j₂)
        · have := h j₂
          rw [ht] at this
          exact Bool.false_ne_true this
        · exact hf (ite_eq_right ht)
      · rw [dite_eq_right hl2, dite_eq_right hn2] at hf
        exact hf rfl
  rw [hz, mul_zero]

/-- For a surjective placement, `⟨r⟩_J` restricts to `⟨r⟩_ι` grouped along `x`. -/
theorem unit_le_group_unit_of_surj {x : ι → J} (hx : Function.Surjective x) (r : ℕ) :
    (unit r : Tensor K J) ≤ (unit r : Tensor K ι).group x := by
  classical
  exact le_trans' (le_group_id _)
    (le_trans' (group_le_diag_range (K := K) Function.injective_id r)
      (le_trans' (diag_le_diag (K := K) (P := (· ∈ Set.range (id : J → J)))
        (Q := (· ∈ Set.range x)) (fun s _ => hx s) r)
        (diag_range_le_group (K := K) x r)))

end Dsum

/-- A spectral point on `J` pulled back along a surjection `x : ι → J`. -/
noncomputable def pullbackPoint {K : Type u} [Field K] {ι J : Type} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] [Nonempty ι] (F : SpectralPoint K J) (x : ι → J)
    (hx : Function.Surjective x) : SpectralPoint K ι where
  toFun T := F (T.group x)
  map_unit' r := by
    have h : F ((unit r : Tensor K ι).group x) = F (unit r) :=
      le_antisymm (F.mono' _ _ (group_unit_le_unit x r))
        (F.mono' _ _ (unit_le_group_unit_of_surj hx r))
    exact h.trans (F.map_unit' r)
  mono' X Y h := F.mono' _ _ (group_mono h x)
  map_dsum' X Y := by
    have h : F ((X.dsum Y).group x) = F ((X.group x).dsum (Y.group x)) :=
      le_antisymm (F.mono' _ _ (group_dsum_le_of_surj X Y hx))
        (F.mono' _ _ (le_group_dsum X Y hx))
    exact h.trans (F.map_dsum' _ _)
  map_tmul' X Y := by
    have h : F ((X.tmul Y).group x) = F ((X.group x).tmul (Y.group x)) :=
      le_antisymm (F.mono' _ _ (group_tmul_le X Y x)) (F.mono' _ _ (le_group_tmul X Y x))
    exact h.trans (F.map_tmul' _ _)

theorem pullbackPoint_apply {K : Type u} [Field K] {ι J : Type} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] [Nonempty ι] (F : SpectralPoint K J) (x : ι → J)
    (hx : Function.Surjective x) (T : Tensor K ι) : pullbackPoint F x hx T = F (T.group x) := rfl

end CapsetPaper.PartI

end
