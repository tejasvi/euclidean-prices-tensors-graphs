module

public import CapsetPaper.PartI.Euclid.PriceGroup

/-!
# Grouping along a placement: monotonicity, products, sums; relabeling spectral points

For a placement `x : ι → J` of legs at parties:

* `fiberEquiv` — index tuples of `T` grouped along `x` are index tuples of `T` (curried along the
  fibers of `x`);
* `group_mono` — grouping preserves restriction (local maps `⊗_{l ∈ x⁻¹(j)} A_l`);
* `group_tmul_le`, `le_group_tmul` — grouping commutes with `⊗` (up to equivalence);
* for a bijective placement: `group_dsum_le`, `le_group_dsum` (grouping commutes with `⊕`),
  `group_unit_le`, `le_group_unit` (`⟨r⟩` grouped is `⟨r⟩`);
* `relabelPoint F x hx` — a spectral point on `J` pulled back along a bijection `x : ι → J`,
  `T ↦ F(T grouped along x)`.
-/

@[expose] public section

namespace CapsetPaper.Tensor

open Finset

universe u

variable {K : Type u} {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

/-- Curry along the fibers of `x`. -/
def fiberEquiv (x : ι → J) (β : ι → Type) :
    ((j : J) → (l : {l : ι // x l = j}) → β l.1) ≃ ((l : ι) → β l) where
  toFun G l := G (x l) ⟨l, rfl⟩
  invFun i _ l := i l.1
  left_inv G := by
    funext j l
    obtain ⟨l, rfl⟩ := l
    rfl
  right_inv _ := rfl

section Mono

variable [CommSemiring K]

/-- Grouping preserves restriction. -/
theorem group_mono {T T' : Tensor K ι} (h : T ≤ T') (x : ι → J) : T.group x ≤ T'.group x := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun j (g : (l : {l : ι // x l = j}) → T.idx l.1)
    (g' : (l : {l : ι // x l = j}) → T'.idx l.1) => ∏ l : {l : ι // x l = j}, A l.1 (g l) (g' l),
    fun (G : (j : J) → (l : {l : ι // x l = j}) → T.idx l.1) => ?_⟩
  show T.coeff (fiberEquiv x T.idx G) = ∑ G' : (j : J) → (l : {l : ι // x l = j}) → T'.idx l.1,
    (∏ j, ∏ l : {l : ι // x l = j}, A l.1 (G j l) (G' j l)) * T'.coeff (fiberEquiv x T'.idx G')
  rw [hA]
  rw [← Equiv.sum_comp (fiberEquiv x T'.idx).symm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Equiv.apply_symm_apply]
  congr 1
  rw [← Fintype.prod_fiberwise x (fun l => A l (fiberEquiv x T.idx G l) (i' l))]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun l _ => ?_
  obtain ⟨l, rfl⟩ := l
  rfl

/-- Grouping commutes with `⊗`. -/
theorem group_tmul_le (T T' : Tensor K ι) (x : ι → J) :
    (T.tmul T').group x ≤ (T.group x).tmul (T'.group x) :=
  le_of_maps (X := (T.tmul T').group x) (Y := (T.group x).tmul (T'.group x))
    (fun j (g : (l : {l : ι // x l = j}) → T.idx l.1 × T'.idx l.1) =>
      ((fun l => (g l).1, fun l => (g l).2) :
        ((l : {l : ι // x l = j}) → T.idx l.1) × ((l : {l : ι // x l = j}) → T'.idx l.1)))
    (fun _ => rfl)

theorem le_group_tmul (T T' : Tensor K ι) (x : ι → J) :
    (T.group x).tmul (T'.group x) ≤ (T.tmul T').group x :=
  le_of_maps (X := (T.group x).tmul (T'.group x)) (Y := (T.tmul T').group x)
    (fun j (p : ((l : {l : ι // x l = j}) → T.idx l.1) × ((l : {l : ι // x l = j}) → T'.idx l.1))
      (l : {l : ι // x l = j}) => ((p.1 l, p.2 l) : T.idx l.1 × T'.idx l.1))
    (fun _ => rfl)

end Mono

section Dsum

variable [CommSemiring K]

/-- For a surjective placement, `T grouped ⊕ T' grouped ≤ (T ⊕ T') grouped`. -/
theorem le_group_dsum [Nonempty ι] (T T' : Tensor K ι) {x : ι → J}
    (hx : Function.Surjective x) :
    (T.group x).dsum (T'.group x) ≤ (T.dsum T').group x := by
  have : Nonempty J := ⟨x (Classical.arbitrary ι)⟩
  let e : (j : J) → (((l : {l : ι // x l = j}) → T.idx l.1) ⊕
      ((l : {l : ι // x l = j}) → T'.idx l.1)) → (l : {l : ι // x l = j}) → T.idx l.1 ⊕ T'.idx l.1 :=
    fun j H l => Sum.elim (fun g => Sum.inl (g l)) (fun g => Sum.inr (g l)) H
  refine le_of_maps (X := (T.group x).dsum (T'.group x)) (Y := (T.dsum T').group x) e
    (fun (H : (j : J) → ((l : {l : ι // x l = j}) → T.idx l.1) ⊕
      ((l : {l : ι // x l = j}) → T'.idx l.1)) => ?_)
  show ((T.group x).dsum (T'.group x)).coeff H =
    (T.dsum T').coeff (fun l => e (x l) (H (x l)) ⟨l, rfl⟩)
  rcases pi_sum_cases H with ⟨g, rfl⟩ | ⟨g, rfl⟩ | ⟨hl, hr⟩
  · exact (dsum_inl (T.group x) (T'.group x) g).trans
      (dsum_inl T T' (fun l => g (x l) ⟨l, rfl⟩)).symm
  · exact (dsum_inr (T.group x) (T'.group x) g).trans
      (dsum_inr T T' (fun l => g (x l) ⟨l, rfl⟩)).symm
  · refine (dsum_mixed (T.group x) (T'.group x) hl hr).trans (dsum_mixed T T' ?_ ?_).symm
    · intro h
      apply hl
      intro j
      obtain ⟨l, rfl⟩ := hx j
      have h1 := h l
      revert h1
      cases H (x l) <;> simp [e]
    · intro h
      apply hr
      intro j
      obtain ⟨l, rfl⟩ := hx j
      have h1 := h l
      revert h1
      cases H (x l) <;> simp [e]

/-- For a bijective placement, `(T ⊕ T') grouped ≤ T grouped ⊕ T' grouped`. -/
theorem group_dsum_le [Nonempty ι] (T T' : Tensor K ι) {x : ι → J}
    (hx : Function.Bijective x) :
    (T.dsum T').group x ≤ (T.group x).dsum (T'.group x) := by
  classical
  have : Nonempty J := ⟨x (Classical.arbitrary ι)⟩
  -- fibers are singletons
  have hsub : ∀ j (l l' : {l : ι // x l = j}), l = l' := fun j l l' =>
    Subtype.ext (hx.1 (l.2.trans l'.2.symm))
  let e : (j : J) → ((l : {l : ι // x l = j}) → T.idx l.1 ⊕ T'.idx l.1) →
      ((l : {l : ι // x l = j}) → T.idx l.1) ⊕ ((l : {l : ι // x l = j}) → T'.idx l.1) :=
    fun j g => if h : ∀ l, (g l).isLeft then Sum.inl (fun l => (g l).getLeft (h l))
      else Sum.inr (fun l => (g l).getRight (by
        push Not at h
        obtain ⟨l', hl'⟩ := h
        rw [hsub j l l']
        simpa using hl'))
  refine le_of_maps (X := (T.dsum T').group x) (Y := (T.group x).dsum (T'.group x)) e
    (fun (G : (j : J) → (l : {l : ι // x l = j}) → T.idx l.1 ⊕ T'.idx l.1) => ?_)
  show (T.dsum T').coeff (fun l => G (x l) ⟨l, rfl⟩) = _
  -- the value at the unique leg of each fiber
  have hfib : ∀ j (l : {l : ι // x l = j}), G j l = G (x l.1) ⟨l.1, rfl⟩ := by
    intro j l; obtain ⟨l, rfl⟩ := l; rfl
  rcases pi_sum_cases (fun l => G (x l) ⟨l, rfl⟩) with ⟨a, ha⟩ | ⟨b, hb⟩ | ⟨hl, hr⟩
  · have hu : ∀ l, G (x l) ⟨l, rfl⟩ = Sum.inl (a l) := fun l => congrFun ha l
    have hG : ∀ j (l : {l : ι // x l = j}), (G j l).isLeft := by
      intro j l; rw [hfib, hu]; rfl
    have he : (fun j => e j (G j)) = fun j => Sum.inl (fun l => (G j l).getLeft (hG j l)) := by
      funext j; simp only [e, hG j, implies_true, dite_true]
    rw [ha, he, dsum_inl]
    refine Eq.trans ?_
      (dsum_inl (T.group x) (T'.group x) (fun j l => (G j l).getLeft (hG j l))).symm
    show T.coeff a = T.coeff (fun l => (G (x l) ⟨l, rfl⟩).getLeft (hG (x l) ⟨l, rfl⟩))
    congr 1
    funext l
    simp only [hu, Sum.getLeft_inl]
  · have hu : ∀ l, G (x l) ⟨l, rfl⟩ = Sum.inr (b l) := fun l => congrFun hb l
    have hG : ∀ j (l : {l : ι // x l = j}), (G j l).isRight := by
      intro j l; rw [hfib, hu]; rfl
    have hnl : ∀ j, ¬ ∀ l : {l : ι // x l = j}, (G j l).isLeft := by
      intro j h
      obtain ⟨l, hl⟩ := hx.2 j
      have h1 := h ⟨l, hl⟩
      have h2 := hG j ⟨l, hl⟩
      rw [← Sum.not_isLeft] at h2
      exact h2 h1
    have he : (fun j => e j (G j)) = fun j => Sum.inr (fun l => (G j l).getRight (hG j l)) := by
      funext j; simp only [e, hnl j, dite_false]
    rw [hb, he, dsum_inr]
    refine Eq.trans ?_
      (dsum_inr (T.group x) (T'.group x) (fun j l => (G j l).getRight (hG j l))).symm
    show T'.coeff b = T'.coeff (fun l => (G (x l) ⟨l, rfl⟩).getRight (hG (x l) ⟨l, rfl⟩))
    congr 1
    funext l
    simp only [hu, Sum.getRight_inr]
  · rw [dsum_mixed _ _ hl hr]
    obtain ⟨l₁, hl₁⟩ := not_forall.1 hl
    obtain ⟨l₂, hl₂⟩ := not_forall.1 hr
    refine (dsum_mixed (T.group x) (T'.group x) (i := fun j => e j (G j)) ?_ ?_).symm
    · intro h
      have h1 := h (x l₁)
      have hn : ¬ ∀ l : {l : ι // x l = x l₁}, (G (x l₁) l).isLeft := fun h' => hl₁ (h' ⟨l₁, rfl⟩)
      simp only [e] at h1
      split at h1
      · rename_i hc; exact hn hc
      · exact Bool.false_ne_true h1
    · intro h
      have h1 := h (x l₂)
      have hy : ∀ l : {l : ι // x l = x l₂}, (G (x l₂) l).isLeft := by
        intro l
        rw [hsub _ l ⟨l₂, rfl⟩]
        have h2 : ¬ (G (x l₂) ⟨l₂, rfl⟩).isRight = true := hl₂
        simpa using h2
      simp only [e] at h1
      split at h1
      · exact Bool.false_ne_true h1
      · rename_i hc; exact hc hy

end Dsum

section Unit

variable [CommSemiring K]

/-- For a bijective placement, `⟨r⟩_ι` grouped along `x` restricts to `⟨r⟩_J`. -/
theorem group_unit_le {x : ι → J} (hx : Function.Bijective x) (r : ℕ) :
    (unit r : Tensor K ι).group x ≤ (unit r : Tensor K J) := by
  let y : J → ι := fun j => (hx.2 j).choose
  have hy : ∀ j, x (y j) = j := fun j => (hx.2 j).choose_spec
  have hyx : ∀ l, y (x l) = l := fun l => hx.1 (hy (x l))
  refine le_of_maps (X := (unit r : Tensor K ι).group x) (Y := (unit r : Tensor K J))
    (fun j (g : {l : ι // x l = j} → Fin r) => g ⟨y j, hy j⟩)
    (fun (g : (j : J) → {l : ι // x l = j} → Fin r) => ?_)
  show ∑ s : Fin r, ∏ l, (if g (x l) ⟨l, rfl⟩ = s then (1 : K) else 0) =
    ∑ s : Fin r, ∏ j, (if g j ⟨y j, hy j⟩ = s then (1 : K) else 0)
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Fintype.prod_bijective x hx (fun l => if g (x l) ⟨l, rfl⟩ = s then (1 : K) else 0)
    (fun j => if g j ⟨y j, hy j⟩ = s then (1 : K) else 0) (fun l => ?_)
  have e : (⟨y (x l), hy (x l)⟩ : {l' : ι // x l' = x l}) = ⟨l, rfl⟩ := Subtype.ext (hyx l)
  simp only [e]

/-- For a bijective placement, `⟨r⟩_J` restricts to `⟨r⟩_ι` grouped along `x`. -/
theorem le_group_unit {x : ι → J} (hx : Function.Bijective x) (r : ℕ) :
    (unit r : Tensor K J) ≤ (unit r : Tensor K ι).group x := by
  refine le_of_maps (X := (unit r : Tensor K J)) (Y := (unit r : Tensor K ι).group x)
    (fun j (a : Fin r) (_ : {l : ι // x l = j}) => a)
    (fun (a : J → Fin r) => ?_)
  show ∑ s : Fin r, ∏ j, (if a j = s then (1 : K) else 0) =
    ∑ s : Fin r, ∏ l, (if a (x l) = s then (1 : K) else 0)
  refine Finset.sum_congr rfl fun s _ => ?_
  exact (Fintype.prod_bijective x hx (fun l => if a (x l) = s then (1 : K) else 0)
    (fun j => if a j = s then (1 : K) else 0) (fun _ => rfl)).symm

end Unit

/-- A spectral point on `J` pulled back along a bijection `x : ι → J`: `T ↦ F(T grouped along x)`
(party `l` of `ι` is party `x l` of `J`). -/
noncomputable def relabelPoint {K : Type u} [Field K] [Nonempty ι] (F : SpectralPoint K J)
    (x : ι → J) (hx : Function.Bijective x) : SpectralPoint K ι where
  toFun T := F (T.group x)
  map_unit' r := by
    have h : F ((unit r : Tensor K ι).group x) = F (unit r) :=
      le_antisymm (F.mono' _ _ (group_unit_le hx r)) (F.mono' _ _ (le_group_unit hx r))
    exact h.trans (F.map_unit' r)
  mono' X Y h := F.mono' _ _ (group_mono h x)
  map_dsum' X Y := by
    have h : F ((X.dsum Y).group x) = F ((X.group x).dsum (Y.group x)) :=
      le_antisymm (F.mono' _ _ (group_dsum_le X Y hx)) (F.mono' _ _ (le_group_dsum X Y hx.2))
    exact h.trans (F.map_dsum' _ _)
  map_tmul' X Y := by
    have h : F ((X.tmul Y).group x) = F ((X.group x).tmul (Y.group x)) :=
      le_antisymm (F.mono' _ _ (group_tmul_le X Y x)) (F.mono' _ _ (le_group_tmul X Y x))
    exact h.trans (F.map_tmul' _ _)

theorem relabelPoint_apply {K : Type u} [Field K] [Nonempty ι] (F : SpectralPoint K J)
    (x : ι → J) (hx : Function.Bijective x) (T : Tensor K ι) :
    relabelPoint F x hx T = F (T.group x) := rfl

end CapsetPaper.Tensor

end
