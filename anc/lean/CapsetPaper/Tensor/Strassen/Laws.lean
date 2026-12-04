module

public import CapsetPaper.Tensor.Strassen.Restrict

/-!
# The semiring laws up to restriction-equivalence

`RestrEq X Y` (`X ≤ Y` and `Y ≤ X`).  For a nonempty party set:

* `⊕` is commutative and associative with unit `⟨0⟩`; `⊗` is commutative and associative with unit
  `⟨1⟩`; `⟨0⟩ ⊗ X ~ ⟨0⟩`; `X ⊗ (Y ⊕ Z) ~ X ⊗ Y ⊕ X ⊗ Z`;
* `⟨n + 1⟩ ~ ⟨n⟩ ⊕ ⟨1⟩`;
* `T^{⊗0} ~ ⟨1⟩` and `T^{⊗(k+1)} ~ T^{⊗k} ⊗ T`.

Each is a restriction along coordinate maps in both directions.
-/

@[expose] public section

namespace CapsetPaper.Tensor

open Finset

universe u

variable {K : Type u} {J : Type}

section Laws

variable [CommSemiring K] [Fintype J] [DecidableEq J]

/-- **Restriction-equivalence**: `X ≤ Y` and `Y ≤ X`. -/
def RestrEq (X Y : Tensor K J) : Prop := X ≤ Y ∧ Y ≤ X

theorem restrEq_of_equivs {X Y : Tensor K J} (e : ∀ j, X.idx j ≃ Y.idx j)
    (h : ∀ i, X.coeff i = Y.coeff (fun j => e j (i j))) : RestrEq X Y :=
  ⟨le_of_equivs e h, ge_of_equivs e h⟩

theorem restrEq_refl (X : Tensor K J) : RestrEq X X := ⟨le_refl' X, le_refl' X⟩

theorem RestrEq.symm {X Y : Tensor K J} (h : RestrEq X Y) : RestrEq Y X := ⟨h.2, h.1⟩

theorem RestrEq.trans {X Y Z : Tensor K J} (h₁ : RestrEq X Y) (h₂ : RestrEq Y Z) :
    RestrEq X Z :=
  ⟨le_trans' h₁.1 h₂.1, le_trans' h₂.2 h₁.2⟩

theorem tmul_comm' (X Y : Tensor K J) : RestrEq (X.tmul Y) (Y.tmul X) :=
  restrEq_of_equivs (fun j => Equiv.prodComm (X.idx j) (Y.idx j)) (fun _ => mul_comm _ _)

theorem tmul_assoc' (X Y Z : Tensor K J) :
    RestrEq ((X.tmul Y).tmul Z) (X.tmul (Y.tmul Z)) :=
  restrEq_of_equivs (fun j => Equiv.prodAssoc (X.idx j) (Y.idx j) (Z.idx j))
    (fun _ => mul_assoc _ _ _)

omit [DecidableEq J] in
theorem unit_one_coeff (k : (j : J) → Fin 1) : (unit 1 : Tensor K J).coeff k = 1 := by
  show ∑ s : Fin 1, ∏ j, (if k j = s then (1 : K) else 0) = 1
  rw [Fin.sum_univ_one]
  exact Finset.prod_eq_one fun j _ => by rw [ite_eq_left (Subsingleton.elim _ _)]

theorem unit_one_tmul (X : Tensor K J) : RestrEq ((unit 1).tmul X) X :=
  restrEq_of_equivs (fun j => Equiv.uniqueProd (X.idx j) (Fin 1))
    (fun (i : (j : J) → Fin 1 × X.idx j) =>
      (congrArg (· * X.coeff (fun j => (i j).2)) (unit_one_coeff (fun j => (i j).1))).trans
        (one_mul _))

theorem unit_zero_tmul [Nonempty J] (X : Tensor K J) : RestrEq ((unit 0).tmul X) (unit 0) := by
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  exact ⟨le_of_maps (fun j (p : Fin 0 × X.idx j) => p.1)
      (fun (i : (j : J) → Fin 0 × X.idx j) => Fin.elim0 (i j₀).1),
    le_of_maps (fun j (s : Fin 0) => (Fin.elim0 s : Fin 0 × X.idx j))
      (fun (i : (j : J) → Fin 0) => Fin.elim0 (i j₀))⟩

theorem unit_zero_dsum [Nonempty J] (X : Tensor K J) : RestrEq ((unit 0).dsum X) X := by
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  refine ⟨le_of_maps (fun j (x : Fin 0 ⊕ X.idx j) => Sum.elim (fun s => Fin.elim0 s) id x)
    (fun (i : (j : J) → Fin 0 ⊕ X.idx j) => ?_),
    le_of_maps (fun j (b : X.idx j) => (Sum.inr b : Fin 0 ⊕ X.idx j))
      (fun (b : (j : J) → X.idx j) => (dsum_inr (unit 0) X b).symm)⟩
  rcases pi_sum_cases i with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨hl, hr⟩
  · exact Fin.elim0 (a j₀)
  · exact dsum_inr (unit 0) X b
  · exact absurd (fun j => by
      rcases h : i j with s | b
      · exact Fin.elim0 s
      · rfl) hr

theorem dsum_comm' [Nonempty J] (X Y : Tensor K J) : RestrEq (X.dsum Y) (Y.dsum X) := by
  refine restrEq_of_equivs (fun j => Equiv.sumComm (X.idx j) (Y.idx j))
    (fun (i : (j : J) → X.idx j ⊕ Y.idx j) => ?_)
  rcases pi_sum_cases i with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨hl, hr⟩
  · exact (dsum_inl X Y a).trans (dsum_inr Y X a).symm
  · exact (dsum_inr X Y b).trans (dsum_inl Y X b).symm
  · exact (dsum_mixed X Y hl hr).trans
      (dsum_mixed Y X (i := fun j => Sum.swap (i j)) (by simpa using hr) (by simpa using hl)).symm

theorem dsum_assoc' [Nonempty J] (X Y Z : Tensor K J) :
    RestrEq ((X.dsum Y).dsum Z) (X.dsum (Y.dsum Z)) := by
  refine restrEq_of_equivs (fun j => Equiv.sumAssoc (X.idx j) (Y.idx j) (Z.idx j))
    (fun (i : (j : J) → (X.idx j ⊕ Y.idx j) ⊕ Z.idx j) => ?_)
  rcases pi_sum_cases i with ⟨u, rfl⟩ | ⟨c, rfl⟩ | ⟨hl, hr⟩
  · refine (dsum_inl (X.dsum Y) Z u).trans ?_
    rcases pi_sum_cases u with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨hl', hr'⟩
    · exact (dsum_inl X Y a).trans (dsum_inl X (Y.dsum Z) a).symm
    · exact (dsum_inr X Y b).trans
        ((dsum_inr X (Y.dsum Z) (fun j => Sum.inl (b j))).trans (dsum_inl Y Z b)).symm
    · have c1 : ¬ ∀ j, (Equiv.sumAssoc (X.idx j) (Y.idx j) (Z.idx j) (Sum.inl (u j))).isLeft := by
        intro h
        apply hl'
        intro j
        have := h j
        revert this
        rcases u j with a | b
        · intro _; rfl
        · intro h'
          simp only [Equiv.sumAssoc_apply_inl_inr, Sum.isLeft_inr] at h'
          exact absurd h' Bool.false_ne_true
      have c2 : ¬ ∀ j, (Equiv.sumAssoc (X.idx j) (Y.idx j) (Z.idx j) (Sum.inl (u j))).isRight := by
        intro h
        apply hr'
        intro j
        have := h j
        revert this
        rcases u j with a | b
        · intro h'
          simp only [Equiv.sumAssoc_apply_inl_inl, Sum.isRight_inl] at h'
          exact absurd h' Bool.false_ne_true
        · intro _; rfl
      exact (dsum_mixed X Y hl' hr').trans
        (dsum_mixed X (Y.dsum Z) (i := fun j => Equiv.sumAssoc _ _ _ (Sum.inl (u j))) c1 c2).symm
  · exact (dsum_inr (X.dsum Y) Z c).trans
      ((dsum_inr X (Y.dsum Z) (fun j => Sum.inr (c j))).trans (dsum_inr Y Z c)).symm
  · refine (dsum_mixed _ _ hl hr).trans ?_
    symm
    obtain ⟨j₁, hj₁⟩ : ∃ j, (i j).isRight := by
      push Not at hl
      obtain ⟨j, hj⟩ := hl
      exact ⟨j, by simpa using hj⟩
    obtain ⟨j₂, hj₂⟩ : ∃ j, (i j).isLeft := by
      push Not at hr
      obtain ⟨j, hj⟩ := hr
      exact ⟨j, by simpa using hj⟩
    obtain ⟨c, hc⟩ : ∃ c, i j₁ = Sum.inr c := ⟨(i j₁).getRight hj₁, (Sum.inr_getRight _ _).symm⟩
    obtain ⟨u₂, hu₂⟩ : ∃ u, i j₂ = Sum.inl u := ⟨(i j₂).getLeft hj₂, (Sum.inl_getLeft _ _).symm⟩
    have hl'' : ¬ ∀ j, (Equiv.sumAssoc (X.idx j) (Y.idx j) (Z.idx j) (i j)).isLeft := by
      intro h
      have := h j₁
      rw [hc, Equiv.sumAssoc_apply_inr, Sum.isLeft_inr] at this
      exact absurd this Bool.false_ne_true
    by_cases hr'' : ∀ j, (Equiv.sumAssoc (X.idx j) (Y.idx j) (Z.idx j) (i j)).isRight
    · obtain ⟨v, hv⟩ : ∃ v : (j : J) → Y.idx j ⊕ Z.idx j,
          (fun j => Equiv.sumAssoc (X.idx j) (Y.idx j) (Z.idx j) (i j)) =
            fun j => Sum.inr (v j) :=
        ⟨fun j => (Equiv.sumAssoc _ _ _ (i j)).getRight (hr'' j),
          funext fun j => (Sum.inr_getRight _ _).symm⟩
      have hv1 : ¬ ∀ j, (v j).isLeft := by
        intro h
        have e : Equiv.sumAssoc (X.idx j₁) (Y.idx j₁) (Z.idx j₁) (i j₁) = Sum.inr (v j₁) :=
          congrFun hv j₁
        rw [hc, Equiv.sumAssoc_apply_inr] at e
        have e' : v j₁ = Sum.inr c := (Sum.inr_injective e).symm
        have := h j₁
        rw [e', Sum.isLeft_inr] at this
        exact absurd this Bool.false_ne_true
      have hv2 : ¬ ∀ j, (v j).isRight := by
        intro h
        have e : Equiv.sumAssoc (X.idx j₂) (Y.idx j₂) (Z.idx j₂) (i j₂) = Sum.inr (v j₂) :=
          congrFun hv j₂
        have h3 := hr'' j₂
        rw [hu₂] at e h3
        rcases u₂ with a | b
        · rw [Equiv.sumAssoc_apply_inl_inl, Sum.isRight_inl] at h3
          exact absurd h3 Bool.false_ne_true
        · rw [Equiv.sumAssoc_apply_inl_inr] at e
          have e' : v j₂ = Sum.inl b := (Sum.inr_injective e).symm
          have := h j₂
          rw [e', Sum.isRight_inl] at this
          exact absurd this Bool.false_ne_true
      exact (congrArg (X.dsum (Y.dsum Z)).coeff hv).trans
        ((dsum_inr X (Y.dsum Z) v).trans (dsum_mixed Y Z hv1 hv2))
    · exact dsum_mixed X (Y.dsum Z) hl'' hr''

theorem isLeft_prodSumDistrib {α β γ : Type*} (x : α × (β ⊕ γ)) :
    (Equiv.prodSumDistrib α β γ x).isLeft = x.2.isLeft := by
  rcases x with ⟨a, b | c⟩ <;> rfl

theorem isRight_prodSumDistrib {α β γ : Type*} (x : α × (β ⊕ γ)) :
    (Equiv.prodSumDistrib α β γ x).isRight = x.2.isRight := by
  rcases x with ⟨a, b | c⟩ <;> rfl

theorem tmul_dsum' [Nonempty J] (X Y Z : Tensor K J) :
    RestrEq (X.tmul (Y.dsum Z)) ((X.tmul Y).dsum (X.tmul Z)) := by
  refine restrEq_of_equivs (fun j => Equiv.prodSumDistrib (X.idx j) (Y.idx j) (Z.idx j))
    (fun (i : (j : J) → X.idx j × (Y.idx j ⊕ Z.idx j)) => ?_)
  have e0 : (X.tmul (Y.dsum Z)).coeff i =
      X.coeff (fun j => (i j).1) * (Y.dsum Z).coeff (fun j => (i j).2) := rfl
  rw [e0]
  rcases pi_sum_cases (fun j => (i j).2) with ⟨b, hb⟩ | ⟨c, hc⟩ | ⟨hl, hr⟩
  · have e1 : (Y.dsum Z).coeff (fun j => (i j).2) = Y.coeff b :=
      (congrArg (Y.dsum Z).coeff hb).trans (dsum_inl Y Z b)
    have e2 : (fun j => Equiv.prodSumDistrib (X.idx j) (Y.idx j) (Z.idx j) (i j)) =
        fun j => Sum.inl ((i j).1, b j) := by
      funext j
      have h : (i j).2 = Sum.inl (b j) := congrFun hb j
      rcases hij : i j with ⟨p, w⟩
      rw [hij] at h
      simp only at h
      subst h
      rfl
    rw [e1]
    exact (dsum_inl (X.tmul Y) (X.tmul Z) (fun j => ((i j).1, b j))).symm.trans
      (congrArg ((X.tmul Y).dsum (X.tmul Z)).coeff e2.symm)
  · have e1 : (Z.dsum Z).coeff (fun j => Sum.inr (c j)) = Z.coeff c := dsum_inr Z Z c
    have e1 : (Y.dsum Z).coeff (fun j => (i j).2) = Z.coeff c :=
      (congrArg (Y.dsum Z).coeff hc).trans (dsum_inr Y Z c)
    have e2 : (fun j => Equiv.prodSumDistrib (X.idx j) (Y.idx j) (Z.idx j) (i j)) =
        fun j => Sum.inr ((i j).1, c j) := by
      funext j
      have h : (i j).2 = Sum.inr (c j) := congrFun hc j
      rcases hij : i j with ⟨p, w⟩
      rw [hij] at h
      simp only at h
      subst h
      rfl
    rw [e1]
    exact (dsum_inr (X.tmul Y) (X.tmul Z) (fun j => ((i j).1, c j))).symm.trans
      (congrArg ((X.tmul Y).dsum (X.tmul Z)).coeff e2.symm)
  · rw [dsum_mixed Y Z hl hr, mul_zero]
    have c1 : ¬ ∀ j, (Equiv.prodSumDistrib (X.idx j) (Y.idx j) (Z.idx j) (i j)).isLeft := by
      simp only [isLeft_prodSumDistrib]
      exact hl
    have c2 : ¬ ∀ j, (Equiv.prodSumDistrib (X.idx j) (Y.idx j) (Z.idx j) (i j)).isRight := by
      simp only [isRight_prodSumDistrib]
      exact hr
    exact (dsum_mixed (X.tmul Y) (X.tmul Z)
      (i := fun j => Equiv.prodSumDistrib (X.idx j) (Y.idx j) (Z.idx j) (i j)) c1 c2).symm

theorem unit_succ [Nonempty J] (n : ℕ) :
    RestrEq (unit (n + 1) : Tensor K J) ((unit n).dsum (unit 1)) := by
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  refine restrEq_of_equivs (fun j => (finSumFinEquiv (m := n) (n := 1)).symm)
    (fun (i : (j : J) → Fin (n + 1)) => ?_)
  rw [unit_coeff]
  rcases pi_sum_cases (fun j => (finSumFinEquiv (m := n) (n := 1)).symm (i j)) with
    ⟨a, ha⟩ | ⟨b, hb⟩ | ⟨hl, hr⟩
  · refine Eq.trans ?_ ((congrArg ((unit n).dsum (unit 1) : Tensor K J).coeff ha).trans
      (dsum_inl (unit n) (unit 1) a)).symm
    rw [unit_coeff]
    have hi : ∀ j, i j = Fin.castAdd 1 (a j) := fun j => by
      have := congrFun ha j
      simp only [Equiv.symm_apply_eq, finSumFinEquiv_apply_left] at this
      exact this
    congr 1
    apply propext
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨a j₀, fun j => ?_⟩
      have := (hs j).trans (hs j₀).symm
      rw [hi, hi] at this
      exact Fin.castAdd_injective _ _ this
    · rintro ⟨s, hs⟩
      exact ⟨Fin.castAdd 1 s, fun j => by rw [hi, hs]⟩
  · refine Eq.trans ?_ ((congrArg ((unit n).dsum (unit 1) : Tensor K J).coeff hb).trans
      (dsum_inr (unit n) (unit 1) b)).symm
    rw [unit_coeff]
    have hi : ∀ j, i j = Fin.natAdd n (b j) := fun j => by
      have := congrFun hb j
      simp only [Equiv.symm_apply_eq, finSumFinEquiv_apply_right] at this
      exact this
    rw [ite_eq_left ⟨Fin.natAdd n 0, fun j => by rw [hi, Subsingleton.elim (b j) 0]⟩,
      ite_eq_left ⟨0, fun j => Subsingleton.elim _ _⟩]
  · refine Eq.trans ?_ (dsum_mixed (unit n) (unit 1) hl hr).symm
    rw [ite_eq_right]
    rintro ⟨s, hs⟩
    have hall : ∀ j, (finSumFinEquiv (m := n) (n := 1)).symm (i j) =
        (finSumFinEquiv (m := n) (n := 1)).symm s := fun j => by rw [hs j]
    rcases h : (finSumFinEquiv (m := n) (n := 1)).symm s with a | b
    · exact hl (fun j => by rw [hall j, h]; rfl)
    · exact hr (fun j => by rw [hall j, h]; rfl)

theorem tpow_zero' (T : Tensor K J) : RestrEq (T.tpow 0) (unit 1) := by
  refine ⟨le_of_maps (fun j (_ : Fin 0 → T.idx j) => (0 : Fin 1))
      (fun (i : (j : J) → Fin 0 → T.idx j) => ?_),
    le_of_maps (fun j (_ : Fin 1) => (fun t => Fin.elim0 t : Fin 0 → T.idx j))
      (fun (i : (j : J) → Fin 1) => ?_)⟩
  · exact (Fin.prod_univ_zero (fun t : Fin 0 => T.coeff (fun j => i j t))).trans
      (unit_one_coeff (fun _ => (0 : Fin 1))).symm
  · exact (unit_one_coeff i).trans (Fin.prod_univ_zero (fun t : Fin 0 =>
      T.coeff (fun j => (fun t => Fin.elim0 t : Fin 0 → T.idx j) t))).symm

theorem tpow_succ' (T : Tensor K J) (k : ℕ) :
    RestrEq (T.tpow (k + 1)) ((T.tpow k).tmul T) := by
  refine ⟨le_of_maps (fun j (f : Fin (k + 1) → T.idx j) =>
      ((Fin.init f, f (Fin.last k)) : (Fin k → T.idx j) × T.idx j))
    (fun (i : (j : J) → Fin (k + 1) → T.idx j) => ?_),
    le_of_maps (fun j (p : (Fin k → T.idx j) × T.idx j) =>
      (Fin.snoc p.1 p.2 : Fin (k + 1) → T.idx j))
    (fun (i : (j : J) → (Fin k → T.idx j) × T.idx j) => ?_)⟩
  · show ∏ t : Fin (k + 1), T.coeff (fun j => i j t) =
      (∏ t : Fin k, T.coeff (fun j => Fin.init (i j) t)) * T.coeff (fun j => i j (Fin.last k))
    rw [Fin.prod_univ_castSucc]
    rfl
  · show (∏ t : Fin k, T.coeff (fun j => (i j).1 t)) * T.coeff (fun j => (i j).2) =
      ∏ t : Fin (k + 1), T.coeff (fun j => (Fin.snoc (i j).1 (i j).2 : Fin (k + 1) → T.idx j) t)
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]

end Laws

end CapsetPaper.Tensor

end
