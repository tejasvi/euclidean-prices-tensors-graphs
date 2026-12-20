module

public import CapsetPaper.PartII.Zhou.Profile
public import CapsetPaper.Tensor.Group
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Appendix C (`app:zhou`), Part 4: Grouping, Theorem 8.3 (`H_zhou`), and `H_zhou_KN`

Formalizes §C.12 and Remark `rem:H14-fields` of Paper II v7 (`FINAL_8`, lines 3193–3329),
completely proving Paper II's named external hypotheses `H_zhou K` (Theorem 8.3) and
`H_zhou_KN K` (`τ(K_N) ≤ N² / 4`) over every infinite field with zero external hypotheses, and
over every field `K` from `H_field K (AlgebraicClosure K)` (`(H3)`) alone:
* `group_mono`, `group_tmul`, `group_dsum`, `group_unit`, `group_wire_ne`, `group_wire_eq`,
  `pullbackGroup`, `pullbackGroup_d` (**Lemma `lem:H14-grouping`**).
* `cor_H14_quadratic_infinite` (**Corollary `cor:H14-quadratic`**): over every infinite field `K`,
  `2 ∑_{u, v} λ_u λ_v d_F(u, v) ≤ 1` for every probability vector `λ`.
* `zhou_infinite` (`[Infinite K] → H_zhou K`) and `zhou_KN_infinite` (`[Infinite K] → H_zhou_KN K`).
* `thm_H14_main_of_H_field`, `zhou_of_H_field` (`H_field K (AlgebraicClosure K) → H_zhou K`), and
  `zhou_KN_of_H_field` (`H_field K (AlgebraicClosure K) → H_zhou_KN K`) (**Remark `rem:H14-fields`**).
-/

@[expose] public section

namespace CapsetPaper.PartII.Zhou

open CapsetPaper CapsetPaper.Tensor Finset NNReal

universe u

/-! ### Grouping (`lem:H14-grouping`) -/

section Grouping

variable {K : Type u} [Field K]
variable {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- Canonical equivalence between fiberwise tuples `(v : V) → (i : {i // κ i = v}) → α i.1` and
flat tuples `(i : ι) → α i`. -/
def fiberEquiv (κ : ι → V) (α : ι → Type) :
    ((v : V) → (i : {i : ι // κ i = v}) → α i.1) ≃ ((i : ι) → α i) where
  toFun g i := g (κ i) ⟨i, rfl⟩
  invFun f _ i := f i.1
  left_inv g := by
    funext v ⟨i, hi⟩
    subst hi; rfl
  right_inv _ := rfl

/-- **Lemma `lem:H14-grouping`(a)**: grouping preserves restriction. -/
theorem group_mono (κ : ι → V) {X Y : Tensor K ι} (h : X ≤ Y) :
    X.group κ ≤ Y.group κ := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun v f g => ∏ i : {i : ι // κ i = v}, A i.1 (f i) (g i), fun g => ?_⟩
  show X.coeff (fiberEquiv κ X.idx g) =
    ∑ g' : (v : V) → (i : {i : ι // κ i = v}) → Y.idx i.1,
      (∏ v : V, ∏ i : {i : ι // κ i = v}, A i.1 (g v i) (g' v i)) *
        Y.coeff (fiberEquiv κ Y.idx g')
  rw [hA (fiberEquiv κ X.idx g)]
  symm
  refine Fintype.sum_equiv (fiberEquiv κ Y.idx) _ _ fun g' => ?_
  congr 1
  have hfib := Fintype.prod_fiberwise κ (fun i => A i (fiberEquiv κ X.idx g i) (fiberEquiv κ Y.idx g' i))
  rw [← hfib]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
  subst hi; rfl

/-- **Lemma `lem:H14-grouping`(b)**: `(X ⊗ Y).group κ ~ (X.group κ) ⊗ (Y.group κ)`. -/
theorem group_tmul (κ : ι → V) (X Y : Tensor K ι) :
    RestrEq ((X.tmul Y).group κ) ((X.group κ).tmul (Y.group κ)) := by
  refine restrEq_of_equivs
    (fun v => Equiv.arrowProdEquivProdArrow {i : ι // κ i = v} (fun i => X.idx i.1) (fun i => Y.idx i.1))
    (fun _ => rfl)

/-- **Lemma `lem:H14-grouping`(c)**: for surjective `κ` and nonempty `V`,
`(X ⊕ Y).group κ ~ (X.group κ) ⊕ (Y.group κ)`. -/
theorem group_dsum [Nonempty V] (κ : ι → V) (hκ : Function.Surjective κ) (X Y : Tensor K ι) :
    RestrEq ((X.dsum Y).group κ) ((X.group κ).dsum (Y.group κ)) := by
  classical
  have hne_fib : ∀ v : V, Nonempty {i : ι // κ i = v} := fun v =>
    let ⟨i, hi⟩ := hκ v; ⟨⟨i, hi⟩⟩
  have hne_ι : Nonempty ι := let ⟨v₀⟩ := (inferInstance : Nonempty V); let ⟨i, _⟩ := hκ v₀; ⟨i⟩
  constructor
  · -- `(X ⊕ Y).group κ ≤ (X.group κ) ⊕ (Y.group κ)` via `0/1` local matrices.
    let M : ∀ v : V,
        ((i : {i : ι // κ i = v}) → X.idx i.1 ⊕ Y.idx i.1) →
        (((i : {i : ι // κ i = v}) → X.idx i.1) ⊕ ((i : {i : ι // κ i = v}) → Y.idx i.1)) → K :=
      fun v g q => match q with
        | Sum.inl a => if g = (fun i => Sum.inl (a i)) then 1 else 0
        | Sum.inr b => if g = (fun i => Sum.inr (b i)) then 1 else 0
    refine ⟨M, fun (g : (v : V) → (i : {i : ι // κ i = v}) → X.idx i.1 ⊕ Y.idx i.1) => ?_⟩
    show (X.dsum Y).coeff (fun i => g (κ i) ⟨i, rfl⟩) =
      ∑ q : (v : V) → (((i : {i : ι // κ i = v}) → X.idx i.1) ⊕ ((i : {i : ι // κ i = v}) → Y.idx i.1)),
        (∏ v : V, M v (g v) (q v)) * ((X.group κ).dsum (Y.group κ)).coeff q
    rcases pi_sum_cases (fun i => g (κ i) ⟨i, rfl⟩) with ⟨a, ha⟩ | ⟨b, hb⟩ | ⟨hl, hr⟩
    · let q₀ : (v : V) → (((i : {i : ι // κ i = v}) → X.idx i.1) ⊕ ((i : {i : ι // κ i = v}) → Y.idx i.1)) :=
        fun v => Sum.inl (fun i => a i.1)
      have hg_eq : ∀ v : V, g v = fun (i : {i : ι // κ i = v}) => Sum.inl (a i.1) := fun v => by
        funext ⟨i, hi⟩; subst hi; exact congrFun ha i
      rw [ha, dsum_inl, Finset.sum_eq_single q₀]
      · have hprod1 : ∏ v : V, M v (g v) (q₀ v) = 1 :=
          Finset.prod_eq_one fun v _ => by dsimp only [M, q₀]; rw [ite_eq_left (hg_eq v)]
        rw [hprod1, one_mul]
        exact (dsum_inl (X.group κ) (Y.group κ) (fun v i => a i.1)).symm
      · intro q _ hne
        have hex : ∃ v : V, q v ≠ q₀ v := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨v, hv⟩ := hex
        have hM0 : M v (g v) (q v) = 0 := by
          dsimp only [M]
          rcases hqv : q v with a' | b'
          · dsimp only; rw [ite_eq_right]
            intro heq; apply hv; rw [hqv]; congr 1; funext i
            exact Sum.inl_injective (congrFun (heq.symm.trans (hg_eq v)) i)
          · dsimp only; rw [ite_eq_right]
            intro heq; obtain ⟨i₀⟩ := hne_fib v
            exact absurd (congrFun (heq.symm.trans (hg_eq v)) i₀) (by simp)
        rw [Finset.prod_eq_zero (Finset.mem_univ v) hM0, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · let q₀ : (v : V) → (((i : {i : ι // κ i = v}) → X.idx i.1) ⊕ ((i : {i : ι // κ i = v}) → Y.idx i.1)) :=
        fun v => Sum.inr (fun i => b i.1)
      have hg_eq : ∀ v : V, g v = fun (i : {i : ι // κ i = v}) => Sum.inr (b i.1) := fun v => by
        funext ⟨i, hi⟩; subst hi; exact congrFun hb i
      rw [hb, dsum_inr, Finset.sum_eq_single q₀]
      · have hprod1 : ∏ v : V, M v (g v) (q₀ v) = 1 :=
          Finset.prod_eq_one fun v _ => by dsimp only [M, q₀]; rw [ite_eq_left (hg_eq v)]
        rw [hprod1, one_mul]
        exact (dsum_inr (X.group κ) (Y.group κ) (fun v i => b i.1)).symm
      · intro q _ hne
        have hex : ∃ v : V, q v ≠ q₀ v := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨v, hv⟩ := hex
        have hM0 : M v (g v) (q v) = 0 := by
          dsimp only [M]
          rcases hqv : q v with a' | b'
          · dsimp only; rw [ite_eq_right]
            intro heq; obtain ⟨i₀⟩ := hne_fib v
            exact absurd (congrFun (heq.symm.trans (hg_eq v)) i₀) (by simp)
          · dsimp only; rw [ite_eq_right]
            intro heq; apply hv; rw [hqv]; congr 1; funext i
            exact Sum.inr_injective (congrFun (heq.symm.trans (hg_eq v)) i)
        rw [Finset.prod_eq_zero (Finset.mem_univ v) hM0, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [dsum_mixed X Y hl hr]
      symm
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hM : ∀ v : V, M v (g v) (q v) ≠ 0
      · have hq_left : ¬ ∀ v : V, (q v).isLeft := by
          intro hqL
          apply hl; intro i
          have h1 := hM (κ i)
          rcases hqv : q (κ i) with a' | b'
          · dsimp only [M] at h1; rw [hqv] at h1
            have heq : g (κ i) = fun k => Sum.inl (a' k) := by
              by_contra hne; exact h1 (ite_eq_right hne)
            rw [congrFun heq ⟨i, rfl⟩]; rfl
          · have := hqL (κ i); rw [hqv] at this; simp at this
        have hq_right : ¬ ∀ v : V, (q v).isRight := by
          intro hqR
          apply hr; intro i
          have h1 := hM (κ i)
          rcases hqv : q (κ i) with a' | b'
          · have := hqR (κ i); rw [hqv] at this; simp at this
          · dsimp only [M] at h1; rw [hqv] at h1
            have heq : g (κ i) = fun k => Sum.inr (b' k) := by
              by_contra hne; exact h1 (ite_eq_right hne)
            rw [congrFun heq ⟨i, rfl⟩]; rfl
        exact mul_eq_zero_of_right _ (dsum_mixed (X.group κ) (Y.group κ) hq_left hq_right)
      · push Not at hM
        obtain ⟨v, hv⟩ := hM
        rw [Finset.prod_eq_zero (Finset.mem_univ v) hv, zero_mul]
  · -- `(X.group κ) ⊕ (Y.group κ) ≤ (X ⊕ Y).group κ` via `le_of_maps`.
    let e : ∀ v : V, ((X.group κ).dsum (Y.group κ)).idx v → ((X.dsum Y).group κ).idx v := fun v q =>
      match q with
      | Sum.inl a => fun i => Sum.inl (a i)
      | Sum.inr b => fun i => Sum.inr (b i)
    refine le_of_maps (X := (X.group κ).dsum (Y.group κ)) (Y := (X.dsum Y).group κ) e (fun q => ?_)
    rcases pi_sum_cases q with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨hl, hr⟩
    · rw [dsum_inl]
      show (X.group κ).coeff a = (X.dsum Y).coeff (fun i => Sum.inl (a (κ i) ⟨i, rfl⟩))
      rw [dsum_inl]; rfl
    · rw [dsum_inr]
      show (Y.group κ).coeff b = (X.dsum Y).coeff (fun i => Sum.inr (b (κ i) ⟨i, rfl⟩))
      rw [dsum_inr]; rfl
    · rw [dsum_mixed _ _ hl hr]
      symm
      have hl' : ¬ ∀ i : ι, (e (κ i) (q (κ i)) ⟨i, rfl⟩).isLeft := by
        intro hL
        apply hl; intro v
        obtain ⟨i, hi⟩ := hκ v
        have h1 := hL i
        subst hi
        rcases hqv : q (κ i) with a | b
        · rfl
        · simp [e, hqv] at h1
      have hr' : ¬ ∀ i : ι, (e (κ i) (q (κ i)) ⟨i, rfl⟩).isRight := by
        intro hR
        apply hr; intro v
        obtain ⟨i, hi⟩ := hκ v
        have h1 := hR i
        subst hi
        rcases hqv : q (κ i) with a | b
        · simp [e, hqv] at h1
        · rfl
      exact dsum_mixed X Y hl' hr'

/-- **Lemma `lem:H14-grouping`(d)**: for surjective `κ` and nonempty `V`,
`⟨r⟩.group κ ~ ⟨r⟩`. -/
theorem group_unit [Nonempty V] (κ : ι → V) (hκ : Function.Surjective κ) (r : ℕ) :
    RestrEq ((Tensor.unit r : Tensor K ι).group κ) (Tensor.unit r) := by
  have hne_ι : Nonempty ι := let ⟨v₀⟩ := (inferInstance : Nonempty V); let ⟨i, _⟩ := hκ v₀; ⟨i⟩
  constructor
  · exact le_unit_of_hasDecomp
      (hasDecomp_mono (hasDecomp_group (exists_decomp_rank (Tensor.unit r : Tensor K ι)) κ) (rank_unit_le r))
  · refine le_of_maps (X := Tensor.unit r) (Y := (Tensor.unit r : Tensor K ι).group κ)
      (fun _ s _ => s) (fun (g : V → Fin r) => ?_)
    refine (unit_coeff r g).trans (Eq.trans ?_ (unit_coeff r (fun i => g (κ i))).symm)
    congr 1; apply propext
    constructor
    · rintro ⟨s, hs⟩; exact ⟨s, fun i => hs (κ i)⟩
    · rintro ⟨s, hs⟩; refine ⟨s, fun v => ?_⟩; obtain ⟨i, rfl⟩ := hκ v; exact hs i

/-- **Lemma `lem:H14-grouping`(e), distinct images**: if `κ a ≠ κ b`, then
`E_{a, b}(2).group κ ~ E_{κ a, κ b}(2)`. -/
theorem group_wire_ne (κ : ι → V) {a b : ι} (hκab : κ a ≠ κ b) :
    RestrEq ((Tensor.wire s(a, b) 2 : Tensor K ι).group κ) (Tensor.wire s(κ a, κ b) 2) := by
  classical
  have hab : a ≠ b := fun h => hκab (congrArg κ h)
  -- For each `v : V`, construct the bijection `((i : {i // κ i = v}) → Fin (if i.1 ∈ s(a, b) then 2 else 1)) ≃ Fin (if v ∈ s(κ a, κ b) then 2 else 1)`:
  have hmem_iff : ∀ v : V, (v ∈ s(κ a, κ b)) ↔ (v = κ a ∨ v = κ b) := fun v => Sym2.mem_iff
  let eqv : ∀ v : V,
      ((i : {i : ι // κ i = v}) → Fin (if i.1 ∈ s(a, b) then 2 else 1)) ≃
      Fin (if v ∈ s(κ a, κ b) then 2 else 1) := fun v =>
    if hva : v = κ a then
      { toFun := fun f =>
          Fin.cast (by
            have h1 : a ∈ s(a, b) := Sym2.mem_mk_left a b
            have h2 : v ∈ s(κ a, κ b) := by rw [hva]; exact Sym2.mem_mk_left _ _
            rw [ite_eq_left h1, ite_eq_left h2]) (f ⟨a, hva.symm⟩)
        invFun := fun x i =>
          if hia : i.1 = a then
            Fin.cast (by
              have h1 : i.1 ∈ s(a, b) := by rw [hia]; exact Sym2.mem_mk_left a b
              have h2 : v ∈ s(κ a, κ b) := by rw [hva]; exact Sym2.mem_mk_left _ _
              rw [ite_eq_left h1, ite_eq_left h2]) x
          else
            ⟨0, by
              have hn : i.1 ∉ s(a, b) := by
                intro hm; rcases Sym2.mem_iff.1 hm with h | h
                · exact hia h
                · exact hκab (hva.symm.trans (i.2.symm.trans (congrArg κ h)))
              rw [ite_eq_right hn]; norm_num⟩
        left_inv := fun f => by
          funext i
          by_cases hia : i.1 = a
          · rcases i with ⟨i', hi'⟩; dsimp only at hia; subst hia
            dsimp only; rw [dite_eq_left rfl]; apply Fin.ext; simp
          · dsimp only; rw [dite_eq_right hia]; apply Fin.ext
            have hn : i.1 ∉ s(a, b) := by
              intro hm; rcases Sym2.mem_iff.1 hm with h | h
              · exact hia h
              · exact hκab (hva.symm.trans (i.2.symm.trans (congrArg κ h)))
            have hlt : (f i).val < 1 := lt_of_lt_of_eq (f i).isLt (ite_eq_right hn)
            change (0 : ℕ) = (f i).val; omega
        right_inv := fun x => by apply Fin.ext; simp }
    else if hvb : v = κ b then
      { toFun := fun f =>
          Fin.cast (by
            have h1 : b ∈ s(a, b) := Sym2.mem_mk_right a b
            have h2 : v ∈ s(κ a, κ b) := by rw [hvb]; exact Sym2.mem_mk_right _ _
            rw [ite_eq_left h1, ite_eq_left h2]) (f ⟨b, hvb.symm⟩)
        invFun := fun x i =>
          if hib : i.1 = b then
            Fin.cast (by
              have h1 : i.1 ∈ s(a, b) := by rw [hib]; exact Sym2.mem_mk_right a b
              have h2 : v ∈ s(κ a, κ b) := by rw [hvb]; exact Sym2.mem_mk_right _ _
              rw [ite_eq_left h1, ite_eq_left h2]) x
          else
            ⟨0, by
              have hn : i.1 ∉ s(a, b) := by
                intro hm; rcases Sym2.mem_iff.1 hm with h | h
                · exact hva (i.2.symm.trans (congrArg κ h))
                · exact hib h
              rw [ite_eq_right hn]; norm_num⟩
        left_inv := fun f => by
          funext i
          by_cases hib : i.1 = b
          · rcases i with ⟨i', hi'⟩; dsimp only at hib; subst hib
            dsimp only; rw [dite_eq_left rfl]; apply Fin.ext; simp
          · dsimp only; rw [dite_eq_right hib]; apply Fin.ext
            have hn : i.1 ∉ s(a, b) := by
              intro hm; rcases Sym2.mem_iff.1 hm with h | h
              · exact hva (i.2.symm.trans (congrArg κ h))
              · exact hib h
            have hlt : (f i).val < 1 := lt_of_lt_of_eq (f i).isLt (ite_eq_right hn)
            change (0 : ℕ) = (f i).val; omega
        right_inv := fun x => by apply Fin.ext; simp }
    else
      have hvn : v ∉ s(κ a, κ b) := fun hm => by rcases Sym2.mem_iff.1 hm with h | h <;> contradiction
      { toFun := fun _ => ⟨0, by rw [ite_eq_right hvn]; norm_num⟩
        invFun := fun _ i => ⟨0, by
          have hn : i.1 ∉ s(a, b) := by
            intro hm; rcases Sym2.mem_iff.1 hm with h | h
            · exact hva (i.2.symm.trans (congrArg κ h))
            · exact hvb (i.2.symm.trans (congrArg κ h))
          rw [ite_eq_right hn]; norm_num⟩
        left_inv := fun f => by
          funext i; apply Fin.ext
          have hn : i.1 ∉ s(a, b) := by
            intro hm; rcases Sym2.mem_iff.1 hm with h | h
            · exact hva (i.2.symm.trans (congrArg κ h))
            · exact hvb (i.2.symm.trans (congrArg κ h))
          have hlt : (f i).val < 1 := lt_of_lt_of_eq (f i).isLt (ite_eq_right hn)
          dsimp only; omega
        right_inv := fun x => by
          apply Fin.ext
          have hlt : x.val < 1 := lt_of_lt_of_eq x.isLt (ite_eq_right hvn)
          dsimp only; omega }
  refine restrEq_of_equivs eqv
    (fun (g : (v : V) → (i : {i : ι // κ i = v}) → Fin (if i.1 ∈ s(a, b) then 2 else 1)) => ?_)
  show (Tensor.wire s(a, b) 2 : Tensor K ι).coeff (fun i => g (κ i) ⟨i, rfl⟩) =
    (Tensor.wire s(κ a, κ b) 2 : Tensor K V).coeff (fun v => eqv v (g v))
  rw [wire_coeff, wire_coeff]
  have hval_a : (eqv (κ a) (g (κ a))).val = (g (κ a) ⟨a, rfl⟩).val := by
    dsimp only [eqv]; rw [dite_eq_left rfl]; simp
  have hval_b : (eqv (κ b) (g (κ b))).val = (g (κ b) ⟨b, rfl⟩).val := by
    dsimp only [eqv]; rw [dite_eq_right hκab.symm, dite_eq_left rfl]; simp
  congr 1; apply propext
  constructor
  · intro H v w hv hw
    have hab_eq := H a b (Sym2.mem_mk_left a b) (Sym2.mem_mk_right a b)
    rcases Sym2.mem_iff.1 hv with rfl | rfl <;> rcases Sym2.mem_iff.1 hw with rfl | rfl
    · rfl
    · rw [hval_a, hval_b]; exact hab_eq
    · rw [hval_a, hval_b]; exact hab_eq.symm
    · rfl
  · intro H v w hv hw
    have hab_eq := H (κ a) (κ b) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    rw [hval_a, hval_b] at hab_eq
    rcases Sym2.mem_iff.1 hv with rfl | rfl <;> rcases Sym2.mem_iff.1 hw with rfl | rfl
    · rfl
    · exact hab_eq
    · exact hab_eq.symm
    · rfl

/-- **Lemma `lem:H14-grouping`(e), equal images**: if `κ a = κ b`, then
`E_{a, b}(2).group κ ~ ⟨1⟩`. -/
theorem group_wire_eq [Nonempty V] (κ : ι → V) {a b : ι} (hκab : κ a = κ b) :
    RestrEq ((Tensor.wire s(a, b) 2 : Tensor K ι).group κ) (Tensor.unit 1) := by
  classical
  set u := κ a
  constructor
  · refine le_unit_of_hasDecomp
      ⟨fun _ v (f : (i : {i : ι // κ i = v}) → Fin (if i.1 ∈ s(a, b) then 2 else 1)) =>
        if hv : v = u then
          (if (f ⟨a, hv.symm⟩).val = (f ⟨b, hκab.symm.trans hv.symm⟩).val then (1 : K) else 0)
        else 1,
       fun (g : (v : V) → (i : {i : ι // κ i = v}) → Fin (if i.1 ∈ s(a, b) then 2 else 1)) => ?_⟩
    show (Tensor.wire s(a, b) 2 : Tensor K ι).coeff (fun i => g (κ i) ⟨i, rfl⟩) =
      ∑ _s : Fin 1, ∏ v : V, if hv : v = u then
        (if (g v ⟨a, hv.symm⟩).val = (g v ⟨b, hκab.symm.trans hv.symm⟩).val then (1 : K) else 0)
      else 1
    rw [wire_coeff, Fin.sum_univ_one, Finset.prod_eq_single u]
    · rw [dite_eq_left rfl]
      have hgb : (g u ⟨b, hκab.symm⟩).val = (g (κ b) ⟨b, rfl⟩).val := by
        have hgen : ∀ (w : V) (hw : κ b = w), (g w ⟨b, hw⟩).val = (g (κ b) ⟨b, rfl⟩).val := by
          rintro _ rfl; rfl
        exact hgen u hκab.symm
      rw [hgb]
      congr 1; apply propext
      constructor
      · intro H; exact H a b (Sym2.mem_mk_left a b) (Sym2.mem_mk_right a b)
      · intro heq v w hv hw
        rcases Sym2.mem_iff.1 hv with rfl | rfl <;> rcases Sym2.mem_iff.1 hw with rfl | rfl
        · rfl
        · exact heq
        · exact heq.symm
        · rfl
    · intro v _ hne; rw [dite_eq_right hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · refine unit_one_le ?_
    obtain ⟨f₀, hf₀⟩ := wire_nonzero_of_pos (K := K) (J := ι) s(a, b) (show 1 ≤ 2 by omega)
    exact ⟨fun _ i => f₀ i.1, hf₀⟩

/-- **Lemma `lem:H14-grouping`**: pulling back a spectral point `F` on `V` along a surjective
grouping `κ : ι → V` gives a spectral point `pullbackGroup F κ hκ` on `ι`. -/
def pullbackGroup [Nonempty V] (F : SpectralPoint K V) (κ : ι → V) (hκ : Function.Surjective κ) :
    SpectralPoint K ι where
  toFun T := F (T.group κ)
  map_unit' r := by rw [sp_eq_of_restrEq F (group_unit κ hκ r), F.map_unit' r]
  mono' _ _ h := F.mono' _ _ (group_mono κ h)
  map_dsum' X Y := by rw [sp_eq_of_restrEq F (group_dsum κ hκ X Y), F.map_dsum']
  map_tmul' X Y := by rw [sp_eq_of_restrEq F (group_tmul κ X Y), F.map_tmul']

theorem pullbackGroup_d [Nonempty V] (F : SpectralPoint K V) (κ : ι → V)
    (hκ : Function.Surjective κ) (a b : ι) :
    (pullbackGroup F κ hκ).d a b = F.d (κ a) (κ b) := by
  unfold SpectralPoint.d SpectralPoint.price pullbackGroup
  dsimp only
  by_cases h : κ a = κ b
  · rw [sp_eq_of_restrEq F (group_wire_eq κ h), sp_map_unit_one, h]
    have hd := sp_d_self F (κ b)
    unfold SpectralPoint.d SpectralPoint.price at hd
    rw [hd]; simp
  · rw [sp_eq_of_restrEq F (group_wire_ne κ h)]

end Grouping

/-! ### Quadratic mass inequality & Theorem 8.3 over infinite fields (`cor:H14-quadratic`) -/

section InfiniteFieldZhou

variable {K : Type u} [Field K]

/-- **Corollary `cor:H14-quadratic`**: over every infinite field `K`, for every finite `V`,
spectral point `F` on `V`, and probability vector `λ ∈ probVec V`,
`2 ∑_{u, v} λ_u λ_v d_F(u, v) ≤ 1`. -/
theorem cor_H14_quadratic_infinite [Infinite K] {V : Type} [Fintype V] [DecidableEq V]
    (F : SpectralPoint K V) {w : V → ℝ} (hw : w ∈ probVec V) :
    2 * ∑ u : V, ∑ v : V, w u * w v * F.d u v ≤ 1 := by
  classical
  rcases Nat.lt_or_ge (Fintype.card V) 2 with hlt | h2
  · rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h1
    · have hEmp : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
      have hsum : ∑ v : V, w v = 0 := Fintype.sum_empty _
      linarith [hw.2]
    · have hcard1 : Fintype.card V = 1 := by omega
      have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
      have hSub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 hcard1.le
      have hsum0 : ∑ u : V, ∑ v : V, w u * w v * F.d u v = 0 :=
        Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
          rw [Subsingleton.elim u v, sp_d_self, mul_zero]
      rw [hsum0]; norm_num
  · have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    -- Step 1: positive integer multiplicities `k : V → ℕ` (`k v ≥ 1`), `N = ∑ k v`:
    have hrat : ∀ k : V → ℕ, (∀ v, 1 ≤ k v) →
        2 * ∑ u : V, ∑ v : V,
            ((k u : ℝ) / ((∑ x : V, k x : ℕ) : ℝ)) *
            ((k v : ℝ) / ((∑ x : V, k x : ℕ) : ℝ)) * F.d u v ≤ 1 := by
      intro k hk
      set N := ∑ x : V, k x
      have hN_ge : 2 ≤ N := by
        calc 2 ≤ Fintype.card V := h2
          _ = ∑ _x : V, 1 := by simp
          _ ≤ ∑ x : V, k x := Finset.sum_le_sum fun x _ => hk x
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      let e : (Σ v : V, Fin (k v)) ≃ Fin N :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp [N])
      let κ : Fin N → V := fun i => (e.symm i).1
      have hκ_surj : Function.Surjective κ := fun v =>
        ⟨e ⟨v, ⟨0, hk v⟩⟩, by simp [κ]⟩
      have hfib_card : ∀ v : V, (Finset.univ.filter fun i : Fin N => κ i = v).card = k v := by
        intro v
        have hbij : (Finset.univ.filter fun i : Fin N => κ i = v).card = Fintype.card (Fin (k v)) := by
          refine Finset.card_bij (fun i hi =>
              cast (congrArg Fin (congrArg k (Finset.mem_filter.1 hi).2)) (e.symm i).2) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ hi₁ i₂ hi₂ heq
            apply e.symm.injective
            have h1 : (e.symm i₁).1 = v := (Finset.mem_filter.1 hi₁).2
            have h2 : (e.symm i₂).1 = v := (Finset.mem_filter.1 hi₂).2
            refine Sigma.ext (h1.trans h2.symm) ?_
            exact (cast_heq _ _).symm.trans ((heq_of_eq heq).trans (cast_heq _ _))
          · intro r _
            refine ⟨e ⟨v, r⟩, by simp [κ], ?_⟩
            have hgen : ∀ (p : Σ x : V, Fin (k x)), p = ⟨v, r⟩ → HEq p.2 r := by rintro _ rfl; rfl
            exact eq_of_heq ((cast_heq _ _).trans (hgen _ (e.symm_apply_apply ⟨v, r⟩)))
        simpa using hbij
      have hmain := thm_H14_main_infinite hN_ge (pullbackGroup F κ hκ_surj)
      simp_rw [pullbackGroup_d] at hmain
      -- Regroup `∑ i, ∑ j, F.d (κ i) (κ j)` by fibers of `κ`:
      have hgroup : ∑ i : Fin N, ∑ j : Fin N, F.d (κ i) (κ j) =
          ∑ u : V, ∑ v : V, (k u : ℝ) * (k v : ℝ) * F.d u v := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hinner : ∀ i ∈ Finset.univ.filter (fun i : Fin N => κ i = u),
            ∑ j : Fin N, F.d (κ i) (κ j) = ∑ v : V, (k v : ℝ) * F.d u v := fun i hi => by
          rw [(Finset.mem_filter.1 hi).2]
          rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hc : ∀ j ∈ Finset.univ.filter (fun j : Fin N => κ j = v), F.d u (κ j) = F.d u v :=
            fun j hj => by rw [(Finset.mem_filter.1 hj).2]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hfib_card v]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hfib_card u, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [hgroup] at hmain
      have hdiv : ∑ u : V, ∑ v : V,
            ((k u : ℝ) / (N : ℝ)) * ((k v : ℝ) / (N : ℝ)) * F.d u v =
          (∑ u : V, ∑ v : V, (k u : ℝ) * (k v : ℝ) * F.d u v) / (N : ℝ) ^ 2 := by
        simp_rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      rw [hdiv]
      have h1 : (∑ u : V, ∑ v : V, (k u : ℝ) * (k v : ℝ) * F.d u v) / (N : ℝ) ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hN_pos)]
        linarith
      linarith
    -- Step 2: approximate `w ∈ probVec V` by `k_m v = ⌊m * w v⌋₊ + 1 ≥ 1`:
    let km : ℕ → V → ℕ := fun m v => ⌊(m : ℝ) * w v⌋₊ + 1
    let Nm : ℕ → ℕ := fun m => ∑ v : V, km m v
    let wm : ℕ → V → ℝ := fun m v => (km m v : ℝ) / (Nm m : ℝ)
    have hkm_ge : ∀ m v, 1 ≤ km m v := fun _ _ => Nat.le_add_left 1 _
    have hwm_tendsto : Filter.Tendsto wm Filter.atTop (nhds w) := by
      rw [tendsto_pi_nhds]
      intro v₀
      set s := Fintype.card V
      have hNm_lo : ∀ m : ℕ, (m : ℝ) ≤ (Nm m : ℝ) := fun m => by
        have h1 : (m : ℝ) = ∑ v : V, (m : ℝ) * w v := by rw [← Finset.mul_sum, hw.2, mul_one]
        have h2 : ∑ v : V, (m : ℝ) * w v ≤ ∑ v : V, (km m v : ℝ) :=
          Finset.sum_le_sum fun v _ => by dsimp only [km]; push_cast; exact (Nat.lt_floor_add_one _).le
        have h3 : (Nm m : ℝ) = ∑ v : V, (km m v : ℝ) := by dsimp only [Nm]; push_cast; rfl
        linarith
      have hNm_hi : ∀ m : ℕ, (Nm m : ℝ) ≤ (m : ℝ) + (s : ℝ) := fun m => by
        have h1 : (m : ℝ) = ∑ v : V, (m : ℝ) * w v := by rw [← Finset.mul_sum, hw.2, mul_one]
        have h2 : ∑ v : V, (km m v : ℝ) ≤ ∑ v : V, ((m : ℝ) * w v + 1) :=
          Finset.sum_le_sum fun v _ => by
            dsimp only [km]; push_cast
            linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (hw.1 v))]
        have h3 : (Nm m : ℝ) = ∑ v : V, (km m v : ℝ) := by dsimp only [Nm]; push_cast; rfl
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
        linarith
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_gt (((s : ℝ) + 2) / ε + 1)
      refine ⟨max M 1, fun m hm => ?_⟩
      have hm1 : 1 ≤ m := le_trans (le_max_right M 1) hm
      have hmM : M ≤ m := le_trans (le_max_left M 1) hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hNm_pos : (0 : ℝ) < (Nm m : ℝ) := lt_of_lt_of_le hm_pos (hNm_lo m)
      have hwv_le1 : w v₀ ≤ 1 := by
        have := Finset.single_le_sum (fun v _ => hw.1 v) (Finset.mem_univ v₀)
        linarith [hw.2]
      have hki_lo : (m : ℝ) * w v₀ ≤ (km m v₀ : ℝ) := by
        dsimp only [km]; push_cast; exact (Nat.lt_floor_add_one _).le
      have hki_hi : (km m v₀ : ℝ) ≤ (m : ℝ) * w v₀ + 1 := by
        dsimp only [km]; push_cast
        linarith [Nat.floor_le (mul_nonneg hm_pos.le (hw.1 v₀))]
      rw [Real.dist_eq, abs_lt]
      have hdiv_lt : ((s : ℝ) + 2) / (m : ℝ) < ε := by
        rw [div_lt_iff₀ hm_pos]
        have : ((s : ℝ) + 2) / ε < (m : ℝ) :=
          lt_of_lt_of_le (by linarith) (by exact_mod_cast hmM : (M : ℝ) ≤ (m : ℝ))
        have := (div_lt_iff₀ hε).1 this
        linarith
      have hlo : w v₀ - wm m v₀ ≤ (s : ℝ) / (m : ℝ) := by
        dsimp only [wm]
        have h1 : w v₀ * (Nm m : ℝ) - (km m v₀ : ℝ) ≤ (s : ℝ) * w v₀ := by
          have := mul_le_mul_of_nonneg_left (hNm_hi m) (hw.1 v₀); linarith
        have h2 : w v₀ - (km m v₀ : ℝ) / (Nm m : ℝ) ≤ (s : ℝ) * w v₀ / (Nm m : ℝ) := by
          rw [sub_div' hNm_pos.ne', div_le_div_iff_of_pos_right hNm_pos]; exact h1
        have h3 : (s : ℝ) * w v₀ / (Nm m : ℝ) ≤ (s : ℝ) / (m : ℝ) := by
          calc (s : ℝ) * w v₀ / (Nm m : ℝ)
              ≤ (s : ℝ) * 1 / (Nm m : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwv_le1 (Nat.cast_nonneg s)) hNm_pos.le
            _ = (s : ℝ) / (Nm m : ℝ) := by rw [mul_one]
            _ ≤ (s : ℝ) / (m : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg s) hm_pos (hNm_lo m)
        linarith
      have hhi : wm m v₀ - w v₀ ≤ 1 / (m : ℝ) := by
        dsimp only [wm]
        have h1 : (km m v₀ : ℝ) - w v₀ * (Nm m : ℝ) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left (hNm_lo m) (hw.1 v₀); linarith
        have h2 : (km m v₀ : ℝ) / (Nm m : ℝ) - w v₀ ≤ 1 / (Nm m : ℝ) := by
          rw [div_sub' hNm_pos.ne', div_le_div_iff_of_pos_right hNm_pos]; linarith
        have h3 : 1 / (Nm m : ℝ) ≤ 1 / (m : ℝ) :=
          div_le_div_of_nonneg_left zero_le_one hm_pos (hNm_lo m)
        linarith
      have hs_div : (s : ℝ) / (m : ℝ) < ((s : ℝ) + 2) / (m : ℝ) :=
        div_lt_div_of_pos_right (by linarith) hm_pos
      have h1_div : (1 : ℝ) / (m : ℝ) < ((s : ℝ) + 2) / (m : ℝ) :=
        div_lt_div_of_pos_right (by linarith) hm_pos
      constructor <;> linarith
    let Q : (V → ℝ) → ℝ := fun x => 2 * ∑ u : V, ∑ v : V, x u * x v * F.d u v
    have hQ_cont : Continuous Q :=
      continuous_const.mul (continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ =>
        ((continuous_apply u).mul (continuous_apply v)).mul continuous_const)
    exact le_of_tendsto (hQ_cont.continuousAt.tendsto.comp hwm_tendsto)
      (Filter.Eventually.of_forall fun m => hrat (km m) (hkm_ge m))

/-- **Theorem 8.3 (`H_zhou K`) over every infinite field `K`** (zero external hypotheses!). -/
theorem zhou_infinite [Infinite K] : H_zhou K := by
  intro V _ _ F
  refine ⟨?_, sp_delta_univ_eq_one F⟩
  unfold PartII.Cq
  rcases isEmpty_or_nonempty V with hEmp | hNe
  · have hemp : probVec V = ∅ := by
      ext w; simp only [Set.mem_empty_iff_false, iff_false]
      intro hw
      have h0 : ∑ v : V, w v = 0 := Fintype.sum_empty _
      linarith [hw.2]
    rw [hemp, Set.image_empty, Real.sSup_empty]
    norm_num
  · have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hnonempty : ((fun w : V → ℝ => ∑ u, ∑ v, w u * w v * F.d u v) '' probVec V).Nonempty := by
      refine ⟨_, ⟨fun _ => (Fintype.card V : ℝ)⁻¹, ⟨fun _ => by positivity, ?_⟩, rfl⟩⟩
      simp [hcard_pos.ne']
    have hsup : sSup ((fun w : V → ℝ => ∑ u, ∑ v, w u * w v * F.d u v) '' probVec V) ≤ 1 / 2 := by
      refine csSup_le hnonempty ?_
      rintro _ ⟨w, hw, rfl⟩
      linarith [cor_H14_quadratic_infinite F hw]
    linarith

/-- Helper: `τ(K_N) ≤ N² / 4` follows from `∑_{i, j} d_F(i, j) ≤ N² / 2` for all spectral points on
`Fin N` (using Strassen's duality, which is proved in `Tensor.Strassen.Main`). -/
theorem zhou_KN_of_sum_d_bound
    (hbound : ∀ {n : ℕ}, 2 ≤ n → ∀ F : SpectralPoint K (Fin n),
      ∑ i : Fin n, ∑ j : Fin n, F.d i j ≤ (n : ℝ) ^ 2 / 2) :
    H_zhou_KN K := by
  classical
  intro N
  rcases Nat.lt_or_ge N 2 with hlt | h2
  · -- `N = 0` or `N = 1`: `K_N` has no edges, so `graphTensor K ⊤ 2` has `asymptoticRank = 1` and `tau = 0`.
    have hE : IsEmpty (⊤ : SimpleGraph (Fin N)).edgeSet := ⟨fun ⟨e, he⟩ => by
      obtain ⟨⟨u, v⟩, huv⟩ := Quot.exists_rep e
      have hne : u ≠ v := by rw [← huv] at he; exact he
      have : Fintype.card (Fin N) ≤ 1 := by rw [Fintype.card_fin]; omega
      exact hne (Fintype.card_le_one_iff.1 this u v)⟩
    have hark : (graphTensor K (⊤ : SimpleGraph (Fin N)) 2).asymptoticRank = 1 := by
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · exact Tensor.asymptoticRank_eq_one_of_isEmpty K _ fun i =>
          Finset.prod_of_isEmpty (s := Finset.univ) (f := fun e : (⊤ : SimpleGraph (Fin 0)).edgeSet =>
            (Tensor.wire e.1 2 : Tensor K (Fin 0)).coeff (fun j => i j e))
      · have hne : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
        have hre : RestrEq (graphTensor K (⊤ : SimpleGraph (Fin N)) 2) (Tensor.unit 1) := by
          refine restrEq_of_equivs
            (fun v => Equiv.ofUnique ((e : (⊤ : SimpleGraph (Fin N)).edgeSet) → Fin (if v ∈ e.1 then 2 else 1)) (Fin 1))
            (fun i => ?_)
          calc (graphTensor K (⊤ : SimpleGraph (Fin N)) 2).coeff i
              = ∏ e : (⊤ : SimpleGraph (Fin N)).edgeSet, _ := rfl
            _ = 1 := Finset.prod_of_isEmpty _
            _ = _ := (unit_one_coeff _).symm
        have h1 : (graphTensor K (⊤ : SimpleGraph (Fin N)) 2).asymptoticRank =
            (Tensor.unit 1 : Tensor K (Fin N)).asymptoticRank :=
          le_antisymm (asymptoticRank_mono hre.1) (asymptoticRank_mono hre.2)
        rw [h1]
        -- `(unit 1).asymptoticRank = 1`:
        refine le_antisymm ?_ (one_le_asymptoticRank ⟨fun _ => (0 : Fin 1), by rw [unit_one_coeff]; exact one_ne_zero⟩)
        have hle1 : ((Tensor.unit 1 : Tensor K (Fin N)).tpow 1).rank ≤ 1 := by
          have : (Tensor.unit 1 : Tensor K (Fin N)).tpow 1 ≤ Tensor.unit 1 :=
            Tensor.le_trans' (tpow_succ' _ 0).1 (Tensor.le_trans'
              (tmul_mono (tpow_zero' _).1 (le_refl' _)) (unit_one_tmul _).1)
          exact (le_unit_iff.1 this)
        have h2 := asymptoticRank_le_rpow (Tensor.unit 1 : Tensor K (Fin N)) (show 1 ≠ 0 by norm_num)
        calc (Tensor.unit 1 : Tensor K (Fin N)).asymptoticRank
            ≤ (((Tensor.unit 1 : Tensor K (Fin N)).tpow 1).rank : ℝ) ^ ((1 : ℕ) : ℝ)⁻¹ := h2
          _ ≤ (1 : ℝ) ^ ((1 : ℕ) : ℝ)⁻¹ :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle1) (by positivity)
          _ = 1 := by norm_num
    unfold tau
    rw [hark, Real.logb_one]
    positivity
  · have hcard : 2 ≤ Fintype.card (Fin N) := by rw [Fintype.card_fin]; exact h2
    have hne : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    obtain ⟨⟨F, hF⟩, _⟩ := strassenDuality K (Fin N) hcard (graphTensor K (⊤ : SimpleGraph (Fin N)) 2)
    unfold tau
    rw [← hF]; dsimp only
    unfold graphTensor
    rw [sp_map_bigTmul, NNReal.coe_prod,
      Real.logb_prod _ _ (fun e _ => ne_of_gt (lt_of_lt_of_le one_pos (sp_one_le_wire F e.1 (by omega))))]
    -- Show `2 * ∑ e : (⊤ : SimpleGraph (Fin N)).edgeSet, logb 2 (F (wire e 2)) = ∑ i, ∑ j, F.d i j`:
    have hedge : 2 * ∑ e : (⊤ : SimpleGraph (Fin N)).edgeSet, Real.logb 2 (F (Tensor.wire e.1 2) : ℝ) =
        ∑ i : Fin N, ∑ j : Fin N, F.d i j := by
      have hsplit : ∑ i : Fin N, ∑ j : Fin N, F.d i j =
          ∑ i : Fin N, ∑ j : Fin N,
            ((if i < j then F.d i j else 0) + (if j < i then F.d i j else 0)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h, not_lt.2 h.le]
        · simp [sp_d_self]
        · simp [h, not_lt.2 h.le]
      rw [hsplit]
      simp_rw [Finset.sum_add_distrib]
      have hsym : ∑ i : Fin N, ∑ j : Fin N, (if j < i then F.d i j else 0) =
          ∑ i : Fin N, ∑ j : Fin N, (if i < j then F.d i j else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [sp_d_comm F j i]
      rw [hsym, ← two_mul]
      congr 1
      let S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)
      have hsum_S : ∑ i : Fin N, ∑ j : Fin N, (if i < j then F.d i j else 0) =
          ∑ p ∈ S, F.d p.1 p.2 := by
        rw [← Fintype.sum_prod_type', Finset.sum_filter]
      rw [hsum_S]
      symm
      refine Finset.sum_bij (fun p hp =>
          (⟨s(p.1, p.2), by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact ne_of_lt hp⟩ : (⊤ : SimpleGraph (Fin N)).edgeSet)) ?_ ?_ ?_ ?_
      · intro p _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        have hsym2 : s(p₁.1, p₁.2) = s(p₂.1, p₂.2) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.1 hsym2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso; rw [h1, h2] at hp₁; exact lt_asymm hp₁ hp₂
      · intro e _
        obtain ⟨⟨u, v⟩, huv⟩ := Quot.exists_rep e.1
        have hne' : u ≠ v := by
          have hmem : e.1 ∈ (⊤ : SimpleGraph (Fin N)).edgeSet := e.2
          rw [← huv] at hmem; exact hmem
        rcases lt_or_gt_of_ne hne' with h | h
        · refine ⟨(u, v), by simp [S, h], Subtype.ext huv⟩
        · refine ⟨(v, u), by simp [S, h], Subtype.ext (by show s(v, u) = e.1; rw [Sym2.eq_swap]; exact huv)⟩
      · intro p _; rfl
    linarith [hbound h2 F]

/-- **`τ(K_N) ≤ N² / 4` (`H_zhou_KN K`) over every infinite field `K`** (zero external hypotheses!). -/
theorem zhou_KN_infinite [Infinite K] : H_zhou_KN K :=
  zhou_KN_of_sum_d_bound (fun hn F => thm_H14_main_infinite hn F)

end InfiniteFieldZhou

/-! ### Arbitrary fields via `(H3)` scalar extension (`rem:H14-fields`) -/

section ArbitraryFields

variable {K : Type u} [Field K]

/-- Scalar extension of a wire tensor along a field homomorphism is the wire tensor over the target
field (coefficients are `0` and `1`). -/
theorem wire_map_eq {L : Type*} [Field L] (f : K →+* L) {V : Type} [Fintype V] [DecidableEq V]
    (e : Sym2 V) (q : ℕ) :
    (Tensor.wire e q : Tensor K V).map f = (Tensor.wire e q : Tensor L V) := by
  unfold Tensor.map Tensor.wire Tensor.diag
  congr 1
  funext i
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- Lifting wire prices of any spectral point `F` over `K` to an algebraically closed (hence
infinite) extension `AlgebraicClosure K` via `H_field K (AlgebraicClosure K)`. -/
theorem exists_algClosure_spectralPoint_same_d (hfield : H_field K (AlgebraicClosure K))
    {V : Type} [Fintype V] [DecidableEq V] (F : SpectralPoint K V) :
    ∃ F' : SpectralPoint (AlgebraicClosure K) V, ∀ u v : V, F'.d u v = F.d u v := by
  let fam : V × V → Tensor K V := fun p => Tensor.wire s(p.1, p.2) 2
  have hmem : (fun p : V × V => F (fam p)) ∈
      {w : V × V → ℝ≥0 | ∃ F₀ : SpectralPoint K V, ∀ p, F₀ (fam p) = w p} := ⟨F, fun _ => rfl⟩
  rw [hfield V (V × V) fam] at hmem
  obtain ⟨F', hF'⟩ := hmem
  refine ⟨F', fun u v => ?_⟩
  unfold SpectralPoint.d SpectralPoint.price
  have h1 := hF' (u, v)
  dsimp only [fam] at h1
  rw [wire_map_eq (algebraMap K (AlgebraicClosure K))] at h1
  rw [h1]

/-- **Theorem `thm:H14-main` over every field `K`** (Remark `rem:H14-fields`): assuming `H_field`
for `K ⊆ AlgebraicClosure K`, every spectral point `F` on `Fin n` (`n ≥ 2`) satisfies
`∑_{i, j} d_F(i, j) ≤ n² / 2` (equivalently `∑_{i < j} d_F(i, j) ≤ n² / 4`). -/
theorem thm_H14_main_of_H_field (hfield : H_field K (AlgebraicClosure K))
    {n : ℕ} (hn : 2 ≤ n) (F : SpectralPoint K (Fin n)) :
    ∑ i : Fin n, ∑ j : Fin n, F.d i j ≤ (n : ℝ) ^ 2 / 2 := by
  obtain ⟨F', hF'⟩ := exists_algClosure_spectralPoint_same_d hfield F
  simp_rw [← hF']
  exact thm_H14_main_infinite hn F'

/-- **Theorem 8.3 (`H_zhou K`) over every field `K`** (Remark `rem:H14-fields`): eliminates `(H14)`
in favor of `(H3)` (`H_field K (AlgebraicClosure K)`). -/
theorem zhou_of_H_field (hfield : H_field K (AlgebraicClosure K)) : H_zhou K := by
  intro V _ _ F
  refine ⟨?_, sp_delta_univ_eq_one F⟩
  obtain ⟨F', hF'⟩ := exists_algClosure_spectralPoint_same_d hfield F
  have hEq : (fun u v => F.d u v) = (fun u v => F'.d u v) := by
    funext u v; exact (hF' u v).symm
  rw [hEq]
  exact (zhou_infinite (K := AlgebraicClosure K) V F').1

/-- **`H_zhou_KN K` (`τ(K_N) ≤ N² / 4`) over every field `K`** (Remark `rem:H14-fields`):
eliminates `(H14)`'s second part in favor of `(H3)` (`H_field K (AlgebraicClosure K)`). -/
theorem zhou_KN_of_H_field (hfield : H_field K (AlgebraicClosure K)) : H_zhou_KN K :=
  zhou_KN_of_sum_d_bound (fun hn F => thm_H14_main_of_H_field hfield hn F)

end ArbitraryFields

end CapsetPaper.PartII.Zhou

end
