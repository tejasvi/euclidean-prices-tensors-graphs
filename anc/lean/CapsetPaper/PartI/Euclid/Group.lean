module

public import CapsetPaper.Tensor.Strassen.All

/-!
# Grouped unit tensors and shared labels

For a placement `x : ι → S` of the legs of a tensor at parties:

* `diag_le_diag` — `Δ_P(r) ≤ Δ_Q(r)` when `P ⊆ Q` (contract the extra parties with the all-ones
  vector);
* `diag_range_le_group` — `Δ_{x(ι)}(r) ≤ ⟨r⟩_ι` grouped along `x` (constant local maps);
* `group_le_diag_range` — for injective `x`, `⟨r⟩_ι` grouped along `x` restricts to
  `Δ_{x(ι)}(r)` (evaluation at the unique leg);
* `group_id_le`, `le_group_id` — grouping along the identity is restriction-equivalent to the
  tensor.
-/

@[expose] public section

namespace CapsetPaper.Tensor

open Finset

universe u

variable {K : Type u} [CommSemiring K] {S : Type} [Fintype S] [DecidableEq S]

/-- `Δ_P(r) ≤ Δ_Q(r)` when `P ⊆ Q`. -/
theorem diag_le_diag {P Q : S → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ s, P s → Q s) (r : ℕ) : (diag P r : Tensor K S) ≤ diag Q r := by
  refine ⟨fun s (a : Fin (if P s then r else 1)) (b : Fin (if Q s then r else 1)) =>
    if P s then (if (a : ℕ) = (b : ℕ) then (1 : K) else 0) else 1,
    fun (a : (s : S) → Fin (if P s then r else 1)) => ?_⟩
  show ∑ t : Fin r, ∏ s, (if P s then (if ((a s : ℕ) = (t : ℕ)) then (1 : K) else 0) else 1) =
    ∑ b : (s : S) → Fin (if Q s then r else 1),
      (∏ s, if P s then (if ((a s : ℕ) = (b s : ℕ)) then (1 : K) else 0) else 1) *
        ∑ t : Fin r, ∏ s, (if Q s then (if ((b s : ℕ) = (t : ℕ)) then (1 : K) else 0) else 1)
  simp_rw [Finset.mul_sum, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Eq.trans ?_ (Fintype.prod_sum (fun s (b : Fin (if Q s then r else 1)) =>
    (if P s then (if ((a s : ℕ) = (b : ℕ)) then (1 : K) else 0) else 1) *
      (if Q s then (if ((b : ℕ) = (t : ℕ)) then (1 : K) else 0) else 1)))
  refine Finset.prod_congr rfl fun s _ => ?_
  by_cases hP : P s
  · have hQ := hPQ s hP
    simp only [hP, hQ, ite_true]
    have ht : (t : ℕ) < (if Q s then r else 1) := by simp only [hQ, ite_true]; exact t.isLt
    rw [Finset.sum_eq_single ⟨t, ht⟩]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ t := fun h => hb (Fin.ext h)
      simp [this]
    · simp
  · simp only [hP, ite_false, one_mul]
    by_cases hQ : Q s
    · simp only [hQ, ite_true]
      have ht : (t : ℕ) < (if Q s then r else 1) := by simp only [hQ, ite_true]; exact t.isLt
      rw [Finset.sum_eq_single ⟨t, ht⟩]
      · simp
      · intro b _ hb
        have : (b : ℕ) ≠ t := fun h => hb (Fin.ext h)
        simp [this]
      · simp
    · simp only [hQ, ite_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      simp [hQ]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `Δ_{x(ι)}(r) ≤ ⟨r⟩_ι` grouped along `x`. -/
theorem diag_range_le_group (x : ι → S) [DecidablePred (· ∈ Set.range x)] (r : ℕ) :
    (diag (· ∈ Set.range x) r : Tensor K S) ≤ (unit r : Tensor K ι).group x := by
  refine le_of_maps (X := diag (· ∈ Set.range x) r) (Y := (unit r : Tensor K ι).group x)
    (fun s (a : Fin (if s ∈ Set.range x then r else 1)) (l : {l : ι // x l = s}) =>
      (⟨(a : ℕ), by
        have hs : s ∈ Set.range x := ⟨l.1, l.2⟩
        have := a.isLt
        simp only [hs, ite_true] at this
        exact this⟩ : Fin r))
    (fun (a : (s : S) → Fin (if s ∈ Set.range x then r else 1)) => ?_)
  show ∑ t : Fin r, ∏ s, (if s ∈ Set.range x then
      (if ((a s : ℕ) = (t : ℕ)) then (1 : K) else 0) else 1) =
    ∑ t : Fin r, ∏ l, (if (⟨(a (x l) : ℕ), _⟩ : Fin r) = t then (1 : K) else 0)
  refine Finset.sum_congr rfl fun t _ => ?_
  have e1 : ∀ s, (if s ∈ Set.range x then (if ((a s : ℕ) = (t : ℕ)) then (1 : K) else 0) else 1) =
      if (s ∈ Set.range x → (a s : ℕ) = (t : ℕ)) then 1 else 0 := by
    intro s; by_cases hs : s ∈ Set.range x <;> by_cases ht : (a s : ℕ) = (t : ℕ) <;> simp [hs, ht]
  simp_rw [e1, Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h l
    exact Fin.ext (h (x l) ⟨l, rfl⟩)
  · rintro h s ⟨l, rfl⟩
    exact congrArg Fin.val (h l)

/-- For an injective placement, `⟨r⟩_ι` grouped along `x` restricts to `Δ_{x(ι)}(r)`. -/
theorem group_le_diag_range {x : ι → S} [DecidablePred (· ∈ Set.range x)]
    (hx : Function.Injective x) (r : ℕ) :
    (unit r : Tensor K ι).group x ≤ (diag (· ∈ Set.range x) r : Tensor K S) := by
  -- the evaluation map at the unique leg placed at `s`
  let ev : (s : S) → ({l : ι // x l = s} → Fin r) → Fin (if s ∈ Set.range x then r else 1) :=
    fun s g => if hs : s ∈ Set.range x then
        ⟨(g ⟨(Set.mem_range.1 hs).choose, (Set.mem_range.1 hs).choose_spec⟩ : ℕ), by
          simp only [hs, ite_true]; exact Fin.isLt _⟩
      else ⟨0, by simp only [hs, ite_false]; exact Nat.one_pos⟩
  have hev : ∀ l (g : {l' : ι // x l' = x l} → Fin r), ((ev (x l) g : Fin _) : ℕ) = g ⟨l, rfl⟩ := by
    intro l g
    have hs : x l ∈ Set.range x := ⟨l, rfl⟩
    have hc : (Set.mem_range.1 hs).choose = l := hx (Set.mem_range.1 hs).choose_spec
    simp only [ev, hs, dite_true]
    congr 2
    exact Subtype.ext hc
  refine le_of_maps (X := (unit r : Tensor K ι).group x) (Y := diag (· ∈ Set.range x) r) ev
    (fun (g : (s : S) → {l : ι // x l = s} → Fin r) => ?_)
  show ∑ t : Fin r, ∏ l, (if g (x l) ⟨l, rfl⟩ = t then (1 : K) else 0) =
    ∑ t : Fin r, ∏ s, (if s ∈ Set.range x then
      (if (((ev s (g s) : Fin _) : ℕ) = (t : ℕ)) then (1 : K) else 0) else 1)
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.prod_boole]
  have e1 : ∀ s, (if s ∈ Set.range x then
      (if (((ev s (g s) : Fin _) : ℕ) = (t : ℕ)) then (1 : K) else 0) else 1) =
      if (s ∈ Set.range x → ((ev s (g s) : Fin _) : ℕ) = (t : ℕ)) then 1 else 0 := by
    intro s; by_cases hs : s ∈ Set.range x <;>
      by_cases ht : ((ev s (g s) : Fin _) : ℕ) = (t : ℕ) <;> simp [hs, ht]
  simp_rw [e1]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · rintro h s ⟨l, rfl⟩
    rw [hev l (g (x l)), h l]
  · intro h l
    have := h (x l) ⟨l, rfl⟩
    rw [hev l (g (x l))] at this
    exact Fin.ext this

/-- Grouping along the identity restricts to the tensor. -/
theorem group_id_le (T : Tensor K S) : T.group id ≤ T :=
  le_of_maps (X := T.group id) (Y := T)
    (fun j (g : (i : {i : S // id i = j}) → T.idx i.1) => g ⟨j, rfl⟩)
    (fun _ => rfl)

/-- A tensor restricts to its grouping along the identity. -/
theorem le_group_id (T : Tensor K S) : T ≤ T.group id :=
  le_of_maps (X := T) (Y := T.group id)
    (fun j (a : T.idx j) (i : {i : S // id i = j}) => cast (congrArg T.idx i.2.symm) a)
    (fun _ => rfl)

end CapsetPaper.Tensor

end
