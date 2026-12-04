module

public import CapsetPaper.PartI.Euclid.Dist

/-!
# Grouping legs: composition, and prices of grouped tensors

* `group_group_le`, `le_group_group` — `(T grouped along ℓ) grouped along q` is
  restriction-equivalent to `T` grouped along `q ∘ ℓ` (curried local indices).
* `price_group` — in a spectral space, `H(T; q ∘ ℓ) = H(T grouped along ℓ; q)`: grouping legs that
  sit at the same site does not change prices.
-/

@[expose] public section

namespace CapsetPaper.Tensor

universe u

variable {K : Type u} [CommSemiring K]

section Compose

variable {ι J S : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Fintype S]
  [DecidableEq S]

theorem group_group_le (T : Tensor K ι) (ℓ : ι → J) (q : J → S) :
    (T.group ℓ).group q ≤ T.group (q ∘ ℓ) :=
  le_of_maps (X := (T.group ℓ).group q) (Y := T.group (q ∘ ℓ))
    (fun s (G : (j : {j : J // q j = s}) → (i : {i : ι // ℓ i = j.1}) → T.idx i.1)
      (i : {i : ι // q (ℓ i) = s}) => G ⟨ℓ i.1, i.2⟩ ⟨i.1, rfl⟩)
    (fun _ => rfl)

theorem le_group_group (T : Tensor K ι) (ℓ : ι → J) (q : J → S) :
    T.group (q ∘ ℓ) ≤ (T.group ℓ).group q :=
  le_of_maps (X := T.group (q ∘ ℓ)) (Y := (T.group ℓ).group q)
    (fun s (H : (i : {i : ι // q (ℓ i) = s}) → T.idx i.1)
      (j : {j : J // q j = s}) (i : {i : ι // ℓ i = j.1}) =>
        H ⟨i.1, by show q (ℓ i.1) = s; rw [i.2, j.2]⟩)
    (fun _ => rfl)

end Compose

end CapsetPaper.Tensor

namespace CapsetPaper.PartI.Euclid

open CapsetPaper.Tensor

universe u

variable {k : Type u} [Field k]

theorem group_nonzero {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {T : Tensor k ι} (hT : T.Nonzero) (ℓ : ι → J) : (T.group ℓ).Nonzero := by
  obtain ⟨i, hi⟩ := hT
  refine ⟨fun j (l : {l : ι // ℓ l = j}) => i l.1, hi⟩

/-- **Prices of grouped tensors**: grouping the legs that sit at the same site does not change
the price, `H(T; q ∘ ℓ) = H(T grouped along ℓ; q)`. -/
theorem price_group {Y : Type} [MetricSpace Y] (P : SpectralSpace k Y) {ι J : Type} [Fintype ι]
    [DecidableEq ι] [Fintype J] [DecidableEq J] (T : Tensor k ι) (hT : T.Nonzero) (ℓ : ι → J)
    (q : J → Y) : P.price T (q ∘ ℓ) = P.price (T.group ℓ) q := by
  classical
  set S : Finset Y := Finset.univ.image q with hS
  have hqS : ∀ j, q j ∈ S := fun j => Finset.mem_image_of_mem q (Finset.mem_univ j)
  set q' : J → S := fun j => ⟨q j, hqS j⟩ with hq'
  have hbdd : Bornology.IsBounded (S : Set Y) := S.finite_toSet.isBounded
  by_cases hdiam : Metric.diam (S : Set Y) = 0
  · -- all sites coincide: both prices vanish
    have heq : ∀ j j', q j = q j' := fun j j' => dist_le_zero.1 (by
      have := Metric.dist_le_diam_of_mem hbdd (hqS j) (hqS j'); rwa [hdiam] at this)
    rw [P.price_site ι T (q ∘ ℓ) hT (fun i i' => heq _ _),
      P.price_site J (T.group ℓ) q (group_nonzero hT ℓ) (fun j j' => heq j j')]
  have hpos : 0 < Metric.diam (S : Set Y) := lt_of_le_of_ne Metric.diam_nonneg (Ne.symm hdiam)
  obtain ⟨F, hF⟩ := P.local_form S hpos
  have h1 := hF ι T (q' ∘ ℓ) hT
  have h2 := hF J (T.group ℓ) q' (group_nonzero hT ℓ)
  have e1 : (fun i => ((q' ∘ ℓ) i : Y)) = q ∘ ℓ := rfl
  have e2 : (fun j => ((q' j : S) : Y)) = q := rfl
  rw [e1] at h1
  rw [e2] at h2
  rw [h1, h2]
  congr 2
  exact congrArg _ (le_antisymm (F.mono' _ _ (le_group_group T ℓ q'))
    (F.mono' _ _ (group_group_le T ℓ q')))

end CapsetPaper.PartI.Euclid

end
