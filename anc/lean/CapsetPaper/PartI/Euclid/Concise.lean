module

public import CapsetPaper.PartI.Euclid.Generic
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Generic tensors: intersections of generic properties, generic local ranks

* `PolyGeneric n Q` — `Q` holds wherever a polynomial in the coefficients that is not identically
  zero does not vanish; it is equivalent to `GenericallyHolds n Q` (`PolyGeneric.genericallyHolds`,
  `GenericallyHolds.polyGeneric`: a proper Zariski-closed set misses a point, so some polynomial
  vanishing on it does not vanish there).
* `PolyGeneric.and` — over an infinite field two generic properties hold generically together
  (the product of two nonzero polynomials is nonzero, and a nonzero polynomial over an infinite
  field has a non-root, `MvPolynomial.funext`).
* `polyGeneric_localRank` — if `n j ≤ ∏_{j' ≠ j} n j'`, generic tensors of format `n` have local
  rank `n j` at party `j`: a maximal minor of the flattening (columns chosen by an injection of
  the rows into the columns) is a polynomial which is `1` at an explicit tensor, and where it is
  nonzero the flattening has full row rank.
-/

@[expose] public section

namespace CapsetPaper.PartI.Euclid

open CapsetPaper.Tensor Set MvPolynomial

universe u

variable {k : Type u} [Field k]

/-- `Q` holds at every tensor of format `n` at which some polynomial `p` in the coefficients does
not vanish, and `p` is not identically zero. -/
def PolyGeneric (n : Fin 3 → ℕ) (Q : Tensor k (Fin 3) → Prop) : Prop :=
  ∃ p : MvPolynomial ((j : Fin 3) → Fin (n j)) k, (∃ f₀, eval f₀ p ≠ 0) ∧
    ∀ f, eval f p ≠ 0 → Q (Tensor.ofArray n f)

theorem PolyGeneric.genericallyHolds {n : Fin 3 → ℕ} {Q : Tensor k (Fin 3) → Prop}
    (h : PolyGeneric n Q) : GenericallyHolds (k := k) n Q := by
  obtain ⟨p, ⟨f₀, hf₀⟩, hQ⟩ := h
  refine ⟨{f | eval f p = 0}, ?_, ?_, fun f hf => hQ f hf⟩
  · exact Subset.antisymm (fun f hf => hf p (fun a ha => ha)) (subset_zariskiClosure _)
  · intro h
    have : f₀ ∈ {f | eval f p = 0} := h ▸ mem_univ f₀
    exact hf₀ this

theorem GenericallyHolds.polyGeneric {n : Fin 3 → ℕ} {Q : Tensor k (Fin 3) → Prop}
    (h : GenericallyHolds (k := k) n Q) : PolyGeneric n Q := by
  obtain ⟨Z, hZ, hne, hQ⟩ := h
  obtain ⟨y, hy⟩ : ∃ y, y ∉ Z := by
    by_contra h'
    push Not at h'
    exact hne (eq_univ_of_forall h')
  rw [← hZ] at hy
  simp only [zariskiClosure, mem_ofPred_eq, not_forall] at hy
  obtain ⟨p, hpZ, hpy⟩ := hy
  exact ⟨p, ⟨y, hpy⟩, fun f hf => hQ f (fun hfZ => hf (hpZ f hfZ))⟩

theorem PolyGeneric.and [Infinite k] {n : Fin 3 → ℕ} {Q₁ Q₂ : Tensor k (Fin 3) → Prop}
    (h₁ : PolyGeneric n Q₁) (h₂ : PolyGeneric n Q₂) :
    PolyGeneric n (fun T => Q₁ T ∧ Q₂ T) := by
  obtain ⟨p₁, ⟨f₁, hf₁⟩, hQ₁⟩ := h₁
  obtain ⟨p₂, ⟨f₂, hf₂⟩, hQ₂⟩ := h₂
  refine ⟨p₁ * p₂, ?_, fun f hf => ?_⟩
  · by_contra h
    push Not at h
    have h0 : p₁ * p₂ = 0 := MvPolynomial.funext fun x => by rw [h x, map_zero]
    rcases mul_eq_zero.1 h0 with h | h
    · exact hf₁ (by rw [h, map_zero])
    · exact hf₂ (by rw [h, map_zero])
  · rw [map_mul] at hf
    exact ⟨hQ₁ f (left_ne_zero_of_mul hf), hQ₂ f (right_ne_zero_of_mul hf)⟩

theorem PolyGeneric.mono {n : Fin 3 → ℕ} {Q₁ Q₂ : Tensor k (Fin 3) → Prop}
    (h : PolyGeneric n Q₁) (hQ : ∀ T, Q₁ T → Q₂ T) : PolyGeneric n Q₂ := by
  obtain ⟨p, hp, hQ₁⟩ := h
  exact ⟨p, hp, fun f hf => hQ _ (hQ₁ f hf)⟩

/-- Generic tensors of format `n` have local rank `n j` at party `j` when
`n j ≤ ∏_{j' ≠ j} n j'`. -/
theorem polyGeneric_localRank (n : Fin 3 → ℕ) (j : Fin 3)
    (hn : n j ≤ ∏ j' ∈ Finset.univ.erase j, n j') :
    PolyGeneric (k := k) n (fun T => T.localRank j = n j) := by
  -- rows and columns of the flattening at `j`
  let R := (j' : ({j} : Finset (Fin 3))) → Fin (n j')
  let C := (j' : {j' : Fin 3 // j' ∉ ({j} : Finset (Fin 3))}) → Fin (n j')
  have hR : Fintype.card R = n j := by
    simp only [R, Fintype.card_pi, Fintype.card_fin]
    rw [Finset.prod_coe_sort ({j} : Finset (Fin 3)) (fun j' => n j'), Finset.prod_singleton]
  have hC : Fintype.card C = ∏ j' ∈ Finset.univ.erase j, n j' := by
    simp only [C, Fintype.card_pi, Fintype.card_fin]
    exact (Finset.prod_subtype (Finset.univ.erase j) (fun x => by simp) (fun j' => n j')).symm
  obtain ⟨σ⟩ : Nonempty (R ↪ C) :=
    Function.Embedding.nonempty_of_card_le (by rw [hR, hC]; exact hn)
  -- the index with row part `a` and column part `b`
  let ix : R → C → ((j : Fin 3) → Fin (n j)) := fun a b j' =>
    if h : j' ∈ ({j} : Finset (Fin 3)) then a ⟨j', h⟩ else b ⟨j', h⟩
  have hrow : ∀ a b, (fun j'' : ({j} : Finset (Fin 3)) => ix a b j''.1) = a := by
    intro a b; funext j''; exact dite_eq_left j''.2
  have hcol : ∀ a b, (fun j'' : {j' : Fin 3 // j' ∉ ({j} : Finset (Fin 3))} => ix a b j''.1) = b := by
    intro a b; funext j''; exact dite_eq_right j''.2
  -- the maximal minor
  let p : MvPolynomial ((j : Fin 3) → Fin (n j)) k :=
    Matrix.det (Matrix.of fun a a' : R => (X (ix a (σ a')) : MvPolynomial _ k))
  have heval : ∀ f, eval f p = Matrix.det (Matrix.of fun a a' : R => f (ix a (σ a'))) := by
    intro f
    rw [RingHom.map_det]
    congr 1
    ext a a'
    simp
  -- full row rank where the minor is nonzero
  have hrank : ∀ f, eval f p ≠ 0 → (Tensor.ofArray n f).localRank j = n j := by
    intro f hf
    rw [heval] at hf
    let M : Matrix R R k := Matrix.of fun a a' => f (ix a (σ a'))
    have h1 : M.rank = n j := by
      rw [Matrix.rank_of_isUnit M ((Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hf)),
        hR]
    have h2 : M.rank ≤ ((Tensor.ofArray n f).flatten {j}).rank :=
      Matrix.rank_submatrix_le ((Tensor.ofArray n f).flatten {j}) id σ
    have h3 : ((Tensor.ofArray n f).flatten {j}).rank ≤ n j :=
      (Matrix.rank_le_card_height _).trans hR.le
    show ((Tensor.ofArray n f).flatten {j}).rank = n j
    omega
  -- the explicit tensor at which the minor is `1`
  let f₀ : ((j : Fin 3) → Fin (n j)) → k := fun i =>
    if (fun j'' : {j' : Fin 3 // j' ∉ ({j} : Finset (Fin 3))} => i j''.1) =
        σ (fun j'' : ({j} : Finset (Fin 3)) => i j''.1) then 1 else 0
  have hf₀ : eval f₀ p = 1 := by
    rw [heval]
    have : (Matrix.of fun a a' : R => f₀ (ix a (σ a'))) = 1 := by
      ext a a'
      simp only [Matrix.of_apply, f₀, hrow, hcol, Matrix.one_apply]
      by_cases h : a = a'
      · subst h; simp
      · have : σ a' ≠ σ a := fun h' => h (σ.injective h').symm
        simp [h, this]
    rw [this, Matrix.det_one]
  exact ⟨p, ⟨f₀, by rw [hf₀]; exact one_ne_zero⟩, hrank⟩

end CapsetPaper.PartI.Euclid

end
