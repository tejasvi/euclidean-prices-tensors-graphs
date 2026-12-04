module

public import CapsetPaper.PartI.Statements
public import CapsetPaper.PartI.Euclid.Group

/-!
# Lemma 3.5: `{R̃ ≤ c}` is Zariski closed; generic tensors exceed `c`

Paper: for each spectral point `F`, `{T : F(T) ≤ c}` is Zariski closed by (H8) applied to `F` viewed
as a spectral space on its three parties ((H1), last assertion); by Strassen's theorem (2),
`{R̃ ≤ c}` is the intersection of these sets.

Lean: `strassenDuality` (G5′) gives `R̃(T) = max_F F(T)`; the quotient space of (H1) has prices
`H(T; π) = log F(T grouped along the identity) = log F(T)`; (H8) transfers `log F(T) ≤ log c`
(`c ≥ 1`) to the Zariski closure.  For `c < 1` the set is `{0}` (nonzero tensors have `R̃ ≥ 1`),
which is Zariski closed.
-/

@[expose] public section

namespace CapsetPaper.PartI.Euclid

open CapsetPaper.Tensor Set

universe u

variable {k : Type u} [Field k]

theorem subset_zariskiClosure {ι : Type*} (A : Set (ι → k)) : A ⊆ zariskiClosure A :=
  fun a ha p hp => hp a ha

theorem zariskiClosure_singleton_zero {ι : Type*} :
    zariskiClosure ({0} : Set (ι → k)) = {0} := by
  refine Subset.antisymm (fun f hf => ?_) (subset_zariskiClosure _)
  by_contra hne
  have hne' : f ≠ 0 := hne
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra h; push Not at h; exact hne' (funext h)
  have := hf (MvPolynomial.X i) (by rintro a rfl; simp)
  simp at this
  exact hi this

theorem spectralPoint_group_id {J : Type} [Fintype J] [DecidableEq J] (F : SpectralPoint k J)
    (T : Tensor k J) : F (T.group id) = F T :=
  le_antisymm (F.mono' _ _ (group_id_le T)) (F.mono' _ _ (le_group_id T))

theorem spectralPoint_zero_of_not_nonzero {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (F : SpectralPoint k J) {T : Tensor k J} (hT : ¬ T.Nonzero) : F T = 0 := by
  have h := F.mono' _ _ (le_unit_zero_of_not_nonzero hT)
  rw [F.map_unit' 0, Nat.cast_zero] at h
  exact le_antisymm h (by positivity)

theorem ofArray_nonzero_iff {n : Fin 3 → ℕ} {f : ((j : Fin 3) → Fin (n j)) → k} :
    (Tensor.ofArray n f).Nonzero ↔ f ≠ 0 := by
  constructor
  · rintro ⟨i, hi⟩ rfl; exact hi rfl
  · intro hf
    by_contra h
    exact hf (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)

/-- **Lemma 3.5.** -/
theorem lemma_3_5 : Lemma3_5 := by
  intro k _ _ hcalc hzar n c hc
  have hdual := CapsetPaper.strassenDuality k (Fin 3) (by simp)
  set A := {f : ((j : Fin 3) → Fin (n j)) → k | (Tensor.ofArray n f).asymptoticRank ≤ c}
  have hA : zariskiClosure A = A := by
    refine Subset.antisymm (fun f hf => ?_) (subset_zariskiClosure A)
    show (Tensor.ofArray n f).asymptoticRank ≤ c
    by_cases hf0 : f = 0
    · -- the zero tensor has `R̃ = 0`
      obtain ⟨⟨F₀, hF₀⟩, -⟩ := hdual (Tensor.ofArray n f)
      have hF₀' : ((F₀ (Tensor.ofArray n f) : NNReal) : ℝ) = (Tensor.ofArray n f).asymptoticRank :=
        hF₀
      rw [← hF₀', spectralPoint_zero_of_not_nonzero F₀
        (by rw [ofArray_nonzero_iff]; exact not_not.2 hf0)]
      exact_mod_cast hc
    by_cases hc1 : c < 1
    · -- then `A = {0}`
      have hA0 : A ⊆ {0} := by
        intro g hg
        by_contra hne
        have hnz : (Tensor.ofArray n g).Nonzero := ofArray_nonzero_iff.2 hne
        have := one_le_asymptoticRank hnz
        exact absurd (lt_of_lt_of_le hc1 this) (not_lt.2 hg)
      have hmono : zariskiClosure A ⊆ zariskiClosure ({0} : Set _) := fun x hx p hp =>
        hx p fun a ha => hp a (hA0 ha)
      have h0 : f ∈ ({0} : Set (((j : Fin 3) → Fin (n j)) → k)) := by
        rw [← zariskiClosure_singleton_zero]; exact hmono hf
      exact absurd h0 hf0
    push Not at hc1
    -- reduce to every spectral point
    obtain ⟨⟨F₀, hF₀⟩, -⟩ := hdual (Tensor.ofArray n f)
    have hF₀' : ((F₀ (Tensor.ofArray n f) : NNReal) : ℝ) = (Tensor.ofArray n f).asymptoticRank :=
      hF₀
    rw [← hF₀']
    obtain ⟨Q, _, P, π, -, -, hP⟩ := hcalc.2.2.2 (Fin 3) F₀
    -- prices at `π` are `log F₀`
    have hprice : ∀ g : ((j : Fin 3) → Fin (n j)) → k, g ≠ 0 →
        P.price (Tensor.ofArray n g) π = Real.logb 2 (F₀ (Tensor.ofArray n g)) := by
      intro g hg
      have := hP (Fin 3) (Tensor.ofArray n g) (ofArray_nonzero_iff.2 hg) id
      rw [show π ∘ id = π from rfl] at this
      rw [this, SpectralPoint.priceAt, SpectralPoint.price, spectralPoint_group_id]
    have hbound : ∀ g ∈ A, g ≠ 0 →
        P.price (Tensor.ofArray n g) π ≤ Real.logb 2 c := by
      intro g hg hg0
      rw [hprice g hg0]
      have h1 : (1 : ℝ) ≤ F₀ (Tensor.ofArray n g) := by
        have := F₀.mono' _ _ (unit_one_le (ofArray_nonzero_iff.2 hg0))
        rw [F₀.map_unit' 1, Nat.cast_one] at this
        exact_mod_cast this
      have h2 : (F₀ (Tensor.ofArray n g) : ℝ) ≤ c :=
        ((hdual (Tensor.ofArray n g)).2 ⟨F₀, rfl⟩).trans hg
      exact Real.logb_le_logb_of_le (by norm_num) (by linarith) h2
    have := hzar Q P (Fin 3) n π A (Real.logb 2 c) hbound f hf hf0
    rw [hprice f hf0] at this
    have h1 : (1 : ℝ) ≤ F₀ (Tensor.ofArray n f) := by
      have := F₀.mono' _ _ (unit_one_le (ofArray_nonzero_iff.2 hf0))
      rw [F₀.map_unit' 1, Nat.cast_one] at this
      exact_mod_cast this
    exact (Real.logb_le_logb (by norm_num) (by linarith) (by linarith)).1 this
  refine ⟨hA, fun f₀ hf₀ => ⟨A, hA, fun h => ?_, fun f hf => not_le.1 hf⟩⟩
  have : f₀ ∈ A := h ▸ mem_univ f₀
  exact absurd this (not_le.2 hf₀)

end CapsetPaper.PartI.Euclid

end
