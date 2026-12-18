import CapsetPaper.OAIBridge.OAIPoint
import CapsetPaper.Tensor.Strassen.Laws

/-!
# Bridge B0: OpenAI's spectral points are Paper II's spectral points

* `rawRestricts_iff_le`: OpenAI's restriction is Paper II's `≤`.
* `rawAdd_restrEq_dsum`, `rawZero_restrEq`, `rawOne_restrEq`: OpenAI's block sum, zero and one are
  restriction-equivalent to Paper II's `dsum`, `unit 0`, `unit 1`.
* `toOAIPoint` (every Paper II spectral point is an OpenAI one, same values) and
  `OAISpectralPoint.toSpectralPoint` (conversely, on a nonempty party set, same values).
-/

namespace CapsetPaper.OAIBridge

open Tensor NNReal

universe u

variable {K : Type u} {I : Type}

section Restr

variable [CommSemiring K] [Fintype I] [DecidableEq I]

theorem rawRestricts_iff_le (X Y : Tensor K I) : rawRestricts X Y ↔ X ≤ Y := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨fun i a b => M i a b, fun x => ?_⟩
    rw [hM x]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · rintro ⟨A, hA⟩
    refine ⟨fun i a b => A i a b, fun x => ?_⟩
    rw [hA x]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem pushCoeff_inl {A B : I → Type} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K)
    (y : ∀ i, A i ⊕ B i) :
    pushCoeff (fun x i => (Sum.inl (x i) : A i ⊕ B i)) T y =
      if h : ∀ i, (y i).isLeft then T (fun i => (y i).getLeft (h i)) else 0 := by
  classical
  unfold pushCoeff
  split_ifs with h
  · have key : ∀ x : ∀ i, A i,
        ((fun i => (Sum.inl (x i) : A i ⊕ B i)) = y) ↔ x = fun i => (y i).getLeft (h i) := by
      intro x
      constructor
      · rintro rfl
        rfl
      · rintro rfl
        funext i
        exact Sum.inl_getLeft (y i) (h i)
    simp_rw [key]
    simp
  · refine Finset.sum_eq_zero fun x _ => ?_
    refine ite_eq_right fun hx => ?_
    exact absurd (fun i => by rw [← hx]; rfl) h

theorem pushCoeff_inr {A B : I → Type} [∀ i, Fintype (B i)] (U : (∀ i, B i) → K)
    (y : ∀ i, A i ⊕ B i) :
    pushCoeff (fun x i => (Sum.inr (x i) : A i ⊕ B i)) U y =
      if h : ∀ i, (y i).isRight then U (fun i => (y i).getRight (h i)) else 0 := by
  classical
  unfold pushCoeff
  split_ifs with h
  · have key : ∀ x : ∀ i, B i,
        ((fun i => (Sum.inr (x i) : A i ⊕ B i)) = y) ↔ x = fun i => (y i).getRight (h i) := by
      intro x
      constructor
      · rintro rfl
        rfl
      · rintro rfl
        funext i
        exact Sum.inr_getRight (y i) (h i)
    simp_rw [key]
    simp
  · refine Finset.sum_eq_zero fun x _ => ?_
    refine ite_eq_right fun hx => ?_
    exact absurd (fun i => by rw [← hx]; rfl) h

theorem rawAdd_restrEq_dsum (X Y : Tensor K I) : RestrEq (rawAdd X Y) (X.dsum Y) := by
  refine restrEq_of_equivs (fun _ => Equiv.refl _) (fun (y : ∀ i, X.idx i ⊕ Y.idx i) => ?_)
  show sumCoeff X.coeff Y.coeff y = (X.dsum Y).coeff y
  unfold sumCoeff
  rw [pushCoeff_inl, pushCoeff_inr]
  unfold Tensor.dsum
  dsimp only
  congr 1 <;> split_ifs <;> rfl

theorem rawZero_restrEq : RestrEq (rawZero I K) (unit 0 : Tensor K I) := by
  refine restrEq_of_equivs (fun _ => Equiv.equivOfIsEmpty PEmpty (Fin 0)) (fun x => ?_)
  simp [rawZero, unit]

theorem rawOne_restrEq : RestrEq (rawOne I K) (unit 1 : Tensor K I) := by
  refine restrEq_of_equivs (fun _ => finOneEquiv.symm) (fun x => ?_)
  show (1 : K) = _
  exact (unit_one_coeff _).symm

end Restr

section Points

variable [Field K] [Fintype I] [DecidableEq I]

theorem spectralPoint_restrEq_eq (F : SpectralPoint K I) {X Y : Tensor K I} (h : RestrEq X Y) :
    F X = F Y :=
  le_antisymm (F.mono' _ _ h.1) (F.mono' _ _ h.2)

theorem OAISpectralPoint.restrEq_eq (g : OAISpectralPoint K I) {X Y : Tensor K I}
    (h : RestrEq X Y) : g.toFun X = g.toFun Y :=
  le_antisymm (g.mono _ _ ((rawRestricts_iff_le X Y).mpr h.1))
    (g.mono _ _ ((rawRestricts_iff_le Y X).mpr h.2))

/-- **B0, Paper II → OpenAI**: a Paper II spectral point is an OpenAI spectral point (same
values). -/
noncomputable def toOAIPoint (F : SpectralPoint K I) : OAISpectralPoint K I where
  toFun := F
  map_zero := by
    simp only [spectralPoint_restrEq_eq F rawZero_restrEq, F.map_unit', Nat.cast_zero]
  map_one := by
    simp only [spectralPoint_restrEq_eq F rawOne_restrEq, F.map_unit', Nat.cast_one]
  map_add X Y := by
    rw [spectralPoint_restrEq_eq F (rawAdd_restrEq_dsum X Y), F.map_dsum']
  map_mul X Y := F.map_tmul' X Y
  mono X Y h := F.mono' X Y ((rawRestricts_iff_le X Y).mp h)

@[simp] theorem toOAIPoint_apply (F : SpectralPoint K I) (T : Tensor K I) :
    (toOAIPoint F).toFun T = F T := rfl

/-- **B0, OpenAI → Paper II**: on a nonempty party set, an OpenAI spectral point is a Paper II
spectral point (same values). -/
noncomputable def OAISpectralPoint.toSpectralPoint [Nonempty I] (g : OAISpectralPoint K I) :
    SpectralPoint K I where
  toFun := g.toFun
  map_unit' r := by
    induction r with
    | zero =>
      simp only [g.restrEq_eq rawZero_restrEq.symm, g.map_zero, Nat.cast_zero]
    | succ n ih =>
      rw [g.restrEq_eq (unit_succ n), ← g.restrEq_eq (rawAdd_restrEq_dsum _ _), g.map_add, ih,
        g.restrEq_eq rawOne_restrEq.symm, g.map_one]
      exact (Nat.cast_succ n).symm
  mono' X Y h := g.mono X Y ((rawRestricts_iff_le X Y).mpr h)
  map_dsum' X Y := by
    rw [← g.restrEq_eq (rawAdd_restrEq_dsum X Y), g.map_add]
  map_tmul' X Y := g.map_mul X Y

@[simp] theorem OAISpectralPoint.toSpectralPoint_apply [Nonempty I] (g : OAISpectralPoint K I)
    (T : Tensor K I) : g.toSpectralPoint T = g.toFun T := rfl

/-- **B0 as an equivalence**: on a nonempty party set, Paper II's spectral points and OpenAI's
(`OAISpectralPoint`) correspond bijectively, with the same values. -/
noncomputable def spectralPointEquiv [Nonempty I] : SpectralPoint K I ≃ OAISpectralPoint K I where
  toFun := toOAIPoint
  invFun g := g.toSpectralPoint
  left_inv _ := rfl
  right_inv _ := rfl

end Points

end CapsetPaper.OAIBridge
