module

public import CapsetPaper.Tensor.Strassen.RankLemmas
public import CapsetPaper.Tensor.Strassen.Abstract.Duality
public import CapsetPaper.Spectral.Point

/-!
# Strassen's spectral theorem: `StrassenDuality K`

Spectral points on `J` are exactly the monotone semiring homomorphisms
`TensorClass K J → ℝ≥0` (`toSpectralPoint`, `ofSpectralPoint`), and the abstract rank of the class
of `T` is `R̃(T)` (`TensorClass.ark_mk`).  The abstract rank duality (`Abstract/Duality.lean`) then
gives `R̃(T) = max_F F(T)`:

* `strassenDuality : StrassenDuality K` — for every field `K`, every finite party set `J` with
  `|J| ≥ 2` and every tensor `T` on `J`, `R̃(T)` is the greatest value `F(T)` over spectral points.
-/

@[expose] public section

namespace CapsetPaper

open Tensor Strassen NNReal

universe u

namespace Tensor.TensorClass

variable {K : Type u} [Field K] {J : Type} [Fintype J] [DecidableEq J]

/-- The spectral point of a monotone semiring homomorphism on tensor classes. -/
noncomputable def toSpectralPoint [Nonempty J] (f : TensorClass K J →+* ℝ≥0)
    (hf : ∀ x y, Le x y → f x ≤ f y) : SpectralPoint K J where
  toFun T := f (mk T)
  map_unit' r := by
    show f (mk (unit r)) = r
    rw [← natCast_def]
    exact map_natCast f r
  mono' X Y h := hf _ _ h
  map_dsum' X Y := by
    show f (mk (X.dsum Y)) = f (mk X) + f (mk Y)
    rw [← mk_add]
    exact map_add f _ _
  map_tmul' X Y := by
    show f (mk (X.tmul Y)) = f (mk X) * f (mk Y)
    rw [← mk_mul]
    exact map_mul f _ _

theorem toSpectralPoint_apply [Nonempty J] (f : TensorClass K J →+* ℝ≥0)
    (hf : ∀ x y, Le x y → f x ≤ f y) (T : Tensor K J) :
    toSpectralPoint f hf T = f (mk T) := rfl

/-- A spectral point, as a function on tensor classes. -/
noncomputable def liftF (F : SpectralPoint K J) : TensorClass K J → ℝ≥0 :=
  Quotient.lift F.toFun (fun _ _ h => le_antisymm (F.mono' _ _ h.1) (F.mono' _ _ h.2))

theorem liftF_mk (F : SpectralPoint K J) (T : Tensor K J) : liftF F (mk T) = F T := rfl

/-- The monotone semiring homomorphism on tensor classes induced by a spectral point. -/
noncomputable def ofSpectralPoint [Nonempty J] (F : SpectralPoint K J) :
    TensorClass K J →+* ℝ≥0 where
  toFun := liftF F
  map_one' := by
    show F (unit 1) = 1
    rw [F.map_unit' 1, Nat.cast_one]
  map_mul' x y := by
    induction x using ind; induction y using ind
    exact F.map_tmul' _ _
  map_zero' := by
    show F (unit 0) = 0
    rw [F.map_unit' 0, Nat.cast_zero]
  map_add' x y := by
    induction x using ind; induction y using ind
    exact F.map_dsum' _ _

theorem ofSpectralPoint_mk [Nonempty J] (F : SpectralPoint K J) (T : Tensor K J) :
    ofSpectralPoint F (mk T) = F T := rfl

theorem ofSpectralPoint_mono [Nonempty J] (F : SpectralPoint K J) :
    ∀ x y, Le x y → ofSpectralPoint F x ≤ ofSpectralPoint F y := by
  intro x y
  induction x using ind; induction y using ind
  exact F.mono' _ _

end Tensor.TensorClass

/-- **Strassen's spectral theorem** (the paper's (2), [Strassen88]): for every field `K`, every
finite party set `J` with `|J| ≥ 2` and every tensor `T` on `J`, the asymptotic rank `R̃(T)` is the
maximum of `F(T)` over all spectral points `F` on `J` (attained, and an upper bound). -/
theorem strassenDuality (K : Type u) [Field K] : StrassenDuality K := by
  intro J _ _ h2 T
  have hne : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have hP := TensorClass.isStrassen (K := K) (J := J) h2
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf, hfa⟩ := exists_monHom_ark hP (TensorClass.mk T)
    refine ⟨TensorClass.toSpectralPoint f hf, ?_⟩
    show (f (TensorClass.mk T) : ℝ) = T.asymptoticRank
    rw [hfa, TensorClass.ark_mk]
  · rintro _ ⟨F, rfl⟩
    have := monHom_le_ark hP (TensorClass.ofSpectralPoint F) (TensorClass.ofSpectralPoint_mono F)
      (TensorClass.mk T)
    rw [TensorClass.ark_mk] at this
    exact this

end CapsetPaper

end
