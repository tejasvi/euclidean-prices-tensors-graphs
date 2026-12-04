module

public import CapsetPaper.Tensor.Strassen.Laws

/-!
# The semiring of restriction-equivalence classes of tensors

`TensorClass K J` is the quotient of `Tensor K J` by restriction-equivalence.  For a nonempty party
set it is a commutative semiring with `+ = ⊕`, `* = ⊗`, `0 = ⟨0⟩`, `1 = ⟨1⟩` and `(n : ℕ) ↦ ⟨n⟩`;
`TensorClass.Le` is restriction on classes.
-/

@[expose] public section

namespace CapsetPaper.Tensor

universe u

variable (K : Type u) (J : Type) [CommSemiring K] [Fintype J] [DecidableEq J]

/-- Restriction-equivalence as a setoid. -/
def restrSetoid : Setoid (Tensor K J) where
  r := RestrEq
  iseqv := ⟨restrEq_refl, RestrEq.symm, RestrEq.trans⟩

/-- Restriction-equivalence classes of tensors on `J` over `K`. -/
def TensorClass : Type (max u 1) := Quotient (restrSetoid K J)

namespace TensorClass

variable {K J}

/-- The class of a tensor. -/
def mk (T : Tensor K J) : TensorClass K J := Quotient.mk (restrSetoid K J) T

theorem ind {motive : TensorClass K J → Prop} (h : ∀ T, motive (mk T)) (x : TensorClass K J) :
    motive x :=
  Quotient.ind h x

theorem sound {X Y : Tensor K J} (h : RestrEq X Y) : mk X = mk Y := Quotient.sound h

noncomputable instance : Add (TensorClass K J) :=
  ⟨Quotient.map₂ Tensor.dsum (fun _ _ h₁ _ _ h₂ => ⟨dsum_mono h₁.1 h₂.1, dsum_mono h₁.2 h₂.2⟩)⟩

instance : Mul (TensorClass K J) :=
  ⟨Quotient.map₂ Tensor.tmul (fun _ _ h₁ _ _ h₂ => ⟨tmul_mono h₁.1 h₂.1, tmul_mono h₁.2 h₂.2⟩)⟩

instance : Zero (TensorClass K J) := ⟨mk (unit 0)⟩

instance : One (TensorClass K J) := ⟨mk (unit 1)⟩

instance : NatCast (TensorClass K J) := ⟨fun n => mk (unit n)⟩

theorem mk_add (X Y : Tensor K J) : mk X + mk Y = mk (X.dsum Y) := rfl

theorem mk_mul (X Y : Tensor K J) : mk X * mk Y = mk (X.tmul Y) := rfl

theorem zero_def : (0 : TensorClass K J) = mk (unit 0) := rfl

theorem one_def : (1 : TensorClass K J) = mk (unit 1) := rfl

theorem natCast_def (n : ℕ) : (n : TensorClass K J) = mk (unit n) := rfl

noncomputable instance instCommSemiring [Nonempty J] : CommSemiring (TensorClass K J) where
  add := (· + ·)
  mul := (· * ·)
  zero := 0
  one := 1
  natCast n := (n : TensorClass K J)
  add_assoc a b c := by
    induction a using ind; induction b using ind; induction c using ind
    exact sound (dsum_assoc' _ _ _)
  zero_add a := by
    induction a using ind
    exact sound (unit_zero_dsum _)
  add_zero a := by
    induction a using ind
    exact sound ((dsum_comm' _ _).trans (unit_zero_dsum _))
  add_comm a b := by
    induction a using ind; induction b using ind
    exact sound (dsum_comm' _ _)
  mul_assoc a b c := by
    induction a using ind; induction b using ind; induction c using ind
    exact sound (tmul_assoc' _ _ _)
  one_mul a := by
    induction a using ind
    exact sound (unit_one_tmul _)
  mul_one a := by
    induction a using ind
    exact sound ((tmul_comm' _ _).trans (unit_one_tmul _))
  zero_mul a := by
    induction a using ind
    exact sound (unit_zero_tmul _)
  mul_zero a := by
    induction a using ind
    exact sound ((tmul_comm' _ _).trans (unit_zero_tmul _))
  left_distrib a b c := by
    induction a using ind; induction b using ind; induction c using ind
    exact sound (tmul_dsum' _ _ _)
  right_distrib a b c := by
    induction a using ind; induction b using ind; induction c using ind
    exact sound ((tmul_comm' _ _).trans ((tmul_dsum' _ _ _).trans
      ⟨dsum_mono (tmul_comm' _ _).1 (tmul_comm' _ _).1,
        dsum_mono (tmul_comm' _ _).2 (tmul_comm' _ _).2⟩))
  mul_comm a b := by
    induction a using ind; induction b using ind
    exact sound (tmul_comm' _ _)
  natCast_zero := rfl
  natCast_succ n := sound (unit_succ n)
  nsmul := nsmulRec
  npow := npowRec

theorem mk_pow [Nonempty J] (T : Tensor K J) (m : ℕ) : mk T ^ m = mk (T.tpow m) := by
  induction m with
  | zero => exact (sound (tpow_zero' T)).symm
  | succ m ih =>
    rw [pow_succ, ih]
    exact (sound (tpow_succ' T m)).symm

/-- Restriction on classes. -/
def Le (x y : TensorClass K J) : Prop :=
  Quotient.liftOn₂ x y (· ≤ ·) (fun _ _ _ _ hX hY => propext
    ⟨fun h => le_trans' hX.2 (le_trans' h hY.1), fun h => le_trans' hX.1 (le_trans' h hY.2)⟩)

theorem le_mk {X Y : Tensor K J} : Le (mk X) (mk Y) ↔ X ≤ Y := Iff.rfl

end TensorClass

end CapsetPaper.Tensor

end
