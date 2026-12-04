module

public import CapsetPaper.PartIII.Proofs.Transform
public import Mathlib.Data.List.Lex

/-!
# Part III proofs: the group of Step 3 and lexicographic minimality

The dihedral maps fixing `a` (rows), those fixing `b` (columns) and, when `a = b`, the
transposition generate a group acting on count matrices by `transformMat`; the set of valid
parameters `(t, f, r, f', r')` is closed under composition of the actions.  Hence the
lexicographically least matrix of the orbit exists and satisfies `IsLexMinInOrbit`.
-/

@[expose] public section

namespace CapsetPaper.Shannon

open Finset

lemma dihedral_mul {q : ℕ} (f : Bool) (r : ZMod q) (f' : Bool) (r' : ZMod q) :
    ∃ (f'' : Bool) (r'' : ZMod q), dihedral f r * dihedral f' r' = dihedral f'' r'' := by
  cases f <;> cases f'
  · refine ⟨false, r' + r, Equiv.ext fun x => ?_⟩
    simp only [dihedral, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.coe_addRight]
    ring
  · refine ⟨true, r' + r, Equiv.ext fun x => ?_⟩
    simp only [dihedral, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.coe_addRight, Equiv.subLeft_apply]
    ring
  · refine ⟨true, r - r', Equiv.ext fun x => ?_⟩
    simp only [dihedral, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.coe_addRight, Equiv.subLeft_apply]
    ring
  · refine ⟨false, r - r', Equiv.ext fun x => ?_⟩
    simp only [dihedral, ↓reduceIte, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.subLeft_apply,
      Bool.false_eq_true, Equiv.coe_addRight]
    ring

lemma fixesProfile_mul {q : ℕ} {a : ZMod q → ℕ} {σ τ : Equiv.Perm (ZMod q)}
    (hσ : FixesProfile a σ) (hτ : FixesProfile a τ) : FixesProfile a (σ * τ) :=
  fun j => by simp only [Equiv.Perm.coe_mul, Function.comp_apply]; rw [hσ, hτ]

lemma transformMat_comp {q : ℕ} (t1 : Bool) (σ1 τ1 : Equiv.Perm (ZMod q)) (t2 : Bool)
    (σ2 τ2 : Equiv.Perm (ZMod q)) (M : CountMat q) :
    transformMat t2 σ2 τ2 (transformMat t1 σ1 τ1 M) =
      if t1 then
        (if t2 then transformMat false (τ2 * σ1) (σ2 * τ1) M
          else transformMat true (τ2 * σ1) (σ2 * τ1) M)
      else
        (if t2 then transformMat true (σ2 * σ1) (τ2 * τ1) M
          else transformMat false (σ2 * σ1) (τ2 * τ1) M) := by
  cases t1 <;> cases t2 <;>
    simp only [transformMat, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.mul_def,
      Equiv.symm_trans_apply]

/-- Valid parameters `(t, f, r, f', r')` of the group of Step 3 for the profiles `a`, `b`. -/
def ValidG {q : ℕ} (a b : ZMod q → ℕ) (g : Bool × Bool × ZMod q × Bool × ZMod q) : Prop :=
  (g.1 = true → a = b) ∧ FixesProfile a (dihedral g.2.1 g.2.2.1) ∧
    FixesProfile b (dihedral g.2.2.2.1 g.2.2.2.2)

/-- The action of a parameter on count matrices. -/
def actG {q : ℕ} (g : Bool × Bool × ZMod q × Bool × ZMod q) (M : CountMat q) : CountMat q :=
  transformMat g.1 (dihedral g.2.1 g.2.2.1) (dihedral g.2.2.2.1 g.2.2.2.2) M

lemma validG_comp {q : ℕ} {a b : ZMod q → ℕ} {g1 g2 : Bool × Bool × ZMod q × Bool × ZMod q}
    (h1 : ValidG a b g1) (h2 : ValidG a b g2) :
    ∃ g3, ValidG a b g3 ∧ ∀ M, actG g2 (actG g1 M) = actG g3 M := by
  obtain ⟨t1, f1, r1, f1', r1'⟩ := g1
  obtain ⟨t2, f2, r2, f2', r2'⟩ := g2
  obtain ⟨ht1, hσ1, hτ1⟩ := h1
  obtain ⟨ht2, hσ2, hτ2⟩ := h2
  simp only at ht1 hσ1 hτ1 ht2 hσ2 hτ2
  unfold actG
  simp only
  cases t1 <;> cases t2
  · obtain ⟨fs, rs, hs⟩ := dihedral_mul f2 r2 f1 r1
    obtain ⟨ft, rt, ht⟩ := dihedral_mul f2' r2' f1' r1'
    refine ⟨(false, fs, rs, ft, rt), ⟨by simp, ?_, ?_⟩, fun M => ?_⟩
    · rw [← hs]; exact fixesProfile_mul hσ2 hσ1
    · rw [← ht]; exact fixesProfile_mul hτ2 hτ1
    · simp only [transformMat_comp, Bool.false_eq_true, ↓reduceIte, hs, ht]
  · have hab := ht2 rfl
    obtain ⟨fs, rs, hs⟩ := dihedral_mul f2 r2 f1 r1
    obtain ⟨ft, rt, ht⟩ := dihedral_mul f2' r2' f1' r1'
    refine ⟨(true, fs, rs, ft, rt), ⟨fun _ => hab, ?_, ?_⟩, fun M => ?_⟩
    · rw [← hs]; exact fixesProfile_mul hσ2 hσ1
    · rw [← ht]; exact fixesProfile_mul hτ2 hτ1
    · simp only [transformMat_comp, Bool.false_eq_true, ↓reduceIte, hs, ht]
  · have hab := ht1 rfl
    obtain ⟨fs, rs, hs⟩ := dihedral_mul f2' r2' f1 r1
    obtain ⟨ft, rt, ht⟩ := dihedral_mul f2 r2 f1' r1'
    refine ⟨(true, fs, rs, ft, rt), ⟨fun _ => hab, ?_, ?_⟩, fun M => ?_⟩
    · rw [← hs]; subst hab; exact fixesProfile_mul hτ2 hσ1
    · rw [← ht]; subst hab; exact fixesProfile_mul hσ2 hτ1
    · simp only [transformMat_comp, Bool.false_eq_true, ↓reduceIte, hs, ht]
  · have hab := ht1 rfl
    obtain ⟨fs, rs, hs⟩ := dihedral_mul f2' r2' f1 r1
    obtain ⟨ft, rt, ht⟩ := dihedral_mul f2 r2 f1' r1'
    refine ⟨(false, fs, rs, ft, rt), ⟨by simp, ?_, ?_⟩, fun M => ?_⟩
    · rw [← hs]; subst hab; exact fixesProfile_mul hτ2 hσ1
    · rw [← ht]; subst hab; exact fixesProfile_mul hσ2 hτ1
    · simp only [transformMat_comp, ↓reduceIte, hs, ht]

instance {q : ℕ} (a : ZMod q → ℕ) (σ : Equiv.Perm (ZMod q)) [NeZero q] :
    Decidable (FixesProfile a σ) := by unfold FixesProfile; infer_instance

instance {q : ℕ} [NeZero q] (a b : ZMod q → ℕ) (g : Bool × Bool × ZMod q × Bool × ZMod q) :
    Decidable (ValidG a b g) := by
  unfold ValidG
  haveI : Decidable (a = b) := decidable_of_iff (∀ j, a j = b j) funext_iff.symm
  infer_instance

lemma validG_one {q : ℕ} (a b : ZMod q → ℕ) : ValidG a b (false, false, 0, false, 0) := by
  refine ⟨by simp, fun j => ?_, fun j => ?_⟩ <;> simp [dihedral]

/-- Every count matrix has a lexicographically least image under the group of Step 3, and that
image is lexicographically minimal in its orbit. -/
theorem exists_lexMin {q : ℕ} [NeZero q] (a b : ZMod q → ℕ) (M : CountMat q) :
    ∃ g, ValidG a b g ∧ IsLexMinInOrbit a b (actG g M) := by
  classical
  have hne : (univ.filter (ValidG a b)).Nonempty := ⟨_, mem_filter.2 ⟨mem_univ _, validG_one a b⟩⟩
  obtain ⟨g, hg, hmin⟩ := exists_min_image (univ.filter (ValidG a b))
    (fun g => rowMajor (actG g M)) hne
  have hgv : ValidG a b g := (mem_filter.1 hg).2
  refine ⟨g, hgv, ?_⟩
  intro t f r f' r' ht hσ hτ
  obtain ⟨g3, hg3, hcomp⟩ := validG_comp hgv (g2 := (t, f, r, f', r')) ⟨ht, hσ, hτ⟩
  have := hmin g3 (mem_filter.2 ⟨mem_univ _, hg3⟩)
  have e : transformMat t (dihedral f r) (dihedral f' r') (actG g M) = actG g3 M := hcomp M
  rw [e]
  exact not_lt_of_ge this

end CapsetPaper.Shannon
