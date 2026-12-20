module

public import CapsetPaper.PartII.Zhou.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Appendix C (`app:zhou`), Part 2: Matched-block sums, separation, and shared-leg entropy

Formalizes §§C.5–C.6 of Paper II v7 (`FINAL_8`, lines 2598–2792):
* `MatchedBlocks`: matched-block sums `T = ⊞_{h ∈ H} A_h` on `l + 2` parties with `l` shared legs
  `0, …, l - 1` and two separated legs `sepLegY = l`, `sepLegZ = l + 1`.
* `separation_ineq` (**Proposition `prop:H14-separation`**): over an infinite field `K`,
  `M^{d_F(l, l+1)} ∑_{h ∈ H} F(A_h) ≤ (1 + (l + 1)(M - 1)) · F(T)` where `M = |H| ≥ 1`.
* `log_factorial_bounds` and `card_wordType_mul_fact` / `log_card_wordType_bounds`
  (**Lemma `lem:H14-types`**): elementary Stirling and multinomial type-class counting.
* `shared_leg_entropy` (**Corollary `cor:H14-entropy`**): over an infinite field `K`, for any
  matched-block sum `T = A_0 ⊞ ⋯ ⊞ A_{s-1}` of nonzero blocks and any probability vector `θ` on
  `Fin s`,
  `exp(d_F(l, l+1) · H(θ)) · ∏_i F(A_i)^{θ_i} ≤ F(T)`.
-/

@[expose] public section

namespace CapsetPaper.PartII.Zhou

open CapsetPaper CapsetPaper.Tensor Finset NNReal

universe u

/-! ### Leg indexing and matched-block sums (`def:H14-matched`) -/

/-- The first separated leg (leg `n - 1`, 0-indexed as `l`) of an `(l + 2)`-party tensor. -/
def sepLegY (l : ℕ) : Fin (l + 2) := (Fin.last l).castSucc

/-- The second separated leg (leg `n`, 0-indexed as `l + 1`) of an `(l + 2)`-party tensor. -/
def sepLegZ (l : ℕ) : Fin (l + 2) := Fin.last (l + 1)

/-- The `j`-th shared leg (`j : Fin l`) of an `(l + 2)`-party tensor. -/
def sharedLeg {l : ℕ} (j : Fin l) : Fin (l + 2) := j.castSucc.castSucc

theorem sepLegY_val (l : ℕ) : (sepLegY l).val = l := rfl
theorem sepLegZ_val (l : ℕ) : (sepLegZ l).val = l + 1 := rfl
theorem sharedLeg_val {l : ℕ} (j : Fin l) : (sharedLeg j).val = j.val := rfl

/-- Local index family with shared bases `X : Fin l → Type`, leg-`l` basis `Y`, leg-`l+1` basis `Z`. -/
def matchedIdx {l : ℕ} (X : Fin l → Type) (Y Z : Type) (i : Fin (l + 2)) : Type :=
  if h : i.val < l then X ⟨i.val, h⟩
  else if i.val = l then Y
  else Z

theorem matchedIdx_eq_X {l : ℕ} {X : Fin l → Type} {Y Z : Type} {i : Fin (l + 2)}
    (h : i.val < l) : matchedIdx X Y Z i = X ⟨i.val, h⟩ := by
  unfold matchedIdx; rw [dite_eq_left h]

theorem matchedIdx_eq_Y {l : ℕ} {X : Fin l → Type} {Y Z : Type} {i : Fin (l + 2)}
    (h : ¬ i.val < l) (h' : i.val = l) : matchedIdx X Y Z i = Y := by
  unfold matchedIdx; rw [dite_eq_right h, ite_eq_left h']

theorem matchedIdx_eq_Z {l : ℕ} {X : Fin l → Type} {Y Z : Type} {i : Fin (l + 2)}
    (h : ¬ i.val < l) (h' : i.val ≠ l) : matchedIdx X Y Z i = Z := by
  unfold matchedIdx; rw [dite_eq_right h, ite_eq_right h']

instance matchedIdxFintype {l : ℕ} (X : Fin l → Type) [∀ j, Fintype (X j)]
    (Y Z : Type) [Fintype Y] [Fintype Z] (i : Fin (l + 2)) :
    Fintype (matchedIdx X Y Z i) := by
  unfold matchedIdx
  split_ifs <;> infer_instance

/-- Extract shared-leg indices from a `matchedIdx` tuple. -/
def matchedGetX {l : ℕ} {X : Fin l → Type} {Y Z : Type}
    (g : (i : Fin (l + 2)) → matchedIdx X Y Z i) (j : Fin l) : X j :=
  cast (matchedIdx_eq_X (X := X) (Y := Y) (Z := Z) (i := sharedLeg j) j.isLt) (g (sharedLeg j))

/-- Extract the leg-`l` index from a `matchedIdx` tuple. -/
def matchedGetY {l : ℕ} {X : Fin l → Type} {Y Z : Type}
    (g : (i : Fin (l + 2)) → matchedIdx X Y Z i) : Y :=
  cast (matchedIdx_eq_Y (X := X) (Y := Y) (Z := Z) (i := sepLegY l)
    (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l) rfl) (g (sepLegY l))

/-- Extract the leg-`l+1` index from a `matchedIdx` tuple. -/
def matchedGetZ {l : ℕ} {X : Fin l → Type} {Y Z : Type}
    (g : (i : Fin (l + 2)) → matchedIdx X Y Z i) : Z :=
  cast (matchedIdx_eq_Z (X := X) (Y := Y) (Z := Z) (i := sepLegZ l)
    (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val])
    (show (sepLegZ l).val ≠ l by simp [sepLegZ_val])) (g (sepLegZ l))

/-- Assemble a `matchedIdx` tuple from `(x, y, z)`. -/
def matchedMk {l : ℕ} {X : Fin l → Type} {Y Z : Type}
    (x : (j : Fin l) → X j) (y : Y) (z : Z) (i : Fin (l + 2)) : matchedIdx X Y Z i :=
  if h : i.val < l then
    cast (matchedIdx_eq_X (X := X) (Y := Y) (Z := Z) h).symm (x ⟨i.val, h⟩)
  else if h' : i.val = l then
    cast (matchedIdx_eq_Y (X := X) (Y := Y) (Z := Z) h h').symm y
  else
    cast (matchedIdx_eq_Z (X := X) (Y := Y) (Z := Z) h h').symm z

theorem matchedGetX_mk {l : ℕ} {X : Fin l → Type} {Y Z : Type}
    (x : (j : Fin l) → X j) (y : Y) (z : Z) (j : Fin l) :
    matchedGetX (matchedMk x y z) j = x j := by
  unfold matchedGetX matchedMk
  rw [dite_eq_left (show (sharedLeg j).val < l from j.isLt)]
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

theorem matchedGetY_mk {l : ℕ} {X : Fin l → Type} {Y Z : Type}
    (x : (j : Fin l) → X j) (y : Y) (z : Z) :
    matchedGetY (matchedMk x y z) = y := by
  unfold matchedGetY matchedMk
  rw [dite_eq_right (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l),
    dite_eq_left (show (sepLegY l).val = l from rfl)]
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

theorem matchedGetZ_mk {l : ℕ} {X : Fin l → Type} {Y Z : Type}
    (x : (j : Fin l) → X j) (y : Y) (z : Z) :
    matchedGetZ (matchedMk x y z) = z := by
  unfold matchedGetZ matchedMk
  rw [dite_eq_right (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val]),
    dite_eq_right (show (sepLegZ l).val ≠ l by simp [sepLegZ_val])]
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

theorem matchedMk_get {l : ℕ} {X : Fin l → Type} {Y Z : Type}
    (g : (i : Fin (l + 2)) → matchedIdx X Y Z i) :
    matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) = g := by
  funext i
  unfold matchedMk
  by_cases h : i.val < l
  · rw [dite_eq_left h]
    unfold matchedGetX
    have hi : sharedLeg ⟨i.val, h⟩ = i := Fin.ext rfl
    exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (by rw [hi])))
  · rw [dite_eq_right h]
    by_cases h' : i.val = l
    · rw [dite_eq_left h']
      unfold matchedGetY
      have hi : sepLegY l = i := Fin.ext h'.symm
      exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (by rw [hi])))
    · rw [dite_eq_right h']
      unfold matchedGetZ
      have hi : sepLegZ l = i := Fin.ext (by have := i.isLt; simp [sepLegZ_val]; omega)
      exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (by rw [hi])))

/-- Coordinatewise map on `matchedIdx` fixing shared legs `X` and mapping `Y₁ → Y₂`, `Z₁ → Z₂`. -/
def matchedMapYZ {l : ℕ} {X : Fin l → Type} {Y₁ Y₂ Z₁ Z₂ : Type}
    (fY : Y₁ → Y₂) (fZ : Z₁ → Z₂) (i : Fin (l + 2)) :
    matchedIdx X Y₁ Z₁ i → matchedIdx X Y₂ Z₂ i :=
  if h : i.val < l then
    fun x => cast (matchedIdx_eq_X h).symm (cast (matchedIdx_eq_X h) x)
  else if h' : i.val = l then
    fun y => cast (matchedIdx_eq_Y h h').symm (fY (cast (matchedIdx_eq_Y h h') y))
  else
    fun z => cast (matchedIdx_eq_Z h h').symm (fZ (cast (matchedIdx_eq_Z h h') z))

theorem cast_cast_symm {α β : Type} (h : α = β) (x : β) : cast h (cast h.symm x) = x := by
  cases h; rfl

theorem matchedMapYZ_mk {l : ℕ} {X : Fin l → Type} {Y₁ Y₂ Z₁ Z₂ : Type}
    (fY : Y₁ → Y₂) (fZ : Z₁ → Z₂) (x : (j : Fin l) → X j) (y : Y₁) (z : Z₁) :
    (fun i => matchedMapYZ fY fZ i (matchedMk x y z i)) = matchedMk x (fY y) (fZ z) := by
  funext i
  dsimp only [matchedMapYZ, matchedMk]
  by_cases h : i.val < l
  · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h, cast_cast_symm]
  · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h]
    by_cases h' : i.val = l
    · rw [dite_eq_left h', dite_eq_left h', dite_eq_left h', cast_cast_symm]
    · rw [dite_eq_right h', dite_eq_right h', dite_eq_right h', cast_cast_symm]

/-- Coordinate representation of a **matched-block sum** (`def:H14-matched`) on `l + 2` parties
with `l` shared legs `0, …, l - 1`, block index type `H`, and separated legs `l, l + 1`. -/
structure MatchedBlocks (K : Type u) (l : ℕ) (H : Type) where
  X : Fin l → Type
  [fintypeX : ∀ j, Fintype (X j)]
  Y : H → Type
  [fintypeY : ∀ h, Fintype (Y h)]
  Z : H → Type
  [fintypeZ : ∀ h, Fintype (Z h)]
  blockCoeff : ∀ h : H, ((j : Fin l) → X j) → Y h → Z h → K

attribute [instance] MatchedBlocks.fintypeX MatchedBlocks.fintypeY MatchedBlocks.fintypeZ

namespace MatchedBlocks

variable {K : Type u} [Zero K] {l : ℕ} {H : Type} [Fintype H] [DecidableEq H]

/-- The `h`-th individual block tensor `A_h`. -/
def block (B : MatchedBlocks K l H) (h : H) : Tensor K (Fin (l + 2)) where
  idx := matchedIdx B.X (B.Y h) (B.Z h)
  coeff g := B.blockCoeff h (matchedGetX g) (matchedGetY g) (matchedGetZ g)

/-- The matched-block sum tensor `T = ⊞_{h ∈ H} A_h`. -/
def total (B : MatchedBlocks K l H) : Tensor K (Fin (l + 2)) where
  idx := matchedIdx B.X (Σ h : H, B.Y h) (Σ h : H, B.Z h)
  coeff g :=
    let y := matchedGetY g
    let z := matchedGetZ g
    if h : y.1 = z.1 then
      B.blockCoeff y.1 (matchedGetX g) y.2 (cast (congrArg B.Z h.symm) z.2)
    else 0

theorem total_coeff_mk (B : MatchedBlocks K l H) (x : (j : Fin l) → B.X j)
    (hY hZ : H) (y : B.Y hY) (z : B.Z hZ) :
    B.total.coeff (matchedMk x (⟨hY, y⟩ : Σ h, B.Y h) (⟨hZ, z⟩ : Σ h, B.Z h)) =
      if h : hY = hZ then B.blockCoeff hY x y (cast (congrArg B.Z h.symm) z) else 0 := by
  have hgen : ∀ (x' : (j : Fin l) → B.X j) (y' : Σ h, B.Y h) (z' : Σ h, B.Z h),
      x' = x → y' = ⟨hY, y⟩ → z' = ⟨hZ, z⟩ →
      (if h : y'.1 = z'.1 then B.blockCoeff y'.1 x' y'.2 (cast (congrArg B.Z h.symm) z'.2) else 0) =
      (if h : hY = hZ then B.blockCoeff hY x y (cast (congrArg B.Z h.symm) z) else 0) := by
    rintro _ _ _ rfl rfl rfl; rfl
  exact hgen _ _ _ (funext fun j => matchedGetX_mk _ _ _ j) (matchedGetY_mk _ _ _) (matchedGetZ_mk _ _ _)

omit [Zero K] [Fintype H] [DecidableEq H] in
theorem block_coeff_mk (B : MatchedBlocks K l H) (h : H) (x : (j : Fin l) → B.X j)
    (y : B.Y h) (z : B.Z h) :
    (B.block h).coeff (matchedMk x y z) = B.blockCoeff h x y z := by
  change B.blockCoeff h (matchedGetX (matchedMk x y z)) (matchedGetY (matchedMk x y z))
      (matchedGetZ (matchedMk x y z)) = _
  rw [matchedGetY_mk, matchedGetZ_mk]
  congr 1; funext j; exact matchedGetX_mk x y z j

end MatchedBlocks

/-! ### Proposition `prop:H14-separation` (Simultaneous separation of `l` shared legs) -/

section Separation

variable {K : Type u} [Field K]

/-- **Proposition `prop:H14-separation`** (c): over an infinite field `K`, for any matched-block sum
`T = ⊞_{h ∈ H} A_h` with `M = |H| ≥ 1` blocks on `l + 2` parties and any spectral point `F`,
`M^{d_F(l, l+1)} ∑_{h ∈ H} F(A_h) ≤ (1 + (l + 1)(M - 1)) · F(T)`. -/
theorem separation_ineq [Infinite K] {l : ℕ} {H : Type} [Fintype H] [DecidableEq H]
    (hM : 1 ≤ Fintype.card H) (B : MatchedBlocks K l H) (F : SpectralPoint K (Fin (l + 2))) :
    ((Fintype.card H : ℕ) : ℝ) ^ (F.d (sepLegY l) (sepLegZ l)) *
        (∑ h : H, (F (B.block h) : ℝ)) ≤
      ((1 + (l + 1) * (Fintype.card H - 1) : ℕ) : ℝ) * (F B.total : ℝ) := by
  classical
  set M := Fintype.card H with hMdef
  let eH : H ≃ Fin M := Fintype.equivFin H
  let aM : Fin (l + 1) → ℕ := fun _ => M
  set DM := polyDim aM with hDMdef
  have hDM_eq : DM = 1 + (l + 1) * (M - 1) := by
    simp [hDMdef, polyDim, aM]
  let C : Tensor K (Fin (l + 2)) := polyMul K aM
  have hC_le : C ≤ Tensor.unit DM := polyMul_le_unit K aM (fun _ => hM)
  have hTC_le : B.total.tmul C ≤ B.total.tmul (Tensor.unit DM) :=
    tmul_mono (le_refl' B.total) hC_le
  -- Integer weights on `(B.total.tmul C).idx`:
  let w : (i : Fin (l + 2)) → (B.total.tmul C).idx i → ℤ := fun i p =>
    if h : i.val < l then
      ((p.2 : Fin (polyDimAt aM i)).val : ℤ) ^ 2
    else if h' : i.val = l then
      let hY : H := (cast (matchedIdx_eq_Y h h') p.1 : Σ h, B.Y h).1
      2 * ((eH hY).val : ℤ) * ((p.2 : Fin (polyDimAt aM i)).val : ℤ) +
        (l : ℤ) * ((eH hY).val : ℤ) ^ 2
    else
      let hZ : H := (cast (matchedIdx_eq_Z h h') p.1 : Σ h, B.Z h).1;
      -(2 * ((eH hZ).val : ℤ) * ((p.2 : Fin (polyDimAt aM i)).val : ℤ))
  -- Exact total weight formula for any nonzero term of `B.total.tmul C`.
  have hwt_calc : ∀ (p : (i : Fin (l + 2)) → (B.total.tmul C).idx i),
      (B.total.tmul C).coeff p ≠ 0 →
      (∑ i : Fin (l + 2), w i (p i)) =
        ∑ j : Fin l, (((p (sharedLeg j)).2 : Fin _).val - ((eH (matchedGetY (fun i => (p i).1)).1).val : ℤ)) ^ 2 := by
    intro p hp
    have hBnz : B.total.coeff (fun i => (p i).1) ≠ 0 := left_ne_zero_of_mul hp
    have hCnz : C.coeff (fun i => (p i).2) ≠ 0 := right_ne_zero_of_mul hp
    set g1 : (i : Fin (l + 2)) → matchedIdx B.X (Σ h, B.Y h) (Σ h, B.Z h) i := fun i => (p i).1
    set g2 : (i : Fin (l + 2)) → Fin (polyDimAt aM i) := fun i => (p i).2
    have hhYZ : (matchedGetY g1).1 = (matchedGetZ g1).1 := by
      by_contra hne
      apply hBnz
      show (if h : (matchedGetY g1).1 = (matchedGetZ g1).1 then _ else 0) = 0
      rw [dite_eq_right hne]
    have hsumC : (∑ j : Fin (l + 1), (g2 j.castSucc).val) = (g2 (Fin.last (l + 1))).val := by
      by_contra hne
      apply hCnz
      show (if (∑ j : Fin (l + 1), (g2 j.castSucc).val) = (g2 (Fin.last (l + 1))).val then (1 : K) else 0) = 0
      rw [ite_eq_right hne]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hshared : ∀ j : Fin l, w (sharedLeg j) (p (sharedLeg j)) =
        ((g2 (sharedLeg j)).val : ℤ) ^ 2 := fun j => by
      dsimp only [w]
      rw [dite_eq_left (show (sharedLeg j).val < l from j.isLt)]
    have hY_w : w (sepLegY l) (p (sepLegY l)) =
        2 * ((eH (matchedGetY g1).1).val : ℤ) * ((g2 (sepLegY l)).val : ℤ) +
          (l : ℤ) * ((eH (matchedGetY g1).1).val : ℤ) ^ 2 := by
      dsimp only [w]
      rw [dite_eq_right (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l),
        dite_eq_left (show (sepLegY l).val = l from rfl)]
      rfl
    have hZ_w : w (sepLegZ l) (p (sepLegZ l)) =
        -(2 * ((eH (matchedGetZ g1).1).val : ℤ) * ((g2 (sepLegZ l)).val : ℤ)) := by
      dsimp only [w]
      rw [dite_eq_right (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val]),
        dite_eq_right (show (sepLegZ l).val ≠ l by simp [sepLegZ_val])]
      rfl
    change (∑ j : Fin l, w (sharedLeg j) (p (sharedLeg j))) +
        w (sepLegY l) (p (sepLegY l)) + w (sepLegZ l) (p (sepLegZ l)) = _
    simp_rw [hshared, hY_w, hZ_w, ← hhYZ]
    have hsumC' : ((g2 (sepLegZ l)).val : ℤ) =
        (∑ j : Fin l, ((g2 (sharedLeg j)).val : ℤ)) + ((g2 (sepLegY l)).val : ℤ) := by
      have h1 : (g2 (sepLegZ l)).val =
          (∑ j : Fin l, (g2 (sharedLeg j)).val) + (g2 (sepLegY l)).val := by
        change (g2 (Fin.last (l + 1))).val = _
        rw [← hsumC, Fin.sum_univ_castSucc]; rfl
      exact_mod_cast h1
    rw [hsumC']
    set m : ℤ := ((eH (matchedGetY g1).1).val : ℤ)
    have hsq : ∑ j : Fin l, (((g2 (sharedLeg j)).val : ℤ) - m) ^ 2 =
        (∑ j : Fin l, ((g2 (sharedLeg j)).val : ℤ) ^ 2) -
        2 * m * (∑ j : Fin l, ((g2 (sharedLeg j)).val : ℤ)) + (l : ℤ) * m ^ 2 := by
      have hexp : ∀ j : Fin l, (((g2 (sharedLeg j)).val : ℤ) - m) ^ 2 =
          ((g2 (sharedLeg j)).val : ℤ) ^ 2 + (-(2 * m * ((g2 (sharedLeg j)).val : ℤ)) + m ^ 2) :=
        fun j => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsq]
    ring
  have hw_nonneg : ∀ p, (B.total.tmul C).coeff p ≠ 0 → 0 ≤ ∑ i : Fin (l + 2), w i (p i) := by
    intro p hp
    rw [hwt_calc p hp]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  -- Step 3: `bigDsum (fun h => (B.block h).tmul (wire s(sepLegY l, sepLegZ l) M)) ≤ weightZero (B.total.tmul C) w`.
  let eYZ : Sym2 (Fin (l + 2)) := s(sepLegY l, sepLegZ l)
  let LHS : Tensor K (Fin (l + 2)) :=
    bigDsum fun h : H => (B.block h).tmul (Tensor.wire eYZ M)
  have hLHS_le : LHS ≤ weightZero (B.total.tmul C) w := by
    let mapCoord : ∀ i : Fin (l + 2),
        (Σ h : H, matchedIdx B.X (B.Y h) (B.Z h) i × Fin (if i ∈ eYZ then M else 1)) →
        matchedIdx B.X (Σ h, B.Y h) (Σ h, B.Z h) i × Fin (polyDimAt aM i) := fun i q =>
      let h : H := q.1
      let x1 : matchedIdx B.X (B.Y h) (B.Z h) i := q.2.1
      let x2 : Fin (if i ∈ eYZ then M else 1) := q.2.2
      if hlt : i.val < l then
        (cast (matchedIdx_eq_X hlt).symm (cast (matchedIdx_eq_X hlt) x1),
         Fin.cast (by
            have hlt1 : i.val < l + 1 := by omega
            have h1 : i = (⟨i.val, hlt1⟩ : Fin (l + 1)).castSucc := Fin.ext rfl
            have h2 := polyDimAt_castSucc aM ⟨i.val, hlt1⟩
            rw [← h1] at h2
            exact h2.symm) (eH h))
      else if heq : i.val = l then
        have hmem : i ∈ eYZ := by
          have : i = sepLegY l := Fin.ext heq; rw [this]; exact Sym2.mem_mk_left _ _
        (cast (matchedIdx_eq_Y hlt heq).symm
            (⟨h, cast (matchedIdx_eq_Y hlt heq) x1⟩ : Σ h', B.Y h'),
         Fin.cast (by
            have hlt1 : i.val < l + 1 := by omega
            have h1 : i = (⟨i.val, hlt1⟩ : Fin (l + 1)).castSucc := Fin.ext rfl
            have h2 := polyDimAt_castSucc aM ⟨i.val, hlt1⟩
            rw [← h1] at h2
            exact (ite_eq_left hmem).trans h2.symm) x2)
      else
        have hlast : i = sepLegZ l := Fin.ext (by have := i.isLt; simp [sepLegZ_val]; omega)
        have hmem : i ∈ eYZ := by rw [hlast]; exact Sym2.mem_mk_right _ _
        have hx2lt : x2.val < M := lt_of_lt_of_eq x2.isLt (ite_eq_left hmem)
        have hbd : l * (eH h).val + x2.val < polyDimAt aM i := by
          have hdimi : polyDimAt aM i = DM := by rw [hlast]; exact polyDimAt_last aM
          rw [hdimi, hDM_eq]
          have heh : (eH h).val ≤ M - 1 := by have := (eH h).isLt; omega
          have h1 : l * (eH h).val ≤ l * (M - 1) := Nat.mul_le_mul_left l heh
          have h2 : x2.val ≤ M - 1 := by omega
          have h3 : (l + 1) * (M - 1) = l * (M - 1) + (M - 1) := by ring
          omega
        (cast (matchedIdx_eq_Z hlt heq).symm
            (⟨h, cast (matchedIdx_eq_Z hlt heq) x1⟩ : Σ h', B.Z h'),
         ⟨l * (eH h).val + x2.val, hbd⟩)
    have hmap_X : ∀ (j : Fin l) (q : LHS.idx (sharedLeg j)),
        (mapCoord (sharedLeg j) q).2.val = (eH q.1).val := fun j q => by
      dsimp only [mapCoord]
      rw [dite_eq_left (show (sharedLeg j).val < l from j.isLt)]
      simp
    have hmap_Y_h : ∀ (q : (i : Fin (l + 2)) → LHS.idx i),
        (matchedGetY (fun i => (mapCoord i (q i)).1)).1 = (q (sepLegY l)).1 := fun q => by
      unfold matchedGetY; dsimp only [mapCoord]
      rw [dite_eq_right (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l),
        dite_eq_left (show (sepLegY l).val = l from rfl), cast_cast_symm]
    have hmap_Z_h : ∀ (q : (i : Fin (l + 2)) → LHS.idx i),
        (matchedGetZ (fun i => (mapCoord i (q i)).1)).1 = (q (sepLegZ l)).1 := fun q => by
      unfold matchedGetZ; dsimp only [mapCoord]
      rw [dite_eq_right (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val]),
        dite_eq_right (show (sepLegZ l).val ≠ l by simp [sepLegZ_val]), cast_cast_symm]
    have hmap_Y_u : ∀ (q : LHS.idx (sepLegY l)),
        (mapCoord (sepLegY l) q).2.val = (q.2.2 : Fin _).val := fun q => by
      dsimp only [mapCoord]
      rw [dite_eq_right (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l),
        dite_eq_left (show (sepLegY l).val = l from rfl)]
      simp
    have hmap_Z_v : ∀ (q : LHS.idx (sepLegZ l)),
        (mapCoord (sepLegZ l) q).2.val = l * (eH q.1).val + (q.2.2 : Fin _).val := fun q => by
      dsimp only [mapCoord]
      rw [dite_eq_right (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val]),
        dite_eq_right (show (sepLegZ l).val ≠ l by simp [sepLegZ_val])]
    refine le_of_maps (X := LHS) (Y := weightZero (B.total.tmul C) w) mapCoord (fun q => ?_)
    set p : (i : Fin (l + 2)) → (B.total.tmul C).idx i := fun i => mapCoord i (q i)
    by_cases hex : ∃ h₀ : H, ∀ i : Fin (l + 2), (q i).1 = h₀
    · obtain ⟨h₀, hh₀⟩ := hex
      let r : (i : Fin (l + 2)) → ((B.block h₀).tmul (Tensor.wire eYZ M)).idx i := fun i =>
        cast (congrArg (fun h => ((B.block h).tmul (Tensor.wire eYZ M)).idx i) (hh₀ i)) (q i).2
      have hq_eq : q = fun i => ⟨h₀, r i⟩ := by
        funext i; exact Sigma.ext (hh₀ i) (cast_heq _ _).symm
      rw [hq_eq, bigDsum_coeff_same]
      have hp_eq : p = fun i => mapCoord i ⟨h₀, r i⟩ := by
        dsimp only [p]; rw [hq_eq]
      have hB_eq : B.total.coeff (fun i => (p i).1) = (B.block h₀).coeff (fun i => (r i).1) := by
        have hY1 : matchedGetY (fun i => (p i).1) = ⟨h₀, matchedGetY (fun i => (r i).1)⟩ := by
          rw [hp_eq]; unfold matchedGetY; dsimp only [mapCoord]
          rw [dite_eq_right (show ¬ (sepLegY l).val < l from Nat.lt_irrefl l),
            dite_eq_left (show (sepLegY l).val = l from rfl)]
          exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
        have hZ1 : matchedGetZ (fun i => (p i).1) = ⟨h₀, matchedGetZ (fun i => (r i).1)⟩ := by
          rw [hp_eq]; unfold matchedGetZ; dsimp only [mapCoord]
          rw [dite_eq_right (show ¬ (sepLegZ l).val < l by simp [sepLegZ_val]),
            dite_eq_right (show (sepLegZ l).val ≠ l by simp [sepLegZ_val])]
          exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
        have hX1 : matchedGetX (fun i => (p i).1) = matchedGetX (fun i => (r i).1) := by
          funext j; rw [hp_eq]; unfold matchedGetX; dsimp only [mapCoord]
          rw [dite_eq_left (show (sharedLeg j).val < l from j.isLt)]
          exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)))
        have hp1 : (fun i => (p i).1) =
            matchedMk (matchedGetX (fun i => (r i).1))
              (⟨h₀, matchedGetY (fun i => (r i).1)⟩ : Σ h, B.Y h)
              (⟨h₀, matchedGetZ (fun i => (r i).1)⟩ : Σ h, B.Z h) :=
          (matchedMk_get (fun i => (p i).1)).symm.trans (by rw [hX1, hY1, hZ1])
        rw [hp1, MatchedBlocks.total_coeff_mk, dite_eq_left rfl]
        rfl
      have hC_eq : C.coeff (fun i => (p i).2) = (Tensor.wire eYZ M : Tensor K (Fin (l + 2))).coeff (fun i => (r i).2) := by
        have hW := wire_coeff (K := K) eYZ M (fun i => (r i).2)
        refine Eq.trans ?_ hW.symm
        show (if (∑ j : Fin (l + 1), ((p j.castSucc).2 : Fin _).val) = ((p (Fin.last (l + 1))).2 : Fin _).val
            then (1 : K) else 0) = _
        have hL_sum : (∑ j : Fin (l + 1), ((p j.castSucc).2 : Fin _).val) =
            l * (eH h₀).val + ((r (sepLegY l)).2 : Fin _).val := by
          rw [Fin.sum_univ_castSucc]
          have h1 : ∀ j : Fin l, ((p (sharedLeg j)).2 : Fin _).val = (eH h₀).val := fun j => by
            rw [hp_eq]; exact hmap_X j ⟨h₀, r (sharedLeg j)⟩
          have h2 : ((p (sepLegY l)).2 : Fin _).val = ((r (sepLegY l)).2 : Fin _).val := by
            rw [hp_eq]; exact hmap_Y_u ⟨h₀, r (sepLegY l)⟩
          change (∑ j : Fin l, ((p (sharedLeg j)).2 : Fin _).val) + ((p (sepLegY l)).2 : Fin _).val = _
          simp_rw [h1, h2]
          simp
        have hR_val : ((p (Fin.last (l + 1))).2 : Fin _).val =
            l * (eH h₀).val + ((r (sepLegZ l)).2 : Fin _).val := by
          rw [hp_eq]; exact hmap_Z_v ⟨h₀, r (sepLegZ l)⟩
        rw [hL_sum, hR_val]
        congr 1; apply propext
        constructor
        · intro heq v w hv hw
          have heq' : ((r (sepLegY l)).2 : Fin _).val = ((r (sepLegZ l)).2 : Fin _).val := by omega
          rcases Sym2.mem_iff.1 hv with rfl | rfl <;> rcases Sym2.mem_iff.1 hw with rfl | rfl
          · rfl
          · exact heq'
          · exact heq'.symm
          · rfl
        · intro H
          have := H (sepLegY l) (sepLegZ l) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
          omega
      show (B.block h₀).coeff (fun i => (r i).1) * (Tensor.wire eYZ M : Tensor K (Fin (l + 2))).coeff (fun i => (r i).2) =
        if ∑ i, w i (p i) = 0 then (B.total.coeff (fun i => (p i).1) * C.coeff (fun i => (p i).2)) else 0
      rw [hB_eq, hC_eq]
      by_cases hprod0 : (B.block h₀).coeff (fun i => (r i).1) *
          (Tensor.wire eYZ M : Tensor K (Fin (l + 2))).coeff (fun i => (r i).2) = 0
      · rw [hprod0]; split_ifs <;> rfl
      · have hp_nz : (B.total.tmul C).coeff p ≠ 0 := by
          change B.total.coeff (fun i => (p i).1) * C.coeff (fun i => (p i).2) ≠ 0
          rw [hB_eq, hC_eq]; exact hprod0
        have hwt0 : ∑ i : Fin (l + 2), w i (p i) = 0 := by
          rw [hwt_calc p hp_nz]
          refine Finset.sum_eq_zero fun j _ => ?_
          have h1 : ((p (sharedLeg j)).2 : Fin _).val = (eH h₀).val := by
            rw [hp_eq]; exact hmap_X j ⟨h₀, r (sharedLeg j)⟩
          have h2 : (matchedGetY (fun i => (p i).1)).1 = h₀ := by
            rw [hp_eq]; exact hmap_Y_h (fun i => ⟨h₀, r i⟩)
          rw [h1, h2]; simp
        rw [ite_eq_left hwt0]
    · rw [bigDsum_coeff_mixed _ hex]
      show 0 = if ∑ i, w i (p i) = 0 then (B.total.tmul C).coeff p else 0
      by_cases hpnz : (B.total.tmul C).coeff p = 0
      · rw [hpnz]; split_ifs <;> rfl
      · have hBnz : B.total.coeff (fun i => (p i).1) ≠ 0 := left_ne_zero_of_mul hpnz
        have hY_eq_Z : (q (sepLegY l)).1 = (q (sepLegZ l)).1 := by
          have hhYZ : (matchedGetY (fun i => (p i).1)).1 = (matchedGetZ (fun i => (p i).1)).1 := by
            by_contra hne; apply hBnz
            show (if h : (matchedGetY (fun i => (p i).1)).1 = (matchedGetZ (fun i => (p i).1)).1 then _ else 0) = 0
            rw [dite_eq_right hne]
          rwa [hmap_Y_h q, hmap_Z_h q] at hhYZ
        have hwt_ne : ∑ i : Fin (l + 2), w i (p i) ≠ 0 := by
          intro hwt0
          rw [hwt_calc p hpnz] at hwt0
          have hall0 : ∀ j : Fin l,
              (((p (sharedLeg j)).2 : Fin _).val - ((eH (matchedGetY (fun i => (p i).1)).1).val : ℤ)) ^ 2 = 0 := by
            intro j
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).1 hwt0 j (Finset.mem_univ j)
          apply hex
          refine ⟨(q (sepLegY l)).1, fun i => ?_⟩
          by_cases hlt : i.val < l
          · have hi : i = sharedLeg ⟨i.val, hlt⟩ := Fin.ext rfl
            rw [hi]
            have hsq := hall0 ⟨i.val, hlt⟩
            have hsub : (((p (sharedLeg ⟨i.val, hlt⟩)).2 : Fin _).val : ℤ) =
                ((eH (matchedGetY (fun i => (p i).1)).1).val : ℤ) := sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
            have hpX : ((p (sharedLeg ⟨i.val, hlt⟩)).2 : Fin _).val = (eH (q (sharedLeg ⟨i.val, hlt⟩)).1).val :=
              hmap_X ⟨i.val, hlt⟩ (q (sharedLeg ⟨i.val, hlt⟩))
            have hpY : (matchedGetY (fun i => (p i).1)).1 = (q (sepLegY l)).1 := hmap_Y_h q
            rw [hpX, hpY] at hsub
            have hnat : (eH (q (sharedLeg ⟨i.val, hlt⟩)).1).val = (eH (q (sepLegY l)).1).val := by
              exact_mod_cast hsub
            exact eH.injective (Fin.ext hnat)
          · by_cases heq : i.val = l
            · have hi : i = sepLegY l := Fin.ext heq; rw [hi]
            · have hi : i = sepLegZ l := Fin.ext (by have := i.isLt; simp [sepLegZ_val]; omega)
              rw [hi, hY_eq_Z]
        rw [ite_eq_right hwt_ne]
  have h1 : F LHS ≤ F (B.total.tmul C) :=
    (F.mono' _ _ hLHS_le).trans (sp_weightZero_le F (B.total.tmul C) w hw_nonneg)
  have h2 : F (B.total.tmul C) ≤ F (B.total.tmul (Tensor.unit DM)) := F.mono' _ _ hTC_le
  have h12 : (F LHS : ℝ) ≤ (DM : ℝ) * (F B.total : ℝ) := by
    have hle := h1.trans h2
    rw [F.map_tmul', F.map_unit' DM] at hle
    have hR : (F LHS : ℝ) ≤ (F B.total : ℝ) * (DM : ℝ) := by exact_mod_cast hle
    linarith
  have hLHS_val : (F LHS : ℝ) =
      (M : ℝ) ^ (F.d (sepLegY l) (sepLegZ l)) * ∑ h : H, (F (B.block h) : ℝ) := by
    dsimp only [LHS]
    rw [sp_map_bigDsum F H (fun h => (B.block h).tmul (Tensor.wire eYZ M)), NNReal.coe_sum]
    have hterm : ∀ h : H, (F ((B.block h).tmul (Tensor.wire eYZ M)) : ℝ) =
        (M : ℝ) ^ (F.d (sepLegY l) (sepLegZ l)) * (F (B.block h) : ℝ) := fun h => by
      rw [F.map_tmul', NNReal.coe_mul, sp_map_wire_eq_rpow F (sepLegY l) (sepLegZ l) hM, mul_comm]
    simp_rw [hterm, ← Finset.mul_sum]
  rw [← hLHS_val, ← hDM_eq]
  exact h12

end Separation

/-! ### Elementary Stirling & multinomial word counting (`lem:H14-types`) -/

section WordCounting

/-- Elementary Stirling bounds proved using only `Real.log_le_sub_one_of_pos`:
for `m ≥ 1`, `m ln m - m + 1 ≤ ln (m!) ≤ m ln m - m + 1 + ln m`. -/
theorem log_factorial_bounds {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + 1 ≤ Real.log ((m.factorial : ℕ) : ℝ) ∧
    Real.log ((m.factorial : ℕ) : ℝ) ≤
      (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + 1 + Real.log (m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k : ℝ) + 1) := by positivity
    have hfact : Real.log (((k + 1).factorial : ℕ) : ℝ) =
        Real.log ((k.factorial : ℕ) : ℝ) + Real.log ((k : ℝ) + 1) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      push_cast; ring
    rw [hfact]
    push_cast
    constructor
    · have hlog : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
        have := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
        have hsub : ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) := by field_simp; ring
        linarith
      have hmul : (k : ℝ) * Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog hk_pos.le
        have h1 : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
        linarith
      rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hmul
      linarith [ih.1]
    · have hlog : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ -(1 / ((k : ℝ) + 1)) := by
        have := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        have hsub : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by field_simp; ring
        linarith
      have hmul : ((k : ℝ) + 1) * Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ -1 := by
        have := mul_le_mul_of_nonneg_left hlog hk1_pos.le
        have h1 : ((k : ℝ) + 1) * (-(1 / ((k : ℝ) + 1))) = -1 := by field_simp
        linarith
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hmul
      linarith [ih.2]

/-- Unified Stirling remainder `ln(m!) = m ln m - m + ρ(m)` with `0 ≤ ρ(m) ≤ 1 + ln(m + 1)`
for all `m : ℕ` (including `m = 0`). -/
theorem log_factorial_rem (m : ℕ) :
    0 ≤ Real.log ((m.factorial : ℕ) : ℝ) - ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) ∧
    Real.log ((m.factorial : ℕ) : ℝ) - ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) ≤
      1 + Real.log ((m : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have ⟨hlo, hhi⟩ := log_factorial_bounds hm
    have hlog_le : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    constructor <;> linarith

/-- Words `w : Fin N → Fin s` of type `k : Fin s → ℕ` (each letter `i` occurs `k i` times). -/
abbrev WordType {s : ℕ} (N : ℕ) (k : Fin s → ℕ) : Type :=
  {w : Fin N → Fin s // ∀ i : Fin s, (Finset.univ.filter fun r => w r = i).card = k i}

instance wordTypeFintype {s : ℕ} (N : ℕ) (k : Fin s → ℕ) : Fintype (WordType N k) := by
  unfold WordType; infer_instance

instance wordTypeDecidableEq {s : ℕ} (N : ℕ) (k : Fin s → ℕ) : DecidableEq (WordType N k) := by
  unfold WordType; infer_instance

/-- Multinomial identity: `(∏ i, (k i)!) * |WordType N k| = N!` whenever `∑ i, k i = N`. -/
theorem card_wordType_mul_fact :
    ∀ {s : ℕ} (N : ℕ) (k : Fin s → ℕ), (∑ i : Fin s, k i) = N →
      (∏ i : Fin s, (k i).factorial) * Fintype.card (WordType N k) = N.factorial
  | 0, N, k, hsum => by
      have hN : N = 0 := by simpa using hsum.symm
      subst hN
      have hcard : Fintype.card (WordType 0 k) = 1 := by
        let hU : Unique (WordType 0 k) :=
          { default := ⟨fun r => Fin.elim0 r, fun i => Fin.elim0 i⟩
            uniq := fun ⟨w, _⟩ => Subtype.ext (funext fun r => Fin.elim0 r) }
        exact @Fintype.card_unique _ hU _
      simp [hcard]
  | s + 1, N, k, hsum => by
      classical
      let k' : Fin s → ℕ := fun j => k j.castSucc
      set c := k (Fin.last s)
      set N' := ∑ j : Fin s, k' j
      have hN_eq : N' + c = N := by
        rw [← hsum, Fin.sum_univ_castSucc]
      have hc_le : c ≤ N := by omega
      let SubC := {S : Finset (Fin N) // S.card = c}
      have hcard_compl : ∀ S : SubC, S.1ᶜ.card = N' := fun S => by
        rw [Finset.card_compl, Fintype.card_fin]
        have := S.2; omega
      let eCompl : ∀ S : SubC, Fin N' ≃ {r : Fin N // r ∈ S.1ᶜ} := fun S =>
        (S.1ᶜ.orderIsoOfFin (hcard_compl S)).toEquiv
      let fwdS : WordType N k → SubC := fun w =>
        ⟨Finset.univ.filter (fun r => w.1 r = Fin.last s), w.2 (Fin.last s)⟩
      let fwdW : ∀ w : WordType N k, Fin N' → Fin s := fun w t =>
        ⟨(w.1 (eCompl (fwdS w) t).1).val, by
          have hmem := (eCompl (fwdS w) t).2
          have hne : w.1 (eCompl (fwdS w) t).1 ≠ Fin.last s := by simpa [fwdS] using hmem
          have hlt := (w.1 (eCompl (fwdS w) t).1).isLt
          have hne' : (w.1 (eCompl (fwdS w) t).1).val ≠ s := fun h => hne (Fin.ext h)
          omega⟩
      let fwd : WordType N k → Σ S : SubC, WordType N' k' := fun w =>
        ⟨fwdS w, ⟨fwdW w, fun j => by
          have hbij : (Finset.univ.filter fun t : Fin N' => fwdW w t = j).card =
              (Finset.univ.filter fun r : Fin N => w.1 r = j.castSucc).card := by
            refine Finset.card_bij (fun t _ => (eCompl (fwdS w) t).1) ?_ ?_ ?_
            · intro t ht
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
              have hval : (w.1 (eCompl (fwdS w) t).1).val = j.val := congrArg Fin.val ht
              exact Fin.ext hval
            · intro t₁ _ t₂ _ heq
              exact (eCompl (fwdS w)).injective (Subtype.ext heq)
            · intro r hr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
              have hr_mem : r ∈ (fwdS w).1ᶜ := by
                simp only [fwdS, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, hr]
                intro h; have := congrArg Fin.val h; simp at this; omega
              refine ⟨(eCompl (fwdS w)).symm ⟨r, hr_mem⟩, ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              apply Fin.ext
              simp [fwdW, hr]
          exact hbij.trans (w.2 j.castSucc)⟩⟩
      let bwd : (Σ S : SubC, WordType N' k') → WordType N k := fun ⟨S, w'⟩ =>
        ⟨fun r => if hr : r ∈ S.1 then Fin.last s
            else (w'.1 ((eCompl S).symm ⟨r, Finset.mem_compl.2 hr⟩)).castSucc,
         fun i => by
          refine Fin.lastCases ?_ (fun j => ?_) i
          · have hflt : (Finset.univ.filter fun r : Fin N =>
                (if hr : r ∈ S.1 then Fin.last s
                  else (w'.1 ((eCompl S).symm ⟨r, Finset.mem_compl.2 hr⟩)).castSucc) = Fin.last s) = S.1 := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hr : r ∈ S.1
              · simp [hr]
              · simp only [hr, dite_false, iff_false]
                intro h; have := congrArg Fin.val h; simp at this; omega
            rw [hflt]; exact S.2
          · have hbij : (Finset.univ.filter fun r : Fin N =>
                (if hr : r ∈ S.1 then Fin.last s
                  else (w'.1 ((eCompl S).symm ⟨r, Finset.mem_compl.2 hr⟩)).castSucc) = j.castSucc).card =
                (Finset.univ.filter fun t : Fin N' => w'.1 t = j).card := by
              refine Finset.card_bij
                (fun r hr => (eCompl S).symm ⟨r, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                  rw [Finset.mem_compl]
                  intro hmem
                  rw [dite_eq_left hmem] at hr
                  have := congrArg Fin.val hr; simp at this; omega⟩) ?_ ?_ ?_
              · intro r hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
                have hnot : r ∉ S.1 := by
                  intro hmem; rw [dite_eq_left hmem] at hr
                  have := congrArg Fin.val hr; simp at this; omega
                rw [dite_eq_right hnot] at hr
                exact Fin.castSucc_injective s hr
              · intro r₁ _ r₂ _ heq
                exact congrArg Subtype.val ((eCompl S).symm.injective heq)
              · intro t ht
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
                have hnot : (eCompl S t).1 ∉ S.1 := Finset.mem_compl.1 (eCompl S t).2
                refine ⟨(eCompl S t).1, ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  rw [dite_eq_right hnot]
                  simp [ht]
                · simp
            exact hbij.trans (w'.2 j)⟩
      have hleft : Function.LeftInverse bwd fwd := by
        intro w
        apply Subtype.ext; funext r
        dsimp only [bwd, fwd]
        by_cases hr : r ∈ (fwdS w).1
        · rw [dite_eq_left hr]
          simp only [fwdS, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact hr.symm
        · rw [dite_eq_right hr]
          apply Fin.ext
          simp [fwdW]
      have hright : Function.RightInverse bwd fwd := by
        rintro ⟨S, w'⟩
        have hS_eq : fwdS (bwd ⟨S, w'⟩) = S := by
          apply Subtype.ext
          ext r
          simp only [fwdS, bwd, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hr : r ∈ S.1
          · simp [hr]
          · simp only [hr, dite_false, iff_false]
            intro h; have := congrArg Fin.val h; simp at this; omega
        have heCompl_eq : ∀ (S₁ S₂ : SubC), S₁ = S₂ → ∀ t : Fin N',
            (eCompl S₁ t).1 = (eCompl S₂ t).1 := by
          rintro S₁ _ rfl _; rfl
        have hW_eq : fwdW (bwd ⟨S, w'⟩) = w'.1 := by
          funext t
          apply Fin.ext
          dsimp only [fwdW]
          have hrt : (eCompl (fwdS (bwd ⟨S, w'⟩)) t).1 = (eCompl S t).1 :=
            heCompl_eq _ S hS_eq t
          have hnot : (eCompl S t).1 ∉ S.1 := Finset.mem_compl.1 (eCompl S t).2
          rw [hrt]
          dsimp only [bwd]
          rw [dite_eq_right hnot]
          simp
        refine Sigma.ext hS_eq (heq_of_eq (Subtype.ext hW_eq))
      have heqv : WordType N k ≃ Σ S : SubC, WordType N' k' :=
        ⟨fwd, bwd, hleft, hright⟩
      have hcard_eq : Fintype.card (WordType N k) = N.choose c * Fintype.card (WordType N' k') := by
        rw [Fintype.card_congr heqv, Fintype.card_sigma, Finset.sum_const, smul_eq_mul, Finset.card_univ]
        congr 1
        have hSub : Fintype.card SubC = ((Finset.univ : Finset (Fin N)).powersetCard c).card := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ S, hS⟩⟩
              invFun := fun ⟨S, hS⟩ => ⟨S, (Finset.mem_powersetCard.1 hS).2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hSub, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have ih := card_wordType_mul_fact N' k' rfl
      rw [Fin.prod_univ_castSucc, hcard_eq]
      calc ((∏ j : Fin s, (k' j).factorial) * c.factorial) *
              (N.choose c * Fintype.card (WordType N' k'))
          = N.choose c * c.factorial *
              ((∏ j : Fin s, (k' j).factorial) * Fintype.card (WordType N' k')) := by ring
        _ = N.choose c * c.factorial * N'.factorial := by rw [ih]
        _ = N.factorial := by
            have hsub : N - c = N' := by omega
            rw [← hsub]
            exact Nat.choose_mul_factorial_mul_factorial hc_le

/-- Shannon entropy `H(θ) = - ∑_i θ_i ln θ_i` (with `0 ln 0 = 0` via Mathlib's `Real.log 0 = 0`). -/
noncomputable def shannonEntropy {s : ℕ} (θ : Fin s → ℝ) : ℝ :=
  - ∑ i : Fin s, θ i * Real.log (θ i)

/-- **Lemma `lem:H14-types`**: for `N ≥ 1`, `k : Fin s → ℕ` with `∑ i, k i = N`, and `θ i = k i / N`,
`|ln |WordType N k| - N · H(θ)| ≤ (s + 1) · (1 + ln(N + 1))`. -/
theorem log_card_wordType_bounds {s : ℕ} {N : ℕ} (hN : 1 ≤ N) (k : Fin s → ℕ)
    (hsum : (∑ i : Fin s, k i) = N) :
    let θ : Fin s → ℝ := fun i => (k i : ℝ) / (N : ℝ)
    |Real.log (Fintype.card (WordType N k) : ℝ) - (N : ℝ) * shannonEntropy θ| ≤
      ((s : ℝ) + 1) * (1 + Real.log ((N : ℝ) + 1)) := by
  intro θ
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hfact := card_wordType_mul_fact N k hsum
  have hcard_pos : 0 < Fintype.card (WordType N k) := by
    by_contra h0
    have h0' : Fintype.card (WordType N k) = 0 := by omega
    rw [h0', mul_zero] at hfact
    exact absurd hfact.symm (Nat.factorial_ne_zero N)
  have hprod_pos : (0 : ℝ) < ∏ i : Fin s, ((k i).factorial : ℝ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (k i)
  have hlog_eq : Real.log (Fintype.card (WordType N k) : ℝ) =
      Real.log ((N.factorial : ℕ) : ℝ) - ∑ i : Fin s, Real.log (((k i).factorial : ℕ) : ℝ) := by
    have hR : (∏ i : Fin s, ((k i).factorial : ℝ)) * (Fintype.card (WordType N k) : ℝ) =
        ((N.factorial : ℕ) : ℝ) := by exact_mod_cast hfact
    have h1 := congrArg Real.log hR
    rw [Real.log_mul hprod_pos.ne' (by positivity),
      Real.log_prod (fun i _ => by exact_mod_cast Nat.factorial_ne_zero (k i))] at h1
    linarith
  let rem : ℕ → ℝ := fun m => Real.log ((m.factorial : ℕ) : ℝ) - ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ))
  have hrem_bd : ∀ m : ℕ, m ≤ N → 0 ≤ rem m ∧ rem m ≤ 1 + Real.log ((N : ℝ) + 1) := fun m hm => by
    have ⟨hlo, hhi⟩ := log_factorial_rem m
    have hle : Real.log ((m : ℝ) + 1) ≤ Real.log ((N : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    exact ⟨hlo, hhi.trans (by linarith)⟩
  have hki_le : ∀ i : Fin s, k i ≤ N := fun i => by
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hsum_k : (∑ i : Fin s, (k i : ℝ)) = (N : ℝ) := by exact_mod_cast hsum
  have hdiff : Real.log (Fintype.card (WordType N k) : ℝ) - (N : ℝ) * shannonEntropy θ =
      rem N - ∑ i : Fin s, rem (k i) := by
    rw [hlog_eq]
    have hterms : ∀ i : Fin s,
        (k i : ℝ) * Real.log (k i : ℝ) =
          (k i : ℝ) * Real.log (N : ℝ) + (N : ℝ) * (θ i * Real.log (θ i)) := fun i => by
      rcases Nat.eq_zero_or_pos (k i) with hk0 | hkpos
      · simp [θ, hk0]
      · have hki_pos : (0 : ℝ) < (k i : ℝ) := by positivity
        dsimp only [θ]
        rw [Real.log_div hki_pos.ne' hNpos.ne']
        field_simp
        ring
    have hsum_log : ∑ i : Fin s, Real.log (((k i).factorial : ℕ) : ℝ) =
        ∑ i : Fin s, ((k i : ℝ) * Real.log (k i : ℝ) - (k i : ℝ) + rem (k i)) :=
      Finset.sum_congr rfl fun i _ => by dsimp only [rem]; ring
    rw [hsum_log]
    simp_rw [hterms]
    have hsplit : ∑ i : Fin s,
        ((k i : ℝ) * Real.log (N : ℝ) + (N : ℝ) * (θ i * Real.log (θ i)) - (k i : ℝ) + rem (k i)) =
        (∑ i : Fin s, (k i : ℝ)) * Real.log (N : ℝ) +
          (N : ℝ) * (∑ i : Fin s, θ i * Real.log (θ i)) -
          (∑ i : Fin s, (k i : ℝ)) + ∑ i : Fin s, rem (k i) := by
      simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsplit, hsum_k]
    unfold shannonEntropy
    dsimp only [rem]
    ring
  rw [hdiff]
  set B := 1 + Real.log ((N : ℝ) + 1)
  have hB0 : 0 ≤ B := by
    have : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
    linarith
  have hremN := hrem_bd N le_rfl
  have hsum_nn : 0 ≤ ∑ i : Fin s, rem (k i) :=
    Finset.sum_nonneg fun i _ => (hrem_bd (k i) (hki_le i)).1
  have hsum_le : ∑ i : Fin s, rem (k i) ≤ (s : ℝ) * B := by
    calc ∑ i : Fin s, rem (k i)
        ≤ ∑ _i : Fin s, B := Finset.sum_le_sum fun i _ => (hrem_bd (k i) (hki_le i)).2
      _ = (s : ℝ) * B := by simp
  rw [abs_le]
  constructor <;> nlinarith

end WordCounting

/-! ### Corollary `cor:H14-entropy` (Shared-leg entropy inequality) -/

section SharedLegEntropy

variable {K : Type u} [Field K]

/-- **Corollary `cor:H14-entropy`** (rational case): for a matched-block sum `B` on `Fin s` (`s ≥ 1`)
with nonzero blocks and a rational probability vector `θ i = k i / N` (`N ≥ 1`, `∑ k i = N`),
`exp(d_F(l, l+1) · H(θ)) · ∏_i F(A_i)^{θ_i} ≤ F(T)`. -/
theorem shared_leg_entropy_rat [Infinite K] {l s : ℕ}
    (B : MatchedBlocks K l (Fin s)) (hnz : ∀ i : Fin s, (B.block i).Nonzero)
    (F : SpectralPoint K (Fin (l + 2)))
    {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (k₀ : Fin s → ℕ) (hsum₀ : (∑ i : Fin s, k₀ i) = N₀) :
    let θ : Fin s → ℝ := fun i => (k₀ i : ℝ) / (N₀ : ℝ)
    Real.exp (F.d (sepLegY l) (sepLegZ l) * shannonEntropy θ) *
        ∏ i : Fin s, (F (B.block i) : ℝ) ^ (θ i) ≤
      (F B.total : ℝ) := by
  classical
  intro θ
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
  set p := F.d (sepLegY l) (sepLegZ l)
  have hp_nn : 0 ≤ p := sp_d_nonneg F _ _
  have hFblock_ge : ∀ i : Fin s, (1 : ℝ) ≤ (F (B.block i) : ℝ) := fun i => by
    exact_mod_cast sp_one_le_of_nonzero F (hnz i)
  have hFtotal_pos : (0 : ℝ) < (F B.total : ℝ) := by
    have hsi : Nonempty (Fin s) := by
      by_contra h
      have h0 : s = 0 := by
        by_contra hs; exact h ⟨⟨0, Nat.pos_of_ne_zero hs⟩⟩
      subst h0; simp at hsum₀; omega
    obtain ⟨i₀⟩ := hsi
    have hblock_le : B.block i₀ ≤ B.total := by
      refine le_of_maps (X := B.block i₀) (Y := B.total)
        (matchedMapYZ (fun y => (⟨i₀, y⟩ : Σ h, B.Y h)) (fun z => (⟨i₀, z⟩ : Σ h, B.Z h)))
        (fun g => ?_)
      rw [← matchedMk_get g, MatchedBlocks.block_coeff_mk, matchedMapYZ_mk,
        MatchedBlocks.total_coeff_mk, dite_eq_left rfl]
      rfl
    have h1 : (1 : ℝ) ≤ (F (B.block i₀) : ℝ) := hFblock_ge i₀
    have h2 : (F (B.block i₀) : ℝ) ≤ (F B.total : ℝ) := by exact_mod_cast F.mono' _ _ hblock_le
    linarith
  have hlog_step : ∀ q : ℕ, 1 ≤ q →
      p * shannonEntropy θ + ∑ i : Fin s, θ i * Real.log (F (B.block i) : ℝ) ≤
        Real.log (F B.total : ℝ) +
          (Real.log ((l : ℝ) + 1) + p * ((s : ℝ) + 1) * (1 + Real.log (((q * N₀ : ℕ) : ℝ) + 1))) /
            ((q * N₀ : ℕ) : ℝ) := by
    intro q hq
    set N := q * N₀
    have hN : 1 ≤ N := Nat.mul_le_mul hq hN₀
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    let k : Fin s → ℕ := fun i => q * k₀ i
    have hsum_k : (∑ i : Fin s, k i) = N := by
      simp only [k, ← Finset.mul_sum, hsum₀]; rfl
    set M := Fintype.card (WordType N k) with hMdef
    have hM_pos : 1 ≤ M := by
      have hfact := card_wordType_mul_fact N k hsum_k
      by_contra h0
      have h0' : M = 0 := by omega
      rw [← hMdef, h0', mul_zero] at hfact
      exact absurd hfact.symm (Nat.factorial_ne_zero N)
    let BN : MatchedBlocks K l (WordType N k) :=
      { X := fun j => Fin N → B.X j
        Y := fun w => (r : Fin N) → B.Y (w.1 r)
        Z := fun w => (r : Fin N) → B.Z (w.1 r)
        blockCoeff := fun w x y z => ∏ r : Fin N, B.blockCoeff (w.1 r) (fun j => x j r) (y r) (z r) }
    have hBN_le : BN.total ≤ B.total.tpow N := by
      let mapPow : ∀ i : Fin (l + 2),
          matchedIdx BN.X (Σ w, BN.Y w) (Σ w, BN.Z w) i →
          Fin N → matchedIdx B.X (Σ h, B.Y h) (Σ h, B.Z h) i := fun i g r =>
        if hlt : i.val < l then
          cast (matchedIdx_eq_X hlt).symm
            ((cast (matchedIdx_eq_X hlt) g : Fin N → B.X ⟨i.val, hlt⟩) r)
        else if heq : i.val = l then
          let p := (cast (matchedIdx_eq_Y hlt heq) g :
              Σ w : WordType N k, (r : Fin N) → B.Y (w.1 r))
          cast (matchedIdx_eq_Y hlt heq).symm (⟨p.1.1 r, p.2 r⟩ : Σ h : Fin s, B.Y h)
        else
          let p := (cast (matchedIdx_eq_Z hlt heq) g :
              Σ w : WordType N k, (r : Fin N) → B.Z (w.1 r))
          cast (matchedIdx_eq_Z hlt heq).symm (⟨p.1.1 r, p.2 r⟩ : Σ h : Fin s, B.Z h)
      refine le_of_maps (X := BN.total) (Y := B.total.tpow N) mapPow (fun g => ?_)
      rw [← matchedMk_get g]
      set x := matchedGetX g
      set y := matchedGetY g
      set z := matchedGetZ g
      rw [MatchedBlocks.total_coeff_mk BN x y.1 z.1 y.2 z.2]
      show _ = ∏ r : Fin N, B.total.coeff (fun i => mapPow i (matchedMk x y z i) r)
      have harg : ∀ r : Fin N, (fun i => mapPow i (matchedMk x y z i) r) =
          matchedMk (fun j => x j r) (⟨y.1.1 r, y.2 r⟩ : Σ h, B.Y h)
            (⟨z.1.1 r, z.2 r⟩ : Σ h, B.Z h) := fun r => by
        funext i
        dsimp only [mapPow, matchedMk]
        by_cases hlt : i.val < l
        · rw [dite_eq_left hlt, dite_eq_left hlt, dite_eq_left hlt, cast_cast_symm]
        · rw [dite_eq_right hlt, dite_eq_right hlt, dite_eq_right hlt]
          by_cases heq : i.val = l
          · rw [dite_eq_left heq, dite_eq_left heq, dite_eq_left heq, cast_cast_symm]
          · rw [dite_eq_right heq, dite_eq_right heq, dite_eq_right heq, cast_cast_symm]
      simp_rw [harg, MatchedBlocks.total_coeff_mk]
      by_cases hyz : y.1 = z.1
      · rw [dite_eq_left hyz]
        have hEq : ∀ (w₁ w₂ : WordType N k) (hw : w₁ = w₂) (y₂ : BN.Y w₁) (z₂ : BN.Z w₂),
            BN.blockCoeff w₁ x y₂ (cast (congrArg BN.Z hw.symm) z₂) =
              ∏ r : Fin N, if h : w₁.1 r = w₂.1 r then
                B.blockCoeff (w₁.1 r) (fun j => x j r) (y₂ r) (cast (congrArg B.Z h.symm) (z₂ r)) else 0 := by
          rintro w₁ _ rfl y₂ z₂
          show ∏ r : Fin N, B.blockCoeff (w₁.1 r) (fun j => x j r) (y₂ r) (z₂ r) = _
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [dite_eq_left rfl]; rfl
        exact hEq y.1 z.1 hyz y.2 z.2
      · rw [dite_eq_right hyz]
        have hex : ∃ r : Fin N, y.1.1 r ≠ z.1.1 r := by
          by_contra hall; push Not at hall; exact hyz (Subtype.ext (funext hall))
        obtain ⟨r₀, hr₀⟩ := hex
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by rw [dite_eq_right hr₀])
    have hblock_val : ∀ w : WordType N k,
        (F (BN.block w) : ℝ) = ∏ i : Fin s, (F (B.block i) : ℝ) ^ (k i) := by
      intro w
      have hre : RestrEq (BN.block w) (bigTmul fun r : Fin N => B.block (w.1 r)) := by
        let eqv : ∀ i : Fin (l + 2), matchedIdx BN.X (BN.Y w) (BN.Z w) i ≃
            ((r : Fin N) → matchedIdx B.X (B.Y (w.1 r)) (B.Z (w.1 r)) i) :=
          fun i =>
          if hlt : i.val < l then
            (Equiv.cast (matchedIdx_eq_X hlt)).trans
              (Equiv.piCongrRight fun _ => (Equiv.cast (matchedIdx_eq_X hlt)).symm)
          else if heq : i.val = l then
            (Equiv.cast (matchedIdx_eq_Y hlt heq)).trans
              (Equiv.piCongrRight fun _ => (Equiv.cast (matchedIdx_eq_Y hlt heq)).symm)
          else
            (Equiv.cast (matchedIdx_eq_Z hlt heq)).trans
              (Equiv.piCongrRight fun _ => (Equiv.cast (matchedIdx_eq_Z hlt heq)).symm)
        refine restrEq_of_equivs eqv (fun g => ?_)
        rw [← matchedMk_get g, MatchedBlocks.block_coeff_mk]
        show ∏ r : Fin N, B.blockCoeff (w.1 r) (fun j => matchedGetX g j r) (matchedGetY g r) (matchedGetZ g r) =
          ∏ r : Fin N, (B.block (w.1 r)).coeff (fun i => eqv i (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) i) r)
        refine Finset.prod_congr rfl fun r _ => ?_
        have harg : (fun i => eqv i (matchedMk (matchedGetX g) (matchedGetY g) (matchedGetZ g) i) r) =
            matchedMk (fun j => matchedGetX g j r) (matchedGetY g r) (matchedGetZ g r) := by
          funext i
          dsimp only [eqv, matchedMk]
          by_cases hlt : i.val < l
          · rw [dite_eq_left hlt, dite_eq_left hlt, dite_eq_left hlt]
            simp [Equiv.cast_apply]; rfl
          · rw [dite_eq_right hlt, dite_eq_right hlt, dite_eq_right hlt]
            by_cases heq : i.val = l
            · rw [dite_eq_left heq, dite_eq_left heq, dite_eq_left heq]
              simp [Equiv.cast_apply]; rfl
            · rw [dite_eq_right heq, dite_eq_right heq, dite_eq_right heq]
              simp [Equiv.cast_apply]; rfl
        rw [harg, MatchedBlocks.block_coeff_mk]
      rw [sp_eq_of_restrEq F hre, sp_map_bigTmul, NNReal.coe_prod]
      rw [← Finset.prod_fiberwise_of_maps_to (g := w.1) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hconst : ∀ r ∈ Finset.univ.filter (fun r => w.1 r = i),
          (F (B.block (w.1 r)) : ℝ) = (F (B.block i) : ℝ) := fun r hr => by
        rw [(Finset.mem_filter.1 hr).2]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, w.2 i]
    have hsep := separation_ineq hM_pos BN F
    have hBN_F : (F BN.total : ℝ) ≤ (F B.total : ℝ) ^ N := by
      have := F.mono' _ _ hBN_le
      rw [sp_map_tpow] at this
      exact_mod_cast this
    have hDM_le : ((1 + (l + 1) * (M - 1) : ℕ) : ℝ) ≤ ((l : ℝ) + 1) * (M : ℝ) := by
      have h1 : 1 + (l + 1) * (M - 1) ≤ (l + 1) * M := by
        have hmul : (l + 1) * M = (l + 1) * (M - 1) + (l + 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hM_pos]
          ring
        omega
      exact_mod_cast h1
    have hsum_blocks : ∑ w : WordType N k, (F (BN.block w) : ℝ) =
        (M : ℝ) * ∏ i : Fin s, (F (B.block i) : ℝ) ^ (k i) := by
      simp_rw [hblock_val, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hMdef]
    rw [hsum_blocks] at hsep
    have hM_real_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hprod_pos : (0 : ℝ) < ∏ i : Fin s, (F (B.block i) : ℝ) ^ (k i) :=
      Finset.prod_pos fun i _ => pow_pos (lt_of_lt_of_le one_pos (hFblock_ge i)) _
    have hmain : (M : ℝ) ^ p * (∏ i : Fin s, (F (B.block i) : ℝ) ^ (k i)) ≤
        ((l : ℝ) + 1) * (F B.total : ℝ) ^ N := by
      have hstep : (M : ℝ) * ((M : ℝ) ^ p * (∏ i : Fin s, (F (B.block i) : ℝ) ^ (k i))) ≤
          (M : ℝ) * (((l : ℝ) + 1) * (F B.total : ℝ) ^ N) := by
        calc (M : ℝ) * ((M : ℝ) ^ p * (∏ i : Fin s, (F (B.block i) : ℝ) ^ (k i)))
            = (M : ℝ) ^ p * ((M : ℝ) * ∏ i : Fin s, (F (B.block i) : ℝ) ^ (k i)) := by ring
          _ ≤ ((1 + (l + 1) * (M - 1) : ℕ) : ℝ) * (F BN.total : ℝ) := hsep
          _ ≤ (((l : ℝ) + 1) * (M : ℝ)) * (F B.total : ℝ) ^ N :=
              mul_le_mul hDM_le hBN_F (NNReal.coe_nonneg _) (by positivity)
          _ = (M : ℝ) * (((l : ℝ) + 1) * (F B.total : ℝ) ^ N) := by ring
      exact le_of_mul_le_mul_left hstep hM_real_pos
    have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hM_real_pos p) hprod_pos) hmain
    rw [Real.log_mul (Real.rpow_pos_of_pos hM_real_pos p).ne' hprod_pos.ne',
      Real.log_rpow hM_real_pos,
      Real.log_prod (fun i _ => (pow_pos (lt_of_lt_of_le one_pos (hFblock_ge i)) _).ne'),
      Real.log_mul (by positivity) (pow_pos hFtotal_pos N).ne',
      Real.log_pow] at hlog
    simp_rw [Real.log_pow] at hlog
    have hθ_eq : (fun i : Fin s => (k i : ℝ) / (N : ℝ)) = θ := by
      funext i
      change ((q * k₀ i : ℕ) : ℝ) / ((q * N₀ : ℕ) : ℝ) = (k₀ i : ℝ) / (N₀ : ℝ)
      have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
      push_cast
      field_simp
    have hM_bd := log_card_wordType_bounds hN k hsum_k
    rw [hθ_eq] at hM_bd
    have hM_lo : (N : ℝ) * shannonEntropy θ - ((s : ℝ) + 1) * (1 + Real.log ((N : ℝ) + 1)) ≤
        Real.log (M : ℝ) := by
      linarith [(abs_le.1 hM_bd).1]
    have hsum_k_eq : ∑ i : Fin s, (k i : ℝ) * Real.log (F (B.block i) : ℝ) =
        (N : ℝ) * ∑ i : Fin s, θ i * Real.log (F (B.block i) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hki : (k i : ℝ) = (N : ℝ) * θ i := by
        have hki' : (k i : ℝ) / (N : ℝ) = θ i := congrFun hθ_eq i
        rw [← hki']; field_simp
      rw [hki, mul_assoc]
    rw [hsum_k_eq] at hlog
    have hpM : p * ((N : ℝ) * shannonEntropy θ - ((s : ℝ) + 1) * (1 + Real.log ((N : ℝ) + 1))) ≤
        p * Real.log (M : ℝ) := mul_le_mul_of_nonneg_left hM_lo hp_nn
    have hNmul : (N : ℝ) * (p * shannonEntropy θ + ∑ i : Fin s, θ i * Real.log (F (B.block i) : ℝ)) ≤
        (N : ℝ) * Real.log (F B.total : ℝ) +
          (Real.log ((l : ℝ) + 1) + p * ((s : ℝ) + 1) * (1 + Real.log ((N : ℝ) + 1))) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hNmul hNpos.le
    rw [mul_div_cancel_left₀ _ hNpos.ne', add_div, mul_div_cancel_left₀ _ hNpos.ne'] at hdiv
    exact hdiv
  have hlog_ineq : p * shannonEntropy θ + ∑ i : Fin s, θ i * Real.log (F (B.block i) : ℝ) ≤
      Real.log (F B.total : ℝ) := by
    by_contra hlt
    rw [not_le] at hlt
    set ε := (p * shannonEntropy θ + ∑ i : Fin s, θ i * Real.log (F (B.block i) : ℝ)) -
        Real.log (F B.total : ℝ)
    have hε : 0 < ε := by linarith
    set C1 : ℝ := Real.log ((l : ℝ) + 1) + p * ((s : ℝ) + 1)
    set C2 : ℝ := p * ((s : ℝ) + 1)
    have hC2_nn : 0 ≤ C2 := by positivity
    obtain ⟨q, hq⟩ := exists_nat_gt ((max C1 0 + 4 * C2 + 1) ^ 2 / ε ^ 2 + 1)
    have hq1 : 1 ≤ q := by
      have h1 : (1 : ℝ) ≤ (max C1 0 + 4 * C2 + 1) ^ 2 / ε ^ 2 + 1 := by
        have : (0 : ℝ) ≤ (max C1 0 + 4 * C2 + 1) ^ 2 / ε ^ 2 := by positivity
        linarith
      exact_mod_cast (lt_of_le_of_lt h1 hq).le
    have hstep := hlog_step q hq1
    set x : ℝ := ((q * N₀ : ℕ) : ℝ)
    have hx_ge_q : (q : ℝ) ≤ x := by
      dsimp only [x]; push_cast
      have : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
      nlinarith
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < (q : ℝ)) hx_ge_q
    have hlog_sqrt : Real.log (x + 1) ≤ 2 * Real.sqrt (x + 1) := by
      have h1 : Real.log (Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith))
      have h2 : Real.log (x + 1) = 2 * Real.log (Real.sqrt (x + 1)) := by
        rw [Real.log_sqrt (by linarith)]; ring
      linarith
    have hsqrt_le : Real.sqrt (x + 1) ≤ 2 * Real.sqrt x := by
      have h4 : (2 : ℝ) * Real.sqrt x = Real.sqrt (4 * x) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
      have hx1 : (1 : ℝ) ≤ x := le_trans (by exact_mod_cast hq1) hx_ge_q
      exact Real.sqrt_le_sqrt (by linarith)
    have hnum_le : Real.log ((l : ℝ) + 1) + p * ((s : ℝ) + 1) * (1 + Real.log (x + 1)) ≤
        (max C1 0 + 4 * C2 + 1) * Real.sqrt x := by
      have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt x := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (le_trans (by exact_mod_cast hq1) hx_ge_q)
      have hC1_le : C1 ≤ max C1 0 := le_max_left _ _
      have hC1_mul : max C1 0 ≤ max C1 0 * Real.sqrt x :=
        le_mul_of_one_le_right (le_max_right _ _) hsq_ge1
      have h2 : C2 * Real.log (x + 1) ≤ 4 * C2 * Real.sqrt x := by
        have : Real.log (x + 1) ≤ 4 * Real.sqrt x := by linarith
        nlinarith
      have h3 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      dsimp only [C1, C2] at hC1_le hC1_mul h2 ⊢
      nlinarith
    have hdiv_lt : (max C1 0 + 4 * C2 + 1) * Real.sqrt x / x < ε := by
      have h1 : (max C1 0 + 4 * C2 + 1) * Real.sqrt x / x =
          (max C1 0 + 4 * C2 + 1) / Real.sqrt x := by
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
        have hsq_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx_pos).ne'
        field_simp [hsq_ne]
        nlinarith [hsq]
      rw [h1, div_lt_iff₀ (Real.sqrt_pos.2 hx_pos)]
      have hA_pos : 0 < max C1 0 + 4 * C2 + 1 := by
        have : 0 ≤ max C1 0 := le_max_right _ _
        linarith
      have hsq_gt : ((max C1 0 + 4 * C2 + 1) / ε) ^ 2 < x := by
        rw [div_pow]
        linarith
      have hlt_sq : (max C1 0 + 4 * C2 + 1) / ε < Real.sqrt x := by
        rw [← Real.sqrt_sq (div_pos hA_pos hε).le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_gt
      exact (div_lt_iff₀ hε).1 hlt_sq |> fun h => by linarith
    have hstep_lt : (Real.log ((l : ℝ) + 1) + p * ((s : ℝ) + 1) * (1 + Real.log (x + 1))) / x < ε :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right hnum_le hx_pos.le) hdiv_lt
    linarith
  have hexp := Real.exp_le_exp.2 hlog_ineq
  rw [Real.exp_add, Real.exp_log hFtotal_pos, Real.exp_sum] at hexp
  have hprod_eq : ∏ i : Fin s, Real.exp (θ i * Real.log (F (B.block i) : ℝ)) =
      ∏ i : Fin s, (F (B.block i) : ℝ) ^ (θ i) :=
    Finset.prod_congr rfl fun i _ => by
      rw [Real.rpow_def_of_pos (lt_of_lt_of_le one_pos (hFblock_ge i)), mul_comm]
  rwa [hprod_eq] at hexp

/-- **Corollary `cor:H14-entropy`** (general real probability vector `θ`): over an infinite field
`K`, for any matched-block sum `T = A_0 ⊞ ⋯ ⊞ A_{s-1}` of nonzero blocks and any probability vector
`θ` on `Fin s`,
`exp(d_F(l, l+1) · H(θ)) · ∏_i F(A_i)^{θ_i} ≤ F(T)`. -/
theorem shared_leg_entropy [Infinite K] {l s : ℕ}
    (B : MatchedBlocks K l (Fin s)) (hnz : ∀ i : Fin s, (B.block i).Nonzero)
    (F : SpectralPoint K (Fin (l + 2)))
    (θ : Fin s → ℝ) (hθ_nn : ∀ i, 0 ≤ θ i) (hθ_sum : (∑ i : Fin s, θ i) = 1) :
    Real.exp (F.d (sepLegY l) (sepLegZ l) * shannonEntropy θ) *
        ∏ i : Fin s, (F (B.block i) : ℝ) ^ (θ i) ≤
      (F B.total : ℝ) := by
  have hs_pos : 1 ≤ s := by
    by_contra h
    have h0 : s = 0 := by omega
    subst h0; simp at hθ_sum
  let k : ℕ → Fin s → ℕ := fun m i => ⌊(m : ℝ) * θ i⌋₊ + 1
  let Nm : ℕ → ℕ := fun m => ∑ i : Fin s, k m i
  let θm : ℕ → Fin s → ℝ := fun m i => (k m i : ℝ) / (Nm m : ℝ)
  have hNm_ge : ∀ m : ℕ, 1 ≤ Nm m := fun m => by
    have : 1 ≤ k m ⟨0, hs_pos⟩ := Nat.le_add_left 1 _
    exact this.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  have hθm_tendsto : Filter.Tendsto θm Filter.atTop (nhds θ) := by
    rw [tendsto_pi_nhds]
    intro i
    have hNm_lo : ∀ m : ℕ, (m : ℝ) ≤ (Nm m : ℝ) := fun m => by
      have h1 : (m : ℝ) = ∑ j : Fin s, (m : ℝ) * θ j := by
        rw [← Finset.mul_sum, hθ_sum, mul_one]
      have h2 : ∑ j : Fin s, (m : ℝ) * θ j ≤ ∑ j : Fin s, (k m j : ℝ) :=
        Finset.sum_le_sum fun j _ => by
          dsimp only [k]; push_cast
          exact (Nat.lt_floor_add_one _).le
      have h3 : (Nm m : ℝ) = ∑ j : Fin s, (k m j : ℝ) := by dsimp only [Nm]; push_cast; rfl
      linarith
    have hNm_hi : ∀ m : ℕ, (Nm m : ℝ) ≤ (m : ℝ) + (s : ℝ) := fun m => by
      have h1 : (m : ℝ) = ∑ j : Fin s, (m : ℝ) * θ j := by
        rw [← Finset.mul_sum, hθ_sum, mul_one]
      have h2 : ∑ j : Fin s, (k m j : ℝ) ≤ ∑ j : Fin s, ((m : ℝ) * θ j + 1) :=
        Finset.sum_le_sum fun j _ => by
          dsimp only [k]; push_cast
          have := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (hθ_nn j))
          linarith
      have h3 : (Nm m : ℝ) = ∑ j : Fin s, (k m j : ℝ) := by dsimp only [Nm]; push_cast; rfl
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at h2
      linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (((s : ℝ) + 2) / ε + 1)
    refine ⟨max M 1, fun m hm => ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_right M 1) hm
    have hmM : M ≤ m := le_trans (le_max_left M 1) hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hNm_pos : (0 : ℝ) < (Nm m : ℝ) := by exact_mod_cast hNm_ge m
    have hθi_le1 : θ i ≤ 1 := by
      have h1 : θ i ≤ ∑ j : Fin s, θ j :=
        Finset.single_le_sum (fun j _ => hθ_nn j) (Finset.mem_univ i)
      linarith
    have hki_lo : (m : ℝ) * θ i ≤ (k m i : ℝ) := by
      dsimp only [k]; push_cast; exact (Nat.lt_floor_add_one _).le
    have hki_hi : (k m i : ℝ) ≤ (m : ℝ) * θ i + 1 := by
      dsimp only [k]; push_cast
      linarith [Nat.floor_le (mul_nonneg hm_pos.le (hθ_nn i))]
    rw [Real.dist_eq, abs_lt]
    have hdiv_lt : ((s : ℝ) + 2) / (m : ℝ) < ε := by
      rw [div_lt_iff₀ hm_pos]
      have : ((s : ℝ) + 2) / ε < (m : ℝ) :=
        lt_of_lt_of_le (by linarith) (by exact_mod_cast hmM : (M : ℝ) ≤ (m : ℝ))
      have := (div_lt_iff₀ hε).1 this
      linarith
    have hlo : θ i - θm m i ≤ (s : ℝ) / (m : ℝ) := by
      dsimp only [θm]
      have h1 : θ i * (Nm m : ℝ) - (k m i : ℝ) ≤ (s : ℝ) * θ i := by
        have := mul_le_mul_of_nonneg_left (hNm_hi m) (hθ_nn i)
        linarith
      have h2 : θ i - (k m i : ℝ) / (Nm m : ℝ) ≤ (s : ℝ) * θ i / (Nm m : ℝ) := by
        rw [sub_div' hNm_pos.ne', div_le_div_iff_of_pos_right hNm_pos]
        exact h1
      have h3 : (s : ℝ) * θ i / (Nm m : ℝ) ≤ (s : ℝ) / (m : ℝ) := by
        calc (s : ℝ) * θ i / (Nm m : ℝ)
            ≤ (s : ℝ) * 1 / (Nm m : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθi_le1 (Nat.cast_nonneg s)) hNm_pos.le
          _ = (s : ℝ) / (Nm m : ℝ) := by rw [mul_one]
          _ ≤ (s : ℝ) / (m : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg s) hm_pos (hNm_lo m)
      linarith
    have hhi : θm m i - θ i ≤ 1 / (m : ℝ) := by
      dsimp only [θm]
      have h1 : (k m i : ℝ) - θ i * (Nm m : ℝ) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left (hNm_lo m) (hθ_nn i)
        linarith
      have h2 : (k m i : ℝ) / (Nm m : ℝ) - θ i ≤ 1 / (Nm m : ℝ) := by
        rw [div_sub' hNm_pos.ne', div_le_div_iff_of_pos_right hNm_pos]
        linarith
      have h3 : 1 / (Nm m : ℝ) ≤ 1 / (m : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one hm_pos (hNm_lo m)
      linarith
    have hs_div : (s : ℝ) / (m : ℝ) < ((s : ℝ) + 2) / (m : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hm_pos
    have h1_div : (1 : ℝ) / (m : ℝ) < ((s : ℝ) + 2) / (m : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hm_pos
    constructor <;> linarith
  let g : (Fin s → ℝ) → ℝ := fun w =>
    Real.exp (F.d (sepLegY l) (sepLegZ l) * shannonEntropy w) *
      ∏ i : Fin s, (F (B.block i) : ℝ) ^ (w i)
  have hg_cont : Continuous g := by
    have hH_cont : Continuous (fun w : Fin s → ℝ => shannonEntropy w) := by
      unfold shannonEntropy
      refine Continuous.neg (continuous_finsetSum _ fun i _ => ?_)
      exact Real.continuous_mul_log.comp (continuous_apply i)
    refine Continuous.mul
      (Real.continuous_exp.comp (continuous_const.mul hH_cont))
      (continuous_finsetProd _ fun i _ => ?_)
    have hpos : (F (B.block i) : ℝ) ≠ 0 :=
      (lt_of_lt_of_le one_pos (by exact_mod_cast sp_one_le_of_nonzero F (hnz i) : (1 : ℝ) ≤ _)).ne'
    exact Continuous.rpow continuous_const (continuous_apply i) (fun _ => Or.inl hpos)
  have hg_le : ∀ m : ℕ, g (θm m) ≤ (F B.total : ℝ) := fun m =>
    shared_leg_entropy_rat B hnz F (hNm_ge m) (k m) rfl
  exact le_of_tendsto (hg_cont.continuousAt.tendsto.comp hθm_tendsto)
    (Filter.Eventually.of_forall hg_le)

end SharedLegEntropy

end CapsetPaper.PartII.Zhou

end
