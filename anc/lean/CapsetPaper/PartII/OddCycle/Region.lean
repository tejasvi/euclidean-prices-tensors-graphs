module

public import CapsetPaper.PartII.OddCycle.Localize

/-!
# Regions of window certificates (Theorem 8.31)

A *region* of a window is given by sign constraints on `δ_i = r_i − s_i` at the window points
(`+1`: `δ_i ≥ 0`, `−1`: `δ_i ≤ 0`, `0`: free); in the near region every window point has
`σ_i = r_i + s_i ∈ [1, 2]` and `δ_i ∈ [−1, 1]`.  A split tree (`SplitT`) cuts the region box along
coordinate hyperplanes into pieces, each contained in the box of one leaf certificate
(`SplitT.cover`, checked by kernel `decide`).  `region_bound` combines this with the leaf
certificates (`leafOK_sound`) and the localization lemma (`Placement.localization_bound`).
-/

@[expose] public section

namespace CapsetPaper.PartII.OddCycle

open Finset CapsetPaper CapsetPaper.PartII

/-! ## Split trees -/

/-- A split tree over leaf certificates. -/
inductive SplitT where
  | leaf (lf : WinLeaf)
  | node (p : ℕ) (m : ℤ) (l r : SplitT)

/-- The leaves of a split tree. -/
def SplitT.leaves : SplitT → List WinLeaf
  | .leaf lf => [lf]
  | .node _ _ l r => l.leaves ++ r.leaves

theorem SplitT.exists_leaf : ∀ t : SplitT, ∃ lf, lf ∈ t.leaves
  | .leaf lf => ⟨lf, by simp [SplitT.leaves]⟩
  | .node _ _ l _ => by
    obtain ⟨lf, h⟩ := SplitT.exists_leaf l
    exact ⟨lf, by simp only [SplitT.leaves, List.mem_append]; exact Or.inl h⟩

/-- `f` with the value at `p` replaced by `m`. -/
def updZ (f : ℕ → ℤ) (p : ℕ) (m : ℤ) : ℕ → ℤ := fun q => if q = p then m else f q

/-- The box `[lo, hi]` (on the first `k` coordinates) lies in the box of `B`. -/
def boxIn (k : ℕ) (lo hi : ℕ → ℤ) (B : WinBox) : Bool :=
  (List.range k).all fun p =>
    decide (getZ B.lo2 p ≤ lo p) && decide (hi p ≤ getZ B.lo2 p + getZ B.len2 p)

/-- Every piece of the box `[lo, hi]` cut by the tree lies in the box of its leaf. -/
def SplitT.cover (k : ℕ) : SplitT → (ℕ → ℤ) → (ℕ → ℤ) → Bool
  | .leaf lf, lo, hi => boxIn k lo hi lf.box
  | .node p m l r, lo, hi => l.cover k lo (updZ hi p m) && r.cover k (updZ lo p m) hi

theorem SplitT.cover_sound (k : ℕ) (y : ℕ → ℝ) :
    ∀ (t : SplitT) (lo hi : ℕ → ℤ), t.cover k lo hi = true →
      (∀ p < k, (lo p : ℝ) ≤ y p ∧ y p ≤ (hi p : ℝ)) →
      ∃ lf ∈ t.leaves, ∀ p < k, (getZ lf.box.lo2 p : ℝ) ≤ y p ∧
        y p ≤ (getZ lf.box.lo2 p : ℝ) + (getZ lf.box.len2 p : ℝ)
  | .leaf lf, lo, hi, h, hy => by
    refine ⟨lf, by simp [SplitT.leaves], fun p hp => ?_⟩
    unfold SplitT.cover boxIn at h
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h p hp
    have h1' : (getZ lf.box.lo2 p : ℝ) ≤ (lo p : ℝ) := by exact_mod_cast h1
    have h2' : (hi p : ℝ) ≤ ((getZ lf.box.lo2 p + getZ lf.box.len2 p : ℤ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h2'
    exact ⟨le_trans h1' (hy p hp).1, le_trans (hy p hp).2 h2'⟩
  | .node q m l r, lo, hi, h, hy => by
    unfold SplitT.cover at h
    rw [Bool.and_eq_true] at h
    by_cases hq : y q ≤ (m : ℝ)
    · obtain ⟨lf, hlf, hb⟩ := SplitT.cover_sound k y l lo (updZ hi q m) h.1 (fun p hp => by
        refine ⟨(hy p hp).1, ?_⟩
        unfold updZ
        by_cases hpq : p = q
        · subst hpq; rw [ite_eq_left rfl]; exact hq
        · rw [ite_eq_right hpq]; exact (hy p hp).2)
      exact ⟨lf, by simp only [SplitT.leaves, List.mem_append]; exact Or.inl hlf, hb⟩
    · push Not at hq
      obtain ⟨lf, hlf, hb⟩ := SplitT.cover_sound k y r (updZ lo q m) hi h.2 (fun p hp => by
        refine ⟨?_, (hy p hp).2⟩
        unfold updZ
        by_cases hpq : p = q
        · subst hpq; rw [ite_eq_left rfl]; exact le_of_lt hq
        · rw [ite_eq_right hpq]; exact (hy p hp).1)
      exact ⟨lf, by simp only [SplitT.leaves, List.mem_append]; exact Or.inr hlf, hb⟩

/-! ## Region boxes from sign vectors -/

/-- Lower end (`2 ×`) of coordinate `q` of the region box of the sign vector `sv`. -/
def regLo (sv : List ℤ) (q : ℕ) : ℤ :=
  if q % 2 = 0 then 2 else if getZ sv (q / 2) = 1 then 0 else -2

/-- Upper end (`2 ×`) of coordinate `q` of the region box of the sign vector `sv`. -/
def regHi (sv : List ℤ) (q : ℕ) : ℤ :=
  if q % 2 = 0 then 4 else if getZ sv (q / 2) = -1 then 0 else 2

theorem inReg_of_signs (nw : ℕ) (sv : List ℤ) (r s : ℕ → ℝ)
    (hσ : ∀ i < nw, 1 ≤ r i + s i ∧ r i + s i ≤ 2)
    (hδ : ∀ i < nw, -1 ≤ r i - s i ∧ r i - s i ≤ 1)
    (hsg : ∀ i < nw, (getZ sv i = 1 → 0 ≤ r i - s i) ∧ (getZ sv i = -1 → r i - s i ≤ 0)) :
    ∀ p < 2 * nw, ((regLo sv p : ℤ) : ℝ) ≤ 2 * sdCoord r s p ∧
      2 * sdCoord r s p ≤ ((regHi sv p : ℤ) : ℝ) := by
  intro p hp
  have hi : p / 2 < nw := by omega
  unfold regLo regHi sdCoord
  by_cases h2 : p % 2 = 0
  · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left h2]
    obtain ⟨a, b⟩ := hσ _ hi
    push_cast
    constructor <;> linarith
  · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h2]
    obtain ⟨a, b⟩ := hδ _ hi
    obtain ⟨c1, c2⟩ := hsg _ hi
    constructor
    · by_cases h1 : getZ sv (p / 2) = 1
      · rw [ite_eq_left h1]; push_cast; linarith [c1 h1]
      · rw [ite_eq_right h1]; push_cast; linarith
    · by_cases h1 : getZ sv (p / 2) = -1
      · rw [ite_eq_left h1]; push_cast; linarith [c2 h1]
      · rw [ite_eq_right h1]; push_cast; linarith

/-- A region certificate: a split tree whose pieces are covered by leaf boxes, all leaves valid,
and a flag `free` (all leaves certified on the whole interval `[0, 1 / k1Den]`). -/
structure RegionCert (spec : WinSpec) where
  sv : List ℤ
  tree : SplitT
  free : Bool
  wf : spec.wf = true
  cover : tree.cover (2 * spec.nw) (regLo sv) (regHi sv) = true
  ok : ∀ lf ∈ tree.leaves, leafOK spec lf = true
  hfree : free = true → ∀ lf ∈ tree.leaves, lf.fixedOnly = false

theorem RegionCert.sound {spec : WinSpec} (R : RegionCert spec) {r s : ℕ → ℝ} {D : ℕ → ℕ → ℝ}
    (hL : LocalData spec r s D)
    (hσ : ∀ i < spec.nw, 1 ≤ r i + s i ∧ r i + s i ≤ 2)
    (hδ : ∀ i < spec.nw, -1 ≤ r i - s i ∧ r i - s i ≤ 1)
    (hsg : ∀ i < spec.nw, (getZ R.sv i = 1 → 0 ≤ r i - s i) ∧ (getZ R.sv i = -1 → r i - s i ≤ 0))
    {κ : ℝ} (hκ : κ = 1 / (spec.k1Den : ℝ) ∨ (R.free = true ∧ 0 ≤ κ ∧ κ ≤ 1 / (spec.k1Den : ℝ))) :
    ∃ mix : WinMix, mix.valid spec = true ∧ 0 ≤ evalMixF spec mix κ r s D := by
  have hy := inReg_of_signs spec.nw R.sv r s hσ hδ hsg
  obtain ⟨lf, hlf, hb⟩ := SplitT.cover_sound (2 * spec.nw) (fun p => 2 * sdCoord r s p) R.tree
    (regLo R.sv) (regHi R.sv) R.cover hy
  have hok := R.ok lf hlf
  refine ⟨lf.mix, ?_, ?_⟩
  · unfold leafOK at hok
    rw [Bool.and_eq_true] at hok
    exact hok.1
  · refine leafOK_sound hok hL hb ?_
    rcases hκ with h | ⟨hf, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨R.hfree hf lf hlf, h⟩

/-! ## The bound from a placed region -/

variable {V : Type} {G : SimpleGraph V} {spec : WinSpec} {A₀ A₁ : V}

/-- **Region bound.** A window placed in `G` relative to a normalized longest edge `A₀A₁`, in the
near region, satisfying the sign constraints of a certified region, gives `∑_E d ≤ L_N C(d)`. -/
theorem Placement.region_bound [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : Placement G spec A₀ A₁) (R : RegionCert spec)
    {d : V → V → ℝ} (hd : IsPseudometric d) (hadj : G.Adj A₀ A₁) (h1 : d A₀ A₁ = 1)
    (hmax : ∀ u v, G.Adj u v → d u v ≤ 1) (hP : FramePtolemy d A₀ A₁)
    (hnear : ∀ x, d x A₀ + d x A₁ ≤ 2)
    (hsg : ∀ i < spec.nw, (getZ R.sv i = 1 → 0 ≤ d (P.wN i) A₀ - d (P.wN i) A₁) ∧
      (getZ R.sv i = -1 → d (P.wN i) A₀ - d (P.wN i) A₁ ≤ 0))
    (hN : spec.k1Den + 2 = G.edgeFinset.card ∨
      (R.free = true ∧ spec.k1Den + 2 ≤ G.edgeFinset.card)) :
    edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  have hL := P.localData R.wf hd h1 hmax hP
  have hσ : ∀ i < spec.nw, 1 ≤ P.r d i + P.s d i ∧ P.r d i + P.s d i ≤ 2 := by
    intro i _
    simp only [Placement.r, Placement.s]
    refine ⟨?_, hnear _⟩
    have := hd.triangle A₀ (P.wN i) A₁
    rw [hd.symm A₀ (P.wN i), h1] at this
    linarith
  have hδ : ∀ i < spec.nw, -1 ≤ P.r d i - P.s d i ∧ P.r d i - P.s d i ≤ 1 := by
    intro i _
    simp only [Placement.r, Placement.s]
    have t1 := hd.triangle (P.wN i) A₀ A₁
    have t2 := hd.triangle (P.wN i) A₁ A₀
    rw [h1] at t1
    rw [hd.symm A₁ A₀, h1] at t2
    constructor <;> linarith
  have hk : spec.k1Den + 2 ≤ G.edgeFinset.card := by
    rcases hN with h | ⟨_, h⟩ <;> omega
  have hκ : 1 / ((G.edgeFinset.card : ℝ) - 2) = 1 / (spec.k1Den : ℝ) ∨
      (R.free = true ∧ 0 ≤ 1 / ((G.edgeFinset.card : ℝ) - 2) ∧
        1 / ((G.edgeFinset.card : ℝ) - 2) ≤ 1 / (spec.k1Den : ℝ)) := by
    have hK : 0 < spec.k1Den := by
      obtain ⟨lf, hlf⟩ := SplitT.exists_leaf R.tree
      have hok := R.ok lf hlf
      have hv : lf.mix.valid spec = true := by
        unfold leafOK at hok; rw [Bool.and_eq_true] at hok; exact hok.1
      unfold WinMix.valid at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.1.1.1
    have hKr : (0 : ℝ) < spec.k1Den := by exact_mod_cast hK
    rcases hN with h | ⟨hf, h⟩
    · left
      have : (G.edgeFinset.card : ℝ) = (spec.k1Den : ℝ) + 2 := by
        rw [← h]; push_cast; ring
      rw [this]; ring_nf
    · right
      have : (spec.k1Den : ℝ) + 2 ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast h
      refine ⟨hf, ?_, ?_⟩
      · apply div_nonneg zero_le_one; linarith
      · apply one_div_le_one_div_of_le hKr; linarith
  obtain ⟨mix, hmix, hF⟩ := R.sound hL hσ hδ (fun i hi => by
    simp only [Placement.r, Placement.s]; exact hsg i hi) hκ
  exact P.localization_bound R.wf hd hadj h1 hmax hmix hk hF

end CapsetPaper.PartII.OddCycle
