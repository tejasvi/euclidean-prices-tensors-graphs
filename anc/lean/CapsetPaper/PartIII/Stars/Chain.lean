module

public import CapsetPaper.PartIII.Stars.ChainDefs

/-!
# Lemma 9.15: proof

(a) The images `expPt j false x = (x_{-j}, t, 2t)` and `expPt j true x = (x_{-j}, t + 2, 2t - 1)`
are injective in `x` and never meet (the last coordinate has different parities). Points that
differ by one in coordinate `j` have images that differ by one in a new coordinate (`expVal_adj`),
and points on the boundary in coordinate `j` have images on the boundary of a new coordinate
(`expVal_bdry`). (b) `v ↦ v - 2` for `v > 2a - 2` keeps differences of one and moves `{1, 2a}` to
`{1, 2a - 2}` (`redVal_adj`, `redVal_bdry`), so `D_j` is injective on a skeleton.
-/

@[expose] public section

namespace CapsetPaper.Shannon

open Finset

theorem int_abs_eq_one {z : ℤ} : |z| = 1 ↔ z = 1 ∨ z = -1 := abs_eq (by norm_num)

/-! ## The new coordinates -/

theorem expVal_adj {u v : ℤ} (h : |u - v| = 1) (b c : Bool) :
    ∃ s : Fin 2, |expVal b s u - expVal c s v| = 1 := by
  rcases int_abs_eq_one.mp h with h1 | h1 <;> cases b <;> cases c
  all_goals first
    | exact ⟨0, int_abs_eq_one.mpr (by simp only [expVal]; omega)⟩
    | exact ⟨1, int_abs_eq_one.mpr (by simp only [expVal]; omega)⟩

theorem expVal_one_adj (t : ℤ) {b c : Bool} (h : b ≠ c) : |expVal b 1 t - expVal c 1 t| = 1 := by
  cases b <;> cases c
  · exact absurd rfl h
  · exact int_abs_eq_one.mpr (by simp only [expVal]; omega)
  · exact int_abs_eq_one.mpr (by simp only [expVal]; omega)
  · exact absurd rfl h

theorem expVal_inj {b : Bool} {u v : ℤ} (h : expVal b 0 u = expVal b 0 v) : u = v := by
  cases b <;> simp only [expVal] at h <;> omega

theorem expVal_one_ne (u v : ℤ) : expVal false 1 u ≠ expVal true 1 v := by
  simp only [expVal]
  omega

theorem expVal_mem {a : ℕ} {t : ℤ} (h1 : 1 ≤ t) (h2 : t ≤ 2 * (a : ℤ)) (b : Bool) :
    (1 ≤ expVal b 0 t ∧ expVal b 0 t ≤ 2 * ((a + 1 : ℕ) : ℤ)) ∧
      (1 ≤ expVal b 1 t ∧ expVal b 1 t ≤ 2 * ((2 * a : ℕ) : ℤ)) := by
  cases b <;> simp only [expVal] <;> push_cast <;> omega

theorem expVal_bdry {a : ℕ} {t : ℤ} (h : t = 1 ∨ t = 2 * (a : ℤ)) (b : Bool) :
    (expVal b 0 t = 1 ∨ expVal b 0 t = 2 * ((a + 1 : ℕ) : ℤ)) ∨
      (expVal b 1 t = 1 ∨ expVal b 1 t = 2 * ((2 * a : ℕ) : ℤ)) := by
  cases b <;> simp only [expVal] <;> push_cast <;> omega

section Exp

variable {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
@[simp] theorem expPt_inl (j : ι) (b : Bool) (x : ι → ℤ) (i : {i : ι // i ≠ j}) :
    expPt j b x (Sum.inl i) = x i := rfl

omit [DecidableEq ι] in
@[simp] theorem expPt_inr (j : ι) (b : Bool) (x : ι → ℤ) (s : Fin 2) :
    expPt j b x (Sum.inr s) = expVal b s (x j) := rfl

omit [DecidableEq ι] in
@[simp] theorem expSides_inl (ns : ι → ℕ) (j : ι) (i : {i : ι // i ≠ j}) :
    expSides ns j (Sum.inl i) = ns i := rfl

omit [DecidableEq ι] in
theorem expSides_inr0 (ns : ι → ℕ) (j : ι) : expSides ns j (Sum.inr 0) = ns j + 1 := rfl

omit [DecidableEq ι] in
theorem expSides_inr1 (ns : ι → ℕ) (j : ι) : expSides ns j (Sum.inr 1) = 2 * ns j := rfl

theorem expPt_injective (j : ι) (b : Bool) : Function.Injective (expPt j b) := by
  intro x y h
  funext i
  by_cases hij : i = j
  · subst hij
    exact expVal_inj (congrFun h (Sum.inr 0))
  · exact congrFun h (Sum.inl ⟨i, hij⟩)

theorem expPt_ne_of_ne {j : ι} {x y : ι → ℤ} (hxy : x ≠ y) (b c : Bool) :
    expPt j b x ≠ expPt j c y := by
  intro h
  by_cases hbc : b = c
  · subst hbc
    exact hxy (expPt_injective j _ h)
  · have h1 := congrFun h (Sum.inr 1)
    simp only [expPt_inr] at h1
    cases b <;> cases c
    · exact hbc rfl
    · exact expVal_one_ne _ _ h1
    · exact expVal_one_ne _ _ h1.symm
    · exact hbc rfl

omit [DecidableEq ι] in
theorem expPt_ne_of_bne {j : ι} (x y : ι → ℤ) {b c : Bool} (hbc : b ≠ c) :
    expPt j b x ≠ expPt j c y := by
  intro h
  have h1 := congrFun h (Sum.inr 1)
  simp only [expPt_inr] at h1
  cases b <;> cases c
  · exact hbc rfl
  · exact expVal_one_ne _ _ h1
  · exact expVal_one_ne _ _ h1.symm
  · exact hbc rfl

/-- Points that differ by one in some coordinate have images that differ by one in some
coordinate. -/
theorem expPt_adj {j : ι} {x y : ι → ℤ} {i : ι} (h : |x i - y i| = 1) (b c : Bool) :
    ∃ i', |expPt j b x i' - expPt j c y i'| = 1 := by
  by_cases hij : i = j
  · subst hij
    obtain ⟨s, hs⟩ := expVal_adj h b c
    exact ⟨Sum.inr s, hs⟩
  · exact ⟨Sum.inl ⟨i, hij⟩, h⟩

theorem inl_mem_expStars {j : ι} {J : Finset ι} {i : {i : ι // i ≠ j}} :
    (Sum.inl i : ExpCoord j) ∈ expStars j J ↔ i.1 ∈ J := by
  unfold expStars
  split_ifs <;> simp [Finset.mem_subtype]

theorem inr_mem_expStars {j : ι} {J : Finset ι} {s : Fin 2} :
    (Sum.inr s : ExpCoord j) ∈ expStars j J ↔ j ∈ J := by
  unfold expStars
  split_ifs with h
  · simp only [h, iff_true, Finset.mem_union, Finset.mem_map, Finset.mem_insert,
      Finset.mem_singleton]
    right
    fin_cases s <;> simp
  · simp [h]

theorem card_expStars_of_notMem {j : ι} {J : Finset ι} (h : j ∉ J) :
    (expStars j J).card = J.card := by
  unfold expStars
  rw [ite_eq_right h, Finset.union_empty, Finset.card_map, Finset.card_subtype]
  congr 1
  apply Finset.filter_true_of_mem
  intro x hx hxj
  exact h (hxj ▸ hx)

theorem card_expStars_of_mem {j : ι} {J : Finset ι} (h : j ∈ J) :
    (expStars j J).card = J.card + 1 := by
  unfold expStars
  rw [ite_eq_left h, Finset.card_union_of_disjoint]
  · rw [Finset.card_map, Finset.card_subtype]
    have h1 : (J.filter (· ≠ j)).card = J.card - 1 := by
      rw [Finset.filter_ne' J j, Finset.card_erase_of_mem h]
    have h2 : ({Sum.inr 0, Sum.inr 1} : Finset (ExpCoord j)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    have h3 : 0 < J.card := Finset.card_pos.mpr ⟨j, h⟩
    rw [h1, h2]
    omega
  · rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
    simp at hz'

variable [Fintype ι]

theorem card_expCoord (j : ι) : Fintype.card (ExpCoord j) = Fintype.card ι + 1 := by
  have h := Fintype.sum_eq_add_sum_subtype_ne (fun _ : ι => (1 : ℕ)) j
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  simp only [ExpCoord, Fintype.card_sum, Fintype.card_fin]
  omega

theorem mem_expSet {j : ι} {S : Finset (ι → ℤ)} {z : ExpCoord j → ℤ} :
    z ∈ expSet j S ↔ ∃ x ∈ S, ∃ b, expPt j b x = z := by
  unfold expSet
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, hx, false, rfl⟩
    · exact ⟨x, hx, true, rfl⟩
  · rintro ⟨x, hx, b, rfl⟩
    cases b
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩

theorem expPt_mem_expSet {j : ι} {S : Finset (ι → ℤ)} {x : ι → ℤ} (hx : x ∈ S) (b : Bool) :
    expPt j b x ∈ expSet j S := mem_expSet.mpr ⟨x, hx, b, rfl⟩

theorem card_expSet (j : ι) (S : Finset (ι → ℤ)) : (expSet j S).card = 2 * S.card := by
  unfold expSet
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (expPt_injective j false),
    Finset.card_image_of_injective _ (expPt_injective j true)]
  · ring
  · rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hz'
    exact expPt_ne_of_bne y x (by decide) hy

theorem expSet_mono {j : ι} {A B : Finset (ι → ℤ)} (h : A ⊆ B) : expSet j A ⊆ expSet j B := by
  intro z hz
  obtain ⟨x, hx, b, rfl⟩ := mem_expSet.mp hz
  exact expPt_mem_expSet (h hx) b

omit [DecidableEq ι] [Fintype ι] in
theorem expPt_inBox {ns : ι → ℕ} {j : ι} {x : ι → ℤ} (hx : InBoxOn ns x) (b : Bool) :
    InBoxOn (expSides ns j) (expPt j b x) := by
  intro i'
  rcases i' with i | s
  · exact hx i
  · have h := expVal_mem (hx j).1 (hx j).2 b
    fin_cases s
    · exact h.1
    · exact h.2

omit [DecidableEq ι] [Fintype ι] in
/-- A point on the boundary in coordinate `j` has images on the boundary of a new coordinate. -/
theorem expPt_bdry_new {ns : ι → ℕ} {j : ι} {x : ι → ℤ} (hx : OnBdryAt ns x j) (b : Bool) :
    ∃ s : Fin 2, OnBdryAt (expSides ns j) (expPt j b x) (Sum.inr s) := by
  rcases expVal_bdry hx b with h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩

theorem expSet_isSkel {ns : ι → ℕ} {S : Finset (ι → ℤ)} (j : ι) (hS : IsSkelOn ns S) :
    IsSkelOn (expSides ns j) (expSet j S) := by
  obtain ⟨hcard, hbox, hadj⟩ := hS
  refine ⟨?_, ?_, ?_⟩
  · rw [card_expSet, hcard, card_expCoord, pow_succ]
    ring
  · intro z hz
    obtain ⟨x, hx, b, rfl⟩ := mem_expSet.mp hz
    obtain ⟨hxb, i, hi⟩ := hbox x hx
    refine ⟨expPt_inBox hxb b, ?_⟩
    by_cases hij : i = j
    · subst hij
      obtain ⟨s, hs⟩ := expPt_bdry_new hi b
      exact ⟨Sum.inr s, hs⟩
    · exact ⟨Sum.inl ⟨i, hij⟩, hi⟩
  · intro z hz z' hz' hzz'
    obtain ⟨x, hx, b, rfl⟩ := mem_expSet.mp hz
    obtain ⟨y, hy, c, rfl⟩ := mem_expSet.mp hz'
    by_cases hxy : x = y
    · subst hxy
      have hbc : b ≠ c := fun e => hzz' (by rw [e])
      exact ⟨Sum.inr 1, expVal_one_adj _ hbc⟩
    · obtain ⟨i, hi⟩ := hadj x hx y hy hxy
      exact expPt_adj hi b c

/-! ## Images of mergeable patterns under `E_j` -/

/-- The image of a mergeable pattern whose star set avoids `j`, under one of the two maps. -/
theorem expImage_mergeable {ns : ι → ℕ} {S P : Finset (ι → ℤ)} {J : Finset ι} {j : ι}
    (hP : IsMergeable ns S P J) (hj : j ∉ J) (b : Bool) :
    IsMergeable (expSides ns j) (expSet j S) (P.image (expPt j b)) (expStars j J) := by
  obtain ⟨hsub, hcard, hagree, ⟨x₀, hx₀, i₀, hi₀, hbd⟩, hsep⟩ := hP
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact expPt_mem_expSet (hsub hx) b
  · rw [Finset.card_image_of_injective _ (expPt_injective j b), hcard,
      card_expStars_of_notMem hj]
  · intro z hz z' hz' i' hi'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz'
    rcases i' with i | s
    · exact hagree x hx y hy i.1 (fun h => hi' (inl_mem_expStars.mpr h))
    · simp only [expPt_inr]
      rw [hagree x hx y hy j hj]
  · refine ⟨expPt j b x₀, Finset.mem_image_of_mem _ hx₀, ?_⟩
    by_cases hij : i₀ = j
    · subst hij
      obtain ⟨s, hs⟩ := expPt_bdry_new hbd b
      exact ⟨Sum.inr s, fun h => hj (inr_mem_expStars.mp h), hs⟩
    · exact ⟨Sum.inl ⟨i₀, hij⟩, fun h => hi₀ (inl_mem_expStars.mp h), hbd⟩
  · intro w hw hwP z hz
    obtain ⟨y, hy, c, rfl⟩ := mem_expSet.mp hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    by_cases hyP : y ∈ P
    · have hbc : c ≠ b := by
        rintro rfl
        exact hwP (Finset.mem_image_of_mem _ hyP)
      refine ⟨Sum.inr 1, fun h => hj (inr_mem_expStars.mp h), ?_⟩
      simp only [expPt_inr]
      rw [hagree y hyP x hx j hj]
      exact expVal_one_adj (x j) hbc
    · obtain ⟨i, hiJ, hi⟩ := hsep y hy hyP x hx
      by_cases hij : i = j
      · subst hij
        obtain ⟨s, hs⟩ := expVal_adj hi c b
        exact ⟨Sum.inr s, fun h => hj (inr_mem_expStars.mp h), hs⟩
      · exact ⟨Sum.inl ⟨i, hij⟩, fun h => hiJ (inl_mem_expStars.mp h), hi⟩

/-- The image of a mergeable pattern whose star set contains `j`. -/
theorem expSet_mergeable {ns : ι → ℕ} {S P : Finset (ι → ℤ)} {J : Finset ι} {j : ι}
    (hP : IsMergeable ns S P J) (hj : j ∈ J) :
    IsMergeable (expSides ns j) (expSet j S) (expSet j P) (expStars j J) := by
  obtain ⟨hsub, hcard, hagree, ⟨x₀, hx₀, i₀, hi₀, hbd⟩, hsep⟩ := hP
  refine ⟨expSet_mono hsub, ?_, ?_, ?_, ?_⟩
  · rw [card_expSet, hcard, card_expStars_of_mem hj, pow_succ]
    ring
  · intro z hz z' hz' i' hi'
    obtain ⟨x, hx, b, rfl⟩ := mem_expSet.mp hz
    obtain ⟨y, hy, c, rfl⟩ := mem_expSet.mp hz'
    rcases i' with i | s
    · exact hagree x hx y hy i.1 (fun h => hi' (inl_mem_expStars.mpr h))
    · exact absurd (inr_mem_expStars.mpr hj) hi'
  · have hij : i₀ ≠ j := fun e => hi₀ (e ▸ hj)
    exact ⟨expPt j false x₀, expPt_mem_expSet hx₀ false, Sum.inl ⟨i₀, hij⟩,
      fun h => hi₀ (inl_mem_expStars.mp h), hbd⟩
  · intro w hw hwP z hz
    obtain ⟨y, hy, c, rfl⟩ := mem_expSet.mp hw
    obtain ⟨x, hx, b, rfl⟩ := mem_expSet.mp hz
    have hyP : y ∉ P := fun h => hwP (expPt_mem_expSet h c)
    obtain ⟨i, hiJ, hi⟩ := hsep y hy hyP x hx
    have hij : i ≠ j := fun e => hiJ (e ▸ hj)
    exact ⟨Sum.inl ⟨i, hij⟩, fun h => hiJ (inl_mem_expStars.mp h), hi⟩

/-- The underlying pattern of an index of the image family. -/
def ExpIdx.base {κ : Type} {J : κ → Finset ι} {j : ι} : ExpIdx J j → κ
  | Sum.inl (k, _) => k.1
  | Sum.inr k => k.1

theorem mem_expFamP {κ : Type} {P : κ → Finset (ι → ℤ)} {J : κ → Finset ι} {j : ι}
    {e : ExpIdx J j} {z : ExpCoord j → ℤ} (hz : z ∈ expFamP P J j e) :
    ∃ x ∈ P (ExpIdx.base e), ∃ b, expPt j b x = z := by
  rcases e with ⟨k, b⟩ | k
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨x, hx, b, rfl⟩
  · exact mem_expSet.mp hz

omit [Fintype ι] in
theorem expFamJ_eq {κ : Type} {J : κ → Finset ι} {j : ι} (e : ExpIdx J j) :
    expFamJ J j e = expStars j (J (ExpIdx.base e)) := by
  rcases e with ⟨k, b⟩ | k <;> rfl

theorem expFam_compat {κ : Type} {ns : ι → ℕ} {S : Finset (ι → ℤ)} {P : κ → Finset (ι → ℤ)}
    {J : κ → Finset ι} (j : ι) (hF : IsCompatFamily ns S P J) :
    IsCompatFamily (expSides ns j) (expSet j S) (expFamP P J j) (expFamJ J j) := by
  obtain ⟨hmerge, hdisj, hcomp⟩ := hF
  refine ⟨?_, ?_, ?_⟩
  · intro e
    rcases e with ⟨⟨k, hk⟩, b⟩ | ⟨k, hk⟩
    · exact expImage_mergeable (hmerge k) hk b
    · exact expSet_mergeable (hmerge k) hk
  · intro e e' hee'
    rw [Finset.disjoint_left]
    intro z hz hz'
    by_cases hbase : ExpIdx.base e = ExpIdx.base e'
    · rcases e with ⟨⟨k, hk⟩, b₁⟩ | ⟨k, hk⟩ <;> rcases e' with ⟨⟨k', hk'⟩, b₂⟩ | ⟨k', hk'⟩
      · simp only [ExpIdx.base] at hbase
        cases hbase
        have hb : b₁ ≠ b₂ := fun hb12 => hee' (by rw [hb12])
        have hz1 : z ∈ (P k).image (expPt j b₁) := hz
        have hz2 : z ∈ (P k).image (expPt j b₂) := hz'
        obtain ⟨u, -, hu⟩ := Finset.mem_image.mp hz1
        obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hz2
        exact expPt_ne_of_bne u v hb (hu.trans hv.symm)
      · simp only [ExpIdx.base] at hbase
        cases hbase
        exact absurd hk' hk
      · simp only [ExpIdx.base] at hbase
        cases hbase
        exact absurd hk hk'
      · simp only [ExpIdx.base] at hbase
        cases hbase
        exact hee' rfl
    · obtain ⟨x, hx, b, rfl⟩ := mem_expFamP hz
      obtain ⟨y, hy, c, hyz⟩ := mem_expFamP hz'
      have hxy : x ≠ y := by
        rintro rfl
        exact Finset.disjoint_left.mp (hdisj _ _ hbase) hx hy
      exact expPt_ne_of_ne hxy b c hyz.symm
  · intro e e' hee'
    by_cases hbase : ExpIdx.base e = ExpIdx.base e'
    · -- two images of the same pattern, whose star set avoids `j`
      rcases e with ⟨⟨k, hk⟩, b⟩ | ⟨k, hk⟩ <;> rcases e' with ⟨⟨k', hk'⟩, b'⟩ | ⟨k', hk'⟩
      · simp only [ExpIdx.base] at hbase
        cases hbase
        have hbb : b ≠ b' := fun hb12 => hee' (by rw [hb12])
        refine ⟨Sum.inr 1, fun h => hk (inr_mem_expStars.mp h),
          fun h => hk (inr_mem_expStars.mp h), ?_⟩
        intro z hz z' hz'
        have hz1 : z ∈ (P k).image (expPt j b) := hz
        have hz2 : z' ∈ (P k).image (expPt j b') := hz'
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz2
        simp only [expPt_inr]
        rw [(hmerge _).2.2.1 x hx y hy j hk]
        exact expVal_one_adj (y j) hbb
      · simp only [ExpIdx.base] at hbase
        cases hbase
        exact absurd hk' hk
      · simp only [ExpIdx.base] at hbase
        cases hbase
        exact absurd hk hk'
      · simp only [ExpIdx.base] at hbase
        cases hbase
        exact absurd rfl hee'
    · obtain ⟨i, hik, hil, hi⟩ := hcomp _ _ hbase
      by_cases hij : i = j
      · -- `j` lies outside both star sets: both indices are images of the first kind
        rw [hij] at hik hil hi
        obtain ⟨x₀, hx₀⟩ : (P (ExpIdx.base e)).Nonempty := by
          rw [← Finset.card_pos, (hmerge _).2.1]
          positivity
        obtain ⟨y₀, hy₀⟩ : (P (ExpIdx.base e')).Nonempty := by
          rw [← Finset.card_pos, (hmerge _).2.1]
          positivity
        rcases e with ⟨⟨k, hk⟩, b⟩ | ⟨k, hk⟩
        · rcases e' with ⟨⟨k', hk'⟩, b'⟩ | ⟨k', hk'⟩
          · obtain ⟨s, hs⟩ := expVal_adj (hi x₀ hx₀ y₀ hy₀) b b'
            refine ⟨Sum.inr s, fun h => hk (inr_mem_expStars.mp h),
              fun h => hk' (inr_mem_expStars.mp h), ?_⟩
            intro z hz z' hz'
            have hz1 : z ∈ (P k).image (expPt j b) := hz
            have hz2 : z' ∈ (P k').image (expPt j b') := hz'
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz1
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz2
            simp only [expPt_inr]
            have h1 : x j = x₀ j := (hmerge k).2.2.1 x hx x₀ hx₀ j hk
            have h2 : y j = y₀ j := (hmerge k').2.2.1 y hy y₀ hy₀ j hk'
            rw [h1, h2]
            exact hs
          · exact absurd hk' hil
        · exact absurd hk hik
      · refine ⟨Sum.inl ⟨i, hij⟩, ?_, ?_, ?_⟩
        · rw [expFamJ_eq]
          exact fun h => hik (inl_mem_expStars.mp h)
        · rw [expFamJ_eq]
          exact fun h => hil (inl_mem_expStars.mp h)
        · intro z hz z' hz'
          obtain ⟨x, hx, b, rfl⟩ := mem_expFamP hz
          obtain ⟨y, hy, c, rfl⟩ := mem_expFamP hz'
          exact hi x hx y hy

end Exp

/-! ## The reduction `D_j` -/

theorem redVal_adj (a : ℕ) {u v : ℤ} (h : |u - v| = 1) : |redVal a u - redVal a v| = 1 := by
  rw [int_abs_eq_one] at h ⊢
  unfold redVal
  split_ifs <;> omega

theorem redVal_mem {a : ℕ} (ha : 2 ≤ a) {u : ℤ} (h1 : 1 ≤ u) (h2 : u ≤ 2 * (a : ℤ)) :
    1 ≤ redVal a u ∧ redVal a u ≤ 2 * ((a - 1 : ℕ) : ℤ) := by
  unfold redVal
  have : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
  rw [this]
  split_ifs <;> omega

theorem redVal_bdry {a : ℕ} (ha : 2 ≤ a) {u : ℤ} (h : u = 1 ∨ u = 2 * (a : ℤ)) :
    redVal a u = 1 ∨ redVal a u = 2 * ((a - 1 : ℕ) : ℤ) := by
  unfold redVal
  have : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
  rw [this]
  split_ifs <;> omega

section Red

variable {ι : Type} [DecidableEq ι]

theorem redPt_self (ns : ι → ℕ) (j : ι) (x : ι → ℤ) : redPt ns j x j = redVal (ns j) (x j) := by
  simp [redPt]

theorem redPt_ne (ns : ι → ℕ) {j i : ι} (h : i ≠ j) (x : ι → ℤ) : redPt ns j x i = x i := by
  simp [redPt, Function.update_of_ne h]

theorem redSides_self (ns : ι → ℕ) (j : ι) : redSides ns j j = ns j - 1 := by
  simp [redSides]

theorem redSides_ne (ns : ι → ℕ) {j i : ι} (h : i ≠ j) : redSides ns j i = ns i := by
  simp [redSides, Function.update_of_ne h]

theorem redPt_adj (ns : ι → ℕ) (j : ι) {x y : ι → ℤ} {i : ι} (h : |x i - y i| = 1) :
    |redPt ns j x i - redPt ns j y i| = 1 := by
  by_cases hij : i = j
  · subst hij
    rw [redPt_self, redPt_self]
    exact redVal_adj _ h
  · rw [redPt_ne ns hij, redPt_ne ns hij]
    exact h

theorem redPt_eq_of_eq (ns : ι → ℕ) (j : ι) {x y : ι → ℤ} {i : ι} (h : x i = y i) :
    redPt ns j x i = redPt ns j y i := by
  by_cases hij : i = j
  · subst hij
    rw [redPt_self, redPt_self, h]
  · rw [redPt_ne ns hij, redPt_ne ns hij, h]

theorem redPt_bdry {ns : ι → ℕ} {j : ι} (hj : 2 ≤ ns j) {x : ι → ℤ} {i : ι}
    (h : OnBdryAt ns x i) : OnBdryAt (redSides ns j) (redPt ns j x) i := by
  by_cases hij : i = j
  · subst hij
    unfold OnBdryAt
    rw [redPt_self, redSides_self]
    exact redVal_bdry hj h
  · unfold OnBdryAt
    rw [redPt_ne ns hij, redSides_ne ns hij]
    exact h

theorem redPt_inBox {ns : ι → ℕ} {j : ι} (hj : 2 ≤ ns j) {x : ι → ℤ} (h : InBoxOn ns x) :
    InBoxOn (redSides ns j) (redPt ns j x) := by
  intro i
  by_cases hij : i = j
  · subst hij
    rw [redPt_self, redSides_self]
    exact redVal_mem hj (h _).1 (h _).2
  · rw [redPt_ne ns hij, redSides_ne ns hij]
    exact h i

variable [Fintype ι]

theorem redPt_injOn {ns : ι → ℕ} {S : Finset (ι → ℤ)} (j : ι)
    (hadj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i, |x i - y i| = 1) :
    Set.InjOn (redPt ns j) (S : Set (ι → ℤ)) := by
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨i, hi⟩ := hadj x hx y hy hne
  have h := redPt_adj ns j hi
  rw [hxy, sub_self, abs_zero] at h
  exact absurd h (by norm_num)

theorem redSet_isSkel {ns : ι → ℕ} {S : Finset (ι → ℤ)} {j : ι} (hj : 2 ≤ ns j)
    (hS : IsSkelOn ns S) : IsSkelOn (redSides ns j) (S.image (redPt ns j)) := by
  obtain ⟨hcard, hbox, hadj⟩ := hS
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn (redPt_injOn j hadj), hcard]
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hxb, i, hi⟩ := hbox x hx
    exact ⟨redPt_inBox hj hxb, i, redPt_bdry hj hi⟩
  · intro z hz z' hz' hzz'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz'
    have hxy : x ≠ y := fun e => hzz' (e ▸ rfl)
    obtain ⟨i, hi⟩ := hadj x hx y hy hxy
    exact ⟨i, redPt_adj ns j hi⟩

theorem redFam_compat {κ : Type} {ns : ι → ℕ} {S : Finset (ι → ℤ)} {P : κ → Finset (ι → ℤ)}
    {J : κ → Finset ι} {j : ι} (hj : 2 ≤ ns j) (hS : IsSkelOn ns S)
    (hF : IsCompatFamily ns S P J) :
    IsCompatFamily (redSides ns j) (S.image (redPt ns j)) (fun k => (P k).image (redPt ns j)) J := by
  obtain ⟨-, -, hadj⟩ := hS
  have hinj := redPt_injOn (ns := ns) j hadj
  obtain ⟨hmerge, hdisj, hcomp⟩ := hF
  refine ⟨?_, ?_, ?_⟩
  · intro k
    obtain ⟨hsub, hcard, hagree, ⟨x₀, hx₀, i₀, hi₀, hbd⟩, hsep⟩ := hmerge k
    refine ⟨Finset.image_subset_image hsub, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast hsub)), hcard]
    · intro z hz z' hz' i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz'
      exact redPt_eq_of_eq ns j (hagree x hx y hy i hi)
    · exact ⟨redPt ns j x₀, Finset.mem_image_of_mem _ hx₀, i₀, hi₀, redPt_bdry hj hbd⟩
    · intro w hw hwP z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      have hyP : y ∉ P k := fun h => hwP (Finset.mem_image_of_mem _ h)
      obtain ⟨i, hiJ, hi⟩ := hsep y hy hyP x hx
      exact ⟨i, hiJ, redPt_adj ns j hi⟩
  · intro k l hkl
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hz'
    have hxy : y = x := hinj (by exact_mod_cast (hmerge l).1 hy) (by exact_mod_cast (hmerge k).1 hx) hyx
    subst hxy
    exact Finset.disjoint_left.mp (hdisj k l hkl) hx hy
  · intro k l hkl
    obtain ⟨i, hik, hil, hi⟩ := hcomp k l hkl
    refine ⟨i, hik, hil, ?_⟩
    intro z hz z' hz'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz'
    exact redPt_adj ns j (hi x hx y hy)

end Red

/-- **Lemma 9.15**. -/
theorem lemma_9_15 : Lemma_9_15 := by
  refine ⟨fun ns S P J j hS hF => ⟨expSet_isSkel j hS, expFam_compat j hF⟩,
    fun ns S P J j hj hS hF => ⟨redSet_isSkel hj hS, redFam_compat hj hS hF⟩⟩

/-- For `ι = Fin k`, `IsSkelOn` is the package's `IsSkeleton`. -/
theorem isSkelOn_fin_iff {k : ℕ} (ns : Fin k → ℕ) (S : Finset (Fin k → ℤ)) :
    IsSkelOn ns S ↔ IsSkeleton ns S := by
  simp only [IsSkelOn, IsSkeleton, zhuBoundary, zhuBox, InBoxOn, OnBdryAt, Fintype.card_fin,
    Set.mem_ofPred_eq]

end CapsetPaper.Shannon
