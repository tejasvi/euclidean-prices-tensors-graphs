module

public import CapsetPaper.PartIII.Proofs.Counting

/-!
# Part III proofs: coordinate transformations, count matrices, near pairs (Section 9.4)

* Dihedral maps of `Z_q` preserve separation; coordinatewise maps and coordinate permutations
  preserve independence and transform profiles and count matrices.
* `OP01 P`: ordered pairs of distinct points near in coordinates 1 and 2 (Lean `0, 1`);
  `2 E(M) = OP01 P` for the count matrix `M` of `P` (so `E(M)` is the paper's `E_{12}`), and
  `OP01 + OP23 ≤ N(N-1)` for independent `P` (Step 2).
* The cyclic `n × n` window sums of the count matrix are at most `α_2` (Step 3).
-/

@[expose] public section

namespace CapsetPaper.Shannon

open SimpleGraph Finset

/-! ## Dihedral maps preserve separation -/

lemma sepR_dihedral {q : ℕ} (f : Bool) (r a b : ZMod q) :
    SepR (dihedral f r a) (dihedral f r b) ↔ SepR a b := by
  cases f
  · simp only [dihedral, Bool.false_eq_true, ↓reduceIte, Equiv.coe_addRight]
    unfold SepR; rw [add_sub_add_right_eq_sub]
  · simp only [dihedral, ↓reduceIte, Equiv.subLeft_apply]
    rw [sepR_comm]
    unfold SepR
    rw [show r - b - (r - a) = a - b by ring]

lemma nearR_dihedral {q : ℕ} (f : Bool) (r a b : ZMod q) :
    NearR (dihedral f r a) (dihedral f r b) ↔ NearR a b := by
  unfold NearR; rw [sepR_dihedral]

/-! ## Coordinatewise maps and coordinate permutations -/

/-- Apply a permutation of `Z_q` in each coordinate. -/
def mapPt {q d : ℕ} (φ : Fin d → Equiv.Perm (ZMod q)) (x : Fin d → ZMod q) : Fin d → ZMod q :=
  fun i => φ i (x i)

/-- Permute the coordinates: `(permPt π x) i = x (π i)`. -/
def permPt {q d : ℕ} (π : Equiv.Perm (Fin d)) (x : Fin d → ZMod q) : Fin d → ZMod q :=
  fun i => x (π i)

lemma mapPt_injective {q d : ℕ} (φ : Fin d → Equiv.Perm (ZMod q)) : Function.Injective (mapPt φ) :=
  fun x y h => funext fun i => (φ i).injective (congrFun h i)

lemma permPt_injective {q d : ℕ} (π : Equiv.Perm (Fin d)) :
    Function.Injective (permPt (q := q) π) := by
  intro x y h
  funext i
  have := congrFun h (π.symm i)
  simpa [permPt] using this

/-- Images under injective maps that preserve separation in the sense below are independent. -/
lemma indep_image {q d : ℕ} (hq : ((half q : ℕ) : ZMod q) ≠ 0) (g : (Fin d → ZMod q) → (Fin d → ZMod q))
    (hg : ∀ x y, (∃ i, Separates i x y) → ∃ i, Separates i (g x) (g y))
    (P : Finset (Fin d → ZMod q))
    (hP : (strongPow (Cbar q) d).IsIndepSet (P : Set (Fin d → ZMod q))) :
    (strongPow (Cbar q) d).IsIndepSet ((P.image g : Finset _) : Set (Fin d → ZMod q)) := by
  rw [isIndepSet_strongPow_Cbar_iff hq] at hP ⊢
  intro u hu v hv huv
  simp only [coe_image, Set.mem_image, mem_coe] at hu hv
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, hy, rfl⟩ := hv
  exact hg x y (hP x hx y hy fun h => huv (by rw [h]))

lemma sep_mapPt {q d : ℕ} {φ : Fin d → Equiv.Perm (ZMod q)}
    (hφ : ∀ i a b, SepR (φ i a) (φ i b) ↔ SepR a b) (x y : Fin d → ZMod q) :
    (∃ i, Separates i x y) → ∃ i, Separates i (mapPt φ x) (mapPt φ y) := by
  rintro ⟨i, hi⟩
  exact ⟨i, by rw [separates_iff_sepR] at hi ⊢; exact (hφ i _ _).2 hi⟩

lemma sep_permPt {q d : ℕ} (π : Equiv.Perm (Fin d)) (x y : Fin d → ZMod q) :
    (∃ i, Separates i x y) → ∃ i, Separates i (permPt π x) (permPt π y) := by
  rintro ⟨i, hi⟩
  refine ⟨π.symm i, ?_⟩
  rw [separates_iff_sepR] at hi ⊢
  simpa [permPt] using hi

lemma profile_image_mapPt {q d : ℕ} (φ : Fin d → Equiv.Perm (ZMod q))
    (P : Finset (Fin d → ZMod q)) (i : Fin d) (j : ZMod q) :
    profile (P.image (mapPt φ)) i j = profile P i ((φ i).symm j) := by
  unfold profile
  rw [filter_image, card_image_of_injective _ (mapPt_injective φ)]
  congr 1
  ext x
  simp only [mem_filter, mapPt, Equiv.apply_eq_iff_eq_symm_apply]

lemma profile_image_permPt {q d : ℕ} (π : Equiv.Perm (Fin d)) (P : Finset (Fin d → ZMod q))
    (i : Fin d) (j : ZMod q) :
    profile (P.image (permPt π)) i j = profile P (π i) j := by
  unfold profile
  rw [filter_image, card_image_of_injective _ (permPt_injective π)]
  rfl

lemma countMatrix_image_mapPt {q : ℕ} (φ : Fin 4 → Equiv.Perm (ZMod q))
    (P : Finset (Fin 4 → ZMod q)) (j k : ZMod q) :
    countMatrix (P.image (mapPt φ)) j k = countMatrix P ((φ 0).symm j) ((φ 1).symm k) := by
  unfold countMatrix
  rw [filter_image, card_image_of_injective _ (mapPt_injective φ)]
  congr 1
  ext x
  simp only [mem_filter, mapPt, Equiv.apply_eq_iff_eq_symm_apply]

lemma countMatrix_image_permPt_swap {q : ℕ} (P : Finset (Fin 4 → ZMod q)) (j k : ZMod q) :
    countMatrix (P.image (permPt (Equiv.swap 0 1))) j k = countMatrix P k j := by
  unfold countMatrix
  rw [filter_image, card_image_of_injective _ (permPt_injective _)]
  congr 1
  ext x
  simp only [mem_filter, permPt, Equiv.swap_apply_left, Equiv.swap_apply_right]
  tauto

/-! ## Row and column sums of the count matrix -/

lemma countMatrix_row_sum {q : ℕ} [NeZero q] (P : Finset (Fin 4 → ZMod q)) (j : ZMod q) :
    ∑ k, countMatrix P j k = profile P 0 j := by
  unfold countMatrix profile
  rw [card_eq_sum_card_fiberwise (f := fun x => x 1) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  apply sum_congr rfl
  intro k _
  congr 1
  ext x
  simp only [mem_filter]
  tauto

lemma countMatrix_col_sum {q : ℕ} [NeZero q] (P : Finset (Fin 4 → ZMod q)) (k : ZMod q) :
    ∑ j, countMatrix P j k = profile P 1 k := by
  unfold countMatrix profile
  rw [card_eq_sum_card_fiberwise (f := fun x => x 0) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  apply sum_congr rfl
  intro j _
  congr 1
  ext x
  simp only [mem_filter]
  tauto

/-! ## Ordered near pairs -/

/-- Ordered pairs of distinct points of `P` near in coordinates `i` and `i'`. -/
def OPnear {q : ℕ} (i i' : Fin 4) (P : Finset (Fin 4 → ZMod q)) : ℕ :=
  ((P ×ˢ P).filter fun p => p.1 ≠ p.2 ∧ NearR (p.1 i) (p.2 i) ∧ NearR (p.1 i') (p.2 i')).card

/-- Invariance of `OPnear` under injective maps preserving the nearness relation. -/
lemma OPnear_image {q : ℕ} (i i' : Fin 4) (g : (Fin 4 → ZMod q) → (Fin 4 → ZMod q))
    (hg : Function.Injective g) (j j' : Fin 4)
    (hnear : ∀ x y, (NearR (g x i) (g y i) ∧ NearR (g x i') (g y i')) ↔
      (NearR (x j) (y j) ∧ NearR (x j') (y j')))
    (P : Finset (Fin 4 → ZMod q)) :
    OPnear i i' (P.image g) = OPnear j j' P := by
  unfold OPnear
  symm
  apply card_bij (fun p _ => (g p.1, g p.2))
  · intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨⟨mem_image_of_mem _ hp.1.1, mem_image_of_mem _ hp.1.2⟩,
      fun h => hp.2.1 (hg h), (hnear _ _).2 hp.2.2⟩
  · intro p _ p' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hg h.1) (hg h.2)
  · intro p hp
    simp only [mem_filter, mem_product, mem_image] at hp
    obtain ⟨⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩, hne, hn⟩ := hp
    refine ⟨(x, y), ?_, ?_⟩
    · simp only [mem_filter, mem_product]
      refine ⟨⟨hx, hy⟩, fun h => hne (by rw [← hx', ← hy', h]), ?_⟩
      exact (hnear x y).1 (by rw [hx', hy']; exact hn)
    · simp only [hx', hy']

/-! ## `2 E(M) = OP01` -/

/-- Cell of a point: its first two coordinates. -/
def cellOf {q : ℕ} (x : Fin 4 → ZMod q) : Cell q := (x 0, x 1)

lemma sum_by_cell {q : ℕ} [NeZero q] (P : Finset (Fin 4 → ZMod q)) (g : Cell q → ℕ) :
    ∑ x ∈ P, g (cellOf x) = ∑ c : Cell q, countMatrix P c.1 c.2 * g c := by
  rw [← sum_fiberwise_of_maps_to (g := cellOf) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro c _
  rw [sum_congr rfl (g := fun _ => g c)]
  · rw [sum_const, smul_eq_mul]
    congr 1
  · intro x hx
    rw [(mem_filter.1 hx).2]

lemma cellIdx_injective {q : ℕ} [NeZero q] : Function.Injective (cellIdx (q := q)) := by
  intro c c' h
  unfold cellIdx at h
  have h1 := c.2.val_lt
  have h2 := c'.2.val_lt
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have e1 : c.1.val = c'.1.val := by
    have := congrArg (· / q) h
    rwa [Nat.mul_add_div hq, Nat.mul_add_div hq, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2,
      add_zero, add_zero] at this
  have e2 : c.2.val = c'.2.val := by rw [e1] at h; omega
  exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)

lemma nearR_self {q : ℕ} (hq : ((half q : ℕ) : ZMod q) ≠ 0) (a : ZMod q) : NearR a a :=
  fun h => ne_of_sepR hq h rfl

lemma nearR_comm {q : ℕ} {a b : ZMod q} : NearR a b ↔ NearR b a := by
  unfold NearR; rw [sepR_comm]

lemma cellNear_comm {q : ℕ} {c c' : Cell q} : CellNear c c' ↔ CellNear c' c := by
  unfold CellNear; rw [nearR_comm, nearR_comm (a := c.2)]

/-- `2 E(M) + ∑ M = ∑_{c, c' near} M_c M_{c'}`. -/
lemma two_nearPairCount {q : ℕ} [NeZero q] (hq : ((half q : ℕ) : ZMod q) ≠ 0) (M : CountMat q) :
    2 * nearPairCount M + ∑ c : Cell q, M c.1 c.2 =
      ∑ c : Cell q, ∑ c' : Cell q, if CellNear c c' then M c.1 c.2 * M c'.1 c'.2 else 0 := by
  -- split the inner sum into `c' = c`, `idx c < idx c'`, `idx c' < idx c`
  have hsplit : ∀ c : Cell q, (∑ c' : Cell q, if CellNear c c' then M c.1 c.2 * M c'.1 c'.2 else 0) =
      M c.1 c.2 * M c.1 c.2 +
      (∑ c' ∈ univ.filter (fun c' : Cell q => cellIdx c < cellIdx c' ∧ CellNear c c'),
        M c.1 c.2 * M c'.1 c'.2) +
      (∑ c' ∈ univ.filter (fun c' : Cell q => cellIdx c' < cellIdx c ∧ CellNear c c'),
        M c.1 c.2 * M c'.1 c'.2) := by
    intro c
    have e0 : M c.1 c.2 * M c.1 c.2 =
        ∑ c' : Cell q, if c = c' then M c.1 c.2 * M c'.1 c'.2 else 0 := by
      rw [sum_ite_eq]; simp
    rw [e0, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro c' _
    by_cases hcc : c = c'
    · subst hcc
      simp [nearR_self hq, CellNear]
    · have hne : cellIdx c ≠ cellIdx c' := fun h => hcc (cellIdx_injective h)
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · simp [hcc, h, Nat.lt_asymm h]
      · simp [hcc, h, Nat.lt_asymm h]
  -- the third sums add up to the second ones
  have hsym : ∑ c : Cell q, ∑ c' ∈ univ.filter (fun c' : Cell q => cellIdx c' < cellIdx c ∧ CellNear c c'),
      M c.1 c.2 * M c'.1 c'.2 =
      ∑ c : Cell q, ∑ c' ∈ univ.filter (fun c' : Cell q => cellIdx c < cellIdx c' ∧ CellNear c c'),
      M c.1 c.2 * M c'.1 c'.2 := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl; intro c _; apply sum_congr rfl; intro c' _
    by_cases h : CellNear c c'
    · have h' : CellNear c' c := cellNear_comm.1 h
      simp only [h, h', and_true, mul_comm]
    · have h' : ¬ CellNear c' c := fun h' => h (cellNear_comm.1 h')
      simp only [h, h', and_false, ↓reduceIte]
  have hch : ∀ m : ℕ, 2 * m.choose 2 + m = m * m := by
    intro m
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
    rcases m with _ | m
    · rfl
    · simp only [Nat.add_sub_cancel]; ring
  set S : Cell q → ℕ := fun c => ∑ c' ∈ univ.filter (fun c' : Cell q => cellIdx c < cellIdx c' ∧ CellNear c c'),
      M c.1 c.2 * M c'.1 c'.2 with hS
  set T : Cell q → ℕ := fun c => ∑ c' ∈ univ.filter (fun c' : Cell q => cellIdx c' < cellIdx c ∧ CellNear c c'),
      M c.1 c.2 * M c'.1 c'.2 with hT
  have hR : ∑ c : Cell q, (M c.1 c.2 * M c.1 c.2 + S c + T c) =
      ∑ c : Cell q, M c.1 c.2 * M c.1 c.2 + ∑ c, S c + ∑ c, T c := by
    rw [sum_add_distrib, sum_add_distrib]
  have hL : 2 * ∑ c : Cell q, ((M c.1 c.2).choose 2 + S c) + ∑ c : Cell q, M c.1 c.2 =
      2 * ∑ c : Cell q, (M c.1 c.2).choose 2 + 2 * ∑ c, S c + ∑ c : Cell q, M c.1 c.2 := by
    rw [sum_add_distrib]; ring
  have e1 : ∑ c : Cell q, M c.1 c.2 * M c.1 c.2 =
      2 * ∑ c : Cell q, (M c.1 c.2).choose 2 + ∑ c : Cell q, M c.1 c.2 := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun c _ => (hch _).symm
  have hsym' : ∑ c, T c = ∑ c, S c := hsym
  have hsplit' : ∀ c : Cell q, (∑ c' : Cell q, if CellNear c c' then M c.1 c.2 * M c'.1 c'.2 else 0) =
      M c.1 c.2 * M c.1 c.2 + S c + T c := hsplit
  unfold nearPairCount
  rw [sum_congr rfl fun c _ => hsplit' c]
  change 2 * ∑ c : Cell q, ((M c.1 c.2).choose 2 + S c) + ∑ c : Cell q, M c.1 c.2 = _
  rw [hL, hR, e1, hsym']
  ring

/-- `OP01 + N = ∑_{c, c' near} M_c M_{c'}`. -/
lemma OPnear_add_card {q : ℕ} [NeZero q] (hq : ((half q : ℕ) : ZMod q) ≠ 0)
    (P : Finset (Fin 4 → ZMod q)) :
    OPnear 0 1 P + P.card = ∑ c : Cell q, ∑ c' : Cell q,
      if CellNear c c' then countMatrix P c.1 c.2 * countMatrix P c'.1 c'.2 else 0 := by
  -- count all ordered near pairs (including the diagonal)
  have hall : ((P ×ˢ P).filter fun p => NearR (p.1 0) (p.2 0) ∧ NearR (p.1 1) (p.2 1)).card =
      ∑ c : Cell q, ∑ c' : Cell q,
        if CellNear c c' then countMatrix P c.1 c.2 * countMatrix P c'.1 c'.2 else 0 := by
    rw [card_filter, sum_product]
    have : ∀ x ∈ P, (∑ y ∈ P, if NearR (x 0) (y 0) ∧ NearR (x 1) (y 1) then 1 else 0) =
        ∑ c' : Cell q, countMatrix P c'.1 c'.2 * (if CellNear (cellOf x) c' then 1 else 0) := by
      intro x _
      rw [← sum_by_cell P (fun c' => if CellNear (cellOf x) c' then 1 else 0)]
      rfl
    rw [sum_congr rfl this]
    rw [sum_by_cell P (fun c => ∑ c' : Cell q, countMatrix P c'.1 c'.2 * (if CellNear c c' then 1 else 0))]
    apply sum_congr rfl; intro c _
    rw [mul_sum]
    apply sum_congr rfl; intro c' _
    split_ifs <;> ring
  rw [← hall]
  unfold OPnear
  have hdiag : ((P ×ˢ P).filter fun p => NearR (p.1 0) (p.2 0) ∧ NearR (p.1 1) (p.2 1)) =
      ((P ×ˢ P).filter fun p => p.1 ≠ p.2 ∧ NearR (p.1 0) (p.2 0) ∧ NearR (p.1 1) (p.2 1)) ∪
        P.diag := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_union, mem_diag]
    constructor
    · rintro ⟨hxy, hn⟩
      by_cases h : x = y
      · right; exact ⟨hxy.1, h⟩
      · left; exact ⟨hxy, h, hn⟩
    · rintro (⟨hxy, -, hn⟩ | ⟨hx, rfl⟩)
      · exact ⟨hxy, hn⟩
      · exact ⟨⟨hx, hx⟩, nearR_self hq _, nearR_self hq _⟩
  rw [hdiag, card_union_of_disjoint, diag_card]
  rw [Finset.disjoint_left]
  rintro ⟨x, y⟩ h1 h2
  simp only [mem_filter, mem_diag] at h1 h2
  exact h1.2.1 h2.2

theorem two_E_eq_OP {q : ℕ} [NeZero q] (hq : ((half q : ℕ) : ZMod q) ≠ 0)
    (P : Finset (Fin 4 → ZMod q)) :
    2 * nearPairCount (countMatrix P) = OPnear 0 1 P := by
  have h1 := two_nearPairCount hq (countMatrix P)
  have h2 := OPnear_add_card hq P
  have h3 : ∑ c : Cell q, countMatrix P c.1 c.2 = P.card := by
    have := sum_by_cell P (fun _ => 1)
    simp only [mul_one, sum_const, smul_eq_mul] at this
    rw [← this]
  omega

/-- Step 2: no ordered pair of distinct points is near in all four coordinates. -/
lemma OP01_add_OP23_le {q : ℕ} (hq : ((half q : ℕ) : ZMod q) ≠ 0) (P : Finset (Fin 4 → ZMod q))
    (hP : (strongPow (Cbar q) 4).IsIndepSet (P : Set (Fin 4 → ZMod q))) :
    OPnear 0 1 P + OPnear 2 3 P ≤ P.card * P.card - P.card := by
  rw [isIndepSet_strongPow_Cbar_iff hq] at hP
  unfold OPnear
  rw [← card_union_of_disjoint]
  · have : P.card * P.card - P.card = P.offDiag.card := by rw [offDiag_card]
    rw [this]
    apply card_le_card
    intro p hp
    simp only [mem_union, mem_filter, mem_product] at hp
    rw [mem_offDiag]
    rcases hp with ⟨h, hne, -⟩ | ⟨h, hne, -⟩ <;> exact ⟨h.1, h.2, hne⟩
  · rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [mem_filter, mem_product] at h1 h2
    obtain ⟨i, hi⟩ := hP x (mem_coe.2 h1.1.1) y (mem_coe.2 h1.1.2) h1.2.1
    rw [separates_iff_sepR] at hi
    fin_cases i
    · exact h1.2.2.1 hi
    · exact h1.2.2.2 hi
    · exact h2.2.2.1 hi
    · exact h2.2.2.2 hi

/-! ## Window sums of the count matrix (Step 3) -/

lemma matWindowSum_eq {n : ℕ} (P : Finset (Fin 4 → ZMod (2 * n + 1))) (s t : ZMod (2 * n + 1)) :
    matWindowSum (countMatrix P) s t =
      (P.filter fun x => x 0 ∈ window (2 * n + 1) s ∧ x 1 ∈ window (2 * n + 1) t).card := by
  unfold matWindowSum
  rw [half_odd]
  rw [← sum_window s (fun j => ∑ y ∈ range n, countMatrix P j (t + (y : ZMod (2 * n + 1))))]
  simp_rw [← sum_window t (countMatrix P _)]
  unfold countMatrix
  rw [card_eq_sum_card_fiberwise (f := fun x => x 0) (t := window (2 * n + 1) s)]
  · apply sum_congr rfl
    intro j hj
    rw [card_eq_sum_card_fiberwise (f := fun x => x 1) (t := window (2 * n + 1) t)]
    · apply sum_congr rfl
      intro k hk
      congr 1
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨hx, rfl, rfl⟩; exact ⟨⟨⟨hx, hj, hk⟩, rfl⟩, rfl⟩
      · rintro ⟨⟨⟨hx, -⟩, h0⟩, h1⟩; exact ⟨hx, h0, h1⟩
    · intro x hx
      rw [mem_coe, mem_filter, mem_filter] at hx
      exact hx.1.2.2
  · intro x hx
    exact (mem_filter.1 (mem_coe.1 hx)).2.1

theorem matWindowSum_le {n : ℕ} (hn : 3 ≤ n) (P : Finset (Fin 4 → ZMod (2 * n + 1)))
    (hP : (strongPow (Cbar (2 * n + 1)) 4).IsIndepSet (P : Set (Fin 4 → ZMod (2 * n + 1))))
    (s t : ZMod (2 * n + 1)) : matWindowSum (countMatrix P) s t ≤ 4 := by
  rw [matWindowSum_eq]
  have h := window_bound (by omega) P hP 2 ![0, 1] ![window (2 * n + 1) s, window (2 * n + 1) t]
    (by decide) (fun l => by fin_cases l <;> exact ⟨_, rfl⟩)
  have h2 := alpha2_le (n := n) hn
  refine le_trans (le_of_eq ?_) (le_trans h h2)
  congr 1
  ext x
  simp only [mem_filter, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]

end CapsetPaper.Shannon
