import CapsetPaper.PartI.QH.Cor77Corner

/-!
# Proposition 7.11 (`prop:stab`): Matrix stabilization rate

Source: Paper II v7 (`FINAL_8`), §7.7 (`prop:stab`).

* `maxFlatRank T`: the largest flattening rank `M(T) = max_{A ⊆ Fin k} flatRank A T`.
* `embedLeft T`, `rankQMatRight K k q`, `stabTensor T q`: `T ⊗ E_q` on `Fin k ⊕ Fin 2`, where
  `E_q = wire s(inr 0, inr 1) q` is a rank-`q` matrix on two new parties.
* `pathWires m φ M`: product of `m` wires of dimension `M` along the path `φ 0 - φ 1 - ⋯ - φ m`.
* `tensor_train_le` (**Liu's tensor train**, proved over every field `K`): for any
  `T : Tensor K (Fin (m + 1))` whose prefix flattening ranks are at most `M`, `T ≤ pathWires m id M`.
  Consequently, for any spectral point `F` realized in a spectral space at sites `x`, and any
  ordering `ρ : Equiv.Perm (Fin k)`,
  `log₂ F(T) ≤ (∑_{r=0}^{k-2} d(x (ρ r), x (ρ (r+1)))) · log₂ M(T)`.
* `kronecker_flatRank_le`: `q · M(T) ≤ R̃(T ⊗ E_q)` via the Kronecker-product submatrix across
  `(A.image inl) ∪ {inr 0}` and v2.4's `flatRank_le_asymptoticRank`.
* `prop711_stab` (**Proposition 7.11**): assuming `(H1)` (at `K` and `AlgebraicClosure K`), `(H2)`,
  `(H3)`, `(H5)`, `(H6)`, `(H9)` and `(H10)` (without `H_zhou`), for every nonzero `k`-tensor `T`
  (`k ≥ 2`) with `M = maxFlatRank T ≥ 2` and every `q : ℕ` with `log₂ q ≥ 12.4 k log₂ M`,
  `0 ≤ log₂ (R̃(T ⊗ E_q) / (q M)) ≤ 3.1 k² (log₂ M)² / log₂ q`.
-/

namespace CapsetPaper.PartI.QH

open Set Finset Matrix CapsetPaper.Geom CapsetPaper.PartI CapsetPaper.Tensor

universe u

/-! ### Definitions: `maxFlatRank`, `T ⊗ E_q`, and `pathWires` -/

/-- The largest flattening rank `M(T) = max_{A ⊆ Fin k} flatRank A T` of a `k`-tensor `T`. -/
noncomputable def maxFlatRank {K : Type u} [Field K] {k : ℕ} (T : Tensor K (Fin k)) : ℕ :=
  (Finset.univ : Finset (Finset (Fin k))).sup fun A => T.flatRank A

theorem flatRank_le_maxFlatRank {K : Type u} [Field K] {k : ℕ} (T : Tensor K (Fin k))
    (A : Finset (Fin k)) : T.flatRank A ≤ maxFlatRank T :=
  Finset.le_sup (f := fun A : Finset (Fin k) => T.flatRank A) (Finset.mem_univ A)

theorem exists_flatRank_eq_maxFlatRank {K : Type u} [Field K] {k : ℕ} (T : Tensor K (Fin k)) :
    ∃ A : Finset (Fin k), T.flatRank A = maxFlatRank T := by
  obtain ⟨A, -, hA⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin k)))
    (fun A => T.flatRank A) Finset.univ_nonempty
  refine ⟨A, le_antisymm (flatRank_le_maxFlatRank T A) ?_⟩
  exact Finset.sup_le fun B hB => hA B hB

/-- Embed a `k`-tensor `T` onto the `Fin k` parties of `Fin k ⊕ Fin 2` (trivial `Fin 1` legs on
the two new parties). -/
def embedLeft {K : Type u} {k : ℕ} (T : Tensor K (Fin k)) : Tensor K (Fin k ⊕ Fin 2) where
  idx := Sum.elim T.idx (fun _ => Fin 1)
  fintype := fun u => match u with | Sum.inl j => T.fintype j | Sum.inr _ => Fin.fintype 1
  coeff i := T.coeff (fun j => i (Sum.inl j))

/-- A rank-`q` matrix `E_q` placed on the two new parties `inr 0`, `inr 1` of `Fin k ⊕ Fin 2`. -/
def rankQMatRight (K : Type u) [CommSemiring K] (k q : ℕ) : Tensor K (Fin k ⊕ Fin 2) :=
  Tensor.wire s(Sum.inr 0, Sum.inr 1) q

/-- The stabilized tensor `T ⊗ E_q` on `Fin k ⊕ Fin 2`. -/
def stabTensor {K : Type u} [CommSemiring K] {k : ℕ} (T : Tensor K (Fin k)) (q : ℕ) :
    Tensor K (Fin k ⊕ Fin 2) :=
  (embedLeft T).tmul (rankQMatRight K k q)

/-- Product of `m` wires of dimension `M` along the path `φ 0 - φ 1 - ⋯ - φ m` in `J`. -/
def pathWires {K : Type u} [CommSemiring K] {J : Type} [Fintype J] [DecidableEq J] :
    (m : ℕ) → (Fin (m + 1) → J) → ℕ → Tensor K J
  | 0, _, _ => Tensor.unit 1
  | m + 1, φ, M => (Tensor.wire s(φ 0, φ 1) M).tmul (pathWires m (φ ∘ Fin.succ) M)

/-! ### Wire price bound and `pathWires` spectral bound -/

/-- For a wire `wire s(u, v) q` (`q ≥ 1`) in a spectral space realization of `F`,
`log₂ F(wire s(u, v) q) ≤ F.d u v · log₂ q`. -/
theorem logb_spectralPoint_wire_le {K : Type u} [Field K] (hcalc : H_calc K) {J : Type}
    [Fintype J] [DecidableEq J] (F : SpectralPoint K J) {Y : Type} [MetricSpace Y]
    (P : SpectralSpace K Y) (x : J → Y)
    (hdx : ∀ a b, dist (x a) (x b) = F.d a b)
    (hpx : ∀ T : Tensor K J, T.Nonzero → P.price T x = Real.logb 2 (F T : ℝ))
    (u v : J) {q : ℕ} (hq : 1 ≤ q) :
    Real.logb 2 (F (Tensor.wire s(u, v) q) : ℝ) ≤ F.d u v * Real.logb 2 (q : ℝ) := by
  classical
  set W : Tensor K J := Tensor.wire s(u, v) q with hWdef
  have hWnz : W.Nonzero := by
    let g0 : (j : J) → Fin (if j ∈ s(u, v) then q else 1) :=
      fun j => ⟨0, by split_ifs <;> omega⟩
    refine ⟨g0, ?_⟩
    show ∑ s : Fin q, ∏ j : J, (if j ∈ s(u, v) then (if (g0 j).val = s.val then (1 : K) else 0) else 1) ≠ 0
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin q)]
    · have h1 : ∀ j : J, (if j ∈ s(u, v) then (if (g0 j).val = 0 then (1 : K) else 0) else 1) = 1 := by
        intro j; simp [g0]
      rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_const_one]
      exact one_ne_zero
    · intro s _ hs0
      refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
      have hu : u ∈ s(u, v) := Sym2.mem_mk_left u v
      have hsne : (0 : ℕ) ≠ s.val := fun h => hs0 (Fin.ext h.symm)
      simp [hu, g0, hsne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpm := price_move_le hcalc.2.1 P W hWnz x (fun _ => x v)
  have hsite : P.price W (fun _ => x v) = 0 := P.price_site J W (fun _ => x v) hWnz (fun _ _ => rfl)
  rw [hsite, sub_zero, hpx W hWnz] at hpm
  have h1 := (le_abs_self _).trans hpm
  have hterm : ∀ j : J, dist (x j) (x v) * Real.logb 2 (Fintype.card (W.idx j) : ℝ) =
      if j = u then F.d u v * Real.logb 2 (q : ℝ) else 0 := by
    intro j
    by_cases hju : j = u
    · rw [hju, ite_eq_left rfl, hdx u v]
      have hu : u ∈ s(u, v) := Sym2.mem_mk_left u v
      have hc : Fintype.card (W.idx u) = q := by
        show Fintype.card (Fin (if u ∈ s(u, v) then q else 1)) = q
        rw [ite_eq_left hu, Fintype.card_fin]
      rw [hc]
    · rw [ite_eq_right hju]
      by_cases hjv : j = v
      · rw [hjv, dist_self, zero_mul]
      · have hnot : j ∉ s(u, v) := by
          intro hm; rcases Sym2.mem_iff.1 hm with rfl | rfl <;> [exact hju rfl; exact hjv rfl]
        have hc : Fintype.card (W.idx j) = 1 := by
          show Fintype.card (Fin (if j ∈ s(u, v) then q else 1)) = 1
          rw [ite_eq_right hnot, Fintype.card_fin]
        rw [hc, Nat.cast_one, Real.logb_one, mul_zero]
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ u)] at h1
  exact h1

/-- `log₂ F(pathWires m φ M) ≤ (∑_{r < m} F.d (φ r.castSucc) (φ r.succ)) · log₂ M`. -/
theorem logb_spectralPoint_pathWires_le {K : Type u} [Field K] (hcalc : H_calc K) {J : Type}
    [Fintype J] [DecidableEq J] (F : SpectralPoint K J) {Y : Type} [MetricSpace Y]
    (P : SpectralSpace K Y) (x : J → Y)
    (hdx : ∀ a b, dist (x a) (x b) = F.d a b)
    (hpx : ∀ T : Tensor K J, T.Nonzero → P.price T x = Real.logb 2 (F T : ℝ))
    {M : ℕ} (hM : 1 ≤ M) :
    ∀ (m : ℕ) (φ : Fin (m + 1) → J),
      Real.logb 2 (F (pathWires m φ M) : ℝ) ≤
        (∑ r : Fin m, F.d (φ r.castSucc) (φ r.succ)) * Real.logb 2 (M : ℝ)
  | 0, φ => by
      simp only [pathWires, Finset.univ_eq_empty, Finset.sum_empty, zero_mul]
      have h1 : (F (Tensor.unit 1 : Tensor K J) : ℝ) = 1 := by have := F.map_unit' 1; exact_mod_cast this
      rw [h1, Real.logb_one]
  | m + 1, φ => by
      have ih := logb_spectralPoint_pathWires_le hcalc F P x hdx hpx hM m (φ ∘ Fin.succ)
      have hw := logb_spectralPoint_wire_le hcalc F P x hdx hpx (φ 0) (φ 1) hM
      have htmul : (F (pathWires (m + 1) φ M) : ℝ) =
          (F (Tensor.wire s(φ 0, φ 1) M) : ℝ) * (F (pathWires m (φ ∘ Fin.succ) M) : ℝ) := by
        show ((F ((Tensor.wire s(φ 0, φ 1) M).tmul (pathWires m (φ ∘ Fin.succ) M)) : NNReal) : ℝ) = _
        rw [F.map_tmul', NNReal.coe_mul]
      rw [Fin.sum_univ_succ, add_mul]
      have hlogM : 0 ≤ Real.logb 2 (M : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hM)
      have hd_nn : ∀ a b, 0 ≤ F.d a b := fun a b => by rw [← hdx a b]; exact dist_nonneg
      rcases eq_or_lt_of_le (NNReal.coe_nonneg (F (Tensor.wire s(φ 0, φ 1) M))) with h0 | hpos1
      · rw [htmul, ← h0, zero_mul, Real.logb_zero]
        exact add_nonneg (mul_nonneg (hd_nn _ _) hlogM)
          (mul_nonneg (Finset.sum_nonneg fun r _ => hd_nn _ _) hlogM)
      · rcases eq_or_lt_of_le (NNReal.coe_nonneg (F (pathWires m (φ ∘ Fin.succ) M))) with h0 | hpos2
        · rw [htmul, ← h0, mul_zero, Real.logb_zero]
          exact add_nonneg (mul_nonneg (hd_nn _ _) hlogM)
            (mul_nonneg (Finset.sum_nonneg fun r _ => hd_nn _ _) hlogM)
        · rw [htmul, Real.logb_mul hpos1.ne' hpos2.ne']
          have h01 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
          have h02 : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := rfl
          rw [h01, h02]
          have htail : ∑ r : Fin m, F.d (φ r.succ.castSucc) (φ r.succ.succ) =
              ∑ r : Fin m, F.d ((φ ∘ Fin.succ) r.castSucc) ((φ ∘ Fin.succ) r.succ) := rfl
          rw [htail]
          linarith

/-! ### Grouping wires and `pathWires` along an injection -/

/-- Grouping a wire along an injective map gives a wire on the image endpoints. -/
theorem group_wire_le {K : Type u} [CommSemiring K] {ι J : Type} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] {f : ι → J} (hf : Function.Injective f) (a b : ι) (q : ℕ) :
    (Tensor.wire s(a, b) q : Tensor K ι).group f ≤ Tensor.wire s(f a, f b) q := by
  classical
  have hmem : ∀ i : ι, i ∈ s(a, b) ↔ f i ∈ s(f a, f b) := fun i => by
    simp only [Sym2.mem_iff]
    exact ⟨fun h => h.elim (fun h => Or.inl (congrArg f h)) (fun h => Or.inr (congrArg f h)),
           fun h => h.elim (fun h => Or.inl (hf h)) (fun h => Or.inr (hf h))⟩
  let mp : ∀ (j : J), ((i : {i : ι // f i = j}) → Fin (if i.1 ∈ s(a, b) then q else 1)) →
      Fin (if j ∈ s(f a, f b) then q else 1) := fun j g =>
    if hj : ∃ i : ι, f i = j then
      Fin.cast (by
        have heq : hj.choose ∈ s(a, b) ↔ j ∈ s(f a, f b) := by rw [hmem, hj.choose_spec]
        simp only [heq]) (g ⟨hj.choose, hj.choose_spec⟩)
    else
      ⟨0, by
        have hnot : j ∉ s(f a, f b) := by
          intro hm; rcases Sym2.mem_iff.1 hm with rfl | rfl
          · exact hj ⟨a, rfl⟩
          · exact hj ⟨b, rfl⟩
        simp [hnot]⟩
  refine le_of_maps (X := (Tensor.wire s(a, b) q : Tensor K ι).group f)
    (Y := Tensor.wire s(f a, f b) q) mp
    (fun (g : (j : J) → (i : {i : ι // f i = j}) → Fin (if i.1 ∈ s(a, b) then q else 1)) => ?_)
  show ∑ s : Fin q, ∏ i : ι, (if i ∈ s(a, b) then (if (g (f i) ⟨i, rfl⟩).val = s.val then (1 : K) else 0) else 1) =
    ∑ s : Fin q, ∏ j : J, (if j ∈ s(f a, f b) then (if (mp j (g j)).val = s.val then (1 : K) else 0) else 1)
  refine Finset.sum_congr rfl fun s _ => ?_
  have hnot_img : ∀ j : J, j ∉ Set.range f →
      (if j ∈ s(f a, f b) then (if (mp j (g j)).val = s.val then (1 : K) else 0) else 1) = 1 := by
    intro j hj
    have hnot : j ∉ s(f a, f b) := by
      intro hm; rcases Sym2.mem_iff.1 hm with rfl | rfl
      · exact hj ⟨a, rfl⟩
      · exact hj ⟨b, rfl⟩
    simp [hnot]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image f))
    (fun j _ hj => hnot_img j (by simpa using hj))]
  rw [Finset.prod_image (fun x _ y _ h => hf h)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hex : ∃ i' : ι, f i' = f i := ⟨i, rfl⟩
  have hch : hex.choose = i := hf hex.choose_spec
  have hval : (mp (f i) (g (f i))).val = (g (f i) ⟨i, rfl⟩).val := by
    dsimp only [mp]
    rw [dite_eq_left hex, Fin.val_cast]
    have hsub : (⟨hex.choose, hex.choose_spec⟩ : {i' : ι // f i' = f i}) = ⟨i, rfl⟩ := Subtype.ext hch
    have hcongr : ∀ a b : {i' : ι // f i' = f i}, a = b → (g (f i) a).val = (g (f i) b).val :=
      fun _ _ hab => by subst hab; rfl
    exact hcongr _ _ hsub
  by_cases hi : i ∈ s(a, b)
  · rw [ite_eq_left hi, ite_eq_left ((hmem i).1 hi), hval]
  · rw [ite_eq_right hi, ite_eq_right (fun hm => hi ((hmem i).2 hm))]

/-- Grouping `pathWires m φ M` along an injective map `f` restricts to `pathWires m (f ∘ φ) M`. -/
theorem group_pathWires_le {K : Type u} [CommSemiring K] {ι J : Type} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] {f : ι → J} (hf : Function.Injective f) (M : ℕ) :
    ∀ (m : ℕ) (φ : Fin (m + 1) → ι),
      (pathWires m φ M : Tensor K ι).group f ≤ pathWires m (f ∘ φ) M
  | 0, _ => group_unit_le_unit f 1
  | m + 1, φ =>
      le_trans' (group_tmul_le _ _ f)
        (tmul_mono (group_wire_le hf (φ 0) (φ 1) M) (group_pathWires_le hf M m (φ ∘ Fin.succ)))

/-! ### Tensor-train factorization (`tensor_train_le`) -/

/-- Auxiliary index assembly: insert `a : α 0` and `(g 0).2 : α 1` in front of `g ∘ Fin.succ`. -/
def consIdx {m ρ : ℕ} {α : Fin (m + 2) → Type} (a : α 0)
    (g : (j : Fin (m + 1)) → Fin.cases (Fin ρ × α 1) (fun r : Fin m => α r.succ.succ) j) :
    (i : Fin (m + 2)) → α i :=
  Fin.cases a (Fin.cases (g 0).2 (fun r => g r.succ))

/-- **Liu's tensor train** (proved over every field `K`): if every prefix flattening
`A_r = {j | j ≤ r}` of `T : Tensor K (Fin (m + 1))` has rank at most `M`, then
`T ≤ pathWires m id M`. -/
theorem tensor_train_le {K : Type u} [Field K] (M : ℕ) :
    ∀ (m : ℕ) (T : Tensor K (Fin (m + 1))),
      (∀ r : Fin (m + 1), T.flatRank (Finset.univ.filter fun j : Fin (m + 1) => j.val ≤ r.val) ≤ M) →
      T ≤ pathWires m id M
  | 0, T, _ => by
      refine ⟨fun j a _ => T.coeff (fun l => cast (congrArg T.idx ((Fin.eq_zero j).trans (Fin.eq_zero l).symm)) a), fun i => ?_⟩
      show T.coeff i = ∑ i' : (j : Fin 1) → Fin 1,
        (∏ j : Fin 1, T.coeff (fun l => cast (congrArg T.idx ((Fin.eq_zero j).trans (Fin.eq_zero l).symm)) (i j))) *
        (Tensor.unit 1 : Tensor K (Fin 1)).coeff i'
      have huniq : ∀ i' : (j : Fin 1) → Fin 1, i' = fun _ => 0 := fun i' =>
        funext fun j => Fin.eq_zero (i' j)
      rw [Finset.sum_eq_single (fun _ : Fin 1 => (0 : Fin 1))]
      · rw [Fin.prod_univ_one, unit_one_coeff, mul_one]
        congr 1; funext l; have hl : l = 0 := Fin.eq_zero l; subst hl; rfl
      · intro i' _ hne; exact absurd (huniq i') hne
      · intro h; exact absurd (Finset.mem_univ _) h
  | m + 1, T, hflat => by
      classical
      obtain ⟨ρ, B, L, hρ_le, hfix⟩ := exists_proj T 0
      by_cases hρ0 : ρ = 0
      · -- `ρ = 0` means `T = 0`, so the zero local maps work trivially
        subst hρ0
        refine ⟨fun _ _ _ => 0, fun g => ?_⟩
        have hTg : T.coeff g = 0 := by
          have h1 := hfix g (g 0)
          rw [Function.update_eq_self] at h1
          rw [← h1]
          refine Finset.sum_eq_zero fun a' _ => ?_
          rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty, zero_mul]
        rw [hTg]
        refine (Finset.sum_eq_zero fun i' _ => ?_).symm
        rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 2))) rfl, zero_mul]
      have hρpos : 0 < ρ := Nat.pos_of_ne_zero hρ0
      have hρM : ρ ≤ M := by
        have h0eq : (Finset.univ.filter fun j : Fin (m + 2) => j.val ≤ (0 : Fin (m + 2)).val) = {0} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.val_zero, Nat.le_zero, Fin.ext_iff]
        have h0 := hflat 0
        rw [h0eq] at h0
        exact hρ_le.trans h0
      -- reduced `(m + 1)`-tensor `T'` with `Fin ρ` merged into party `0`
      let idx' : Fin (m + 1) → Type := Fin.cases (Fin ρ × T.idx 1) (fun r : Fin m => T.idx r.succ.succ)
      let T' : Tensor K (Fin (m + 1)) :=
        { idx := idx'
          fintype := fun j => Fin.cases (@instFintypeProd _ _ inferInstance (T.fintype 1))
            (fun r => T.fintype r.succ.succ) j
          coeff := fun g => ∑ a' : T.idx 0, L (g 0).1 a' * T.coeff (consIdx a' g) }
      let _ : ∀ j : Fin (m + 1), Fintype (T'.idx j) := T'.fintype
      -- prefix flattening ranks of `T'` are bounded by those of `T`
      have hflat' : ∀ r : Fin (m + 1),
          T'.flatRank (Finset.univ.filter fun j : Fin (m + 1) => j.val ≤ r.val) ≤ M := by
        intro r
        set A' : Finset (Fin (m + 1)) := Finset.univ.filter fun j : Fin (m + 1) => j.val ≤ r.val
        set A : Finset (Fin (m + 2)) := Finset.univ.filter fun i : Fin (m + 2) => i.val ≤ r.succ.val
        have h0A' : (0 : Fin (m + 1)) ∈ A' := by simp [A']
        have h0A : (0 : Fin (m + 2)) ∈ A := by simp [A]
        have hmem_succ : ∀ j : Fin (m + 1), j ∈ A' ↔ j.succ ∈ A := fun j => by
          simp [A', A, Fin.val_succ]
        let colMap : ((j : {j : Fin (m + 1) // j ∉ A'}) → T'.idx j.1) →
            ((i : {i : Fin (m + 2) // i ∉ A}) → T.idx i.1) := fun w i =>
          Fin.cases (motive := fun x => x ∉ A → T.idx x)
            (fun h => absurd h0A h)
            (fun j => Fin.cases (motive := fun y => y.succ ∉ A → T.idx y.succ)
              (fun h => absurd ((hmem_succ 0).1 h0A') h)
              (fun k hk => w ⟨k.succ, fun hm => hk ((hmem_succ k.succ).1 hm)⟩) j)
            i.1 i.2
        let rowLift : ((j : A') → T'.idx j.1) → T.idx 0 → ((i : A) → T.idx i.1) := fun u a' i =>
          Fin.cases (motive := fun x => x ∈ A → T.idx x)
            (fun _ => a')
            (fun j => Fin.cases (motive := fun y => y.succ ∈ A → T.idx y.succ)
              (fun _ => (u ⟨0, h0A'⟩).2)
              (fun k hk => u ⟨k.succ, (hmem_succ k.succ).2 hk⟩) j)
            i.1 i.2
        let Q : Matrix ((j : A') → T'.idx j.1) ((i : A) → T.idx i.1) K :=
          fun u v => ∑ a' : T.idx 0, if rowLift u a' = v then L (u ⟨0, h0A'⟩).1 a' else 0
        have hfac : T'.flatten A' = Q * (T.flatten A).submatrix id colMap := by
          ext u w
          rw [Matrix.mul_apply]
          have h1 : ∑ v : (i : A) → T.idx i.1, Q u v * ((T.flatten A).submatrix id colMap) v w =
              ∑ a' : T.idx 0, L (u ⟨0, h0A'⟩).1 a' * (T.flatten A) (rowLift u a') (colMap w) := by
            simp only [Q, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a' _ => ?_
            simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
              Matrix.submatrix_apply, id]
          rw [h1]
          show ∑ a' : T.idx 0, L (if h : (0 : Fin (m + 1)) ∈ A' then u ⟨0, h⟩ else w ⟨0, h⟩).1 a' *
              T.coeff (consIdx a' fun j => if h : j ∈ A' then u ⟨j, h⟩ else w ⟨j, h⟩) =
            ∑ a' : T.idx 0, L (u ⟨0, h0A'⟩).1 a' *
              T.coeff (fun i => if h : i ∈ A then rowLift u a' ⟨i, h⟩ else colMap w ⟨i, h⟩)
          refine Finset.sum_congr rfl fun a' _ => ?_
          have hL : (if h : (0 : Fin (m + 1)) ∈ A' then u ⟨0, h⟩ else w ⟨0, h⟩) = u ⟨0, h0A'⟩ :=
            dite_eq_left h0A'
          rw [hL]; congr 2
          funext i
          refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
          · show a' = if h : (0 : Fin (m + 2)) ∈ A then rowLift u a' ⟨0, h⟩ else colMap w ⟨0, h⟩
            rw [dite_eq_left h0A]; rfl
          · have h1A : (Fin.succ (0 : Fin (m + 1)) : Fin (m + 2)) ∈ A := (hmem_succ 0).1 h0A'
            have hR1 : (if h : (Fin.succ (0 : Fin (m + 1)) : Fin (m + 2)) ∈ A then rowLift u a' ⟨_, h⟩ else colMap w ⟨_, h⟩) =
                (u ⟨0, h0A'⟩).2 := dite_eq_left h1A
            exact (congrArg (fun x : Fin ρ × T.idx 1 => x.2) hL).trans hR1.symm
          · show (if h : k.succ ∈ A' then u ⟨k.succ, h⟩ else w ⟨k.succ, h⟩) =
              if h : k.succ.succ ∈ A then rowLift u a' ⟨k.succ.succ, h⟩ else colMap w ⟨k.succ.succ, h⟩
            by_cases hk : k.succ ∈ A'
            · have hkA : k.succ.succ ∈ A := (hmem_succ k.succ).1 hk
              have hL1 : (if h : k.succ ∈ A' then u ⟨k.succ, h⟩ else w ⟨k.succ, h⟩) = u ⟨k.succ, hk⟩ :=
                dite_eq_left hk
              rw [hL1, dite_eq_left hkA]; rfl
            · have hkA : k.succ.succ ∉ A := fun hm => hk ((hmem_succ k.succ).2 hm)
              have hL1 : (if h : k.succ ∈ A' then u ⟨k.succ, h⟩ else w ⟨k.succ, h⟩) = w ⟨k.succ, hk⟩ :=
                dite_eq_right hk
              rw [hL1, dite_eq_right hkA]; rfl
        unfold Tensor.flatRank
        rw [hfac]
        exact (Matrix.rank_mul_le_right Q _).trans
          ((Matrix.rank_submatrix_le (T.flatten A) id colMap).trans (hflat r.succ))
      -- IH on `T'`
      set P : Tensor K (Fin (m + 1)) := pathWires m id M
      obtain ⟨A', hA'⟩ := tensor_train_le M m T' hflat'
      set PG := P.group Fin.succ
      set W01 : Tensor K (Fin (m + 2)) := Tensor.wire s((0 : Fin (m + 2)), (1 : Fin (m + 2))) M
      let A : ∀ (i : Fin (m + 2)), T.idx i → (W01.tmul PG).idx i → K :=
        Fin.cases
          (fun a (p : Fin (if (0 : Fin (m + 2)) ∈ s(0, 1) then M else 1) × PG.idx 0) =>
            if h : p.1.val < ρ then B a ⟨p.1.val, h⟩ else 0)
          (Fin.cases
            (fun a₁ (p : Fin (if (1 : Fin (m + 2)) ∈ s(0, 1) then M else 1) × PG.idx 1) =>
              if h : p.1.val < ρ then A' 0 (⟨p.1.val, h⟩, a₁) (p.2 ⟨0, rfl⟩) else 0)
            (fun r a p => A' r.succ a (p.2 ⟨r.succ, rfl⟩)))
      have hstep : T ≤ W01.tmul PG := by
        refine ⟨A, fun g => ?_⟩
        let eProd : ((i : Fin (m + 2)) → (W01.tmul PG).idx i) ≃
            (((i : Fin (m + 2)) → W01.idx i) × ((i : Fin (m + 2)) → PG.idx i)) :=
          Equiv.arrowProdEquivProdArrow (Fin (m + 2)) W01.idx PG.idx
        let ePG : ((i : Fin (m + 2)) → PG.idx i) ≃ ((j : Fin (m + 1)) → P.idx j) :=
          fiberEquiv Fin.succ P.idx
        have hsum1 : ∑ i' : (i : Fin (m + 2)) → (W01.tmul PG).idx i,
            (∏ i, A i (g i) (i' i)) * (W01.tmul PG).coeff i' =
            ∑ w : (i : Fin (m + 2)) → W01.idx i, ∑ p : (j : Fin (m + 1)) → P.idx j,
              (∏ i, A i (g i) (w i, (ePG.symm p) i)) * (W01.coeff w * P.coeff p) := by
          rw [← Fintype.sum_prod_type']
          refine Fintype.sum_equiv (eProd.trans (Equiv.prodCongr (Equiv.refl _) ePG)) _ _ ?_
          intro i'
          have heq : ∀ i, ePG.symm (ePG fun j => (i' j).2) i = (i' i).2 := fun i => by
            rw [Equiv.symm_apply_apply]
          show (∏ i, A i (g i) (i' i)) * (W01.tmul PG).coeff i' =
            (∏ i, A i (g i) ((i' i).1, ePG.symm (ePG fun j => (i' j).2) i)) *
              (W01.coeff (fun i => (i' i).1) * P.coeff (ePG fun j => (i' j).2))
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          exact congrArg (A i (g i)) (Prod.ext rfl (heq i).symm)
        rw [hsum1]
        have hW_exp : ∀ w : (i : Fin (m + 2)) → W01.idx i,
            W01.coeff w = ∑ s : Fin M, if (w 0).val = s.val ∧ (w 1).val = s.val then (1 : K) else 0 := by
          intro w
          show ∑ s : Fin M, ∏ i : Fin (m + 2),
              (if i ∈ s((0 : Fin (m + 2)), (1 : Fin (m + 2))) then
                (if (w i).val = s.val then (1 : K) else 0) else 1) = _
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
          have h0 : (0 : Fin (m + 2)) ∈ s((0 : Fin (m + 2)), (1 : Fin (m + 2))) := Sym2.mem_mk_left _ _
          have h1 : (1 : Fin (m + 2)) ∈ s((0 : Fin (m + 2)), (1 : Fin (m + 2))) := Sym2.mem_mk_right _ _
          have hrest : ∀ r : Fin m, (r.succ.succ : Fin (m + 2)) ∉ s((0 : Fin (m + 2)), (1 : Fin (m + 2))) := by
            intro r hm; rcases Sym2.mem_iff.1 hm with h | h <;> exact absurd (congrArg Fin.val h) (by simp)
          have hprod1 : ∏ r : Fin m, (if (r.succ.succ : Fin (m + 2)) ∈ s((0 : Fin (m + 2)), (1 : Fin (m + 2)))
              then (if (w r.succ.succ).val = s.val then (1 : K) else 0) else 1) = 1 :=
            Finset.prod_eq_one fun r _ => by rw [ite_eq_right (hrest r)]
          have h1s : Fin.succ (0 : Fin (m + 1)) = (1 : Fin (m + 2)) := rfl
          rw [h1s, ite_eq_left h0, ite_eq_left h1, hprod1, mul_one]
          by_cases hw0 : (w 0).val = s.val <;> by_cases hw1 : (w 1).val = s.val <;> simp [hw0, hw1]
        let ws : Fin M → (i : Fin (m + 2)) → W01.idx i :=
          fun s i => if h : i ∈ s((0 : Fin (m + 2)), (1 : Fin (m + 2))) then
            Fin.cast (by simp [h]) s else ⟨0, by simp [h]⟩
        have hws_val : ∀ (s : Fin M) (i : Fin (m + 2)),
            (ws s i).val = if i ∈ s((0 : Fin (m + 2)), (1 : Fin (m + 2))) then s.val else 0 := by
          intro s i
          change (if h : i ∈ s((0 : Fin (m + 2)), (1 : Fin (m + 2))) then
            (Fin.cast (by simp [h]) s : Fin (if i ∈ s((0 : Fin (m + 2)), (1 : Fin (m + 2))) then M else 1))
            else ⟨0, by simp [h]⟩).val = _
          by_cases hi : i ∈ s((0 : Fin (m + 2)), (1 : Fin (m + 2)))
          · rw [dite_eq_left hi, Fin.val_cast, ite_eq_left hi]
          · rw [dite_eq_right hi]; show (0 : ℕ) = _; rw [ite_eq_right hi]
        have hws_uniq : ∀ (s : Fin M) (w : (i : Fin (m + 2)) → W01.idx i),
            ((w 0).val = s.val ∧ (w 1).val = s.val) ↔ w = ws s := by
          intro s w
          constructor
          · rintro ⟨h0, h1⟩
            funext i
            refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun r => ?_) j) i
            · exact Fin.ext (h0.trans (by rw [hws_val, ite_eq_left (Sym2.mem_mk_left _ _)]))
            · have h1s : Fin.succ (0 : Fin (m + 1)) = (1 : Fin (m + 2)) := rfl
              rw [h1s]
              exact Fin.ext (h1.trans (by rw [hws_val, ite_eq_left (Sym2.mem_mk_right _ _)]))
            · have hnot : (r.succ.succ : Fin (m + 2)) ∉ s((0 : Fin (m + 2)), (1 : Fin (m + 2))) := by
                intro hm; rcases Sym2.mem_iff.1 hm with h | h <;> exact absurd (congrArg Fin.val h) (by simp)
              have hval1 : (w r.succ.succ).val < 1 := by
                have := (w r.succ.succ).isLt; simpa [hnot] using this
              have hw0 : (w r.succ.succ).val = 0 := by omega
              exact Fin.ext (hw0.trans (by rw [hws_val, ite_eq_right hnot]))
          · rintro rfl
            exact ⟨by rw [hws_val, ite_eq_left (Sym2.mem_mk_left _ _)],
              by rw [hws_val, ite_eq_left (Sym2.mem_mk_right _ _)]⟩
        have hsum2 : ∑ w : (i : Fin (m + 2)) → W01.idx i, ∑ p : (j : Fin (m + 1)) → P.idx j,
              (∏ i, A i (g i) (w i, (ePG.symm p) i)) * (W01.coeff w * P.coeff p) =
            ∑ s : Fin M, ∑ p : (j : Fin (m + 1)) → P.idx j,
              (∏ i, A i (g i) (ws s i, (ePG.symm p) i)) * P.coeff p := by
          have hW_exp' : ∀ w : (i : Fin (m + 2)) → W01.idx i,
              W01.coeff w = ∑ s : Fin M, if w = ws s then (1 : K) else 0 := fun w => by
            rw [hW_exp w]
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases h : w = ws s
            · rw [ite_eq_left ((hws_uniq s w).2 h), ite_eq_left h]
            · rw [ite_eq_right (fun hw => h ((hws_uniq s w).1 hw)), ite_eq_right h]
          have hterm_w : ∀ w p, (∏ i, A i (g i) (w i, (ePG.symm p) i)) * (W01.coeff w * P.coeff p) =
              ∑ s : Fin M, (∏ i, A i (g i) (w i, (ePG.symm p) i)) * ((if w = ws s then (1 : K) else 0) * P.coeff p) :=
            fun w p => by rw [hW_exp' w, Finset.sum_mul, Finset.mul_sum]
          simp_rw [hterm_w]
          rw [Finset.sum_comm]
          have hsw : ∀ p : (j : Fin (m + 1)) → P.idx j,
              ∑ w : (i : Fin (m + 2)) → W01.idx i, ∑ s : Fin M,
                (∏ i, A i (g i) (w i, (ePG.symm p) i)) * ((if w = ws s then (1 : K) else 0) * P.coeff p) =
              ∑ s : Fin M, (∏ i, A i (g i) (ws s i, (ePG.symm p) i)) * P.coeff p := by
            intro p
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_eq_single (ws s)]
            · simp
            · intro w _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [Finset.sum_congr rfl fun p _ => hsw p, Finset.sum_comm]
        rw [hsum2]
        have hterm_s : ∀ s : Fin M,
            ∑ p : (j : Fin (m + 1)) → P.idx j,
              (∏ i, A i (g i) (ws s i, (ePG.symm p) i)) * P.coeff p =
            if h : s.val < ρ then
              B (g 0) ⟨s.val, h⟩ * ∑ a' : T.idx 0, L ⟨s.val, h⟩ a' * T.coeff (Function.update g 0 a')
            else 0 := by
          intro s
          have hws0 : (ws s 0).val = s.val := by
            rw [hws_val, ite_eq_left (Sym2.mem_mk_left _ _)]
          have hws1 : (ws s 1).val = s.val := by
            rw [hws_val, ite_eq_left (Sym2.mem_mk_right _ _)]
          by_cases hs : s.val < ρ
          · rw [dite_eq_left hs]
            let β : Fin ρ := ⟨s.val, hs⟩
            let g' : (j : Fin (m + 1)) → T'.idx j := Fin.cases (β, g 1) (fun r => g r.succ.succ)
            have hprod_p : ∀ p : (j : Fin (m + 1)) → P.idx j,
                (∏ i : Fin (m + 2), A i (g i) (ws s i, (ePG.symm p) i)) =
                B (g 0) β * ∏ j : Fin (m + 1), A' j (g' j) (p j) := by
              intro p
              rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
              have h1s : Fin.succ (0 : Fin (m + 1)) = (1 : Fin (m + 2)) := rfl
              have hA0 : A 0 (g 0) (ws s 0, (ePG.symm p) 0) = B (g 0) β := by
                show (if h : (ws s 0).val < ρ then B (g 0) ⟨(ws s 0).val, h⟩ else 0) = B (g 0) β
                rw [dite_eq_left (by rw [hws0]; exact hs)]
                exact congrArg (B (g 0)) (Fin.ext hws0)
              have hA1 : A 1 (g 1) (ws s 1, (ePG.symm p) 1) = A' 0 (g' 0) (p 0) := by
                show (if h : (ws s 1).val < ρ then A' 0 (⟨(ws s 1).val, h⟩, g 1) ((ePG.symm p) (Fin.succ 0) ⟨0, rfl⟩) else 0) =
                  A' 0 (β, g 1) (p 0)
                rw [dite_eq_left (by rw [hws1]; exact hs)]
                have hβ : (⟨(ws s 1).val, by rw [hws1]; exact hs⟩ : Fin ρ) = β := Fin.ext hws1
                rw [hβ]; rfl
              have hAr : ∀ r : Fin m, A r.succ.succ (g r.succ.succ)
                  (ws s r.succ.succ, (ePG.symm p) r.succ.succ) = A' r.succ (g' r.succ) (p r.succ) := by
                intro r; rfl
              rw [h1s, hA0, hA1, Finset.prod_congr rfl fun r _ => hAr r]
            simp_rw [hprod_p, mul_assoc, ← Finset.mul_sum]
            have hT'g : T'.coeff g' = ∑ p : (j : Fin (m + 1)) → P.idx j,
                (∏ j : Fin (m + 1), A' j (g' j) (p j)) * P.coeff p := hA' g'
            rw [← hT'g]
            congr 1
            show ∑ a' : T.idx 0, L β a' * T.coeff (consIdx a' g') = _
            refine Finset.sum_congr rfl fun a' _ => ?_
            congr 2
            funext i
            refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun r => ?_) j) i
            · simp [consIdx, Function.update]
            · show g 1 = Function.update g 0 a' (Fin.succ 0)
              rw [Function.update_of_ne (Fin.succ_ne_zero _)]; rfl
            · show g r.succ.succ = Function.update g 0 a' r.succ.succ
              rw [Function.update_of_ne (Fin.succ_ne_zero _)]
          · rw [dite_eq_right hs]
            refine Finset.sum_eq_zero fun p _ => ?_
            rw [Fin.prod_univ_succ]
            have hA0 : A 0 (g 0) (ws s 0, (ePG.symm p) 0) = 0 := by
              show (if h : (ws s 0).val < ρ then B (g 0) ⟨(ws s 0).val, h⟩ else 0) = 0
              rw [dite_eq_right (by rw [hws0]; exact hs)]
            rw [hA0, zero_mul, zero_mul]
        rw [Finset.sum_congr rfl fun s _ => hterm_s s]
        have hsum_ρ : ∑ s : Fin M, (if h : s.val < ρ then
              B (g 0) ⟨s.val, h⟩ * ∑ a' : T.idx 0, L ⟨s.val, h⟩ a' * T.coeff (Function.update g 0 a')
            else 0) =
            ∑ β : Fin ρ, B (g 0) β * ∑ a' : T.idx 0, L β a' * T.coeff (Function.update g 0 a') := by
          have hfilt : ∑ s : Fin M, (if h : s.val < ρ then
                B (g 0) ⟨s.val, h⟩ * ∑ a' : T.idx 0, L ⟨s.val, h⟩ a' * T.coeff (Function.update g 0 a')
              else 0) =
              ∑ s ∈ Finset.univ.filter (fun s : Fin M => s.val < ρ),
                (if h : s.val < ρ then
                  B (g 0) ⟨s.val, h⟩ * ∑ a' : T.idx 0, L ⟨s.val, h⟩ a' * T.coeff (Function.update g 0 a')
                else 0) := by
            refine (Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs => ?_).symm
            have hnot : ¬ s.val < ρ := fun h => hs (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
            rw [dite_eq_right hnot]
          rw [hfilt]
          refine Finset.sum_nbij' (fun s => if h : s.val < ρ then ⟨s.val, h⟩ else ⟨0, hρpos⟩)
            (fun β => ⟨β.val, lt_of_lt_of_le β.isLt hρM⟩) ?_ ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro β _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, β.isLt⟩
          · intro s hs; have h := (Finset.mem_filter.1 hs).2; rw [dite_eq_left h]
          · intro β _; rw [dite_eq_left β.isLt]
          · intro s hs; have h := (Finset.mem_filter.1 hs).2; rw [dite_eq_left h, dite_eq_left h]
        rw [hsum_ρ]
        have hre : ∑ β : Fin ρ, B (g 0) β * ∑ a' : T.idx 0, L β a' * T.coeff (Function.update g 0 a') =
            ∑ a' : T.idx 0, (B * L) (g 0) a' * T.coeff (Function.update g 0 a') := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ => by ring
        rw [hre, hfix g (g 0), Function.update_eq_self]
      exact le_trans' hstep (tmul_mono (le_refl' _) (group_pathWires_le (Fin.succ_injective (m + 1)) M m id))

/-- Transport `tensor_train_le` to `embedLeft T` along any permutation `ρ : Equiv.Perm (Fin (m + 1))`. -/
theorem embedLeft_le_pathWires {K : Type u} [Field K] {m : ℕ} (T : Tensor K (Fin (m + 1)))
    (ρ : Equiv.Perm (Fin (m + 1))) :
    embedLeft T ≤ pathWires m ((Sum.inl : Fin (m + 1) → Fin (m + 1) ⊕ Fin 2) ∘ ρ) (maxFlatRank T) := by
  classical
  set Tρ : Tensor K (Fin (m + 1)) := T.group ρ.symm with hTρdef
  have hflat_ρ : ∀ r : Fin (m + 1),
      Tρ.flatRank (Finset.univ.filter fun j : Fin (m + 1) => j.val ≤ r.val) ≤ maxFlatRank T := by
    intro r
    set A' : Finset (Fin (m + 1)) := Finset.univ.filter fun j : Fin (m + 1) => j.val ≤ r.val
    set A : Finset (Fin (m + 1)) := A'.image ρ
    have hmem : ∀ i : Fin (m + 1), ρ.symm i ∈ A' ↔ i ∈ A := fun i => by
      simp only [A, Finset.mem_image]
      exact ⟨fun h => ⟨ρ.symm i, h, Equiv.apply_symm_apply ρ i⟩,
             fun ⟨j, hj, hji⟩ => by rw [← hji, Equiv.symm_apply_apply]; exact hj⟩
    let rMap : ((j : A') → Tρ.idx j.1) → ((i : A) → T.idx i.1) :=
      fun u i => u ⟨ρ.symm i.1, (hmem i.1).2 i.2⟩ ⟨i.1, rfl⟩
    let cMap : ((j : {j // j ∉ A'}) → Tρ.idx j.1) → ((i : {i // i ∉ A}) → T.idx i.1) :=
      fun v i => v ⟨ρ.symm i.1, fun h => i.2 ((hmem i.1).1 h)⟩ ⟨i.1, rfl⟩
    have hsub : Tρ.flatten A' = (T.flatten A).submatrix rMap cMap := by
      ext u v
      show T.coeff _ = T.coeff _
      congr 1; funext i
      by_cases hi : i ∈ A
      · have hi' : ρ.symm i ∈ A' := (hmem i).2 hi
        simp only [dite_eq_left hi, dite_eq_left hi', rMap]
      · have hi' : ρ.symm i ∉ A' := fun h => hi ((hmem i).1 h)
        simp only [dite_eq_right hi, dite_eq_right hi', cMap]
    unfold Tensor.flatRank
    rw [hsub]
    exact (Matrix.rank_submatrix_le (T.flatten A) rMap cMap).trans (flatRank_le_maxFlatRank T A)
  have hTρ_le : Tρ ≤ pathWires m id (maxFlatRank T) := tensor_train_le (maxFlatRank T) m Tρ hflat_ρ
  let f : Fin (m + 1) → Fin (m + 1) ⊕ Fin 2 := Sum.inl ∘ ρ
  have hf : Function.Injective f := Sum.inl_injective.comp ρ.injective
  have hgrp : Tρ.group f ≤ pathWires m f (maxFlatRank T) :=
    le_trans' (group_mono hTρ_le f) (group_pathWires_le hf (maxFlatRank T) m id)
  have hemb : embedLeft T ≤ Tρ.group f := by
    let mp : ∀ (s : Fin (m + 1) ⊕ Fin 2), (embedLeft T).idx s → (Tρ.group f).idx s :=
      fun s => match s with
        | Sum.inl i => fun a j l =>
            cast (congrArg T.idx (by
              have h1 : ρ j.1 = i := Sum.inl.inj j.2
              have h2 : ρ.symm l.1 = j.1 := l.2
              exact h1.symm.trans ((congrArg ρ h2).symm.trans (Equiv.apply_symm_apply ρ l.1)))) a
        | Sum.inr _ => fun _ j => absurd j.2 (by simp [f])
    refine le_of_maps (X := embedLeft T) (Y := Tρ.group f) mp (fun g => ?_)
    show T.coeff (fun i => g (Sum.inl i)) =
      T.coeff (fun i => mp (Sum.inl (ρ (ρ.symm i))) (g (Sum.inl (ρ (ρ.symm i))))
        ⟨ρ.symm i, rfl⟩ ⟨i, rfl⟩)
    congr 1; funext i
    simp only [mp]
    have he : ρ (ρ.symm i) = i := Equiv.apply_symm_apply ρ i
    generalize_proofs pf
    revert pf; rw [he]; intro _; rfl
  exact le_trans' hemb hgrp

/-! ### Kronecker-flattening lower bound (`q · M(T) ≤ R̃(T ⊗ E_q)`) -/

/-- For any `k`-tensor `T` and `q : ℕ`, `q · M(T) ≤ R̃(T ⊗ E_q)`. -/
theorem kronecker_flatRank_le {K : Type u} [Field K] {k : ℕ} (T : Tensor K (Fin k)) (q : ℕ) :
    ((q * maxFlatRank T : ℕ) : ℝ) ≤ (stabTensor T q).asymptoticRank := by
  classical
  obtain ⟨A, hA⟩ := exists_flatRank_eq_maxFlatRank T
  set M := maxFlatRank T with hMdef
  set A' : Finset (Fin k ⊕ Fin 2) := A.image Sum.inl ∪ {Sum.inr 0}
  have hmem_inl : ∀ j : Fin k, Sum.inl j ∈ A' ↔ j ∈ A := fun j => by simp [A']
  have hmem_inr0 : (Sum.inr 0 : Fin k ⊕ Fin 2) ∈ A' := by simp [A']
  have hmem_inr1 : (Sum.inr 1 : Fin k ⊕ Fin 2) ∉ A' := by simp [A']
  obtain ⟨a, b, hN⟩ := exists_isUnit_submatrix (T.flatten A)
  set N := (T.flatten A).submatrix a b with hNdef
  have hNinv : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N ((Matrix.isUnit_iff_isUnit_det N).1 hN)
  let row : Fin (T.flatten A).rank × Fin q → ((u : A') → (stabTensor T q).idx u.1) :=
    fun ⟨α, s⟩ u => match u with
      | ⟨Sum.inl j, hj⟩ => (a α ⟨j, (hmem_inl j).1 hj⟩,
          (⟨0, by simp⟩ : Fin (if (Sum.inl j : Fin k ⊕ Fin 2) ∈ s(Sum.inr 0, Sum.inr 1) then q else 1)))
      | ⟨Sum.inr 0, _⟩ => ((⟨0, Nat.zero_lt_one⟩ : Fin 1),
          Fin.cast (by simp) s)
      | ⟨Sum.inr 1, h⟩ => absurd h hmem_inr1
  let col : Fin (T.flatten A).rank × Fin q → ((u : {u : Fin k ⊕ Fin 2 // u ∉ A'}) → (stabTensor T q).idx u.1) :=
    fun ⟨β, t⟩ u => match u with
      | ⟨Sum.inl j, hj⟩ => (b β ⟨j, fun hm => hj ((hmem_inl j).2 hm)⟩,
          (⟨0, by simp⟩ : Fin (if (Sum.inl j : Fin k ⊕ Fin 2) ∈ s(Sum.inr 0, Sum.inr 1) then q else 1)))
      | ⟨Sum.inr 0, h⟩ => absurd hmem_inr0 h
      | ⟨Sum.inr 1, _⟩ => ((⟨0, Nat.zero_lt_one⟩ : Fin 1),
          Fin.cast (by simp) t)
  set Kron : Matrix (Fin (T.flatten A).rank × Fin q) (Fin (T.flatten A).rank × Fin q) K :=
    ((stabTensor T q).flatten A').submatrix row col
  have hKron_entry : ∀ (α β : Fin (T.flatten A).rank) (s t : Fin q),
      Kron (α, s) (β, t) = N α β * (if s = t then 1 else 0) := by
    intro α β s t
    let g : (u : Fin k ⊕ Fin 2) → (embedLeft T).idx u × (rankQMatRight K k q).idx u :=
      fun u => if h : u ∈ A' then row (α, s) ⟨u, h⟩ else col (β, t) ⟨u, h⟩
    show (embedLeft T).coeff (fun u => (g u).1) * (rankQMatRight K k q).coeff (fun u => (g u).2) = _
    have hT_eq : (embedLeft T).coeff (fun u => (g u).1) = N α β := by
      show T.coeff _ = T.coeff _
      congr 1; funext j
      by_cases hj : j ∈ A
      · have hj' : Sum.inl j ∈ A' := (hmem_inl j).2 hj
        have hg1 : g (Sum.inl j) = row (α, s) ⟨Sum.inl j, hj'⟩ := dite_eq_left hj'
        have hr : (row (α, s) ⟨Sum.inl j, hj'⟩).1 = a α ⟨j, hj⟩ := rfl
        have hd : (if h : j ∈ A then a α ⟨j, h⟩ else b β ⟨j, h⟩) = a α ⟨j, hj⟩ := dite_eq_left hj
        exact ((congrArg Prod.fst hg1).trans hr).trans hd.symm
      · have hj' : Sum.inl j ∉ A' := fun hm => hj ((hmem_inl j).1 hm)
        have hg1 : g (Sum.inl j) = col (β, t) ⟨Sum.inl j, hj'⟩ := dite_eq_right hj'
        have hc : (col (β, t) ⟨Sum.inl j, hj'⟩).1 = b β ⟨j, hj⟩ := rfl
        have hd : (if h : j ∈ A then a α ⟨j, h⟩ else b β ⟨j, h⟩) = b β ⟨j, hj⟩ := dite_eq_right hj
        exact ((congrArg Prod.fst hg1).trans hc).trans hd.symm
    have hE_eq : (rankQMatRight K k q).coeff (fun u => (g u).2) = if s = t then 1 else 0 := by
      show ∑ r : Fin q, ∏ u : Fin k ⊕ Fin 2, _ = _
      have hprod : ∀ r : Fin q, ∏ u : Fin k ⊕ Fin 2,
          (if u ∈ s((Sum.inr 0 : Fin k ⊕ Fin 2), Sum.inr 1) then
            (if ((g u).2 : Fin _).val = r.val then (1 : K) else 0)
          else 1) = (if s.val = r.val then (1 : K) else 0) * (if t.val = r.val then 1 else 0) := by
        intro r
        rw [Fintype.prod_sum_type, Fin.prod_univ_two]
        have hinl : ∏ j : Fin k, (if (Sum.inl j : Fin k ⊕ Fin 2) ∈ s(Sum.inr 0, Sum.inr 1) then
            (if ((g (Sum.inl j)).2 : Fin _).val = r.val then (1 : K) else 0) else (1 : K)) = 1 :=
          Finset.prod_eq_one fun j _ => by simp
        rw [hinl, one_mul]
        have h0m : (Sum.inr 0 : Fin k ⊕ Fin 2) ∈ s(Sum.inr 0, Sum.inr 1) := Sym2.mem_mk_left _ _
        have h1m : (Sum.inr 1 : Fin k ⊕ Fin 2) ∈ s(Sum.inr 0, Sum.inr 1) := Sym2.mem_mk_right _ _
        have hg0 : ((g (Sum.inr 0)).2 : Fin _).val = s.val := by
          have h0g : g (Sum.inr 0) = row (α, s) ⟨Sum.inr 0, hmem_inr0⟩ := dite_eq_left hmem_inr0
          have h0r : ((row (α, s) ⟨Sum.inr 0, hmem_inr0⟩).2 : Fin _).val = s.val := rfl
          exact (congrArg (fun x : Fin 1 × Fin (if (Sum.inr 0 : Fin k ⊕ Fin 2) ∈ s(Sum.inr 0, Sum.inr 1) then q else 1) => x.2.val) h0g).trans h0r
        have hg1 : ((g (Sum.inr 1)).2 : Fin _).val = t.val := by
          have h1g : g (Sum.inr 1) = col (β, t) ⟨Sum.inr 1, hmem_inr1⟩ := dite_eq_right hmem_inr1
          have h1c : ((col (β, t) ⟨Sum.inr 1, hmem_inr1⟩).2 : Fin _).val = t.val := rfl
          exact (congrArg (fun x : Fin 1 × Fin (if (Sum.inr 1 : Fin k ⊕ Fin 2) ∈ s(Sum.inr 0, Sum.inr 1) then q else 1) => x.2.val) h1g).trans h1c
        rw [ite_eq_left h0m, ite_eq_left h1m, hg0, hg1]
      rw [Finset.sum_congr rfl fun r _ => hprod r, Finset.sum_eq_single s]
      · simp [Fin.ext_iff, eq_comm]
      · intro r _ hrs; have hne : s.val ≠ r.val := fun h => hrs (Fin.ext h.symm); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hT_eq, hE_eq]
  let KronInv : Matrix (Fin (T.flatten A).rank × Fin q) (Fin (T.flatten A).rank × Fin q) K :=
    fun ⟨α, s⟩ ⟨β, t⟩ => N⁻¹ α β * (if s = t then 1 else 0)
  have hKron_inv : Kron * KronInv = 1 := by
    ext ⟨α, s⟩ ⟨γ, u⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h1 : ∀ β : Fin (T.flatten A).rank,
        ∑ t : Fin q, Kron (α, s) (β, t) * KronInv (β, t) (γ, u) =
        N α β * N⁻¹ β γ * (if s = u then 1 else 0) := by
      intro β
      rw [Finset.sum_eq_single s]
      · rw [hKron_entry]; dsimp only [KronInv]; simp
      · intro t _ hts; rw [hKron_entry, ite_eq_right (Ne.symm hts), mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun β _ => h1 β, ← Finset.sum_mul, ← Matrix.mul_apply, hNinv,
      Matrix.one_apply, Matrix.one_apply]
    by_cases hαγ : α = γ <;> by_cases hsu : s = u <;> simp [hαγ, hsu]
  have hKron_unit : IsUnit Kron :=
    (Matrix.isUnit_iff_isUnit_det Kron).2
      (isUnit_iff_exists_inv.2 ⟨KronInv.det, by rw [← Matrix.det_mul, hKron_inv, Matrix.det_one]⟩)
  have hKron_rank : Kron.rank = (T.flatten A).rank * q := by
    have h1 : Kron.rank = Fintype.card (Fin (T.flatten A).rank × Fin q) :=
      Matrix.rank_of_isUnit Kron hKron_unit
    rw [h1, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hflat_ge : q * M ≤ (stabTensor T q).flatRank A' := by
    have h1 := Matrix.rank_submatrix_le ((stabTensor T q).flatten A') row col
    change Kron.rank ≤ (stabTensor T q).flatRank A' at h1
    have hA' : (T.flatten A).rank = M := hA
    rw [hKron_rank, hA', mul_comm] at h1
    exact h1
  have : Nonempty (Fin k ⊕ Fin 2) := ⟨Sum.inr 0⟩
  exact (by exact_mod_cast hflat_ge : ((q * M : ℕ) : ℝ) ≤ ((stabTensor T q).flatRank A' : ℝ)).trans
    (flatRank_le_asymptoticRank (stabTensor T q) A')

/-! ### Proposition 7.11 (`prop:stab`): Matrix stabilization rate -/

/-- **Proposition 7.11 (`prop:stab`)**: assuming `(H1)` (at `K` and `AlgebraicClosure K`), `(H2)`,
`(H3)`, `(H5)`, `(H6)`, `(H9)` and `(H10)` (without `H_zhou`), let `T ≠ 0` be a `k`-tensor (`k ≥ 2`)
over `K` with `M = maxFlatRank T ≥ 2`, and let `q : ℕ` satisfy `log₂ q ≥ 12.4 k log₂ M`.  Then
`0 ≤ log₂ (R̃(T ⊗ E_q) / (q M)) ≤ 3.1 k² (log₂ M)² / log₂ q`. -/
theorem prop711_stab (K : Type u) [Field K] (hcalc : H_calc K)
    (hcalcK : H_calc (AlgebraicClosure K)) (hlim : H_limits K)
    (hfield : H_field K (AlgebraicClosure K)) (hgeod : H_geod K) (hcat : H_cat K)
    (hpatch : H_patch K) (htri : H_tripod (AlgebraicClosure K))
    {k : ℕ} (hk : 2 ≤ k) (T : Tensor K (Fin k)) (_hT : T.Nonzero)
    (hM2 : 2 ≤ maxFlatRank T) {q : ℕ}
    (hq_cond : (124 / 10 : ℝ) * (k : ℝ) * Real.logb 2 (maxFlatRank T : ℝ) ≤ Real.logb 2 (q : ℝ)) :
    let M := maxFlatRank T
    0 ≤ Real.logb 2 ((stabTensor T q).asymptoticRank / ((q : ℝ) * (M : ℝ))) ∧
      Real.logb 2 ((stabTensor T q).asymptoticRank / ((q : ℝ) * (M : ℝ))) ≤
        (31 / 10 : ℝ) * (k : ℝ) ^ 2 * Real.logb 2 (M : ℝ) ^ 2 / Real.logb 2 (q : ℝ) := by
  intro M
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlogM : 1 ≤ Real.logb 2 (M : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast hM2)
  have hkpos : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogq_pos : 0 < Real.logb 2 (q : ℝ) := by
    have h1 : (2 : ℝ) ≤ (k : ℝ) * Real.logb 2 (M : ℝ) := by nlinarith
    have h2 : (124 / 10 : ℝ) * (k : ℝ) * Real.logb 2 (M : ℝ) ≤ Real.logb 2 (q : ℝ) := hq_cond
    linarith
  have hq2 : 2 ≤ q := by
    by_contra hlt
    have hq_le1 : q = 0 ∨ q = 1 := by omega
    rcases hq_le1 with rfl | rfl
    · simp at hlogq_pos
    · simp at hlogq_pos
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  -- lower bound: `q * M ≤ R̃(T ⊗ E_q)`
  have hlo : (q : ℝ) * (M : ℝ) ≤ (stabTensor T q).asymptoticRank := by
    have h := kronecker_flatRank_le T q
    push_cast at h; exact h
  have hlo0 : 0 ≤ Real.logb 2 ((stabTensor T q).asymptoticRank / ((q : ℝ) * (M : ℝ))) :=
    Real.logb_nonneg one_lt_two ((one_le_div (mul_pos hqpos hMpos)).2 hlo)
  refine ⟨hlo0, ?_⟩
  -- upper bound via Strassen duality on `Fin k ⊕ Fin 2`
  have hcard : 2 ≤ Fintype.card (Fin k ⊕ Fin 2) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  obtain ⟨⟨F, hF_eq⟩, -⟩ := strassenDuality K (Fin k ⊕ Fin 2) hcard (stabTensor T q)
  dsimp only at hF_eq
  -- realize `F` in a Hadamard spectral space `(Y, P)`
  obtain ⟨Q, _, PQ, π, -, hπd, hπp⟩ := hcalc.2.2.2 (Fin k ⊕ Fin 2) F
  obtain ⟨Y, _, P, e, hYc, hYu, he, hep⟩ := hgeod.1 Q PQ
  have hHad : IsHadamard Y := ⟨hcat Y ⟨P⟩ hYc hYu.1, hYc⟩
  set x : Fin k ⊕ Fin 2 → Y := fun u => e (π u)
  have hdx : ∀ u v, dist (x u) (x v) = F.d u v := fun u v => by rw [he.dist_eq, hπd]
  have hpx : ∀ S : Tensor K (Fin k ⊕ Fin 2), S.Nonzero → P.price S x = Real.logb 2 (F S : ℝ) := by
    intro S hS
    have h1 := hep (Fin k ⊕ Fin 2) S hS π
    have h2 := hπp (Fin k ⊕ Fin 2) S hS id
    show P.price S (e ∘ π) = _
    rw [h1, show π = π ∘ id from rfl, h2, SpectralPoint.priceAt, SpectralPoint.price,
      spectralPoint_group_id_eq]
  have hδ3 : ∀ u v w : Fin k ⊕ Fin 2, δ3 P ![x u, x v, x w] ≤ 1 := by
    intro u v w
    have heq : ![x u, x v, x w] = x ∘ ![u, v, w] := by funext l; fin_cases l <;> rfl
    show P.price (Tensor.unit 2 : Tensor K (Fin 3)) ![x u, x v, x w] ≤ 1
    have h1 := hep (Fin 3) (Tensor.unit 2) (unit2_nonzero K) (π ∘ ![u, v, w])
    have h2 := hπp (Fin 3) (Tensor.unit 2) (unit2_nonzero K) ![u, v, w]
    rw [heq]
    show P.price (Tensor.unit 2) (e ∘ (π ∘ ![u, v, w])) ≤ 1
    rw [h1, h2, SpectralPoint.priceAt, SpectralPoint.price]
    have hle : (F ((Tensor.unit 2 : Tensor K (Fin 3)).group ![u, v, w]) : ℝ) ≤ 2 := by
      have h' := F.mono' _ _ (group_unit_le_unit (K := K) ![u, v, w] 2)
      have h2' : (F (Tensor.unit 2 : Tensor K (Fin k ⊕ Fin 2)) : ℝ) = 2 := by
        have := F.map_unit' 2; exact_mod_cast this
      have h3' : ((F ((Tensor.unit 2 : Tensor K (Fin 3)).group ![u, v, w]) : NNReal) : ℝ) ≤
          ((F (Tensor.unit 2 : Tensor K (Fin k ⊕ Fin 2)) : NNReal) : ℝ) := by exact_mod_cast h'
      linarith
    rcases eq_or_lt_of_le (NNReal.coe_nonneg (F ((Tensor.unit 2 : Tensor K (Fin 3)).group ![u, v, w])))
      with h0 | hpos
    · rw [← h0, Real.logb_zero]; norm_num
    · calc Real.logb 2 _ ≤ Real.logb 2 2 := Real.logb_le_logb_of_le one_lt_two hpos hle
        _ = 1 := Real.logb_self_eq_one one_lt_two
  set A := x (Sum.inr 0)
  set B := x (Sum.inr 1)
  set D := dist A B
  set η := 1 - D
  have hD1 : D ≤ 1 := (Euclid.dist_le_delta3 P ![A, B, B] 0 1).trans (hδ3 (Sum.inr 0) (Sum.inr 1) (Sum.inr 1))
  have hη0 : 0 ≤ η := by linarith
  choose π_pt hπseg hπnear using fun i : Fin k => exists_nearest_on_geodSeg hHad A B (x (Sum.inl i))
  set σ : Fin k → ℝ := fun i => dist A (π_pt i)
  set y : Fin k → ℝ := fun i => dist (π_pt i) (x (Sum.inl i))
  have hσ_le : ∀ i, σ i ≤ D := fun i => by
    have := dist_add_of_mem_geodSeg (hπseg i); linarith [dist_nonneg (x := π_pt i) (y := B)]
  have hy_bound : ∀ i : Fin k, y i ≤ 2 * η / g0 + Real.sqrt (η / g0) := by
    intro i
    have hqh := quadratic_height hcalc hcalcK hlim hfield hgeod hcat hpatch htri P hHad
      ![A, B, x (Sum.inl i)] (hπseg i) (hπnear i)
    have h1 : D + g0 * y i ^ 2 / (D + 2 * y i) ≤ 1 :=
      (hqh.1.trans hqh.2).trans (hδ3 (Sum.inr 0) (Sum.inr 1) (Sum.inl i))
    have hden : 0 ≤ D + 2 * y i := by
      linarith [dist_nonneg (x := A) (y := B), dist_nonneg (x := π_pt i) (y := x (Sum.inl i))]
    have hsq : g0 * y i ^ 2 ≤ η * (1 + 2 * y i) := by
      rcases eq_or_lt_of_le hden with h0 | hpos
      · have hy0 : y i = 0 := by
          linarith [dist_nonneg (x := A) (y := B), dist_nonneg (x := π_pt i) (y := x (Sum.inl i))]
        rw [hy0]; norm_num; positivity
      · have h2 : g0 * y i ^ 2 / (D + 2 * y i) ≤ η := by linarith
        rw [div_le_iff₀ hpos] at h2
        have h3 : η * (D + 2 * y i) ≤ η * (1 + 2 * y i) := mul_le_mul_of_nonneg_left (by linarith) hη0
        linarith
    have hcomp : (y i - η / g0) ^ 2 ≤ (η / g0 + Real.sqrt (η / g0)) ^ 2 := by
      have hrt : Real.sqrt (η / g0) ^ 2 = η / g0 := Real.sq_sqrt (div_nonneg hη0 g0_pos.le)
      have hdiv : y i ^ 2 - 2 * (η / g0) * y i ≤ η / g0 := by
        have h2 : g0 * (y i ^ 2 - 2 * (η / g0) * y i) ≤ g0 * (η / g0) := by
          have hg00 : g0 ≠ 0 := g0_pos.ne'
          have e1 : g0 * (y i ^ 2 - 2 * (η / g0) * y i) = g0 * y i ^ 2 - 2 * η * y i := by field_simp
          have e2 : g0 * (η / g0) = η := by field_simp
          rw [e1, e2]; linarith
        exact le_of_mul_le_mul_left h2 g0_pos
      have hnn : 0 ≤ 2 * (η / g0) * Real.sqrt (η / g0) := by have := g0_pos; positivity
      nlinarith
    have hle := le_of_sq_le_sq' (by have := g0_pos; positivity) hcomp
    have h2η : η / g0 + η / g0 = 2 * η / g0 := by ring
    linarith
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  set ρ : Equiv.Perm (Fin (m + 1)) := Tuple.sort σ
  have hmono : Monotone (σ ∘ ρ) := Tuple.monotone_sort σ
  have hpath_len : ∑ r : Fin m, dist (x (Sum.inl (ρ r.castSucc))) (x (Sum.inl (ρ r.succ))) ≤
      D + 2 * ∑ i : Fin (m + 1), y i := by
    have hγ := geodPath_spec (hHad.1.1 A B)
    have hU := cat0_uniquelyGeodesic Y hHad.1
    have hπ_eq : ∀ i, geodPath A B (σ i) = π_pt i := fun i =>
      eq_of_dist_add_eq hU hγ (dist_add_of_mem_geodSeg (hπseg i))
    have hstep : ∀ r : Fin m, dist (x (Sum.inl (ρ r.castSucc))) (x (Sum.inl (ρ r.succ))) ≤
        y (ρ r.castSucc) + (σ (ρ r.succ) - σ (ρ r.castSucc)) + y (ρ r.succ) := by
      intro r
      have h1 : dist (x (Sum.inl (ρ r.castSucc))) (x (Sum.inl (ρ r.succ))) ≤
          dist (x (Sum.inl (ρ r.castSucc))) (π_pt (ρ r.castSucc)) +
          dist (π_pt (ρ r.castSucc)) (π_pt (ρ r.succ)) +
          dist (π_pt (ρ r.succ)) (x (Sum.inl (ρ r.succ))) := by
        linarith [dist_triangle (x (Sum.inl (ρ r.castSucc))) (π_pt (ρ r.castSucc)) (x (Sum.inl (ρ r.succ))),
                  dist_triangle (π_pt (ρ r.castSucc)) (π_pt (ρ r.succ)) (x (Sum.inl (ρ r.succ)))]
      have hle : σ (ρ r.castSucc) ≤ σ (ρ r.succ) := hmono (Fin.castSucc_le_succ r)
      have h2 : dist (π_pt (ρ r.castSucc)) (π_pt (ρ r.succ)) = σ (ρ r.succ) - σ (ρ r.castSucc) := by
        rw [← hπ_eq, ← hπ_eq, hγ.2.2 _ ⟨dist_nonneg, hσ_le _⟩ _ ⟨dist_nonneg, hσ_le _⟩, abs_sub_comm]
        exact abs_of_nonneg (sub_nonneg.2 hle)
      rw [dist_comm (x (Sum.inl (ρ r.castSucc))) (π_pt (ρ r.castSucc)), h2] at h1
      exact h1
    have hsum_step := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hstep r
    simp only [Finset.sum_add_distrib] at hsum_step
    have htele : ∑ r : Fin m, (σ (ρ r.succ) - σ (ρ r.castSucc)) =
        σ (ρ (Fin.last m)) - σ (ρ 0) := by
      rw [Finset.sum_sub_distrib]
      have h1 := Fin.sum_univ_succ (f := fun i : Fin (m + 1) => σ (ρ i))
      have h2 := Fin.sum_univ_castSucc (f := fun i : Fin (m + 1) => σ (ρ i))
      linarith
    have htele_le : σ (ρ (Fin.last m)) - σ (ρ 0) ≤ D := by
      linarith [hσ_le (ρ (Fin.last m)), dist_nonneg (x := A) (y := π_pt (ρ 0))]
    have hy_cast : ∑ r : Fin m, y (ρ r.castSucc) ≤ ∑ i : Fin (m + 1), y i := by
      rw [← Equiv.sum_comp ρ y, Fin.sum_univ_castSucc]
      linarith [dist_nonneg (x := π_pt (ρ (Fin.last m))) (y := x (Sum.inl (ρ (Fin.last m))))]
    have hy_succ : ∑ r : Fin m, y (ρ r.succ) ≤ ∑ i : Fin (m + 1), y i := by
      rw [← Equiv.sum_comp ρ y, Fin.sum_univ_succ]
      linarith [dist_nonneg (x := π_pt (ρ 0)) (y := x (Sum.inl (ρ 0)))]
    linarith
  have hsum_y : ∑ i : Fin (m + 1), y i ≤ ((m + 1 : ℕ) : ℝ) * (2 * η / g0 + Real.sqrt (η / g0)) := by
    calc ∑ i : Fin (m + 1), y i ≤ ∑ _i : Fin (m + 1), (2 * η / g0 + Real.sqrt (η / g0)) :=
          Finset.sum_le_sum fun i _ => hy_bound i
      _ = ((m + 1 : ℕ) : ℝ) * (2 * η / g0 + Real.sqrt (η / g0)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hFT_le : Real.logb 2 (F (embedLeft T) : ℝ) ≤
      (D + 2 * ((m + 1 : ℕ) : ℝ) * (2 * η / g0 + Real.sqrt (η / g0))) * Real.logb 2 (M : ℝ) := by
    have htrain := embedLeft_le_pathWires T ρ
    have hFmono : (F (embedLeft T) : ℝ) ≤ (F (pathWires m ((Sum.inl : Fin (m + 1) → Fin (m + 1) ⊕ Fin 2) ∘ ρ) M) : ℝ) := by
      exact_mod_cast F.mono' _ _ htrain
    have hpath_log := logb_spectralPoint_pathWires_le hcalc F P x hdx hpx (by omega : 1 ≤ M) m
      ((Sum.inl : Fin (m + 1) → Fin (m + 1) ⊕ Fin 2) ∘ ρ)
    have hdx_sum : ∑ r : Fin m, F.d (((Sum.inl : Fin (m + 1) → Fin (m + 1) ⊕ Fin 2) ∘ ρ) r.castSucc)
          (((Sum.inl : Fin (m + 1) → Fin (m + 1) ⊕ Fin 2) ∘ ρ) r.succ) =
        ∑ r : Fin m, dist (x (Sum.inl (ρ r.castSucc))) (x (Sum.inl (ρ r.succ))) :=
      Finset.sum_congr rfl fun r _ => (hdx _ _).symm
    rw [hdx_sum] at hpath_log
    have h1 : Real.logb 2 (F (embedLeft T) : ℝ) ≤
        (∑ r : Fin m, dist (x (Sum.inl (ρ r.castSucc))) (x (Sum.inl (ρ r.succ)))) * Real.logb 2 (M : ℝ) := by
      rcases eq_or_lt_of_le (NNReal.coe_nonneg (F (embedLeft T))) with h0 | hpos
      · rw [← h0, Real.logb_zero]
        exact mul_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) (by linarith)
      · exact (Real.logb_le_logb_of_le one_lt_two hpos hFmono).trans hpath_log
    have hlen : ∑ r : Fin m, dist (x (Sum.inl (ρ r.castSucc))) (x (Sum.inl (ρ r.succ))) ≤
        D + 2 * ((m + 1 : ℕ) : ℝ) * (2 * η / g0 + Real.sqrt (η / g0)) := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hlen (by linarith))
  have hFE_le : Real.logb 2 (F (rankQMatRight K (m + 1) q) : ℝ) ≤ D * Real.logb 2 (q : ℝ) := by
    have h1 := logb_spectralPoint_wire_le hcalc F P x hdx hpx (Sum.inr 0) (Sum.inr 1) (by omega : 1 ≤ q)
    rwa [← hdx (Sum.inr 0) (Sum.inr 1)] at h1
  have hFstab_pos : 0 < (F (stabTensor T q) : ℝ) := by
    rw [hF_eq]; exact lt_of_lt_of_le (mul_pos hqpos hMpos) hlo
  have hFstab_mul : (F (stabTensor T q) : ℝ) =
      (F (embedLeft T) : ℝ) * (F (rankQMatRight K (m + 1) q) : ℝ) := by
    show ((F ((embedLeft T).tmul (rankQMatRight K (m + 1) q)) : NNReal) : ℝ) = _
    rw [F.map_tmul', NNReal.coe_mul]
  have hFT_pos : 0 < (F (embedLeft T) : ℝ) := by
    rcases eq_or_lt_of_le (NNReal.coe_nonneg (F (embedLeft T))) with h0 | hpos
    · exfalso; rw [hFstab_mul, ← h0, zero_mul] at hFstab_pos; exact lt_irrefl _ hFstab_pos
    · exact hpos
  have hFE_pos : 0 < (F (rankQMatRight K (m + 1) q) : ℝ) := by
    rcases eq_or_lt_of_le (NNReal.coe_nonneg (F (rankQMatRight K (m + 1) q))) with h0 | hpos
    · exfalso; rw [hFstab_mul, ← h0, mul_zero] at hFstab_pos; exact lt_irrefl _ hFstab_pos
    · exact hpos
  have hlog_div : Real.logb 2 ((stabTensor T q).asymptoticRank / ((q : ℝ) * (M : ℝ))) =
      Real.logb 2 (F (embedLeft T) : ℝ) + Real.logb 2 (F (rankQMatRight K (m + 1) q) : ℝ) -
        Real.logb 2 (q : ℝ) - Real.logb 2 (M : ℝ) := by
    rw [← hF_eq, Real.logb_div hFstab_pos.ne' (mul_pos hqpos hMpos).ne',
      hFstab_mul, Real.logb_mul hFT_pos.ne' hFE_pos.ne', Real.logb_mul hqpos.ne' hMpos.ne']
    ring
  rw [hlog_div]
  set kR : ℝ := ((m + 1 : ℕ) : ℝ)
  set lM : ℝ := Real.logb 2 (M : ℝ)
  set lq : ℝ := Real.logb 2 (q : ℝ)
  have h8g0 : 8 / g0 < 124 / 10 := by
    rw [div_lt_iff₀ g0_pos]; linarith [g0_bounds.1]
  have hq_ge8 : (8 / g0) * kR * lM ≤ lq := by
    have : (8 / g0) * (kR * lM) ≤ (124 / 10) * (kR * lM) :=
      mul_le_mul_of_nonneg_right h8g0.le (by positivity)
    linarith
  have hstep1 : Real.logb 2 (F (embedLeft T) : ℝ) + Real.logb 2 (F (rankQMatRight K (m + 1) q) : ℝ) -
      lq - lM ≤ 2 * kR * Real.sqrt (η / g0) * lM - (lq / 2) * η := by
    have hD_eq : D = 1 - η := by linarith
    have halg : (D + 2 * kR * (2 * η / g0 + Real.sqrt (η / g0))) * lM + D * lq - lq - lM =
        2 * kR * Real.sqrt (η / g0) * lM - η * (lq - (4 * kR / g0 - 1) * lM) := by
      rw [hD_eq]; ring
    have hcoef : lq / 2 ≤ lq - (4 * kR / g0 - 1) * lM := by
      have : (4 * kR / g0) * lM ≤ lq / 2 := by
        have h1 : (8 / g0) * kR * lM = 2 * ((4 * kR / g0) * lM) := by ring
        linarith
      linarith
    have hηmul : η * (lq / 2) ≤ η * (lq - (4 * kR / g0 - 1) * lM) :=
      mul_le_mul_of_nonneg_left hcoef hη0
    linarith
  have hquad : 2 * kR * Real.sqrt (η / g0) * lM - (lq / 2) * η ≤
      2 * kR ^ 2 * lM ^ 2 / (g0 * lq) := by
    have hrt : Real.sqrt (η / g0) ^ 2 = η / g0 := Real.sq_sqrt (div_nonneg hη0 g0_pos.le)
    have hid : 2 * kR ^ 2 * lM ^ 2 / (g0 * lq) - (2 * kR * Real.sqrt (η / g0) * lM - (lq / 2) * η) =
        (g0 * lq / 2) * (Real.sqrt (η / g0) - 2 * kR * lM / (g0 * lq)) ^ 2 := by
      have hg00 : g0 ≠ 0 := g0_pos.ne'
      have hlq0 : lq ≠ 0 := hlogq_pos.ne'
      have hexp : (Real.sqrt (η / g0) - 2 * kR * lM / (g0 * lq)) ^ 2 =
          η / g0 - 4 * kR * lM / (g0 * lq) * Real.sqrt (η / g0) +
            (2 * kR * lM / (g0 * lq)) ^ 2 := by
        rw [sub_sq, hrt]; ring
      rw [hexp]; field_simp; ring
    have hnn : 0 ≤ (g0 * lq / 2) * (Real.sqrt (η / g0) - 2 * kR * lM / (g0 * lq)) ^ 2 := by
      have := g0_pos; positivity
    linarith
  have h2g0 : 2 * kR ^ 2 * lM ^ 2 / (g0 * lq) ≤ (31 / 10 : ℝ) * kR ^ 2 * lM ^ 2 / lq := by
    have h1 : 2 / g0 < 31 / 10 := two_div_g0_lt
    have h2 : 2 * kR ^ 2 * lM ^ 2 / (g0 * lq) = (2 / g0) * (kR ^ 2 * lM ^ 2 / lq) := by ring
    have h3 : (31 / 10 : ℝ) * kR ^ 2 * lM ^ 2 / lq = (31 / 10) * (kR ^ 2 * lM ^ 2 / lq) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1.le (by positivity)
  linarith

end CapsetPaper.PartI.QH
