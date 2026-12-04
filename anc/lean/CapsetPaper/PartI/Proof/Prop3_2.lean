module

public import CapsetPaper.PartI.Proof.Pullback
public import CapsetPaper.PartI.Proof.Concise
public import CapsetPaper.PartI.Euclid.EuclidPoint
public import CapsetPaper.PartI.Euclid.Generic
public import CapsetPaper.PartI.Euclid.Outside
public import CapsetPaper.Tensor.Strassen.Laws

/-!
# Proposition 3.2 (star bound)

"By Lemma 2.1, `δ(x₁, x₂, x₃, p) = δ(x₁, x₂, x₃) = 1`.  So the prices at the four points define a
spectral point `F'` on four parties, with the fourth party at `p`, and `F'` extends `F` with
`d_{F'}(p, i) = d(p, xᵢ)`.  (If `p` coincides with a site, group the corresponding indices.)  By (H4),
`g_F(w) ≤ ∑ᵢ wᵢ d(p, xᵢ)` for every `w ∈ ℤ³_{≥0}`.  We may assume that `T` is concise in
`𝕜^{r₁} ⊗ 𝕜^{r₂} ⊗ 𝕜^{r₃}`.  For `m ≥ 1` the tensor `T^{⊗m}` lies in a subspace of `⊗ᵢ 𝕜^{2^{wᵢ}}`
with `wᵢ = ⌈m log rᵢ⌉`. … `m log F(T) ≤ g_F(w) ≤ ∑ᵢ ⌈m log rᵢ⌉ d(p, xᵢ)`.  Divide by `m` and let
`m → ∞`."

Lean: the four points are the finite set `S = {p, x₁, x₂, x₃}`; `F'` is the local-form spectral
point `F_S` pulled back along `Option (Fin 3) → S` (`pullbackPoint`, which groups coinciding
parties); conciseness is `exists_le_ofArray_localRank` (`T ≤ T'` of format `≤ (r₁, r₂, r₃)`), and
`T'^{⊗m}` is padded to the format `2^{wᵢ}` (`exists_le_ofArray`).
-/

@[expose] public section

namespace CapsetPaper.PartI

open Set CapsetPaper.Geom CapsetPaper.Tensor

universe u

variable {k : Type u} [Field k]

theorem spectralPoint_tpow {J : Type} [Fintype J] [DecidableEq J] (F : SpectralPoint k J)
    (T : Tensor k J) (m : ℕ) : F (T.tpow m) = F T ^ m := by
  induction m with
  | zero =>
    have h := tpow_zero' T
    rw [le_antisymm (F.mono' _ _ h.1) (F.mono' _ _ h.2), F.map_unit' 1, pow_zero, Nat.cast_one]
  | succ m ih =>
    have h := tpow_succ' T m
    rw [le_antisymm (F.mono' _ _ h.1) (F.mono' _ _ h.2), F.map_tmul', ih, pow_succ]

theorem nonzero_of_le {J : Type} [Fintype J] [DecidableEq J] {X Y : Tensor k J} (h : X ≤ Y)
    (hX : X.Nonzero) : Y.Nonzero := by
  by_contra hY
  obtain ⟨A, hA⟩ := h
  obtain ⟨i, hi⟩ := hX
  apply hi
  rw [hA i]
  refine Finset.sum_eq_zero fun i' _ => ?_
  have : Y.coeff i' = 0 := by
    by_contra h'; exact hY ⟨i', h'⟩
  rw [this, mul_zero]

theorem tpow_nonzero {J : Type} [Fintype J] {T : Tensor k J} (hT : T.Nonzero) (m : ℕ) :
    (T.tpow m).Nonzero := by
  obtain ⟨i, hi⟩ := hT
  refine ⟨fun j _ => i j, ?_⟩
  show ∏ t : Fin m, T.coeff (fun j => i j) ≠ 0
  rw [Finset.prod_const]
  exact pow_ne_zero _ hi

theorem logb_nat_nonneg (n : ℕ) : 0 ≤ Real.logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)

/-- The set defining `g_F(w)` is bounded above (by `∑ⱼ wⱼ`): `F(X) ≤ R(X) ≤ ∏ⱼ 2^{h wⱼ}`. -/
theorem gF_bddAbove {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] (F : SpectralPoint k J)
    (w : J → ℕ) :
    BddAbove {r : ℝ | ∃ h : ℕ, 1 ≤ h ∧ ∃ c : ((j : J) → Fin (2 ^ (h * w j))) → k, c ≠ 0 ∧
      r = (1 / (h : ℝ)) * F.price (Tensor.ofArray (fun j => 2 ^ (h * w j)) c)} := by
  refine ⟨∑ j, (w j : ℝ), ?_⟩
  rintro r ⟨h, hh, c, hc, rfl⟩
  set X := Tensor.ofArray (fun j => 2 ^ (h * w j)) c with hXdef
  have hX : X.Nonzero := by
    by_contra hn
    apply hc
    funext i
    by_contra hi
    exact hn ⟨i, hi⟩
  have hF1 : (1 : ℝ) ≤ F X := Euclid.one_le_spectralPoint F hX
  have hrank : (F X : ℝ) ≤ X.rank := by
    have := F.mono' _ _ (le_unit_of_hasDecomp (exists_decomp_rank X))
    rw [F.map_unit'] at this
    exact_mod_cast this
  have hcard : (X.rank : ℝ) ≤ 2 ^ (h * ∑ j, w j) := by
    have h1 := rank_le_of_hasDecomp (hasDecomp_card X)
    have h2 : Fintype.card ((j : J) → X.idx j) = 2 ^ (h * ∑ j, w j) := by
      rw [Fintype.card_pi]
      show ∏ j, Fintype.card (Fin (2 ^ (h * w j))) = _
      simp_rw [Fintype.card_fin]
      rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    rw [h2] at h1
    exact_mod_cast h1
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hlog : F.price X ≤ h * ∑ j, (w j : ℝ) := by
    unfold SpectralPoint.price
    calc Real.logb 2 (F X : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (h * ∑ j, w j)) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) (hrank.trans hcard)
      _ = h * ∑ j, (w j : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
          push_cast; ring
  rw [one_div, inv_mul_le_iff₀ hh']
  exact hlog

open Classical in
/-- `δ(x₁, x₂, x₃) = δ({x₁, x₂, x₃})`, also when sites coincide. -/
theorem delta3_eq_delta_image' {Y : Type} [MetricSpace Y] (P : SpectralSpace k Y)
    (x : Fin 3 → Y) : δ3 P x = P.δ (Finset.univ.image x) := by
  set V : Finset Y := Finset.univ.image x with hV
  have hxV : ∀ i, x i ∈ V := fun i => Finset.mem_image_of_mem x (Finset.mem_univ i)
  set q : Fin 3 → V := fun i => ⟨x i, hxV i⟩ with hq
  have hqs : Function.Surjective q := by
    rintro ⟨y, hy⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨i, rfl⟩
  have : Nonempty V := ⟨q 0⟩
  rcases (Metric.diam_nonneg (s := (V : Set Y))).eq_or_lt with h0 | hpos
  · have hbdd : Bornology.IsBounded (V : Set Y) := V.finite_toSet.isBounded
    have hall : ∀ y ∈ V, ∀ y' ∈ V, y = y' := fun y hy y' hy' => dist_le_zero.1 (by
      have := Metric.dist_le_diam_of_mem hbdd hy hy'; rw [← h0] at this; exact this)
    have e1 : δ3 P x = 0 := P.price_site (Fin 3) _ x (Euclid.unit_two_nonzero (Fin 3))
      (fun i j => hall _ (hxV i) _ (hxV j))
    have e2 : P.δ V = 0 := P.price_site V _ (fun s => (s : Y)) (Euclid.unit_two_nonzero V)
      (fun s s' => hall _ s.2 _ s'.2)
    rw [e1, e2]
  obtain ⟨F, hF⟩ := P.local_form V hpos
  have h1 := hF (Fin 3) (Tensor.unit 2) q (Euclid.unit_two_nonzero (Fin 3))
  have h2 := hF V (Tensor.unit 2) id (Euclid.unit_two_nonzero V)
  have e1 : F ((Tensor.unit 2 : Tensor k (Fin 3)).group q) =
      F ((Tensor.unit 2 : Tensor k V).group id) := by
    have a1 := le_antisymm (F.mono' _ _ (group_unit_le_unit q 2))
      (F.mono' _ _ (unit_le_group_unit_of_surj hqs 2))
    have a2 := le_antisymm (F.mono' _ _ (group_id_le (Tensor.unit 2 : Tensor k V)))
      (F.mono' _ _ (le_group_id _))
    rw [a1, a2]
  show P.price (Tensor.unit 2 : Tensor k (Fin 3)) (fun i => ((q i : V) : Y)) =
    P.price (Tensor.unit 2 : Tensor k V) (fun s => ((id s : V) : Y))
  rw [h1, h2, e1]

open Classical in
/-- **The four-point extension** (first paragraph of the proof of Proposition 3.2): for a point `p`
of the closed convex hull of three sites realizing `F`, there is a spectral point `F'` on
`Option (Fin 3)` (the fourth party `none` at `p`) extending `F`, with `d_{F'}(none, some j) =
d(p, xⱼ)`. -/
theorem exists_star_extension (hcalc : H_calc k) (hgeod : H_geod k) {Y : Type} [MetricSpace Y]
    (P : SpectralSpace k Y) (hHad : IsHadamard Y) (x : Fin 3 → Y) (F : SpectralPoint k (Fin 3))
    (hreal : P.Realizes x F) (p : Y) (hp : p ∈ geodClosedConvexHull (range x)) :
    ∃ F' : SpectralPoint k (Option (Fin 3)), (∀ T : Tensor k (Fin 3), F' T.extendTrivial = F T) ∧
      ∀ j, F'.d none (some j) = dist p (x j) := by
  set e₀ : Option (Fin 3) → Y := fun o => o.elim p x with he₀
  set S : Finset Y := Finset.univ.image e₀ with hS
  have he₀S : ∀ o, e₀ o ∈ S := fun o => Finset.mem_image_of_mem e₀ (Finset.mem_univ o)
  set e : Option (Fin 3) → S := fun o => ⟨e₀ o, he₀S o⟩ with he
  have hes : Function.Surjective e := by
    rintro ⟨y, hy⟩
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨o, rfl⟩
  -- `S = {p} ∪ {x₁, x₂, x₃}` and `δ(S) = 1`
  have hSeq : S = insert p (Finset.univ.image x) := by
    ext y
    simp only [hS, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, he₀]
    constructor
    · rintro ⟨o, rfl⟩
      cases o with
      | none => exact Or.inl rfl
      | some i => exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some i, rfl⟩
  have hp' : p ∈ geodClosedConvexHull ((Finset.univ.image x : Finset Y) : Set Y) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hp
  have hδS : P.δ S = 1 := by
    rw [hSeq, lemma2_1 k hcalc hgeod Y P hHad _ p hp', ← delta3_eq_delta_image']
    exact hreal.1
  -- `S` has positive diameter
  have hpos : 0 < Metric.diam (S : Set Y) := by
    have hne : ¬ ∀ i j, x i = x j := by
      intro hall
      have := P.price_site (Fin 3) (Tensor.unit 2) x (Euclid.unit_two_nonzero (Fin 3)) hall
      rw [hreal.1] at this
      exact one_ne_zero this
    push Not at hne
    obtain ⟨i, j, hij⟩ := hne
    have hbdd : Bornology.IsBounded (S : Set Y) := S.finite_toSet.isBounded
    exact lt_of_lt_of_le (dist_pos.2 hij)
      (Metric.dist_le_diam_of_mem hbdd (he₀S (some i)) (he₀S (some j)))
  obtain ⟨FS, hF⟩ := P.local_form S hpos
  have : Nonempty S := ⟨e none⟩
  have hδ : P.price (Tensor.unit 2 : Tensor k S) (fun s => (s : Y)) = 1 := hδS
  refine ⟨pullbackPoint FS e hes, fun T => ?_, fun j => ?_⟩
  · -- `F'` extends `F`
    rw [pullbackPoint_apply]
    set q : Fin 3 → S := e ∘ some with hq
    have hgr : FS (T.extendTrivial.group e) = FS (T.group q) := by
      have a1 : T.extendTrivial.group e ≤ T.group q :=
        le_trans' (group_mono (le_group_some T) e) (group_group_le T some e)
      have a2 : T.group q ≤ T.extendTrivial.group e :=
        le_trans' (le_group_group T some e) (group_mono (group_some_le T) e)
      exact le_antisymm (FS.mono' _ _ a1) (FS.mono' _ _ a2)
    rw [hgr]
    by_cases hT : T.Nonzero
    · have h1 := hreal.2 T hT
      have h2 := hF (Fin 3) T q hT
      have h3 : P.price T x = P.price T (fun i => ((q i : S) : Y)) := rfl
      rw [h3, h2, hδ, one_mul] at h1
      have hpos1 : (0 : ℝ) < FS (T.group q) :=
        lt_of_lt_of_le one_pos (Euclid.one_le_spectralPoint FS (by
          obtain ⟨i, hi⟩ := hT
          exact ⟨fun s l => i l.1, hi⟩))
      have hpos2 : (0 : ℝ) < F T := lt_of_lt_of_le one_pos (Euclid.one_le_spectralPoint F hT)
      exact NNReal.coe_injective (Real.logb_injOn_pos (by norm_num : (1 : ℝ) < 2) hpos1 hpos2 h1.symm)
    · have h1 := Euclid.spectralPoint_zero_of_not_nonzero F hT
      have h2 : ¬ (T.group q).Nonzero := by
        rintro ⟨g, hg⟩
        exact hT ⟨fun i => g (q i) ⟨i, rfl⟩, hg⟩
      rw [h1, Euclid.spectralPoint_zero_of_not_nonzero FS h2]
  · -- the distances to `p`
    have hne : (none : Option (Fin 3)) ≠ some j := (Option.some_ne_none j).symm
    unfold SpectralPoint.d SpectralPoint.price
    rw [spectralPoint_wire_eq' _ hne, pullbackPoint_apply]
    set q₂ : Fin 2 → S := e ∘ ![none, some j] with hq₂
    have hgr : FS (((Tensor.unit 2 : Tensor k (Fin 2)).group ![none, some j]).group e) =
        FS ((Tensor.unit 2 : Tensor k (Fin 2)).group q₂) :=
      le_antisymm (FS.mono' _ _ (group_group_le _ _ _)) (FS.mono' _ _ (le_group_group _ _ _))
    rw [hgr]
    have h1 := hF (Fin 2) (Tensor.unit 2) q₂ (Euclid.unit_two_nonzero (Fin 2))
    have h2 : (fun i => ((q₂ i : S) : Y)) = ![p, x j] := by
      funext i; fin_cases i <;> rfl
    rw [h2, P.price_wire, hδ, one_mul] at h1
    exact h1.symm

open Classical in
/-- **Proposition 3.2 (star bound).** -/
theorem prop3_2 : Prop3_2.{u} := by
  intro k _ hcalc hstar hgeod Y _ P hHad x F hreal p hp T
  have hRHS : 0 ≤ ∑ i, Real.logb 2 (T.localRank i) * dist p (x i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (logb_nat_nonneg _) dist_nonneg
  by_cases hT : ¬ T.Nonzero
  · rw [Euclid.spectralPoint_zero_of_not_nonzero F hT, NNReal.coe_zero, Real.logb_zero]
    exact hRHS
  push Not at hT
  obtain ⟨F', hext, hd⟩ := exists_star_extension hcalc hgeod P hHad x F hreal p hp
  have hstar' : ∀ w : Fin 3 → ℕ, gF k F w ≤ ∑ j, (w j : ℝ) * dist p (x j) := by
    intro w
    have h := (hstar (Fin 3) F w).2 ⟨F', hext, rfl⟩
    simp_rw [hd] at h
    exact h
  obtain ⟨n, f, hn, hTf⟩ := exists_le_ofArray_localRank T
  have hF1 : (0 : ℝ) < F T := lt_of_lt_of_le one_pos (Euclid.one_le_spectralPoint F hT)
  -- the bound at every `m ≥ 1`
  have key : ∀ m : ℕ, 1 ≤ m → (m : ℝ) * Real.logb 2 (F T : ℝ) ≤
      ∑ j, (⌈(m : ℝ) * Real.logb 2 (T.localRank j)⌉₊ : ℝ) * dist p (x j) := by
    intro m hm
    set w : Fin 3 → ℕ := fun j => ⌈(m : ℝ) * Real.logb 2 (T.localRank j)⌉₊ with hw
    have hcard : ∀ j, Fintype.card (((Tensor.ofArray n f).tpow m).idx j) ≤ 2 ^ (1 * w j) := by
      intro j
      rw [card_tpow_idx, card_ofArray_idx, one_mul]
      rcases Nat.eq_zero_or_pos (T.localRank j) with h0 | hr
      · have : n j = 0 := Nat.le_zero.1 (h0 ▸ hn j)
        rw [this, zero_pow (by omega)]
        exact Nat.zero_le _
      · have hr' : (1 : ℝ) ≤ T.localRank j := by exact_mod_cast hr
        have hreal' : ((n j ^ m : ℕ) : ℝ) ≤ ((2 ^ w j : ℕ) : ℝ) := by
          push_cast
          calc (n j : ℝ) ^ m ≤ (T.localRank j : ℝ) ^ m :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn j) m
            _ = (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (T.localRank j)) := by
                rw [mul_comm (m : ℝ), Real.rpow_mul (by norm_num),
                  Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast]
            _ ≤ (2 : ℝ) ^ ((w j : ℕ) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
            _ = (2 : ℝ) ^ w j := Real.rpow_natCast _ _
        exact_mod_cast hreal'
    obtain ⟨c, hc⟩ := exists_le_ofArray ((Tensor.ofArray n f).tpow m) (fun j => 2 ^ (1 * w j))
      hcard
    have hle : T.tpow m ≤ Tensor.ofArray (fun j => 2 ^ (1 * w j)) c :=
      le_trans' (tpow_mono hTf m) hc
    have hX : (Tensor.ofArray (fun j => 2 ^ (1 * w j)) c).Nonzero :=
      nonzero_of_le hle (tpow_nonzero hT m)
    have hc0 : c ≠ 0 := by
      rintro rfl
      obtain ⟨i, hi⟩ := hX
      exact hi rfl
    have hmem : F.price (Tensor.ofArray (fun j => 2 ^ (1 * w j)) c) ∈
        {r : ℝ | ∃ h : ℕ, 1 ≤ h ∧ ∃ c : ((j : Fin 3) → Fin (2 ^ (h * w j))) → k, c ≠ 0 ∧
          r = (1 / (h : ℝ)) * F.price (Tensor.ofArray (fun j => 2 ^ (h * w j)) c)} :=
      ⟨1, le_rfl, c, hc0, by simp⟩
    have hg : F.price (Tensor.ofArray (fun j => 2 ^ (1 * w j)) c) ≤ gF k F w :=
      le_csSup (gF_bddAbove F w) hmem
    calc (m : ℝ) * Real.logb 2 (F T : ℝ) = Real.logb 2 (F (T.tpow m) : ℝ) := by
          rw [spectralPoint_tpow, NNReal.coe_pow, Real.logb_pow]
      _ ≤ F.price (Tensor.ofArray (fun j => 2 ^ (1 * w j)) c) := by
          unfold SpectralPoint.price
          refine Real.logb_le_logb_of_le (by norm_num) ?_ (by exact_mod_cast F.mono' _ _ hle)
          rw [spectralPoint_tpow, NNReal.coe_pow]
          exact pow_pos hF1 m
      _ ≤ gF k F w := hg
      _ ≤ ∑ j, (w j : ℝ) * dist p (x j) := hstar' w
  -- let `m → ∞`
  set R := ∑ i, Real.logb 2 (T.localRank i) * dist p (x i) with hR
  set D := ∑ i, dist p (x i) with hD
  have hbound : ∀ m : ℕ, 1 ≤ m → Real.logb 2 (F T : ℝ) ≤ R + D / m := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 := key m hm
    have h2 : ∑ j, (⌈(m : ℝ) * Real.logb 2 (T.localRank j)⌉₊ : ℝ) * dist p (x j) ≤
        ∑ j, ((m : ℝ) * Real.logb 2 (T.localRank j) + 1) * dist p (x j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (Nat.ceil_lt_add_one (mul_nonneg hm0.le (logb_nat_nonneg _))).le dist_nonneg
    have h3 : ∑ j, ((m : ℝ) * Real.logb 2 (T.localRank j) + 1) * dist p (x j) = m * R + D := by
      rw [hR, hD, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h4 : Real.logb 2 (F T : ℝ) ≤ (m * R + D) / m := by
      rw [le_div_iff₀ hm0]
      linarith [h1.trans (h2.trans h3.le)]
    calc Real.logb 2 (F T : ℝ) ≤ (m * R + D) / m := h4
      _ = R + D / m := by field_simp
  by_contra hlt
  push Not at hlt
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => dist_nonneg
  obtain ⟨m, hm⟩ := exists_nat_gt (D / (Real.logb 2 (F T : ℝ) - R))
  have hgap : 0 < Real.logb 2 (F T : ℝ) - R := by linarith
  have hm1 : 1 ≤ m := by
    by_contra h
    push Not at h
    have : m = 0 := by omega
    rw [this, Nat.cast_zero] at hm
    have : 0 ≤ D / (Real.logb 2 (F T : ℝ) - R) := div_nonneg hD0 hgap.le
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have h1 := hbound m hm1
  rw [div_lt_iff₀ hgap] at hm
  have : D / m < Real.logb 2 (F T : ℝ) - R := by
    rw [div_lt_iff₀ hm0]; linarith
  linarith

end CapsetPaper.PartI

end

#print axioms CapsetPaper.PartI.prop3_2
