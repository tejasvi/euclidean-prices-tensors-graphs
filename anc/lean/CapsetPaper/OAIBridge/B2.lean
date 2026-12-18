import CapsetPaper.OAIBridge.Defs
import CapsetPaper.OAIBridge.B0
import CapsetPaper.PartI.Euclid.Relabel

/-!
# Bridge B2: a Paper II spectral space gives OpenAI's spectral placement prices

`toOAISpp P hTr hDi` turns a Paper II `SpectralSpace K Y` into the restatement `OAISpp K Y` of
OpenAI's `SpectralPlacementPrices` (`Defs.lean`): keep Paper II's price on nonzero tensors and put
price `0` on zero tensors.  The fields `zero_tensor`, `collapsed`, `group`, `wire`, `normalized`
follow from Paper II's fields (`price_wire`, `local_form`, `price_site`) and Paper II's own lemmas
(`price_group`, `relabelPoint`); `transport` and `dist_le_diagonal` follow from `local_form` on the
finite set of occupied sites together with OpenAI's two spectral-point theorems
`rawLogPrice_transport` and `rawWireDistance_le_group_diagonal`, restated as
`OAI_rawLogPrice_transport` and `OAI_rawWireDistance_le_group_diagonal`, applied at the scale
`c = δ(S) > 0`; OpenAI's spectral points (`OAISpectralPoint`) and Paper II's are converted by
bridge B0 (`B0.lean`).  No Paper II hypothesis is used.
-/

namespace CapsetPaper.OAIBridge

open Tensor NNReal CapsetPaper.PartI.Euclid

universe u

variable {K : Type u} [Field K]

/-- OpenAI's binary diagonal `Raw.diagonal I K (Fin 2)` is Paper II's unit tensor `⟨2⟩`. -/
theorem rawDiagonal_two (I : Type) [Fintype I] :
    rawDiagonal I K (Fin 2) = (unit 2 : Tensor K I) := by
  unfold rawDiagonal unit
  congr 1
  funext x
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.prod_boole]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (fun j => congrFun h1 j) h2
  · exact absurd (funext h2) h1
  · rfl

theorem nonzero_iff_coeff_ne {I : Type} (T : Tensor K I) : T.Nonzero ↔ T.coeff ≠ 0 := by
  constructor
  · rintro ⟨i, hi⟩ h
    exact hi (congrFun h i)
  · intro h
    by_contra h'
    apply h
    funext i
    by_contra hi
    exact h' ⟨i, hi⟩

theorem group_nonzero_iff {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (T : Tensor K I) (σ : I → J) : (T.group σ).Nonzero ↔ T.Nonzero := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨fun i => g (σ i) ⟨i, rfl⟩, hg⟩
  · intro h
    exact group_nonzero h σ

theorem logb_natCast_nonneg (n : ℕ) : 0 ≤ Real.logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · exact Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr h)

section Space

variable {Y : Type} [MetricSpace Y] (P : SpectralSpace K Y)

/-- Paper II's price does not depend on the decidable-equality instance of the leg type. -/
theorem price_congr_inst {I : Type} [Fintype I] (d₁ d₂ : DecidableEq I) (T : Tensor K I)
    (x : I → Y) :
    @SpectralSpace.price K _ Y _ P I _ d₁ T x = @SpectralSpace.price K _ Y _ P I _ d₂ T x := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim _ _
  rfl

theorem eq_of_diam_eq_zero {S : Finset Y} (h : Metric.diam (S : Set Y) = 0) {a b : Y}
    (ha : a ∈ S) (hb : b ∈ S) : a = b := by
  have hbdd : Bornology.IsBounded (S : Set Y) := S.finite_toSet.isBounded
  have h1 := Metric.dist_le_diam_of_mem hbdd ha hb
  rw [h] at h1
  exact dist_le_zero.mp h1

theorem exists_ne_of_diam_pos {S : Finset Y} (h : 0 < Metric.diam (S : Set Y)) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
  by_contra hne
  apply (lt_irrefl (0 : ℝ))
  have h0 : Metric.diam (S : Set Y) = 0 := by
    apply le_antisymm _ Metric.diam_nonneg
    apply Metric.diam_le_of_forall_dist_le le_rfl
    intro a ha b hb
    by_cases hab : a = b
    · rw [hab, dist_self]
    · exact absurd ⟨a, ha, b, hb, hab⟩ hne
  rw [h0] at h
  exact h

/-! ### Core lemmas for an abstract local form

`S` with its instances, `F`, `incl` and `δ` stand for the data `local_form` provides on a finite set
(`incl = Subtype.val`, `δ = δ(S)`); the instances are ordinary implicit arguments so that they are
taken from `F`. -/

section Core

variable {S : Type} {_ : Fintype S} {_ : DecidableEq S} (F : SpectralPoint K S) (incl : S → Y)
  (δ : ℝ)

/-- On a finite set of positive diameter, `δ(S) > 0`. -/
theorem delta_pos_core
    (hF : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Tensor K ι) (x : ι → S), T.Nonzero →
      P.price T (fun i => incl (x i)) = δ * Real.logb 2 (F (T.group x) : ℝ))
    (a b : S) (hab : incl a ≠ incl b) : 0 < δ := by
  have : Nonempty S := ⟨a⟩
  have h3 := hF (Fin 2) (unit 2) ![a, b] (unit_two_nonzero (Fin 2))
  have e3 : (fun k => incl (![a, b] k)) = ![incl a, incl b] := by
    funext k
    fin_cases k <;> rfl
  rw [e3, P.price_wire] at h3
  have hL : 0 ≤ Real.logb 2 (F ((unit 2 : Tensor K (Fin 2)).group ![a, b]) : ℝ) :=
    Real.logb_nonneg one_lt_two (one_le_spectralPoint F (group_unit_two_nonzero ![a, b]))
  have hd : 0 < dist (incl a) (incl b) := dist_pos.mpr hab
  by_contra hδ
  have hδ' : δ ≤ 0 := not_lt.mp hδ
  nlinarith [hL, hd, h3, hδ']

theorem transport_core (hTr : OAI_rawLogPrice_transport K) [Nonempty S] (hδ : 0 ≤ δ)
    (hF : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Tensor K ι) (x : ι → S), T.Nonzero →
      P.price T (fun i => incl (x i)) = δ * Real.logb 2 (F (T.group x) : ℝ))
    {I : Type} [Fintype I] [DecidableEq I] (T : Tensor K I) (hT : T.Nonzero) (x y : I → S) :
    dist (P.price T (fun i => incl (x i))) (P.price T (fun i => incl (y i))) ≤
      ∑ i, dist (incl (x i)) (incl (y i)) * Real.logb 2 (Fintype.card (T.idx i)) := by
  have key := hTr I S (toOAIPoint F) δ hδ T x y
  simp only [toOAIPoint_apply] at key
  have hw : ∀ i, δ * Real.logb 2 (F ((rawDiagonal (Fin 2) K (Fin 2)).group ![x i, y i]) : ℝ) =
      dist (incl (x i)) (incl (y i)) := by
    intro i
    rw [rawDiagonal_two]
    have h3 := hF (Fin 2) (unit 2) ![x i, y i] (unit_two_nonzero (Fin 2))
    have e3 : (fun k => incl (![x i, y i] k)) = ![incl (x i), incl (y i)] := by
      funext k
      fin_cases k <;> rfl
    rw [e3, P.price_wire] at h3
    exact h3.symm
  simp only [hw] at key
  rw [Real.dist_eq, hF I T x hT, hF I T y hT]
  exact key

theorem diag_core (hDi : OAI_rawWireDistance_le_group_diagonal K) [Nonempty S] (hδ : 0 ≤ δ)
    (hF : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Tensor K ι) (x : ι → S), T.Nonzero →
      P.price T (fun i => incl (x i)) = δ * Real.logb 2 (F (T.group x) : ℝ))
    {I : Type} [Fintype I] [DecidableEq I] (x : I → S) (i j : I) :
    dist (incl (x i)) (incl (x j)) ≤ P.price (unit 2 : Tensor K I) (fun k => incl (x k)) := by
  have : Nonempty I := ⟨i⟩
  have key := hDi I S (toOAIPoint F) δ hδ x i j
  simp only [rawDiagonal_two, toOAIPoint_apply] at key
  have h3 := hF (Fin 2) (unit 2) ![x i, x j] (unit_two_nonzero (Fin 2))
  have e3 : (fun k => incl (![x i, x j] k)) = ![incl (x i), incl (x j)] := by
    funext k
    fin_cases k <;> rfl
  rw [e3, P.price_wire] at h3
  rw [h3, hF I (unit 2) x (unit_two_nonzero I)]
  exact key

theorem normalized_core
    (hF : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Tensor K ι) (x : ι → S), T.Nonzero →
      P.price T (fun i => incl (x i)) = δ * Real.logb 2 (F (T.group x) : ℝ))
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (x : I → S) (hx : Function.Bijective x) :
    ∃ G : SpectralPoint K I, ∀ T : Tensor K I, T.Nonzero →
      P.price T (fun i => incl (x i)) =
        P.price (unit 2 : Tensor K I) (fun i => incl (x i)) * Real.logb 2 (G T : ℝ) := by
  refine ⟨relabelPoint F x hx, fun T hT => ?_⟩
  rw [hF I T x hT, hF I (unit 2) x (unit_two_nonzero I), relabelPoint_apply]
  have h2 : F ((unit 2 : Tensor K I).group x) = 2 := by
    have h := le_antisymm (F.mono' _ _ (group_unit_le hx 2)) (F.mono' _ _ (le_group_unit hx 2))
    rw [h, F.map_unit']
    norm_num
  rw [h2, show ((2 : ℝ≥0) : ℝ) = 2 by norm_num, Real.logb_self_eq_one one_lt_two, mul_one]

end Core

/-! ### The B2 prices -/

/-- B2's price: Paper II's price on nonzero tensors, `0` on zero tensors. -/
noncomputable def b2price {I : Type} [Fintype I] (T : Tensor K I) (x : I → Y) : ℝ :=
  @ite ℝ T.Nonzero (Classical.propDecidable _)
    (@SpectralSpace.price K _ Y _ P I _ (Classical.decEq I) T x) 0

theorem b2price_nonzero {I : Type} [Fintype I] [DecidableEq I] {T : Tensor K I} (h : T.Nonzero)
    (x : I → Y) : b2price P T x = P.price T x := by
  have e : b2price P T x = @SpectralSpace.price K _ Y _ P I _ (Classical.decEq I) T x := by
    unfold b2price
    exact ite_eq_left h
  rw [e]
  exact price_congr_inst P _ _ T x

theorem b2price_zero {I : Type} [Fintype I] {T : Tensor K I} (h : ¬T.Nonzero) (x : I → Y) :
    b2price P T x = 0 := by
  unfold b2price
  exact ite_eq_right h

theorem b2_transport (hTr : OAI_rawLogPrice_transport K) {I : Type} [Fintype I] (T : Tensor K I)
    (x y : I → Y) :
    dist (b2price P T x) (b2price P T y) ≤
      ∑ i, dist (x i) (y i) * Real.logb 2 (Fintype.card (T.idx i)) := by
  classical
  have hRHS : 0 ≤ ∑ i, dist (x i) (y i) * Real.logb 2 (Fintype.card (T.idx i)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg dist_nonneg (logb_natCast_nonneg _)
  by_cases hT : T.Nonzero
  swap
  · rw [b2price_zero P hT, b2price_zero P hT, dist_self]
    exact hRHS
  rw [b2price_nonzero P hT, b2price_nonzero P hT]
  obtain ⟨S, hxS, hyS⟩ : ∃ S : Finset Y, (∀ i, x i ∈ S) ∧ ∀ i, y i ∈ S :=
    ⟨Finset.univ.image x ∪ Finset.univ.image y,
      fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i)),
      fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ i))⟩
  by_cases hdiam : Metric.diam (S : Set Y) = 0
  · rw [P.price_site I T x hT (fun i j => eq_of_diam_eq_zero hdiam (hxS i) (hxS j)),
      P.price_site I T y hT (fun i j => eq_of_diam_eq_zero hdiam (hyS i) (hyS j)), dist_self]
    exact hRHS
  have hpos : 0 < Metric.diam (S : Set Y) := lt_of_le_of_ne Metric.diam_nonneg (Ne.symm hdiam)
  obtain ⟨F, hF⟩ := P.local_form S hpos
  obtain ⟨a, ha, b, hb, hab⟩ := exists_ne_of_diam_pos hpos
  have : Nonempty S := ⟨⟨a, ha⟩⟩
  have hδ := delta_pos_core P F Subtype.val _ hF ⟨a, ha⟩ ⟨b, hb⟩ hab
  exact transport_core P F Subtype.val _ hTr hδ.le hF T hT (fun i => ⟨x i, hxS i⟩)
    (fun i => ⟨y i, hyS i⟩)

theorem b2_dist_le_diagonal (hDi : OAI_rawWireDistance_le_group_diagonal K) {I : Type}
    [Fintype I] (x : I → Y) (i j : I) :
    dist (x i) (x j) ≤ b2price P (rawDiagonal I K (Fin 2)) x := by
  classical
  have : Nonempty I := ⟨i⟩
  rw [rawDiagonal_two, b2price_nonzero P (unit_two_nonzero I)]
  have hxS : ∀ k, x k ∈ Finset.univ.image x := fun k =>
    Finset.mem_image_of_mem x (Finset.mem_univ k)
  by_cases hdiam : Metric.diam ((Finset.univ.image x : Finset Y) : Set Y) = 0
  · rw [eq_of_diam_eq_zero hdiam (hxS i) (hxS j), dist_self,
      P.price_site I (unit 2) x (unit_two_nonzero I)
        (fun k l => eq_of_diam_eq_zero hdiam (hxS k) (hxS l))]
  have hpos : 0 < Metric.diam ((Finset.univ.image x : Finset Y) : Set Y) :=
    lt_of_le_of_ne Metric.diam_nonneg (Ne.symm hdiam)
  obtain ⟨F, hF⟩ := P.local_form _ hpos
  obtain ⟨a, ha, b, hb, hab⟩ := exists_ne_of_diam_pos hpos
  have : Nonempty (Finset.univ.image x) := ⟨⟨a, ha⟩⟩
  have hδ := delta_pos_core P F Subtype.val _ hF ⟨a, ha⟩ ⟨b, hb⟩ hab
  exact diag_core P F Subtype.val _ hDi hδ.le hF (fun k => ⟨x k, hxS k⟩) i j

theorem b2_normalized {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I] (x : I ↪ Y) :
    ∃ φ : OAISpectralPoint K I, ∀ T : Tensor K I, T.coeff ≠ 0 →
      b2price P T x = b2price P (rawDiagonal I K (Fin 2)) x * Real.logb 2 (φ.toFun T : ℝ) := by
  classical
  obtain ⟨i₀, j₀, hij⟩ := exists_pair_ne I
  have hxS : ∀ k, x k ∈ Finset.univ.image x := fun k =>
    Finset.mem_image_of_mem x (Finset.mem_univ k)
  have hpos : 0 < Metric.diam ((Finset.univ.image x : Finset Y) : Set Y) := by
    have hbdd : Bornology.IsBounded ((Finset.univ.image x : Finset Y) : Set Y) :=
      (Finset.univ.image x).finite_toSet.isBounded
    exact lt_of_lt_of_le (dist_pos.mpr (x.injective.ne hij))
      (Metric.dist_le_diam_of_mem hbdd (hxS i₀) (hxS j₀))
  obtain ⟨F, hF⟩ := P.local_form _ hpos
  have hx' : Function.Bijective (fun k => (⟨x k, hxS k⟩ : (Finset.univ.image x : Finset Y))) := by
    refine ⟨fun k l h => x.injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨s, hs⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨k, rfl⟩
  obtain ⟨G, hG⟩ := normalized_core P F Subtype.val _ hF _ hx'
  refine ⟨toOAIPoint G, fun T hT => ?_⟩
  have hTn : T.Nonzero := (nonzero_iff_coeff_ne T).mpr hT
  rw [rawDiagonal_two, b2price_nonzero P hTn, b2price_nonzero P (unit_two_nonzero I)]
  exact hG T hTn

/-- **Bridge B2.**  A Paper II spectral space gives OpenAI's spectral placement prices
(restated as `OAISpp`), with the same prices on nonzero tensors (`toOAISpp_price`). -/
noncomputable def toOAISpp (hTr : OAI_rawLogPrice_transport K)
    (hDi : OAI_rawWireDistance_le_group_diagonal K) : OAISpp K Y where
  price T x := b2price P T x
  zero_tensor T h x := b2price_zero P (fun hn => (nonzero_iff_coeff_ne T).mp hn h) x
  collapsed T p := by
    classical
    by_cases h : T.Nonzero
    · rw [b2price_nonzero P h]
      exact P.price_site _ T _ h (fun _ _ => rfl)
    · exact b2price_zero P h _
  group T σ x := by
    by_cases h : T.Nonzero
    · rw [b2price_nonzero P h, b2price_nonzero P ((group_nonzero_iff T σ).mpr h)]
      exact price_group P T h σ x
    · rw [b2price_zero P h, b2price_zero P (fun h' => h ((group_nonzero_iff T σ).mp h'))]
  wire x := by
    rw [rawDiagonal_two, b2price_nonzero P (unit_two_nonzero (Fin 2))]
    have hx : x = ![x 0, x 1] := by
      funext k
      fin_cases k <;> rfl
    have hw := P.price_wire (x 0) (x 1)
    rw [← hx] at hw
    exact hw
  transport T x y := b2_transport P hTr T x y
  dist_le_diagonal x i j := b2_dist_le_diagonal P hDi x i j
  normalized x := b2_normalized P x

theorem toOAISpp_price (hTr : OAI_rawLogPrice_transport K)
    (hDi : OAI_rawWireDistance_le_group_diagonal K) {I : Type} [Fintype I] [DecidableEq I]
    (T : Tensor K I) (hT : T.Nonzero) (x : I → Y) :
    (toOAISpp P hTr hDi).price T x = P.price T x :=
  b2price_nonzero P hT x

end Space

end CapsetPaper.OAIBridge
