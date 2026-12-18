import CapsetPaper.OAIBridge.Defs2
import CapsetPaper.OAIBridge.B2
import CapsetPaper.OAIBridge.Geodesic

/-!
# Bridge B1 and lemmas on OpenAI's spectral placement prices

* `toSpectralSpace Q`: OpenAI's spectral placement prices (restated as `OAISpp`) give a Paper II
  `SpectralSpace` with the same prices (on a nonempty space; on the empty space the price of the
  empty placement is set to `0`, which `local_form` does not constrain).
* `price_congr_mutual`, `price_unit_two_eq_diagonal`: at an injective placement, mutually
  restricting tensors have equal prices, and the binary diagonal's price is OpenAI's `diagonal` of
  the occupied set (the content of OpenAI's `price_eq_of_class_eq` and `price_binaryDiagonal_eq`,
  for injective placements, proved here from the fields).
* `jointlyConvexDiagonal_of_fraction`: OpenAI's `JointlyConvexDiagonal` from the restated
  `OAI_binaryDiagonal_fraction` (the content of OpenAI's `jointlyConvexDiagonal_of_raw`).
* `oaiCATZero_inner`: a real inner product space is CAT(0) in OpenAI's sense (OpenAI's
  `innerProductSpace_catZero`, proved here).
* `oaiMeanWidth_eq_meanWidth`: OpenAI's mean width of a finite nonempty set of `ℝ^m` is Paper II's
  `Geom.meanWidth` of the set.
-/

namespace CapsetPaper.OAIBridge

open Tensor NNReal CapsetPaper.PartI.Euclid
open scoped RealInnerProductSpace

universe u

variable {K : Type u} [Field K]

section B1

variable {X : Type} [MetricSpace X] (Q : OAISpp K X)

/-- B1's price: OpenAI's price on a nonempty space, `0` on the empty space. -/
noncomputable def b1price {I : Type} [Fintype I] (T : Tensor K I) (x : I → X) : ℝ :=
  @ite ℝ (Nonempty X) (Classical.propDecidable _) (Q.price T x) 0

theorem b1price_of_nonempty [h : Nonempty X] {I : Type} [Fintype I] (T : Tensor K I)
    (x : I → X) : b1price Q T x = Q.price T x := by
  unfold b1price
  exact ite_eq_left h

theorem b1price_of_not_nonempty (h : ¬Nonempty X) {I : Type} [Fintype I] (T : Tensor K I)
    (x : I → X) : b1price Q T x = 0 := by
  unfold b1price
  exact ite_eq_right h

/-- **Bridge B1.**  OpenAI's spectral placement prices (restated) give a Paper II spectral
space. -/
noncomputable def toSpectralSpace : SpectralSpace K X where
  price T x := b1price Q T x
  price_wire a b := by
    have : Nonempty X := ⟨a⟩
    rw [b1price_of_nonempty, ← rawDiagonal_two (Fin 2), Q.wire]
    rfl
  local_form S hS := by
    classical
    obtain ⟨a, ha, b, hb, hab⟩ := exists_ne_of_diam_pos hS
    have : Nonempty X := ⟨a⟩
    have : Nontrivial S := ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩⟩
    obtain ⟨φ, hF⟩ := Q.normalized (Function.Embedding.subtype (· ∈ S))
    refine ⟨φ.toSpectralPoint, fun ι _ _ T x hT => ?_⟩
    have hg : Q.price T (fun i => (x i : X)) = Q.price (T.group x) Subtype.val :=
      Q.group T x Subtype.val
    have hn := hF (T.group x) ((nonzero_iff_coeff_ne _).mp (group_nonzero hT x))
    rw [rawDiagonal_two] at hn
    show b1price Q T _ = b1price Q (unit 2) _ * _
    rw [b1price_of_nonempty, b1price_of_nonempty, hg]
    exact hn
  price_site ι _ _ T x _ hx := by
    by_cases hX : Nonempty X
    · rw [b1price_of_nonempty]
      by_cases hι : Nonempty ι
      · obtain ⟨i₀⟩ := hι
        have e : x = fun _ => x i₀ := funext fun i => hx i i₀
        rw [e]
        exact Q.collapsed T _
      · obtain ⟨p⟩ := hX
        have e : x = fun _ => p := funext fun i => absurd ⟨i⟩ hι
        rw [e]
        exact Q.collapsed T p
    · exact b1price_of_not_nonempty Q hX T x

theorem toSpectralSpace_price [Nonempty X] {I : Type} [Fintype I] [DecidableEq I]
    (T : Tensor K I) (x : I → X) : (toSpectralSpace Q).price T x = Q.price T x :=
  b1price_of_nonempty Q T x

theorem toSpectralSpace_price_of_not_nonempty (h : ¬Nonempty X) {I : Type} [Fintype I]
    [DecidableEq I] (T : Tensor K I) (x : I → X) : (toSpectralSpace Q).price T x = 0 :=
  b1price_of_not_nonempty Q h T x

end B1

/-! ### Prices at injective placements -/

theorem coeff_eq_zero_of_le {I : Type} [Fintype I] [DecidableEq I] {T V : Tensor K I}
    (h : T ≤ V) (hV : V.coeff = 0) : T.coeff = 0 := by
  obtain ⟨A, hA⟩ := h
  funext i
  rw [hA i]
  simp [hV]

section Injective

variable {X : Type} [MetricSpace X] (Q : OAISpp K X)

/-- At an injective placement with nonempty leg type, mutually restricting tensors have equal
prices. -/
theorem price_congr_mutual {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (x : I → X)
    (hx : Function.Injective x) {T V : Tensor K I} (h1 : T ≤ V) (h2 : V ≤ T) :
    Q.price T x = Q.price V x := by
  rcases subsingleton_or_nontrivial I with hs | hn
  · obtain ⟨i₀⟩ := (inferInstance : Nonempty I)
    have e : x = fun _ => x i₀ := funext fun i => congrArg x (Subsingleton.elim i i₀)
    rw [e, Q.collapsed, Q.collapsed]
  · obtain ⟨F, hF⟩ := Q.normalized ⟨x, hx⟩
    by_cases hT : T.coeff = 0
    · rw [Q.zero_tensor T hT, Q.zero_tensor V (coeff_eq_zero_of_le h2 hT)]
    · have hV : V.coeff ≠ 0 := fun hV => hT (coeff_eq_zero_of_le h1 hV)
      have hFe : F.toFun T = F.toFun V := F.restrEq_eq ⟨h1, h2⟩
      calc Q.price T x = Q.price (rawDiagonal I K (Fin 2)) x * Real.logb 2 (F.toFun T : ℝ) :=
            hF T hT
        _ = Q.price (rawDiagonal I K (Fin 2)) x * Real.logb 2 (F.toFun V : ℝ) := by rw [hFe]
        _ = Q.price V x := (hF V hV).symm

/-- The price of the binary diagonal at an injective placement is OpenAI's `diagonal` of the
occupied set. -/
theorem price_unit_two_eq_diagonal [DecidableEq X] {I : Type} [Fintype I] [DecidableEq I]
    [Nonempty I] (p : I → X) (hp : Function.Injective p) :
    Q.price (unit 2 : Tensor K I) p = Q.diagonal (Finset.univ.image p) := by
  classical
  generalize hS : Finset.univ.image p = S
  have hpS : ∀ i, p i ∈ S := fun i => hS ▸ Finset.mem_image_of_mem p (Finset.mem_univ i)
  have hSne : S.Nonempty := ⟨p (Classical.arbitrary I), hpS _⟩
  let f : Fin S.card → X := fun k => (S.equivFin.symm k).val
  let σ : I → Fin S.card := fun i => S.equivFin ⟨p i, hpS i⟩
  have hpf : p = f ∘ σ := by
    funext i
    simp [f, σ]
  have hσ : Function.Bijective σ := by
    refine ⟨fun i j h => hp (congrArg Subtype.val (S.equivFin.injective h)), fun k => ?_⟩
    have hk : ((S.equivFin.symm k : S) : X) ∈ Finset.univ.image p := by
      rw [hS]
      exact (S.equivFin.symm k).2
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hk
    refine ⟨i, ?_⟩
    show S.equivFin ⟨p i, hpS i⟩ = k
    rw [show (⟨p i, hpS i⟩ : S) = S.equivFin.symm k from Subtype.ext hi, Equiv.apply_symm_apply]
  have hf : Function.Injective f := fun k l h => S.equivFin.symm.injective (Subtype.ext h)
  have : Nonempty (Fin S.card) := ⟨σ (Classical.arbitrary I)⟩
  unfold OAISpp.diagonal
  rw [ite_eq_left hSne, rawDiagonal_two, hpf, Q.group]
  exact price_congr_mutual Q f hf (group_unit_le hσ 2) (le_group_unit hσ 2)

end Injective

/-! ### Joint convexity of the placed diagonal, Euclidean CAT(0), mean width -/

theorem jointlyConvexDiagonal_of_fraction (hfr : OAI_binaryDiagonal_fraction K) {X : Type}
    [MetricSpace X] (P : OAISpp K X) (hX : OAICATZero X) : P.JointlyConvexDiagonal hX := by
  intro I _ _ p q t ht
  apply hfr X P p _ q t ht
  · intro i
    obtain ⟨h0, -, hd⟩ := (hX (p i) (q i)).choose_spec.1
    have h := hd t ht 0 ⟨le_refl 0, zero_le_one⟩
    rw [h0, sub_zero, abs_of_nonneg ht.1] at h
    exact h
  · intro i
    obtain ⟨-, h1, hd⟩ := (hX (p i) (q i)).choose_spec.1
    have h := hd t ht 1 ⟨zero_le_one, le_refl 1⟩
    rw [h1, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])] at h
    exact h

/-- A real inner product space is CAT(0) in OpenAI's sense (OpenAI's `innerProductSpace_catZero`,
`SpectralBooks/GridCubeExtension.lean:22`, proved here). -/
theorem oaiCATZero_inner (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    OAICATZero E := by
  intro a b
  refine ⟨fun t => a + t • (b - a), ⟨by simp, by simp, fun s _ t _ => ?_⟩, fun z t _ => ?_⟩
  · rw [dist_eq_norm, dist_eq_norm]
    have h : a + s • (b - a) - (a + t • (b - a)) = (s - t) • (b - a) := by
      rw [sub_smul]
      abel
    rw [h, norm_smul, Real.norm_eq_abs, norm_sub_rev b a]
  · rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have h1 : z - (a + t • (b - a)) = (1 - t) • (z - a) + t • (z - b) := by
      simp only [smul_sub, sub_smul, one_smul]
      abel
    have h2 : a - b = (z - b) - (z - a) := by abel
    rw [h1, h2]
    apply le_of_eq
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    ring

/-- OpenAI's mean width of a finite nonempty set of `ℝ^m` is Paper II's `Geom.meanWidth`. -/
theorem oaiMeanWidth_eq_meanWidth {m : ℕ} (S : Finset (EuclideanSpace ℝ (Fin m)))
    (hS : S.Nonempty) :
    oaiMeanWidth S hS = Geom.meanWidth (S : Set (EuclideanSpace ℝ (Fin m))) := by
  unfold oaiMeanWidth Geom.meanWidth
  congr 1
  congr 1
  funext u
  unfold oaiSupport Geom.supportFun
  rw [Finset.sup'_eq_csSup_image, sSup_image']

end CapsetPaper.OAIBridge
