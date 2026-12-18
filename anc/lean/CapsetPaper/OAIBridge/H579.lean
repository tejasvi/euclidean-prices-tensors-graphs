import CapsetPaper.OAIBridge.B1
import CapsetPaper.OAIBridge.H6

/-!
# (H5), (H7), (H9) from OpenAI's theorems

* `H_geod_embed_of_OAI`, `H_geod_convex_of_OAI`, `H_geod_of_OAI`: Paper II's (H5) from OpenAI's
  `exists_complete_catZero_extension` and `joint_convexity` (through B2, B1, G).
* `H_euclid_of_OAI`: (H7) from OpenAI's `matrix_spectral_plane`, `flatDiagonalLaw_chart` and
  `price_binaryDiagonal_le_of_fraction` + `rawDiagonalJointConvexity` (through B1).
* `H_patch_of_OAI`: (H9) from OpenAI's `exists_complete_catZero_extension`,
  `flatDiagonalLaw_chart` and `price_binaryDiagonal_le_of_fraction` + `rawDiagonalJointConvexity`
  (through B2).
* `H5_H6_H7_H9_of_OAI`: the four together.

B2 also consumes OpenAI's spectral-point theorems `rawLogPrice_transport` and
`rawWireDistance_le_group_diagonal`.  All OpenAI statements are restated in `Defs.lean`,
`Defs2.lean`; no Paper II hypothesis is used.
-/

namespace CapsetPaper.OAIBridge

open Tensor NNReal CapsetPaper.PartI.Euclid

universe u

variable {K : Type u} [Field K]

/-! Instance-agnostic forms of three rewriting lemmas (the decidable-equality instances are
ordinary implicit arguments, so they are taken from the goal). -/

theorem finset_image_id' {α : Type*} {inst : DecidableEq α} (s : Finset α) :
    @Finset.image α α inst id s = s := Finset.image_id

theorem toSpectralSpace_price' {X : Type} [MetricSpace X] (Q : OAISpp K X) [Nonempty X] {I : Type}
    [Fintype I] {d : DecidableEq I} (T : Tensor K I) (x : I → X) :
    @SpectralSpace.price K _ X _ (toSpectralSpace Q) I _ d T x = Q.price T x :=
  b1price_of_nonempty Q T x

theorem toOAISpp_price' {Y : Type} [MetricSpace Y] (P : SpectralSpace K Y)
    (hTr : OAI_rawLogPrice_transport K) (hDi : OAI_rawWireDistance_le_group_diagonal K)
    {I : Type} [Fintype I] {d : DecidableEq I} (T : Tensor K I) (hT : T.Nonzero) (x : I → Y) :
    (toOAISpp P hTr hDi).price T x = @SpectralSpace.price K _ Y _ P I _ d T x :=
  toOAISpp_price P hTr hDi T hT x

/-- **(H5), first assertion, from OpenAI's theorems.** -/
theorem H_geod_embed_of_OAI (hTr : OAI_rawLogPrice_transport K)
    (hDi : OAI_rawWireDistance_le_group_diagonal K)
    (hext : OAI_exists_complete_catZero_extension K) : H_geod_embed K := by
  intro Y _ P
  obtain ⟨Z, mZ, R', ⟨ι⟩, hc, hZ⟩ := hext Y (toOAISpp P hTr hDi)
  refine ⟨Z, mZ, toSpectralSpace R', ι.map, hc, isUniquelyGeodesic_of_oaiCATZero hZ, ι.isometry,
    ?_⟩
  intro I _ _ T hT x
  by_cases hZne : Nonempty Z
  · rw [toSpectralSpace_price', ι.price, toOAISpp_price P hTr hDi T hT x]
  · have hYe : IsEmpty Y := ⟨fun y => hZne ⟨ι.map y⟩⟩
    have hIe : IsEmpty I := ⟨fun i => hYe.false (x i)⟩
    rw [toSpectralSpace_price_of_not_nonempty R' hZne,
      P.price_site I T x hT (fun i _ => (hIe.false i).elim)]

/-- **(H5), second assertion, from OpenAI's theorems.** -/
theorem H_geod_convex_of_OAI (hTr : OAI_rawLogPrice_transport K)
    (hDi : OAI_rawWireDistance_le_group_diagonal K) (hjc : OAI_joint_convexity K) :
    H_geod_convex K := by
  intro Y _ P ι _ _ T hT γ x y hγ
  classical
  refine ⟨convex_Icc 0 1, fun s hs s' hs' a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hz : a * s + b * s' ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hs.1, hs'.1], by nlinarith [hs.2, hs'.2]⟩
  have hdist : ∀ i, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      dist (γ i u) (γ i v) = |u - v| * dist (x i) (y i) := fun i => (hγ i).2.2
  have ha' : a = 1 - b := by linarith
  have hza : ∀ i, dist (γ i (a * s + b * s')) (γ i s) = b * dist (γ i s) (γ i s') := by
    intro i
    rw [hdist i _ hz _ hs, hdist i _ hs _ hs', ha',
      show (1 - b) * s + b * s' - s = b * (s' - s) by ring, abs_mul, abs_of_nonneg hb,
      abs_sub_comm s' s]
    ring
  have hzb : ∀ i, dist (γ i (a * s + b * s')) (γ i s') = (1 - b) * dist (γ i s) (γ i s') := by
    intro i
    rw [hdist i _ hz _ hs', hdist i _ hs _ hs', ha',
      show (1 - b) * s + b * s' - s' = (1 - b) * (s - s') by ring, abs_mul,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - b)]
    ring
  set μ : (ι → Bool) → ℝ := fun w =>
    (if w = (fun _ => true) then b else 0) + (if w = (fun _ => false) then a else 0) with hμ
  have hμnn : ∀ w, 0 ≤ μ w := fun w => by
    simp only [hμ]
    split_ifs <;> linarith
  have hmass : ∑ w, μ w = 1 := by
    simp only [hμ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hmarg : ∀ i, (∑ w, if w i then μ w else 0) = b := by
    intro i
    have hTF : (fun _ : ι => true) ≠ (fun _ => false) := fun h => by
      simpa using congrFun h i
    rw [Finset.sum_eq_single (fun _ => true)]
    · simp only [hμ, ↓reduceIte, hTF, add_zero]
    · intro w _ hw
      by_cases hwi : w i = true
      · have hwF : w ≠ (fun _ => false) := fun h => by simp [h] at hwi
        simp [hμ, hwi, hw, hwF]
      · simp [hwi]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have key := hjc Y (toOAISpp P hTr hDi) T (fun i => γ i s) (fun i => γ i (a * s + b * s'))
    (fun i => γ i s') (fun _ => b) (fun _ => ⟨hb, by linarith⟩) hza hzb μ hμnn hmass hmarg
  have hsum : ∑ w : ι → Bool, μ w * (toOAISpp P hTr hDi).price T
      (fun i => if w i then γ i s' else γ i s) =
      b * (toOAISpp P hTr hDi).price T (fun i => γ i s') +
        a * (toOAISpp P hTr hDi).price T (fun i => γ i s) := by
    simp only [hμ, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Bool.false_eq_true]
  rw [hsum, toOAISpp_price P hTr hDi T hT, toOAISpp_price P hTr hDi T hT,
    toOAISpp_price P hTr hDi T hT] at key
  linarith

/-- **(H5) from OpenAI's theorems.** -/
theorem H_geod_of_OAI (hTr : OAI_rawLogPrice_transport K)
    (hDi : OAI_rawWireDistance_le_group_diagonal K)
    (hext : OAI_exists_complete_catZero_extension K) (hjc : OAI_joint_convexity K) : H_geod K :=
  ⟨H_geod_embed_of_OAI hTr hDi hext, H_geod_convex_of_OAI hTr hDi hjc⟩

/-- **(H7) from OpenAI's theorems.**  Only the existence part of `OAI_matrix_spectral_plane` is used
(not its convexity clause). -/
theorem H_euclid_of_OAI (hplane : OAI_matrix_spectral_plane K)
    (hflat : OAI_flatDiagonalLaw_chart K) (hfr : OAI_binaryDiagonal_fraction K) :
    H_euclid K := by
  obtain ⟨Q, -⟩ := hplane
  refine ⟨toSpectralSpace Q, fun S hS => ?_⟩
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := exists_ne_of_diam_pos hS
  have hSne : S.Nonempty := ⟨a, ha⟩
  have : Nonempty (EuclideanSpace ℝ (Fin 2)) := ⟨a⟩
  have : Nonempty S := ⟨⟨a, ha⟩⟩
  have hX := oaiCATZero_inner (EuclideanSpace ℝ (Fin 2))
  have hlaw := hflat _ Q hX (jointlyConvexDiagonal_of_fraction hfr Q hX)
    (EuclideanSpace ℝ (Fin 2)) Set.univ convex_univ id (fun x _ y _ => rfl) S hSne
    (Set.subset_univ _)
  rw [finset_image_id'] at hlaw
  unfold SpectralSpace.δ
  rw [toSpectralSpace_price', price_unit_two_eq_diagonal Q _ Subtype.val_injective,
    Finset.univ_eq_attach, Finset.attach_image_val, hlaw, oaiMeanWidth_eq_meanWidth]

/-- **(H9) from OpenAI's theorems.** -/
theorem H_patch_of_OAI (hTr : OAI_rawLogPrice_transport K)
    (hDi : OAI_rawWireDistance_le_group_diagonal K)
    (hext : OAI_exists_complete_catZero_extension K) (hflat : OAI_flatDiagonalLaw_chart K)
    (hfr : OAI_binaryDiagonal_fraction K) : H_patch K := by
  intro Y _ P Q m e he V hV hVQ
  classical
  obtain ⟨-, heiso, hconv, -⟩ := he
  obtain ⟨Z, _, R', ⟨ι⟩, -, hZ⟩ := hext Y (toOAISpp P hTr hDi)
  have hj : R'.JointlyConvexDiagonal hZ := jointlyConvexDiagonal_of_fraction hfr R' hZ
  obtain ⟨y₀, hy₀⟩ := hV
  have hQne : Nonempty Q := ⟨⟨y₀, hVQ hy₀⟩⟩
  let e' : EuclideanSpace ℝ (Fin m) → Z := fun v => ι.map ((Function.invFun e v : Q) : Y)
  have he'e : ∀ q : Q, e' (e q) = ι.map q := fun q => by
    show ι.map ((Function.invFun e (e q) : Q) : Y) = ι.map q
    rw [Function.leftInverse_invFun heiso.injective q]
  have hd : ∀ v ∈ Set.range e, ∀ w ∈ Set.range e, dist (e' v) (e' w) = dist v w := by
    rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩
    rw [he'e, he'e, ι.isometry.dist_eq, heiso.dist_eq]
    rfl
  let W : Finset Q := V.subtype (· ∈ Q)
  let S : Finset (EuclideanSpace ℝ (Fin m)) := W.image e
  have hSne : S.Nonempty :=
    ⟨e ⟨y₀, hVQ hy₀⟩, Finset.mem_image_of_mem e (Finset.mem_subtype.mpr hy₀)⟩
  have hSC : (S : Set (EuclideanSpace ℝ (Fin m))) ⊆ Set.range e := by
    intro v hv
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨q, rfl⟩
  have hlaw := hflat Z R' hZ hj _ (Set.range e) hconv e' hd S hSne hSC
  have himg : S.image e' = V.image ι.map := by
    ext z
    simp only [S, W, Finset.mem_image, Finset.mem_subtype]
    constructor
    · rintro ⟨v, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨q, hq, (he'e q).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e ⟨y, hVQ hy⟩, ⟨⟨y, hVQ hy⟩, hy, rfl⟩, he'e _⟩
  have hset : (S : Set (EuclideanSpace ℝ (Fin m))) = e '' {q : Q | (q : Y) ∈ V} := by
    ext v
    simp [S, W]
  have : Nonempty V := ⟨⟨y₀, hy₀⟩⟩
  have hinj : Function.Injective (ι.map ∘ fun s : V => (s : Y)) :=
    ι.isometry.injective.comp Subtype.val_injective
  have hu : Finset.univ.image (ι.map ∘ fun s : V => (s : Y)) = V.image ι.map := by
    rw [← Finset.image_image, Finset.univ_eq_attach, Finset.attach_image_val]
  unfold SpectralSpace.δ
  rw [← toOAISpp_price' P hTr hDi (unit 2 : Tensor K V) (unit_two_nonzero _), ← ι.price,
    price_unit_two_eq_diagonal R' _ hinj, hu, ← himg, hlaw, oaiMeanWidth_eq_meanWidth, hset]

/-- **(H5), (H6), (H7), (H9) from OpenAI's theorems** (restated in `Defs.lean`, `Defs2.lean`). -/
theorem H5_H6_H7_H9_of_OAI (hTr : OAI_rawLogPrice_transport K)
    (hDi : OAI_rawWireDistance_le_group_diagonal K) (hcat : OAI_catZero K)
    (hext : OAI_exists_complete_catZero_extension K) (hjc : OAI_joint_convexity K)
    (hplane : OAI_matrix_spectral_plane K) (hflat : OAI_flatDiagonalLaw_chart K)
    (hfr : OAI_binaryDiagonal_fraction K) :
    H_geod K ∧ H_cat K ∧ H_euclid K ∧ H_patch K :=
  ⟨H_geod_of_OAI hTr hDi hext hjc, H_cat_of_OAI hcat hTr hDi, H_euclid_of_OAI hplane hflat hfr,
    H_patch_of_OAI hTr hDi hext hflat hfr⟩

end CapsetPaper.OAIBridge
