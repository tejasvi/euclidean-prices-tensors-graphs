module

public import CapsetPaper.PartI.Proof.Lemma2_2
public import CapsetPaper.PartI.Proof.Prop4_5
public import CapsetPaper.PartI.Proof.Prop5_5
public import CapsetPaper.Metric.Proof.MeanWidth3
public import CapsetPaper.PartI.Euclid.Dist

/-!
# Lemma 5.4 (side bound): proof

Blow up `T` at the side point `y` (Lemma 2.2): `δ ≥ δ'`, the shared bit at
`p'ᵢ = Rᵢeᵢ, p'ⱼ = Rⱼeⱼ, p'ₖ = hω` in the tangent space, with `d(eᵢ, eⱼ) = π` (the halves of
`[pᵢ, pⱼ]`, `halves_angle_U`) and `d(eⱼ, ω) = βⱼ`.  For `βⱼ ∈ {0, π}` the bound follows from
`δ ≥ diam` (`dist_le_delta3`).  For `0 < βⱼ < π` blow up again at `z = (Rⱼ/2) eⱼ`: the directions
at `z` of the geodesics to the three points are `ψⱼ, ψₖ, ψᵢ` with `d(ψⱼ, ψᵢ) = π`,
`d(ψⱼ, ψₖ) = φ`, `d(ψₖ, ψᵢ) = π - φ` (planar angles in the sector over `[eⱼ, ω]`, `Geom.angle_chartRays`);
the cone over a geodesic `ψⱼ → ψₖ → ψᵢ` of length `π` is a flat closed half-plane (`halfPlane_flat`),
containing the doubly blown-up points at planar positions `(-(s+Rᵢ), 0)`, `(Rⱼ - s, 0)`,
`(h cos βⱼ - s, h sin βⱼ)`.  The patch law (H9) and the mean width of three points give `𝒲`.
-/

@[expose] public section

namespace CapsetPaper.PartI

open Set Filter Topology CapsetPaper.Geom
open CapsetPaper.CompHyp.ConeCert (calW)

universe u

/-! ### Halves of a geodesic in a uniquely geodesic space -/

theorem halves_angle_U {Z : Type*} [MetricSpace Z] (hU : IsUniquelyGeodesic Z) {a b : Z}
    {c : ℝ → Z} (hc : IsGeodesicPath c a b) {φ : ℝ} (hφ0 : 0 < φ) (hφθ : φ < dist a b) :
    alexAngle (geodPath (c φ) a) (geodPath (c φ) b) = Real.pi := by
  have hφI : φ ∈ Icc (0 : ℝ) (dist a b) := ⟨hφ0.le, hφθ.le⟩
  have hda : dist (c φ) a = φ := by rw [dist_comm]; exact hc.dist_start hφI
  have hdb : dist (c φ) b = dist a b - φ := hc.dist_end hφI
  have hga : IsGeodesicPath (fun τ => c (φ - τ)) (c φ) a := by
    refine ⟨by simp, by show c (φ - dist (c φ) a) = a; rw [hda, sub_self]; exact hc.1, ?_⟩
    intro s hs t ht
    rw [hda] at hs ht
    rw [hc.2.2 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    rw [show φ - s - (φ - t) = -(s - t) by ring, abs_neg]
  have hgb : IsGeodesicPath (fun τ => c (φ + τ)) (c φ) b := by
    refine ⟨by simp, by
      show c (φ + dist (c φ) b) = b
      rw [hdb, show φ + (dist a b - φ) = dist a b by ring]; exact hc.2.1, ?_⟩
    intro s hs t ht
    rw [hdb] at hs ht
    rw [hc.2.2 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    rw [show φ + s - (φ + t) = s - t by ring]
  have hpa : IsGeodesicPath (geodPath (c φ) a) (c φ) a := geodPath_spec ⟨_, hga⟩
  have hpb : IsGeodesicPath (geodPath (c φ) b) (c φ) b := geodPath_spec ⟨_, hgb⟩
  have hea := hU.2 (c φ) a _ _ hpa hga
  have heb := hU.2 (c φ) b _ _ hpb hgb
  have hε : 0 < min φ (dist a b - φ) := lt_min hφ0 (by linarith)
  apply alexAngle_of_const hpa.1 hε
  intro s hs s' hs'
  have hm1 := min_le_left φ (dist a b - φ)
  have hm2 := min_le_right φ (dist a b - φ)
  have hs1 : s ∈ Icc (0 : ℝ) (dist (c φ) a) := ⟨hs.1.le, by rw [hda]; linarith [hs.2]⟩
  have hs2 : s' ∈ Icc (0 : ℝ) (dist (c φ) b) := ⟨hs'.1.le, by rw [hdb]; linarith [hs'.2]⟩
  rw [hea hs1, heb hs2]
  unfold compAngle
  have d1 : dist (c φ) (c (φ - s)) = s := by
    rw [hc.2.2 _ hφI _ ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    rw [show φ - (φ - s) = s by ring, abs_of_pos hs.1]
  have d2 : dist (c φ) (c (φ + s')) = s' := by
    rw [hc.2.2 _ hφI _ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩]
    rw [show φ - (φ + s') = -s' by ring, abs_neg, abs_of_pos hs'.1]
  have d3 : dist (c (φ - s)) (c (φ + s')) = s + s' := by
    rw [hc.2.2 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩]
    rw [show φ - s - (φ + s') = -(s + s') by ring, abs_neg, abs_of_pos (by linarith [hs.1, hs'.1])]
  simp only
  rw [d1, d2, d3]
  have hs0 : s ≠ 0 := hs.1.ne'
  have hs0' : s' ≠ 0 := hs'.1.ne'
  rw [show (s ^ 2 + s' ^ 2 - (s + s') ^ 2) / (2 * s * s') = -1 by field_simp; ring,
    Real.arccos_neg_one]

/-! ### The blow-up package -/

/-- Lemma 2.2 in usable form: a tangent space with prices, a completed space of directions, a
convex cone embedding and the price inequality. -/
theorem blowup_package {k : Type u} [Field k] (hcalc : H_calc k) (hlim : H_limits k)
    (hgeod : H_geod k) (hcat : H_cat k) {Y : Type} [MetricSpace Y] (P : SpectralSpace k Y)
    (hHad : IsHadamard Y) (y : Y) (hg : ∃ c : ℝ → Y, IsGeodesicFrom c y) :
    ∃ (L : Type) (_ : MetricSpace L) (PL : SpectralSpace k L) (Sig : Type) (_ : MetricSpace Sig)
      (dir : (ℝ → Y) → Sig) (emb : ℝ → Sig → L),
      IsHadamard L ∧ IsDirectionsCompletion y dir ∧ IsConvexConeEmbedding emb ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Tensor k ι), T.Nonzero → ∀ p : ι → Y,
        PL.price T (fun m => emb (dist y (p m)) (directionOf dir y (p m))) ≤ P.price T p := by
  set ω : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hω : IsNonprincipal ω := Filter.hyperfilter_le_cofinite
  obtain ⟨L, _, cls, hL⟩ := ultralimit_exists_proof (fun _ => Y) ω (fun _ => y) tangentScale
    (fun n => by show (0 : ℝ) ≤ (n : ℝ) + 1; positivity)
  have htan : IsTangentUltralimit ω y cls := ⟨hω, hL⟩
  obtain ⟨Sig, _, dir, hdir⟩ := directions_completion_exists_proof Y y hg
  obtain ⟨⟨⟨PL, hPL⟩, hLHad⟩, hrest⟩ := lemma2_2 k hcalc hlim hgeod hcat Y P hHad y ω L cls htan
  obtain ⟨emb, hemb, -, hprice⟩ := hrest Sig dir hdir
  exact ⟨L, inferInstance, PL, Sig, inferInstance, dir, emb, hLHad, hdir, hemb, hprice PL hPL⟩

/-! ### Planar points and the half-plane chart -/

/-- A complex number as a point of `E2`. -/
noncomputable def toE2 (P : ℂ) : E2 := !₂[P.re, P.im]

theorem toE2_dist (P Q : ℂ) : dist (toE2 P) (toE2 Q) = ‖P - Q‖ := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Complex.norm_eq_sqrt_sq_add_sq]
  simp [toE2, Real.dist_eq, sq_abs]

theorem toE2_one (P : ℂ) : toE2 P 1 = P.im := by simp [toE2]

/-- The cone over a geodesic `Γ` of length `π` is a flat closed half-plane. -/
theorem halfPlane_flat {Sig : Type*} [MetricSpace Sig] {L : Type*} [MetricSpace L]
    {emb : ℝ → Sig → L} (hι : IsConeEmbedding emb) (hU : IsUniquelyGeodesic L) {a b : Sig}
    {Γ : ℝ → Sig} (hΓ : IsGeodesicPath Γ a b) (hab : dist a b = Real.pi) :
    ∃ e : (chart emb Γ '' {P : ℂ | 0 ≤ P.im}) → E2,
      IsFlatChart (chart emb Γ '' {P : ℂ | 0 ≤ P.im}) 2 e ∧
        ∀ P : ℂ, ∀ hP : 0 ≤ P.im, e ⟨chart emb Γ P, P, hP, rfl⟩ = toE2 P := by
  set UH : Set ℂ := {P : ℂ | 0 ≤ P.im} with hUH
  have harg : ∀ P ∈ UH, Complex.arg P ∈ Icc (0 : ℝ) (dist a b) := fun P hP =>
    ⟨Complex.arg_nonneg_iff.2 hP, by rw [hab]; exact Complex.arg_le_pi P⟩
  have hd : ∀ P ∈ UH, ∀ Q ∈ UH, dist (chart emb Γ P) (chart emb Γ Q) = ‖P - Q‖ :=
    fun P hP Q hQ => chart_dist hι hΓ (harg P hP) (harg Q hQ)
  have hinj : InjOn (chart emb Γ) UH := fun P hP Q hQ h => by
    have := hd P hP Q hQ
    rw [h, dist_self] at this
    exact sub_eq_zero.1 (norm_eq_zero.1 this.symm)
  set Q := chart emb Γ '' UH with hQ
  set e : Q → E2 := fun q => toE2 (Function.invFunOn (chart emb Γ) UH (q : L)) with he
  have hinv : ∀ q : Q, Function.invFunOn (chart emb Γ) UH (q : L) ∈ UH ∧
      chart emb Γ (Function.invFunOn (chart emb Γ) UH (q : L)) = q := fun q =>
    Function.invFunOn_pos q.2
  have heP : ∀ P : ℂ, ∀ hP : 0 ≤ P.im, e ⟨chart emb Γ P, P, hP, rfl⟩ = toE2 P := by
    intro P hP
    show toE2 (Function.invFunOn (chart emb Γ) UH (chart emb Γ P)) = toE2 P
    congr 1
    obtain ⟨h1, h2⟩ := hinv ⟨chart emb Γ P, P, hP, rfl⟩
    exact hinj h1 hP h2
  refine ⟨e, ⟨?_, ?_, ?_, ?_⟩, heP⟩
  · -- convex in `L`
    apply isGeodConvex_of_geodesics hU
    rintro _ ⟨P, hP, rfl⟩ _ ⟨P', hP', rfl⟩
    set D := ‖P' - P‖ with hD
    have hDd : dist (chart emb Γ P) (chart emb Γ P') = D := by
      rw [hd P hP P' hP', norm_sub_rev]
    rcases eq_or_lt_of_le (norm_nonneg (P' - P)) with h0 | hDpos
    · have hPP : P = P' := (sub_eq_zero.1 (norm_eq_zero.1 h0.symm)).symm
      subst hPP
      refine ⟨fun _ => chart emb Γ P, ⟨rfl, rfl, fun s hs t ht => ?_⟩, ?_⟩
      · rw [dist_self] at hs ht
        rw [le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1, dist_self, sub_self, abs_zero]
      · rintro _ ⟨τ, -, rfl⟩; exact ⟨P, hP, rfl⟩
    · set seg : ℝ → ℂ := fun τ => P + ((τ / D : ℝ) : ℂ) * (P' - P) with hseg
      have hsegUH : ∀ τ ∈ Icc (0 : ℝ) D, seg τ ∈ UH := by
        intro τ hτ
        have hl : 0 ≤ τ / D := div_nonneg hτ.1 hDpos.le
        have hl1 : τ / D ≤ 1 := (div_le_one hDpos).2 hτ.2
        show 0 ≤ (P + ((τ / D : ℝ) : ℂ) * (P' - P)).im
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.sub_im, zero_mul, add_zero]
        have := hP; have := hP'
        simp only [hUH, mem_setOf_eq] at *
        nlinarith
      refine ⟨fun τ => chart emb Γ (seg τ), ⟨?_, ?_, ?_⟩, ?_⟩
      · show chart emb Γ (P + ((0 / D : ℝ) : ℂ) * (P' - P)) = chart emb Γ P
        simp
      · show chart emb Γ (P + ((dist (chart emb Γ P) (chart emb Γ P') / D : ℝ) : ℂ) * (P' - P)) =
          chart emb Γ P'
        rw [hDd, div_self hDpos.ne']; simp
      · intro s hs t ht
        rw [hDd] at hs ht
        show dist (chart emb Γ (seg s)) (chart emb Γ (seg t)) = |s - t|
        rw [hd _ (hsegUH s hs) _ (hsegUH t ht)]
        simp only [hseg]
        rw [show P + ((s / D : ℝ) : ℂ) * (P' - P) - (P + ((t / D : ℝ) : ℂ) * (P' - P)) =
          (((s - t) / D : ℝ) : ℂ) * (P' - P) by push_cast; ring]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hDpos, ← hD,
          div_mul_cancel₀ _ hDpos.ne']
      · rintro _ ⟨τ, hτ, rfl⟩
        rw [hDd] at hτ
        exact ⟨seg τ, hsegUH τ hτ, rfl⟩
  · -- isometry
    apply Isometry.of_dist_eq
    intro q q'
    show dist (toE2 _) (toE2 _) = dist (q : L) (q' : L)
    rw [toE2_dist, ← hd _ (hinv q).1 _ (hinv q').1, (hinv q).2, (hinv q').2]
  · -- the range is the closed upper half-plane
    have hrange : range e = {x : E2 | 0 ≤ x 1} := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        show 0 ≤ toE2 _ 1
        rw [toE2_one]; exact (hinv q).1
      · intro hx
        refine ⟨⟨chart emb Γ ⟨x 0, x 1⟩, ⟨x 0, x 1⟩, hx, rfl⟩, ?_⟩
        rw [heP ⟨x 0, x 1⟩ hx]
        ext m; fin_cases m <;> simp [toE2]
    rw [hrange]
    have hlin : IsLinearMap ℝ (fun x : E2 => x 1) :=
      ⟨fun x y => by simp, fun c x => by simp⟩
    exact convex_halfSpace_ge hlin 0
  · -- nonempty interior
    refine ⟨toE2 ⟨0, 1⟩, ?_⟩
    have hsub : {x : E2 | 0 < x 1} ⊆ range e := by
      intro x hx
      have hx' : (0 : ℝ) ≤ (⟨x 0, x 1⟩ : ℂ).im := le_of_lt hx
      refine ⟨⟨chart emb Γ ⟨x 0, x 1⟩, ⟨x 0, x 1⟩, hx', rfl⟩, ?_⟩
      rw [heP ⟨x 0, x 1⟩ hx']
      ext m; fin_cases m <;> simp [toE2]
    have hopen : IsOpen {x : E2 | 0 < x 1} :=
      isOpen_lt continuous_const (by fun_prop)
    exact interior_mono hsub (hopen.mem_nhds (by simp [toE2]) |> mem_interior_iff_mem_nhds.2)

/-! ### `δ` of three distinct points -/

open Classical in
/-- For three distinct points, `δ(x₀, x₁, x₂)` (the shared bit on three legs) is `δ` of the set
`{x₀, x₁, x₂}`: both are `δ(S) log F(⟨2⟩ grouped)` by the local form, and the grouped unit
tensors are restriction-equivalent to the same diagonal tensor. -/
theorem delta3_eq_delta_image {k : Type u} [Field k] {Y : Type} [MetricSpace Y]
    (P : SpectralSpace k Y) (x : Fin 3 → Y) (hx : Function.Injective x) :
    δ3 P x = P.δ (Finset.univ.image x) := by
  set S : Finset Y := Finset.univ.image x with hS
  have hxS : ∀ l, x l ∈ S := fun l => Finset.mem_image_of_mem x (Finset.mem_univ l)
  set x' : Fin 3 → S := fun l => ⟨x l, hxS l⟩ with hx'def
  have hx' : Function.Injective x' := fun a b h => hx (congrArg Subtype.val h)
  have hsurj : ∀ s : S, s ∈ Set.range x' := by
    rintro ⟨s, hs⟩
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨l, rfl⟩
  have hbdd : Bornology.IsBounded (S : Set Y) := S.finite_toSet.isBounded
  have hpos : 0 < Metric.diam (S : Set Y) := by
    have h01 : x 0 ≠ x 1 := fun h => absurd (hx h) (by decide)
    have := Metric.dist_le_diam_of_mem hbdd (hxS 0) (hxS 1)
    exact lt_of_lt_of_le (dist_pos.2 h01) this
  haveI : Nonempty S := ⟨x' 0⟩
  obtain ⟨F, hF⟩ := P.local_form S hpos
  have h3 := hF (Fin 3) (Tensor.unit 2) x' (Euclid.unit_two_nonzero (Fin 3))
  have hS' := hF S (Tensor.unit 2) id (Euclid.unit_two_nonzero S)
  have hle1 : (Tensor.unit 2 : Tensor k (Fin 3)).group x' ≤ (Tensor.unit 2 : Tensor k S).group id :=
    Tensor.le_trans' (Tensor.group_le_diag_range (K := k) hx' 2)
      (Tensor.le_trans' (Tensor.diag_le_diag (K := k) (fun s _ => ⟨s, rfl⟩) 2)
        (Tensor.diag_range_le_group (K := k) (id : S → S) 2))
  have hle2 : (Tensor.unit 2 : Tensor k S).group id ≤ (Tensor.unit 2 : Tensor k (Fin 3)).group x' :=
    Tensor.le_trans' (Tensor.group_le_diag_range (K := k) Function.injective_id 2)
      (Tensor.le_trans' (Tensor.diag_le_diag (K := k) (fun s _ => hsurj s) 2)
        (Tensor.diag_range_le_group (K := k) x' 2))
  have hFeq : F ((Tensor.unit 2 : Tensor k (Fin 3)).group x') =
      F ((Tensor.unit 2 : Tensor k S).group id) :=
    le_antisymm (F.mono' _ _ hle1) (F.mono' _ _ hle2)
  show P.price (Tensor.unit 2 : Tensor k (Fin 3)) (fun i => ((x' i : S) : Y)) =
    P.price (Tensor.unit 2 : Tensor k S) (fun i => ((id i : S) : Y))
  rw [h3, hS', hFeq]

/-! ### The side bound -/

theorem max_eq_half (a b : ℝ) : max a b = (a + b + |a - b|) / 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

theorem calW_neg_one {Ra Rb h : ℝ} (hb : 0 ≤ Rb) (hh : 0 ≤ h) :
    calW Ra Rb h (-1) = Rb + max Ra h := by
  unfold calW
  rw [show Ra ^ 2 + h ^ 2 + 2 * Ra * h * -1 = (Ra - h) ^ 2 by ring,
    show Rb ^ 2 + h ^ 2 - 2 * Rb * h * -1 = (Rb + h) ^ 2 by ring, Real.sqrt_sq_eq_abs,
    Real.sqrt_sq (by linarith), max_eq_half]
  ring

theorem calW_one {Ra Rb h : ℝ} (ha : 0 ≤ Ra) (hh : 0 ≤ h) :
    calW Ra Rb h 1 = Ra + max Rb h := by
  unfold calW
  rw [show Ra ^ 2 + h ^ 2 + 2 * Ra * h * 1 = (Ra + h) ^ 2 by ring,
    show Rb ^ 2 + h ^ 2 - 2 * Rb * h * 1 = (Rb - h) ^ 2 by ring, Real.sqrt_sq (by linarith),
    Real.sqrt_sq_eq_abs, max_eq_half]
  ring

/-- The sum of the three pairwise distances does not depend on the labelling. -/
theorem three_dist_perm {X : Type*} [MetricSpace X] (x : Fin 3 → X) {i j l : Fin 3} (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) :
    dist (x 0) (x 1) + dist (x 1) (x 2) + dist (x 0) (x 2) =
      dist (x i) (x j) + dist (x j) (x l) + dist (x i) (x l) := by
  have c1 := dist_comm (x 0) (x 1)
  have c2 := dist_comm (x 1) (x 2)
  have c3 := dist_comm (x 0) (x 2)
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first
    | exact absurd rfl hij
    | exact absurd rfl hil
    | exact absurd rfl hjl
    | ((try simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> linarith)

theorem fin3_cases {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (m : Fin 3) :
    m = i ∨ m = j ∨ m = l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;> simp_all

set_option maxHeartbeats 1000000 in
/-- **The second blow-up** of Lemma 5.4: in a Hadamard spectral space `L₁` containing a cone over a
CAT(1) space, for `p'ᵢ = Rᵢeᵢ`, `p'ⱼ = Rⱼeⱼ`, `p'ₖ = hω` with `d(eᵢ, eⱼ) = π` and
`d(eⱼ, ω) = βⱼ ∈ (0, π)`: `𝒲(Rᵢ, Rⱼ, h, cos βⱼ) ≤ δ(p')`. -/
theorem second_blowup {k : Type u} [Field k] (hcalc : H_calc k) (hlim : H_limits k)
    (hgeod : H_geod k) (hcat : H_cat k) (hpatch : H_patch k)
    {L₁ : Type} [MetricSpace L₁] (PL₁ : SpectralSpace k L₁) (hL₁ : IsHadamard L₁)
    {Sig₁ : Type} [MetricSpace Sig₁] (hcat1 : IsCAT1 Sig₁) (hdiam1 : DiamLePi Sig₁)
    {emb₁ : ℝ → Sig₁ → L₁} (hι₁ : IsConeEmbedding emb₁) (p' : Fin 3 → L₁) {i j l : Fin 3}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) {Ri Rj h : ℝ} {e : Fin 3 → Sig₁} (hRi : 0 < Ri)
    (hRj : 0 < Rj) (hpos : 0 < h) (deij : dist (e i) (e j) = Real.pi) {βj : ℝ}
    (dejl : dist (e j) (e l) = βj) (hβpos : 0 < βj) (hβlt : βj < Real.pi)
    (hp'i : p' i = emb₁ Ri (e i)) (hp'j : p' j = emb₁ Rj (e j)) (hp'l : p' l = emb₁ h (e l)) :
    calW Ri Rj h (Real.cos βj) ≤ δ3 PL₁ p' := by
  classical
  have hU₁ := cat0_uniquelyGeodesic L₁ hL₁.1
  have hβπ : βj ≤ Real.pi := hβlt.le
  set s := Rj / 2 with hsdef
  have hs : 0 < s := by positivity
  have hsRj : s < Rj := by linarith
  set z := emb₁ s (e j) with hzdef
  set qi := emb₁ Ri (e i) with hqi
  set qj := emb₁ Rj (e j) with hqj
  set ql := emb₁ h (e l) with hql
  have hσ : IsGeodesicPath (geodPath (e j) (e l)) (e j) (e l) :=
    geodPath_spec (hcat1.1 (e j) (e l) (by rw [dejl]; exact hβlt))
  have deji : dist (e j) (e i) = Real.pi := by rw [dist_comm]; exact deij
  have hcosβ : Real.cos βj < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hβπ hβpos; rwa [Real.cos_zero] at this
  have hsinβ : 0 < Real.sin βj := Real.sin_pos_of_pos_of_lt_pi hβpos hβlt
  -- distances from `z`
  have hDj : dist z qj = Rj - s := by
    rw [hqj, radial_dist hι₁ (e j) hs.le hRj.le, abs_sub_comm, abs_of_pos (by linarith)]
  have hDi : dist z qi = s + Ri :=
    cone_antipodal_proof Sig₁ L₁ emb₁ hι₁ (e j) (e i) s Ri hs.le hRi.le deji
  have hDl2 : dist z ql = Real.sqrt (s ^ 2 + h ^ 2 - 2 * s * h * Real.cos βj) := by
    rw [hql, hι₁ s h (e j) (e l) hs.le hpos.le, coneDist, dejl]
  have hDlpos : 0 < dist z ql := by
    rw [hDl2]
    apply Real.sqrt_pos.2
    nlinarith [sq_nonneg (s - h), mul_pos hs hpos]
  have hne_j : qj ≠ z := fun hh => by have := hDj; rw [hh, dist_self] at this; linarith
  have hne_i : qi ≠ z := fun hh => by have := hDi; rw [hh, dist_self] at this; linarith
  have hne_l : ql ≠ z := fun hh => by
    have := hDlpos; rw [hh, dist_self] at this; exact lt_irrefl _ this
  -- the three geodesics from `z` as rays in the sector chart over `[eⱼ, ω]`
  obtain ⟨-, -, -, -, -, hradj⟩ := target_ray hU₁ hι₁ hcat1 hdiam1 hs hRj.le hne_j rfl rfl rfl
  obtain ⟨-, -, -, -, -, hradi⟩ := target_ray hU₁ hι₁ hcat1 hdiam1 hs hRi.le hne_i rfl rfl rfl
  obtain ⟨-, -, hul, -, hchl, -⟩ := target_ray hU₁ hι₁ hcat1 hdiam1 hs hpos.le hne_l rfl rfl rfl
  set cl := (h * Real.cos (dist (e j) (e l)) - s) / dist z ql with hcl
  set sl := h * Real.sin (dist (e j) (e l)) / dist z ql with hsl
  have hcj1 : (Rj * Real.cos (dist (e j) (e j)) - s) / dist z qj = 1 := by
    rw [dist_self, Real.cos_zero, mul_one, hDj, div_self (by linarith)]
  have hsj0 : Rj * Real.sin (dist (e j) (e j)) / dist z qj = 0 := by
    rw [dist_self, Real.sin_zero, mul_zero, zero_div]
  have hci1 : (Ri * Real.cos (dist (e j) (e i)) - s) / dist z qi = -1 := by
    rw [deji, Real.cos_pi, hDi]; field_simp; ring
  have hsi0 : Ri * Real.sin (dist (e j) (e i)) / dist z qi = 0 := by
    rw [deji, Real.sin_pi, mul_zero, zero_div]
  have hJ := (hradj hsj0).toChart hσ
  have hI := (hradi hsi0).toChart hσ
  have hL := hchl (by rw [dejl]; exact hβlt)
  rw [hcj1] at hJ
  rw [hci1] at hI
  have hslpos : 0 < sl := by
    rw [hsl, dejl]; exact div_pos (mul_pos hpos hsinβ) hDlpos
  have hcl_lt : cl ^ 2 < 1 := by linarith [hul, pow_pos hslpos 2]
  have habs : |cl| < 1 := (sq_lt_one_iff_abs_lt_one cl).1 hcl_lt
  have hcl1 : cl < 1 := (abs_lt.1 habs).2
  have hcl2 : -1 < cl := (abs_lt.1 habs).1
  have ajl : alexAngle (geodPath z qj) (geodPath z ql) = Real.arccos cl := by
    rw [angle_chartRays hι₁ hs hJ hL]; congr 1; ring
  have ali : alexAngle (geodPath z ql) (geodPath z qi) = Real.pi - Real.arccos cl := by
    rw [angle_chartRays hι₁ hs hL hI, ← Real.arccos_neg]; congr 1; ring
  have aji : alexAngle (geodPath z qj) (geodPath z qi) = Real.pi := by
    rw [angle_chartRays hι₁ hs hJ hI, show (1 : ℝ) * -1 + 0 * 0 = -1 by ring, Real.arccos_neg_one]
  -- the second blow-up
  have hgz : ∀ q : L₁, IsGeodesicPath (geodPath z q) z q := fun q => geodPath_spec (hL₁.1.1 z q)
  have hfGj : IsGeodesicFrom (geodPath z qj) z := ⟨(hgz qj).1, _, by rw [hDj]; linarith, (hgz qj).2.2⟩
  have hfGi : IsGeodesicFrom (geodPath z qi) z := ⟨(hgz qi).1, _, by rw [hDi]; linarith, (hgz qi).2.2⟩
  have hfGl : IsGeodesicFrom (geodPath z ql) z := ⟨(hgz ql).1, _, hDlpos, (hgz ql).2.2⟩
  obtain ⟨L₂, _, PL₂, Sig₂, _, dir₂, emb₂, hL₂, hdir₂, hemb₂, hprice₂⟩ :=
    blowup_package hcalc hlim hgeod hcat PL₁ hL₁ z ⟨_, hfGj⟩
  have hSig₂ := directions_CAT1_proof L₁ hL₁.1 z Sig₂ dir₂ hdir₂
  have hU₂ := cat0_uniquelyGeodesic L₂ hL₂.1
  set ψi := dir₂ (geodPath z qi) with hψi
  set ψj := dir₂ (geodPath z qj) with hψj
  set ψl := dir₂ (geodPath z ql) with hψl
  set p'' : Fin 3 → L₂ := fun m => emb₂ (dist z (p' m)) (directionOf dir₂ z (p' m)) with hp''def
  have hδ₂ : δ3 PL₂ p'' ≤ δ3 PL₁ p' := hprice₂ (Fin 3) (Tensor.unit 2) (unit2_nonzero k) p'
  have hp''i : p'' i = emb₂ (s + Ri) ψi := by
    show emb₂ (dist z (p' i)) (dir₂ (geodPath z (p' i))) = _; rw [hp'i, hDi]
  have hp''j : p'' j = emb₂ (Rj - s) ψj := by
    show emb₂ (dist z (p' j)) (dir₂ (geodPath z (p' j))) = _; rw [hp'j, hDj]
  have hp''l : p'' l = emb₂ (dist z ql) ψl := by
    show emb₂ (dist z (p' l)) (dir₂ (geodPath z (p' l))) = _; rw [hp'l]
  set φl := Real.arccos cl with hφl
  have hφl0 : 0 < φl := Real.arccos_pos.2 hcl1
  have hφlπ : φl < Real.pi := Real.arccos_lt_pi.2 hcl2
  have dψjl : dist ψj ψl = φl := by rw [hdir₂.2.1 _ _ hfGj hfGl, ajl]
  have dψli : dist ψl ψi = Real.pi - φl := by rw [hdir₂.2.1 _ _ hfGl hfGi, ali]
  have dψji : dist ψj ψi = Real.pi := by rw [hdir₂.2.1 _ _ hfGj hfGi, aji]
  have hΓ₁ : IsGeodesicPath (geodPath ψj ψl) ψj ψl :=
    geodPath_spec (hSig₂.1.1 _ _ (by rw [dψjl]; exact hφlπ))
  have hΓ₂ : IsGeodesicPath (geodPath ψl ψi) ψl ψi :=
    geodPath_spec (hSig₂.1.1 _ _ (by rw [dψli]; linarith))
  have hΓ := hΓ₁.concat hΓ₂ (by rw [dψjl, dψli, dψji]; ring)
  set Γ := fun τ => if τ ≤ dist ψj ψl then geodPath ψj ψl τ
    else geodPath ψl ψi (τ - dist ψj ψl) with hΓdef
  obtain ⟨e₂, hflat, he₂⟩ := halfPlane_flat hemb₂.1 hU₂ hΓ dψji
  -- the planar positions of the doubly blown-up points
  set Pm : Fin 3 → ℂ := fun m => if m = i then ⟨-(s + Ri), 0⟩ else if m = j then ⟨Rj - s, 0⟩
    else ⟨h * Real.cos βj - s, h * Real.sin βj⟩ with hPmdef
  have hPmi : Pm i = ⟨-(s + Ri), 0⟩ := by simp [hPmdef]
  have hPmj : Pm j = ⟨Rj - s, 0⟩ := by simp [hPmdef, Ne.symm hij]
  have hPml : Pm l = ⟨h * Real.cos βj - s, h * Real.sin βj⟩ := by
    simp [hPmdef, Ne.symm hil, Ne.symm hjl]
  have hm3 := fin3_cases hij hil hjl
  have hPmUH : ∀ m, 0 ≤ (Pm m).im := by
    intro m
    rcases hm3 m with hm | hm | hm <;> rw [hm]
    · rw [hPmi]
    · rw [hPmj]
    · rw [hPml]; exact (mul_pos hpos hsinβ).le
  have hchart : ∀ m, chart emb₂ Γ (Pm m) = p'' m := by
    intro m
    rcases hm3 m with hm | hm | hm <;> rw [hm]
    · rw [hPmi, hp''i]
      unfold chart
      have hneg : (⟨-(s + Ri), 0⟩ : ℂ) = ((-(s + Ri) : ℝ) : ℂ) := Complex.ext rfl rfl
      rw [hneg, Complex.arg_ofReal_of_neg (by linarith), Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith), neg_neg, ← dψji, hΓ.2.1]
    · rw [hPmj, hp''j]
      unfold chart
      have hpos' : (⟨Rj - s, 0⟩ : ℂ) = ((Rj - s : ℝ) : ℂ) := Complex.ext rfl rfl
      rw [hpos', Complex.arg_ofReal_of_nonneg (by linarith), Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith), hΓ.1]
    · rw [hPml, hp''l]
      unfold chart
      set Pl : ℂ := ⟨h * Real.cos βj - s, h * Real.sin βj⟩ with hPl
      have hPlim : 0 < Pl.im := mul_pos hpos hsinβ
      have hPlne : Pl ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0
        rw [Complex.zero_im] at this; linarith
      have hnorm : ‖Pl‖ = dist z ql := by
        rw [hDl2, hPl, cnorm_mk]; congr 1
        linear_combination h ^ 2 * Real.sin_sq_add_cos_sq βj
      have harg : Complex.arg Pl = φl := by
        have hc := Complex.cos_arg hPlne
        rw [hnorm] at hc
        have hcl' : cl = Pl.re / dist z ql := by rw [hcl, dejl]
        rw [hφl, hcl', ← hc, Real.arccos_cos (Complex.arg_nonneg_iff.2 hPlim.le)
          (Complex.arg_le_pi _)]
      rw [hnorm, harg]
      have : Γ φl = ψl := by
        show (if φl ≤ dist ψj ψl then geodPath ψj ψl φl
          else geodPath ψl ψi (φl - dist ψj ψl)) = ψl
        rw [if_pos (le_of_eq dψjl.symm), ← dψjl, hΓ₁.2.1]
      rw [this]
  -- the flat half-plane and the patch law
  set V : Finset L₂ := Finset.univ.image p'' with hV
  have hVQ : (V : Set L₂) ⊆ chart emb₂ Γ '' {P : ℂ | 0 ≤ P.im} := by
    intro q hq
    rw [hV, Finset.coe_image] at hq
    obtain ⟨m, -, rfl⟩ := hq
    exact ⟨Pm m, hPmUH m, hchart m⟩
  have hVne : V.Nonempty := ⟨p'' 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have hpat := hpatch L₂ PL₂ _ 2 e₂ hflat V hVne hVQ
  have himg : e₂ '' {q : (chart emb₂ Γ '' {P : ℂ | 0 ≤ P.im}) | (q : L₂) ∈ V} =
      ({toE2 (Pm 0), toE2 (Pm 1), toE2 (Pm 2)} : Set E2) := by
    ext x
    constructor
    · rintro ⟨q, hqV, rfl⟩
      have hq' : (q : L₂) ∈ V := hqV
      rw [hV, Finset.mem_image] at hq'
      obtain ⟨m, -, hm⟩ := hq'
      have hq : q = ⟨chart emb₂ Γ (Pm m), Pm m, hPmUH m, rfl⟩ :=
        Subtype.ext (by rw [← hm, ← hchart m])
      rw [hq, he₂ (Pm m) (hPmUH m)]
      fin_cases m <;> simp
    · intro hx
      have hmem : ∀ m, (⟨chart emb₂ Γ (Pm m), Pm m, hPmUH m, rfl⟩ :
          (chart emb₂ Γ '' {P : ℂ | 0 ≤ P.im})) ∈
          {q : (chart emb₂ Γ '' {P : ℂ | 0 ≤ P.im}) | (q : L₂) ∈ V} :=
        fun m => by
          show chart emb₂ Γ (Pm m) ∈ V
          rw [hchart m]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨_, hmem 0, he₂ _ (hPmUH 0)⟩
      · exact ⟨_, hmem 1, he₂ _ (hPmUH 1)⟩
      · exact ⟨_, hmem 2, he₂ _ (hPmUH 2)⟩
  have hmw := meanWidthThreePoints_proof (fun m => toE2 (Pm m))
  have hhp : halfPerim (fun m => toE2 (Pm m)) = calW Ri Rj h (Real.cos βj) := by
    unfold halfPerim
    rw [three_dist_perm (fun m => toE2 (Pm m)) hij hil hjl]
    simp only [toE2_dist, hPmi, hPmj, hPml]
    rw [cmk_sub, cmk_sub, cmk_sub, cnorm_mk, cnorm_mk, cnorm_mk]
    have e1 : Real.sqrt ((-(s + Ri) - (Rj - s)) ^ 2 + ((0 : ℝ) - 0) ^ 2) = Ri + Rj := by
      rw [show (-(s + Ri) - (Rj - s)) ^ 2 + ((0 : ℝ) - 0) ^ 2 = (Ri + Rj) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    have e2 : Real.sqrt ((Rj - s - (h * Real.cos βj - s)) ^ 2 + (0 - h * Real.sin βj) ^ 2) =
        Real.sqrt (Rj ^ 2 + h ^ 2 - 2 * Rj * h * Real.cos βj) := by
      congr 1; linear_combination h ^ 2 * Real.sin_sq_add_cos_sq βj
    have e3 : Real.sqrt ((-(s + Ri) - (h * Real.cos βj - s)) ^ 2 + (0 - h * Real.sin βj) ^ 2) =
        Real.sqrt (Ri ^ 2 + h ^ 2 + 2 * Ri * h * Real.cos βj) := by
      congr 1; linear_combination h ^ 2 * Real.sin_sq_add_cos_sq βj
    rw [e1, e2, e3]
    unfold calW
    ring
  -- injectivity of `p''`
  have hargUH : ∀ m, Complex.arg (Pm m) ∈ Icc (0 : ℝ) (dist ψj ψi) := fun m =>
    ⟨Complex.arg_nonneg_iff.2 (hPmUH m), by rw [dψji]; exact Complex.arg_le_pi _⟩
  have hdist'' : ∀ a b, dist (p'' a) (p'' b) = ‖Pm a - Pm b‖ := fun a b => by
    rw [← hchart a, ← hchart b, chart_dist hemb₂.1 hΓ (hargUH a) (hargUH b)]
  have hsinpos : 0 < h * Real.sin βj := mul_pos hpos hsinβ
  have hPne : ∀ a b, a ≠ b → Pm a ≠ Pm b := by
    intro a b hab hPab
    rcases hm3 a with ha | ha | ha <;> rcases hm3 b with hb | hb | hb <;>
      rw [ha, hb] at hPab hab <;>
      first
      | exact hab rfl
      | (simp only [hPmi, hPmj, hPml, Complex.ext_iff] at hPab
         obtain ⟨h1, h2⟩ := hPab
         linarith)
  have hinj : Function.Injective p'' := by
    intro a b hab
    by_contra hne
    have h0 := hdist'' a b
    rw [hab, dist_self] at h0
    exact hPne a b hne (sub_eq_zero.1 (norm_eq_zero.1 h0.symm))
  have hbr := delta3_eq_delta_image PL₂ p'' hinj
  calc calW Ri Rj h (Real.cos βj) = halfPerim (fun m => toE2 (Pm m)) := hhp.symm
    _ = meanWidth ({toE2 (Pm 0), toE2 (Pm 1), toE2 (Pm 2)} : Set E2) := hmw.symm
    _ = PL₂.δ V := by rw [hpat, himg]
    _ = δ3 PL₂ p'' := hbr.symm
    _ ≤ δ3 PL₁ p' := hδ₂

/-- **One half of the side bound** (Lemma 5.4, `h > 0`): `𝒲(Rᵢ, Rⱼ, h, cos βⱼ) ≤ δ`. -/
theorem side_bound_one {k : Type u} [Field k] (hcalc : H_calc k) (hlim : H_limits k)
    (hgeod : H_geod k) (hcat : H_cat k) (hpatch : H_patch k)
    {T : Type} [MetricSpace T] (P : SpectralSpace k T) (hHad : IsHadamard T) (p : Fin 3 → T)
    {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) {y : T}
    (hseg : y ∈ geodSeg (p i) (p j)) (hyi : y ≠ p i) (hyj : y ≠ p j) (hpos : 0 < dist y (p l)) :
    calW (dist y (p i)) (dist y (p j)) (dist y (p l)) (Real.cos (angleAt y (p l) (p j))) ≤
      δ3 P p := by
  classical
  have hT : IsCAT0 T := hHad.1
  have hU := cat0_uniquelyGeodesic T hT
  set Ri := dist y (p i) with hRidef
  set Rj := dist y (p j) with hRjdef
  set h := dist y (p l) with hhdef
  have hRi : 0 < Ri := dist_pos.2 hyi
  have hRj : 0 < Rj := dist_pos.2 hyj
  have hgm : ∀ m, IsGeodesicPath (geodPath y (p m)) y (p m) := fun m =>
    geodPath_spec (hT.1 y (p m))
  have hfi : IsGeodesicFrom (geodPath y (p i)) y := ⟨(hgm i).1, Ri, hRi, (hgm i).2.2⟩
  have hfj : IsGeodesicFrom (geodPath y (p j)) y := ⟨(hgm j).1, Rj, hRj, (hgm j).2.2⟩
  have hfl : IsGeodesicFrom (geodPath y (p l)) y := ⟨(hgm l).1, h, hpos, (hgm l).2.2⟩
  -- the halves of `[pᵢ, pⱼ]` at `y`
  obtain ⟨c, hc⟩ := hT.1 (p i) (p j)
  have hsum := dist_add_of_mem_geodSeg hseg
  have hyc : c (dist (p i) y) = y := eq_of_dist_add_eq hU hc hsum
  have hhalf : alexAngle (geodPath y (p i)) (geodPath y (p j)) = Real.pi := by
    have h1 : 0 < dist (p i) y := by rw [dist_comm]; exact hRi
    have h2 : dist (p i) y < dist (p i) (p j) := by rw [← hsum]; linarith
    have := halves_angle_U hU hc h1 h2
    rwa [hyc] at this
  -- first blow-up, at `y`
  obtain ⟨L₁, _, PL₁, Sig₁, _, dir₁, emb₁, hL₁, hdir₁, hemb₁, hprice₁⟩ :=
    blowup_package hcalc hlim hgeod hcat P hHad y ⟨_, hfi⟩
  have hSig₁ := directions_CAT1_proof T hT y Sig₁ dir₁ hdir₁
  have hι₁ := hemb₁.1
  have hU₁ := cat0_uniquelyGeodesic L₁ hL₁.1
  set e : Fin 3 → Sig₁ := fun m => directionOf dir₁ y (p m) with hedef
  set p' : Fin 3 → L₁ := fun m => emb₁ (dist y (p m)) (e m) with hp'def
  have hδ₁ : δ3 PL₁ p' ≤ δ3 P p := hprice₁ (Fin 3) (Tensor.unit 2) (unit2_nonzero k) p
  have deij : dist (e i) (e j) = Real.pi := by
    show dist (dir₁ (geodPath y (p i))) (dir₁ (geodPath y (p j))) = Real.pi
    rw [hdir₁.2.1 _ _ hfi hfj, hhalf]
  set βj := angleAt y (p l) (p j) with hβjdef
  have dejl : dist (e j) (e l) = βj := by
    show dist (dir₁ (geodPath y (p j))) (dir₁ (geodPath y (p l))) =
      alexAngle (geodPath y (p l)) (geodPath y (p j))
    rw [hdir₁.2.1 _ _ hfj hfl, alexAngle_comm ((hgm j).1.trans (hgm l).1.symm)]
  have hβ0 : 0 ≤ βj := alexAngle_nonneg' _ _
  have hβπ : βj ≤ Real.pi := alexAngle_le_pi' _ _
  have hp'i : p' i = emb₁ Ri (e i) := rfl
  have hp'j : p' j = emb₁ Rj (e j) := rfl
  have hp'l : p' l = emb₁ h (e l) := rfl
  have dij' : dist (p' i) (p' j) = Ri + Rj :=
    cone_antipodal_proof Sig₁ L₁ emb₁ hι₁ (e i) (e j) Ri Rj hRi.le hRj.le deij
  have hdij := Euclid.dist_le_delta3 PL₁ p' i j
  rcases eq_or_lt_of_le hβπ with hβeq | hβlt
  · -- `βⱼ = π`
    have djl' : dist (p' j) (p' l) = Rj + h :=
      cone_antipodal_proof Sig₁ L₁ emb₁ hι₁ (e j) (e l) Rj h hRj.le hpos.le (dejl.trans hβeq)
    have hdjl := Euclid.dist_le_delta3 PL₁ p' j l
    rw [hβeq, Real.cos_pi, calW_neg_one hRj.le hpos.le]
    refine le_trans ?_ hδ₁
    rcases le_total Ri h with hc' | hc'
    · rw [max_eq_right hc']; linarith
    · rw [max_eq_left hc']; linarith
  rcases eq_or_lt_of_le hβ0 with hβeq0 | hβpos
  · -- `βⱼ = 0`
    have hel : e l = e j := dist_eq_zero.1 (by rw [dist_comm, dejl, ← hβeq0])
    have dil' : dist (p' i) (p' l) = Ri + h := by
      rw [hp'i, hp'l, hel]
      exact cone_antipodal_proof Sig₁ L₁ emb₁ hι₁ (e i) (e j) Ri h hRi.le hpos.le deij
    have hdil := Euclid.dist_le_delta3 PL₁ p' i l
    rw [← hβeq0, Real.cos_zero, calW_one hRi.le hpos.le]
    refine le_trans ?_ hδ₁
    rcases le_total Rj h with hc' | hc'
    · rw [max_eq_right hc']; linarith
    · rw [max_eq_left hc']; linarith
  -- `0 < βⱼ < π`: the second blow-up
  exact le_trans (second_blowup hcalc hlim hgeod hcat hpatch PL₁ hL₁ hSig₁.1 hSig₁.2 hι₁
    p' hij hil hjl hRi hRj hpos deij dejl hβpos hβlt rfl rfl rfl) hδ₁

theorem geodSeg_symm {X : Type*} [MetricSpace X] {a b y : X} (h : y ∈ geodSeg a b) :
    y ∈ geodSeg b a := by
  obtain ⟨c, hc, τ, hτ, rfl⟩ := h
  refine ⟨_, hc.reverse, dist a b - τ, ⟨by linarith [hτ.2], by rw [dist_comm]; linarith [hτ.1]⟩, ?_⟩
  show c (dist a b - (dist a b - τ)) = c τ
  ring_nf

/-- **Lemma 5.4 (side bound).** -/
theorem lemma5_4 : Lemma5_4.{u} := by
  intro k _ hcalc hlim hgeod hcat hpatch T _ P Sig _ emb u r hdata i j l hij hil hjl
  intro p y hseg hyi hyj
  have hHad : IsHadamard T := hdata.1
  refine ⟨fun hpos => max_le ?_ ?_, fun _ => ?_⟩
  · exact side_bound_one hcalc hlim hgeod hcat hpatch P hHad p hij hil hjl hseg hyi hyj hpos
  · exact side_bound_one hcalc hlim hgeod hcat hpatch P hHad p (Ne.symm hij) hjl hil
      (geodSeg_symm hseg) hyj hyi hpos
  · have hsum := dist_add_of_mem_geodSeg hseg
    rw [dist_comm y (p i), hsum]
    exact Euclid.dist_le_delta3 P p i j

/-- **Proposition 5.5 (side certificate).** -/
theorem prop5_5 : Prop5_5.{u} := prop5_5_of_lemma5_4 lemma5_4

end CapsetPaper.PartI

end

#print axioms CapsetPaper.PartI.lemma5_4
#print axioms CapsetPaper.PartI.prop5_5
