module

public import CapsetPaper.PartI.Proof.Lemma5_4
public import CapsetPaper.PartI.Euclid.FlatIneq

/-!
# Proposition 4.3 (the vertex case): proof

`prop4_3 : Prop4_3`.  Let the site `x_k` be a weighted Fermat point.  If it coincides with another
site, `FW ≤ max d ≤ δ`.  Otherwise blow up at `x_k` (Lemma 2.2): with `α` the angle between the
directions `eᵢ, eⱼ` of `[x_k, xᵢ]`, `[x_k, xⱼ]`:
* `α = π`: `δ ≥ |d_{ki}eᵢ, d_{kj}eⱼ| = d_{ki} + d_{kj} ≥ FW`;
* `α < π`: the first-order condition at the site (`site_first_order`), extended to `Σ̄` and
  evaluated along `[eᵢ, eⱼ]`, gives `|wᵢēᵢ + wⱼēⱼ| ≤ w_k`, so `0` is a weighted Fermat point of
  the planar triangle `x̄` (`planar_vertex_fermat`) and `FW(x) = FW(x̄) ≤ W(x̄)` (Lemma 4.2);
  the three blown-up points lie in the flat sector over `[eᵢ, eⱼ]` (`sector_flat`) and form a
  triangle congruent to `x̄`, so (H9) gives `δ ≥ W(x̄)` (for `α = 0`, `δ ≥ diam = W(x̄)`).
-/

@[expose] public section

namespace CapsetPaper.PartI

open Set Filter Topology CapsetPaper.Geom

universe u

/-! ### Planar sectors -/

/-- The closed planar sector `{r e^{iφ} : r ≥ 0, 0 ≤ φ ≤ α}` (for `0 < α ≤ π`). -/
def sectorSet (α : ℝ) : Set ℂ := {P : ℂ | 0 ≤ P.im ∧ P.im * Real.cos α ≤ P.re * Real.sin α}

theorem arg_mem_of_sector {α : ℝ} (hα0 : 0 < α) (hαπ : α ≤ Real.pi) {P : ℂ}
    (hP : P ∈ sectorSet α) : Complex.arg P ∈ Icc 0 α := by
  by_cases h0 : P = 0
  · rw [h0, Complex.arg_zero]; exact ⟨le_rfl, hα0.le⟩
  refine ⟨Complex.arg_nonneg_iff.2 hP.1, ?_⟩
  by_contra hgt
  push Not at hgt
  have hφπ : Complex.arg P ≤ Real.pi := Complex.arg_le_pi P
  have hn : 0 < ‖P‖ := norm_pos_iff.2 h0
  have hre : P.re = ‖P‖ * Real.cos (Complex.arg P) := (Complex.norm_mul_cos_arg P).symm
  have him : P.im = ‖P‖ * Real.sin (Complex.arg P) := (Complex.norm_mul_sin_arg P).symm
  have hsin : Real.sin (α - Complex.arg P) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have e : P.re * Real.sin α - P.im * Real.cos α = ‖P‖ * Real.sin (α - Complex.arg P) := by
    rw [hre, him, Real.sin_sub]; ring
  have h2 := hP.2
  nlinarith [mul_neg_of_pos_of_neg hn hsin]

theorem sector_segment {α : ℝ} {P Q : ℂ} (hP : P ∈ sectorSet α) (hQ : Q ∈ sectorSet α) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : P + (t : ℂ) * (Q - P) ∈ sectorSet α := by
  obtain ⟨hP1, hP2⟩ := hP
  obtain ⟨hQ1, hQ2⟩ := hQ
  simp only [sectorSet, mem_setOf_eq, Complex.add_im, Complex.add_re, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.sub_re, zero_mul,
    add_zero, sub_zero]
  constructor
  · nlinarith
  · nlinarith

/-- The cone over a geodesic `Γ` of length `α ∈ (0, π]` is a flat convex sector. -/
theorem sector_flat {Sig : Type*} [MetricSpace Sig] {L : Type*} [MetricSpace L]
    {emb : ℝ → Sig → L} (hι : IsConeEmbedding emb) (hU : IsUniquelyGeodesic L) {a b : Sig}
    {Γ : ℝ → Sig} (hΓ : IsGeodesicPath Γ a b) (hα0 : 0 < dist a b) (hαπ : dist a b ≤ Real.pi) :
    ∃ e : (chart emb Γ '' sectorSet (dist a b)) → E2,
      IsFlatChart (chart emb Γ '' sectorSet (dist a b)) 2 e ∧
        ∀ P : ℂ, ∀ hP : P ∈ sectorSet (dist a b), e ⟨chart emb Γ P, P, hP, rfl⟩ = toE2 P := by
  set α := dist a b with hαdef
  set U := sectorSet α with hUdef
  have harg : ∀ P ∈ U, Complex.arg P ∈ Icc (0 : ℝ) (dist a b) := fun P hP =>
    arg_mem_of_sector hα0 hαπ hP
  have hd : ∀ P ∈ U, ∀ Q ∈ U, dist (chart emb Γ P) (chart emb Γ Q) = ‖P - Q‖ :=
    fun P hP Q hQ => chart_dist hι hΓ (harg P hP) (harg Q hQ)
  have hinj : InjOn (chart emb Γ) U := fun P hP Q hQ h => by
    have := hd P hP Q hQ
    rw [h, dist_self] at this
    exact sub_eq_zero.1 (norm_eq_zero.1 this.symm)
  set e : (chart emb Γ '' U) → E2 := fun q => toE2 (Function.invFunOn (chart emb Γ) U (q : L))
    with he
  have hinv : ∀ q : (chart emb Γ '' U), Function.invFunOn (chart emb Γ) U (q : L) ∈ U ∧
      chart emb Γ (Function.invFunOn (chart emb Γ) U (q : L)) = q := fun q =>
    Function.invFunOn_pos q.2
  have heP : ∀ P : ℂ, ∀ hP : P ∈ U, e ⟨chart emb Γ P, P, hP, rfl⟩ = toE2 P := by
    intro P hP
    show toE2 (Function.invFunOn (chart emb Γ) U (chart emb Γ P)) = toE2 P
    congr 1
    obtain ⟨h1, h2⟩ := hinv ⟨chart emb Γ P, P, hP, rfl⟩
    exact hinj h1 hP h2
  have hlin1 : IsLinearMap ℝ (fun x : E2 => x 1) := ⟨fun x y => by simp, fun c x => by simp⟩
  have hlin2 : IsLinearMap ℝ (fun x : E2 => x 1 * Real.cos α - x 0 * Real.sin α) :=
    ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩
  have htoE2_mem : ∀ x : E2, (⟨x 0, x 1⟩ : ℂ) ∈ U ↔ 0 ≤ x 1 ∧ x 1 * Real.cos α ≤ x 0 * Real.sin α :=
    fun x => Iff.rfl
  have htoE2_back : ∀ x : E2, toE2 ⟨x 0, x 1⟩ = x := fun x => by
    ext m; fin_cases m <;> simp [toE2]
  refine ⟨e, ⟨?_, ?_, ?_, ?_⟩, heP⟩
  · apply isGeodConvex_of_geodesics hU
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
      have hsegU : ∀ τ ∈ Icc (0 : ℝ) D, seg τ ∈ U := fun τ hτ =>
        sector_segment hP hP' (div_nonneg hτ.1 hDpos.le) ((div_le_one hDpos).2 hτ.2)
      refine ⟨fun τ => chart emb Γ (seg τ), ⟨?_, ?_, ?_⟩, ?_⟩
      · show chart emb Γ (P + ((0 / D : ℝ) : ℂ) * (P' - P)) = chart emb Γ P
        simp
      · show chart emb Γ (P + ((dist (chart emb Γ P) (chart emb Γ P') / D : ℝ) : ℂ) * (P' - P)) =
          chart emb Γ P'
        rw [hDd, div_self hDpos.ne']; simp
      · intro s hs t ht
        rw [hDd] at hs ht
        show dist (chart emb Γ (seg s)) (chart emb Γ (seg t)) = |s - t|
        rw [hd _ (hsegU s hs) _ (hsegU t ht)]
        simp only [hseg]
        rw [show P + ((s / D : ℝ) : ℂ) * (P' - P) - (P + ((t / D : ℝ) : ℂ) * (P' - P)) =
          (((s - t) / D : ℝ) : ℂ) * (P' - P) by push_cast; ring]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hDpos, ← hD,
          div_mul_cancel₀ _ hDpos.ne']
      · rintro _ ⟨τ, hτ, rfl⟩
        rw [hDd] at hτ
        exact ⟨seg τ, hsegU τ hτ, rfl⟩
  · apply Isometry.of_dist_eq
    intro q q'
    show dist (toE2 _) (toE2 _) = dist (q : L) (q' : L)
    rw [toE2_dist, ← hd _ (hinv q).1 _ (hinv q').1, (hinv q).2, (hinv q').2]
  · have hrange : range e = {x : E2 | 0 ≤ x 1} ∩
        {x : E2 | x 1 * Real.cos α - x 0 * Real.sin α ≤ 0} := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        have h := (hinv q).1
        refine ⟨?_, ?_⟩
        · show 0 ≤ toE2 _ 1; rw [toE2_one]; exact h.1
        · show toE2 _ 1 * Real.cos α - toE2 _ 0 * Real.sin α ≤ 0
          simp only [toE2]; simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Matrix.head_cons]
          linarith [h.2]
      · rintro ⟨hx1, hx2⟩
        have hxU : (⟨x 0, x 1⟩ : ℂ) ∈ U := (htoE2_mem x).2 ⟨hx1, by
          simp only [mem_setOf_eq] at hx2; linarith⟩
        exact ⟨⟨chart emb Γ ⟨x 0, x 1⟩, ⟨x 0, x 1⟩, hxU, rfl⟩, by rw [heP _ hxU, htoE2_back]⟩
    rw [hrange]
    exact (convex_halfSpace_ge hlin1 0).inter (convex_halfSpace_le hlin2 0)
  · refine ⟨toE2 ⟨Real.cos (α / 2), Real.sin (α / 2)⟩, ?_⟩
    have hsα : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsub : {x : E2 | 0 < x 1 ∧ x 1 * Real.cos α < x 0 * Real.sin α} ⊆ range e := by
      rintro x ⟨hx1, hx2⟩
      have hxU : (⟨x 0, x 1⟩ : ℂ) ∈ U := (htoE2_mem x).2 ⟨hx1.le, hx2.le⟩
      exact ⟨⟨chart emb Γ ⟨x 0, x 1⟩, ⟨x 0, x 1⟩, hxU, rfl⟩, by rw [heP _ hxU, htoE2_back]⟩
    have hopen : IsOpen {x : E2 | 0 < x 1 ∧ x 1 * Real.cos α < x 0 * Real.sin α} :=
      (isOpen_lt continuous_const (by fun_prop)).and (isOpen_lt (by fun_prop) (by fun_prop))
    apply interior_mono hsub
    rw [mem_interior_iff_mem_nhds]
    apply hopen.mem_nhds
    have e1 : Real.sin (α / 2) * Real.cos α < Real.cos (α / 2) * Real.sin α := by
      have : Real.cos (α / 2) * Real.sin α - Real.sin (α / 2) * Real.cos α = Real.sin (α / 2) := by
        have h := Real.sin_sub α (α / 2)
        rw [show α - α / 2 = α / 2 by ring] at h
        linarith
      linarith
    refine ⟨?_, ?_⟩
    · show 0 < toE2 _ 1; rw [toE2_one]; exact hsα
    · simp only [toE2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.head_cons]
      exact e1

/-! ### The planar vertex configuration -/

/-- `Re(z conj v) ≤ ‖z‖ ‖v‖`. -/
theorem re_mul_conj_le (z v : ℂ) : z.re * v.re + z.im * v.im ≤ ‖z‖ * ‖v‖ := by
  have h := Complex.re_le_norm (z * (starRingEnd ℂ) v)
  rw [norm_mul, Complex.norm_conj] at h
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h
  linarith

/-- If `wᵢ cos φ + wⱼ cos(α - φ) ≤ w_k` on `[0, α]`, then `0` is a weighted Fermat point of the
planar triangle `0, a, b e^{iα}`. -/
theorem planar_vertex_fermat {w : Fin 3 → ℝ} (hw : ∀ m, 0 ≤ w m) {kk i j : Fin 3} (hki : kk ≠ i)
    (hkj : kk ≠ j) (hij : i ≠ j) {a b α : ℝ} (hα0 : 0 ≤ α) (hαπ : α < Real.pi)
    (hcond : ∀ φ ∈ Icc (0 : ℝ) α, w i * Real.cos φ + w j * Real.cos (α - φ) ≤ w kk)
    (Pm : Fin 3 → ℂ) (hPk : Pm kk = 0) (hPi : Pm i = ⟨a, 0⟩)
    (hPj : Pm j = ⟨b * Real.cos α, b * Real.sin α⟩) :
    w i * a + w j * b ≤ FW w (fun m => toE2 (Pm m)) := by
  -- `‖v‖ ≤ w_k` for `v = wᵢ + wⱼ e^{iα}`
  set v : ℂ := ⟨w i + w j * Real.cos α, w j * Real.sin α⟩ with hv
  have hvk : ‖v‖ ≤ w kk := by
    by_cases hv0 : v = 0
    · rw [hv0, norm_zero]; exact hw kk
    have hargv : Complex.arg v ∈ Icc (0 : ℝ) α := by
      rcases eq_or_lt_of_le hα0 with h0 | hpos
      · have hvr : v = ((w i + w j : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [hv, ← h0]
        rw [hvr, Complex.arg_ofReal_of_nonneg (by linarith [hw i, hw j])]
        exact ⟨le_rfl, hα0⟩
      · apply arg_mem_of_sector hpos hαπ.le
        refine ⟨?_, ?_⟩
        · show 0 ≤ w j * Real.sin α
          exact mul_nonneg (hw j) (Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαπ.le)
        · show w j * Real.sin α * Real.cos α ≤ (w i + w j * Real.cos α) * Real.sin α
          nlinarith [mul_nonneg (hw i) (Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαπ.le)]
    have h := hcond _ hargv
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hc := Complex.cos_arg hv0
    have hs := Complex.sin_arg v
    rw [Real.cos_sub, hc, hs] at h
    have e : w i * (v.re / ‖v‖) + w j * (Real.cos α * (v.re / ‖v‖) + Real.sin α * (v.im / ‖v‖)) =
        (v.re ^ 2 + v.im ^ 2) / ‖v‖ := by
      simp only [hv]; field_simp; ring
    rw [e] at h
    have hnn : v.re ^ 2 + v.im ^ 2 = ‖v‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnn, sq, mul_div_assoc, div_self hn.ne', mul_one] at h
    exact h
  -- the lower bound for `f_w`
  apply le_ciInf
  intro p
  set z : ℂ := ⟨p 0, p 1⟩ with hz
  have hp : p = toE2 z := by ext m; fin_cases m <;> simp [toE2, hz]
  rw [hp]
  unfold fw
  rw [sum_fin3_distinct (fun m => w m * dist (toE2 z) (toE2 (Pm m))) hki hkj hij]
  simp only [toE2_dist, hPk, hPi, hPj, sub_zero]
  have b1 : a - z.re ≤ ‖z - ⟨a, 0⟩‖ := by
    rw [norm_sub_rev]
    have := Complex.re_le_norm (⟨a, 0⟩ - z)
    simpa using this
  have b2 : b - (z.re * Real.cos α + z.im * Real.sin α) ≤ ‖z - ⟨b * Real.cos α, b * Real.sin α⟩‖ := by
    rw [norm_sub_rev]
    have h := re_mul_conj_le (⟨b * Real.cos α, b * Real.sin α⟩ - z) ⟨Real.cos α, Real.sin α⟩
    have hu : ‖(⟨Real.cos α, Real.sin α⟩ : ℂ)‖ = 1 := by
      rw [cnorm_mk, show Real.cos α ^ 2 + Real.sin α ^ 2 = 1 from Real.cos_sq_add_sin_sq α,
        Real.sqrt_one]
    rw [hu, mul_one] at h
    simp only [Complex.sub_re, Complex.sub_im] at h
    have e : (b * Real.cos α - z.re) * Real.cos α + (b * Real.sin α - z.im) * Real.sin α =
        b - (z.re * Real.cos α + z.im * Real.sin α) := by
      linear_combination b * Real.cos_sq_add_sin_sq α
    linarith [h, e]
  have b3 : z.re * v.re + z.im * v.im ≤ w kk * ‖z‖ := by
    have := re_mul_conj_le z v
    nlinarith [norm_nonneg z]
  simp only [hv] at b3
  nlinarith [mul_le_mul_of_nonneg_left b1 (hw i), mul_le_mul_of_nonneg_left b2 (hw j)]

/-! ### The first-order condition at a site -/

/-- **First-order condition at a site that is a weighted Fermat point**: for every geodesic `c`
issuing from `x_k`, `wᵢ cos ∠(c, [x_k, xᵢ]) + wⱼ cos ∠(c, [x_k, xⱼ]) ≤ w_k`. -/
theorem site_first_order {X : Type*} [MetricSpace X] (hX : IsCAT0 X) {w : Fin 3 → ℝ}
    {x : Fin 3 → X} {kk i j : Fin 3} (hki : kk ≠ i) (hkj : kk ≠ j) (hij : i ≠ j)
    (hq : IsWeightedFermatPoint w x (x kk)) (hxi : x kk ≠ x i) (hxj : x kk ≠ x j)
    {c : ℝ → X} (hc : IsGeodesicFrom c (x kk)) :
    w i * Real.cos (alexAngle c (geodPath (x kk) (x i))) +
      w j * Real.cos (alexAngle c (geodPath (x kk) (x j))) ≤ w kk := by
  have hfi := cat0_first_variation X hX (x kk) (x i) c hc (Ne.symm hxi)
  have hfj := cat0_first_variation X hX (x kk) (x j) c hc (Ne.symm hxj)
  have hsum := (hfi.const_mul (w i)).add (hfj.const_mul (w j))
  rw [mul_zero, mul_zero, add_zero] at hsum
  obtain ⟨hc0, a, ha, hca⟩ := hc
  set Ai := alexAngle c (geodPath (x kk) (x i))
  set Aj := alexAngle c (geodPath (x kk) (x j))
  have key : ∀ᶠ t in 𝓝[>] (0 : ℝ), w i * Real.cos Ai + w j * Real.cos Aj - w kk ≤
      w i * ((dist (c t) (x i) - dist (x kk) (x i) + t * Real.cos Ai) / t) +
        w j * ((dist (c t) (x j) - dist (x kk) (x j) + t * Real.cos Aj) / t) := by
    filter_upwards [Ioo_mem_nhdsGT ha] with t ht
    have hct : dist (x kk) (c t) = t := (geodesicPath_of_from hc0 hca ⟨ht.1.le, ht.2.le⟩).1
    have hmin := hq (c t)
    unfold fw at hmin
    rw [sum_fin3_distinct (fun m => w m * dist (x kk) (x m)) hki hkj hij,
      sum_fin3_distinct (fun m => w m * dist (c t) (x m)) hki hkj hij, dist_self, mul_zero,
      zero_add, dist_comm (c t) (x kk), hct] at hmin
    have ht0 : 0 < t := ht.1
    have e : w i * ((dist (c t) (x i) - dist (x kk) (x i) + t * Real.cos Ai) / t) +
        w j * ((dist (c t) (x j) - dist (x kk) (x j) + t * Real.cos Aj) / t) =
        (w i * (dist (c t) (x i) - dist (x kk) (x i)) + w j * (dist (c t) (x j) - dist (x kk) (x j))) / t +
          (w i * Real.cos Ai + w j * Real.cos Aj) := by
      field_simp; ring
    rw [e]
    have : -w kk ≤ (w i * (dist (c t) (x i) - dist (x kk) (x i)) +
        w j * (dist (c t) (x j) - dist (x kk) (x j))) / t := by
      rw [le_div_iff₀ ht0]; linarith
    linarith
  have := ge_of_tendsto hsum key
  linarith

/-! ### Proposition 4.3 -/

theorem chart_eqPt {Sig : Type*} [MetricSpace Sig] {L : Type*} [MetricSpace L]
    {emb : ℝ → Sig → L} {a b : Sig} {Γ : ℝ → Sig} (hΓ : IsGeodesicPath Γ a b)
    (hπ : dist a b < Real.pi) {t : ℝ} (ht : 0 < t) :
    chart emb Γ ⟨t * Real.cos (dist a b), t * Real.sin (dist a b)⟩ = emb t b := by
  unfold chart
  set α := dist a b
  have e2 : (⟨t * Real.cos α, t * Real.sin α⟩ : ℂ) =
      (t : ℂ) * (Complex.cos (α : ℂ) + Complex.sin (α : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    · simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have hargz : Complex.arg ((t : ℂ) * (Complex.cos (α : ℂ) + Complex.sin (α : ℂ) * Complex.I)) = α := by
    rw [Complex.arg_real_mul _ ht]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos, dist_nonneg (x := a) (y := b)], hπ.le⟩
  have hnormz : ‖(t : ℂ) * (Complex.cos (α : ℂ) + Complex.sin (α : ℂ) * Complex.I)‖ = t := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, ← Complex.exp_mul_I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [e2, hargz, hnormz, hΓ.2.1]

set_option maxHeartbeats 1000000 in
/-- **Proposition 4.3 (the vertex case).** -/
theorem prop4_3 : Prop4_3.{u} := by
  intro k _ hcalc hlim hgeod hcat hpatch w hw hflat Y _ P hHad x hex
  classical
  obtain ⟨kk, hkk⟩ := hex
  have hY : IsCAT0 Y := hHad.1
  have hw0 : ∀ m, 0 ≤ w m := fun m => (hw m).1
  have hw1 : ∀ m, w m ≤ 1 := fun m => (hw m).2
  obtain ⟨i, j, hki, hkj, hij⟩ : ∃ i j : Fin 3, kk ≠ i ∧ kk ≠ j ∧ i ≠ j := by
    fin_cases kk
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  have hFW : FW w x = w i * dist (x kk) (x i) + w j * dist (x kk) (x j) := by
    haveI : Nonempty Y := ⟨x kk⟩
    have hbdd : BddBelow (range (fw w x)) := ⟨0, by
      rintro _ ⟨p, rfl⟩; unfold fw; exact Finset.sum_nonneg fun m _ => mul_nonneg (hw0 m) dist_nonneg⟩
    unfold FW
    rw [le_antisymm (ciInf_le hbdd (x kk)) (le_ciInf hkk)]
    unfold fw
    rw [sum_fin3_distinct (fun m => w m * dist (x kk) (x m)) hki hkj hij, dist_self, mul_zero,
      zero_add]
  rw [hFW]
  by_cases hxi : x kk = x i
  · rw [← hxi, dist_self, mul_zero, zero_add]
    calc w j * dist (x kk) (x j) ≤ dist (x kk) (x j) := by
          nlinarith [hw1 j, hw0 j, dist_nonneg (x := x kk) (y := x j)]
      _ ≤ δ3 P x := Euclid.dist_le_delta3 P x kk j
  by_cases hxj : x kk = x j
  · rw [← hxj, dist_self, mul_zero, add_zero]
    calc w i * dist (x kk) (x i) ≤ dist (x kk) (x i) := by
          nlinarith [hw1 i, hw0 i, dist_nonneg (x := x kk) (y := x i)]
      _ ≤ δ3 P x := Euclid.dist_le_delta3 P x kk i
  set di := dist (x kk) (x i) with hdidef
  set dj := dist (x kk) (x j) with hdjdef
  have hdi : 0 < di := dist_pos.2 hxi
  have hdj : 0 < dj := dist_pos.2 hxj
  have hgm : ∀ m, IsGeodesicPath (geodPath (x kk) (x m)) (x kk) (x m) := fun m =>
    geodPath_spec (hY.1 (x kk) (x m))
  have hfi : IsGeodesicFrom (geodPath (x kk) (x i)) (x kk) := ⟨(hgm i).1, di, hdi, (hgm i).2.2⟩
  have hfj : IsGeodesicFrom (geodPath (x kk) (x j)) (x kk) := ⟨(hgm j).1, dj, hdj, (hgm j).2.2⟩
  obtain ⟨L, _, PL, Sig, _, dir, emb, hL, hdir, hemb, hprice⟩ :=
    blowup_package hcalc hlim hgeod hcat P hHad (x kk) ⟨_, hfi⟩
  have hSig := directions_CAT1_proof Y hY (x kk) Sig dir hdir
  have hι := hemb.1
  have hUL := cat0_uniquelyGeodesic L hL.1
  set e : Fin 3 → Sig := fun m => directionOf dir (x kk) (x m) with hedef
  set p' : Fin 3 → L := fun m => emb (dist (x kk) (x m)) (e m) with hp'def
  have hδ : δ3 PL p' ≤ δ3 P x := hprice (Fin 3) (Tensor.unit 2) (unit2_nonzero k) x
  have hp'k : p' kk = emb 0 (e kk) := by
    show emb (dist (x kk) (x kk)) (e kk) = _; rw [dist_self]
  have hp'i : p' i = emb di (e i) := rfl
  have hp'j : p' j = emb dj (e j) := rfl
  set α := dist (e i) (e j) with hαdef
  have hα0 : 0 ≤ α := dist_nonneg
  have hαπ : α ≤ Real.pi := hSig.2 _ _
  -- the first-order condition on `Σ̄`
  have hfo : ∀ ξ : Sig, w i * Real.cos (dist ξ (e i)) + w j * Real.cos (dist ξ (e j)) ≤ w kk := by
    have hdirs : ∀ c : ℝ → Y, IsGeodesicFrom c (x kk) →
        w i * Real.cos (dist (dir c) (e i)) + w j * Real.cos (dist (dir c) (e j)) ≤ w kk := by
      intro c hc
      show w i * Real.cos (dist (dir c) (dir (geodPath (x kk) (x i)))) +
        w j * Real.cos (dist (dir c) (dir (geodPath (x kk) (x j)))) ≤ w kk
      rw [hdir.2.1 c _ hc hfi, hdir.2.1 c _ hc hfj]
      exact site_first_order hY hki hkj hij hkk hxi hxj hc
    intro ξ
    by_contra hpos
    push Not at hpos
    have hcont : Continuous fun ξ' : Sig =>
        w i * Real.cos (dist ξ' (e i)) + w j * Real.cos (dist ξ' (e j)) := by fun_prop
    have hev := hcont.continuousAt.eventually (lt_mem_nhds hpos)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨c, hc, hcξ⟩ := hdir.2.2 ξ ε hε
    have h1 := hball hcξ
    have h2 := hdirs c hc
    linarith
  rcases eq_or_lt_of_le hαπ with hαeq | hαlt
  · -- `α = π`
    have hd' : dist (p' i) (p' j) = di + dj :=
      cone_antipodal_proof Sig L emb hι (e i) (e j) di dj hdi.le hdj.le hαeq
    have := Euclid.dist_le_delta3 PL p' i j
    calc w i * di + w j * dj ≤ di + dj := by nlinarith [hw1 i, hw1 j, hw0 i, hw0 j]
      _ ≤ δ3 PL p' := by linarith
      _ ≤ δ3 P x := hδ
  -- `α < π`: the planar comparison triangle
  have hσ : IsGeodesicPath (geodPath (e i) (e j)) (e i) (e j) := geodPath_spec (hSig.1.1 _ _ hαlt)
  have hcond : ∀ φ ∈ Icc (0 : ℝ) α, w i * Real.cos φ + w j * Real.cos (α - φ) ≤ w kk := by
    intro φ hφ
    have h := hfo (geodPath (e i) (e j) φ)
    rw [dist_comm, hσ.dist_start hφ, hσ.dist_end hφ] at h
    exact h
  set Pm : Fin 3 → ℂ := fun m => if m = kk then 0 else if m = i then ⟨di, 0⟩
    else ⟨dj * Real.cos α, dj * Real.sin α⟩ with hPmdef
  have hPk : Pm kk = 0 := by simp [hPmdef]
  have hPi : Pm i = ⟨di, 0⟩ := by simp [hPmdef, Ne.symm hki]
  have hPj : Pm j = ⟨dj * Real.cos α, dj * Real.sin α⟩ := by
    simp [hPmdef, Ne.symm hkj, Ne.symm hij]
  have hFWbar := planar_vertex_fermat hw0 hki hkj hij hα0 hαlt hcond Pm hPk hPi hPj
  have hL42 := Euclid.lemma_4_2 w hw0 hflat 2 (fun m => toE2 (Pm m))
  have hm3 := fin3_cases hki hkj hij
  have hW : halfPerim (fun m => toE2 (Pm m)) ≤ δ3 PL p' := by
    have hperm := three_dist_perm (fun m => toE2 (Pm m)) hki hkj hij
    unfold halfPerim
    rw [hperm]
    simp only [toE2_dist, hPk, hPi, hPj, zero_sub, norm_neg]
    rcases eq_or_lt_of_le hα0 with hα00 | hαpos
    · -- `α = 0`: the three points lie on a ray
      rw [← hα00, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, cmk_sub, cnorm_mk, cnorm_mk,
        cnorm_mk]
      simp only [sub_self]
      rw [show (0 : ℝ) ^ 2 = 0 by ring, add_zero, add_zero, add_zero, Real.sqrt_sq hdi.le,
        Real.sqrt_sq hdj.le, Real.sqrt_sq_eq_abs]
      have hdki : dist (p' kk) (p' i) = di := by
        rw [hp'k, hp'i, hι 0 di _ _ le_rfl hdi.le, coneDist_zero_left _ _ _ hdi.le]
      have hdkj : dist (p' kk) (p' j) = dj := by
        rw [hp'k, hp'j, hι 0 dj _ _ le_rfl hdj.le, coneDist_zero_left _ _ _ hdj.le]
      have h1 := Euclid.dist_le_delta3 PL p' kk i
      have h2 := Euclid.dist_le_delta3 PL p' kk j
      rw [hdki] at h1
      rw [hdkj] at h2
      rcases le_total di dj with hc | hc
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    · -- `0 < α < π`: the flat sector and (H9)
      obtain ⟨eS, hflatS, heS⟩ := sector_flat hι hUL hσ hαpos hαπ
      have hPS : ∀ m, Pm m ∈ sectorSet α := by
        intro m
        rcases hm3 m with hm | hm | hm <;> rw [hm]
        · rw [hPk]; exact ⟨le_rfl, by simp⟩
        · rw [hPi]; exact ⟨le_rfl, by
            show (0 : ℝ) * Real.cos α ≤ di * Real.sin α
            rw [zero_mul]
            exact mul_nonneg hdi.le (Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαπ)⟩
        · rw [hPj]
          refine ⟨mul_nonneg hdj.le (Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαπ), ?_⟩
          show dj * Real.sin α * Real.cos α ≤ dj * Real.cos α * Real.sin α
          linarith [mul_comm (Real.sin α) (Real.cos α)]
      have hchart : ∀ m, chart emb (geodPath (e i) (e j)) (Pm m) = p' m := by
        intro m
        rcases hm3 m with hm | hm | hm <;> rw [hm]
        · rw [hPk, hp'k]
          unfold chart
          rw [norm_zero, Complex.arg_zero, hσ.1, apex_eq hι (e i) (e kk)]
        · rw [hPi, chart_real hσ.1 hdi.le, hp'i]
        · rw [hPj, hp'j]
          exact chart_eqPt hσ hαlt hdj
      set V : Finset L := Finset.univ.image p' with hV
      have hVQ : (V : Set L) ⊆ chart emb (geodPath (e i) (e j)) '' sectorSet α := by
        intro q hq
        rw [hV, Finset.coe_image] at hq
        obtain ⟨m, -, rfl⟩ := hq
        exact ⟨Pm m, hPS m, hchart m⟩
      have hVne : V.Nonempty := ⟨p' 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
      have hpat := hpatch L PL _ 2 eS hflatS V hVne hVQ
      have himg : eS '' {q : (chart emb (geodPath (e i) (e j)) '' sectorSet α) | (q : L) ∈ V} =
          ({toE2 (Pm 0), toE2 (Pm 1), toE2 (Pm 2)} : Set E2) := by
        ext y
        constructor
        · rintro ⟨q, hqV, rfl⟩
          have hq' : (q : L) ∈ V := hqV
          rw [hV, Finset.mem_image] at hq'
          obtain ⟨m, -, hm⟩ := hq'
          have hq : q = ⟨chart emb (geodPath (e i) (e j)) (Pm m), Pm m, hPS m, rfl⟩ :=
            Subtype.ext (by rw [← hm, ← hchart m])
          rw [hq, heS (Pm m) (hPS m)]
          fin_cases m <;> simp
        · intro hy
          have hmem : ∀ m, (⟨chart emb (geodPath (e i) (e j)) (Pm m), Pm m, hPS m, rfl⟩ :
              (chart emb (geodPath (e i) (e j)) '' sectorSet α)) ∈
              {q : (chart emb (geodPath (e i) (e j)) '' sectorSet α) | (q : L) ∈ V} := fun m => by
            show chart emb (geodPath (e i) (e j)) (Pm m) ∈ V
            rw [hchart m]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          simp only [mem_insert_iff, mem_singleton_iff] at hy
          rcases hy with rfl | rfl | rfl
          · exact ⟨_, hmem 0, heS _ (hPS 0)⟩
          · exact ⟨_, hmem 1, heS _ (hPS 1)⟩
          · exact ⟨_, hmem 2, heS _ (hPS 2)⟩
      have hmw := meanWidthThreePoints_proof (fun m => toE2 (Pm m))
      have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hαpos hαlt
      have hPne : ∀ a b, a ≠ b → Pm a ≠ Pm b := by
        intro a b hab hPab
        rcases hm3 a with ha | ha | ha <;> rcases hm3 b with hb | hb | hb <;>
          rw [ha, hb] at hPab hab <;>
          first
          | exact hab rfl
          | (simp only [hPk, hPi, hPj, Complex.ext_iff, Complex.zero_re, Complex.zero_im] at hPab
             obtain ⟨h1, h2⟩ := hPab
             nlinarith [mul_pos hdj hsinα])
      have hargS : ∀ m, Complex.arg (Pm m) ∈ Icc (0 : ℝ) (dist (e i) (e j)) := fun m =>
        arg_mem_of_sector hαpos hαπ (hPS m)
      have hinj : Function.Injective p' := by
        intro a b hab
        by_contra hne
        have h0 : dist (p' a) (p' b) = ‖Pm a - Pm b‖ := by
          rw [← hchart a, ← hchart b, chart_dist hι hσ (hargS a) (hargS b)]
        rw [hab, dist_self] at h0
        exact hPne a b hne (sub_eq_zero.1 (norm_eq_zero.1 h0.symm))
      have hbr := delta3_eq_delta_image PL p' hinj
      have hfinal : halfPerim (fun m => toE2 (Pm m)) = δ3 PL p' := by
        rw [hbr, hpat, himg, hmw]
      unfold halfPerim at hfinal
      rw [hperm] at hfinal
      simp only [toE2_dist, hPk, hPi, hPj, zero_sub, norm_neg] at hfinal
      exact hfinal.le
  calc w i * di + w j * dj ≤ FW w (fun m => toE2 (Pm m)) := hFWbar
    _ ≤ halfPerim (fun m => toE2 (Pm m)) := hL42
    _ ≤ δ3 PL p' := hW
    _ ≤ δ3 P x := hδ

end CapsetPaper.PartI

end

#print axioms CapsetPaper.PartI.prop4_3
