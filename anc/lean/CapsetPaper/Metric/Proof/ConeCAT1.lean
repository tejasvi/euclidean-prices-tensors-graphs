module

public import CapsetPaper.Metric.Proof.ConeSector
public import CapsetPaper.Metric.Proof.RTree
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Berestovskii's theorem, `⇒`: if the cone is CAT(0), the base is CAT(1)

`cat1_of_cone_CAT0`, and with `cone_CAT0_of_CAT1` (`ConeCN`) the library statement
`berestovskii_proof : Berestovskii` [BH, II.3.14].

* **Spherical Stewart from the cone** (`sphStewart_of_cone_CAT0`): for a geodesic `σ` of length
  `L ∈ (0, π)` from `q` to `r` and any `p`, `a ∈ [0, L]`:
  `sin L cos d(p, σ a) ≥ sin(L - a) cos d(p,q) + sin a cos d(p,r)`.  With
  `α = sin(L-a)/sin L`, `β = sin a / sin L`, `T = α + β`, the planar point `e^{ia}` is
  `α + β e^{iL} = (1-λ) T + λ T e^{iL}` (`λ = β/T`); so `X = 1·σ(a)` lies on the cone geodesic
  from `Q = T q` to `R = T r` at fraction `λ`, and Stewart's inequality in `C(Z)` for `P = 1·p`
  is the claim.
* **Comparison** (`cat1_comparison_of_sphStewart`): comparison points on `S²` are
  `x̄ = (sin(ℓ-s) Ā + sin s B̄)/sin ℓ` (`sph_point_eq`); two applications of the spherical Stewart
  inequality give the CAT(1) inequality for points on two sides (`two_sides_comparison`).
* **`π`-geodesic** (`piGeodesic_of_cone_CAT0`): for `d(u,v) < π` the cone geodesic from `1u` to
  `1v` avoids the apex; along it the directions satisfy `d(ξ₁,ξ₂) = d(ξ₁,ξ₃) + d(ξ₃,ξ₂)`
  (`cone_flat`, planar), so `φ(s) = d(u, ξ(s))` is continuous and monotone, and `ξ ∘ φ⁻¹` is a
  geodesic from `u` to `v`.
-/

@[expose] public section

namespace CapsetPaper.Geom

open Set

universe u v

/-! ### Unit vectors -/

theorem norm_S2 (A : S2) : ‖(A : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 A.2

/-- `⟪A, B⟫ = cos d(A, B)` on the unit sphere. -/
theorem inner_of_sphDist {A B : S2} {s : ℝ} (h : sphDist A B = s) :
    inner ℝ (A : E3) (B : E3) = Real.cos s := by
  rw [← h]
  unfold sphDist
  rw [InnerProductGeometry.cos_angle, norm_S2, norm_S2, mul_one, div_one]

theorem inner_self_S2 (A : S2) : inner ℝ (A : E3) (A : E3) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_S2, one_pow]

theorem sphDist_comm (A B : S2) : sphDist A B = sphDist B A := InnerProductGeometry.angle_comm _ _

theorem sphDist_nonneg (A B : S2) : 0 ≤ sphDist A B := InnerProductGeometry.angle_nonneg _ _

theorem sphDist_le_pi (A B : S2) : sphDist A B ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _

theorem sphDist_triangle (A B C : S2) : sphDist A C ≤ sphDist A B + sphDist B C :=
  InnerProductGeometry.angle_le_angle_add_angle _ _ _

/-- **Comparison points on `S²`**: if `d(A,B) = ℓ ∈ (0, π)`, `d(A,X) = s` and `d(X,B) = ℓ - s`,
then `X = (sin(ℓ - s) A + sin s B) / sin ℓ`. -/
theorem sph_point_eq {A B X : S2} {ℓ s : ℝ} (hAB : sphDist A B = ℓ) (hℓ0 : 0 < ℓ)
    (hℓπ : ℓ < Real.pi) (hAX : sphDist A X = s) (hXB : sphDist X B = ℓ - s) :
    (X : E3) = (Real.sin (ℓ - s) / Real.sin ℓ) • (A : E3) + (Real.sin s / Real.sin ℓ) • (B : E3) := by
  have hsl : 0 < Real.sin ℓ := Real.sin_pos_of_pos_of_lt_pi hℓ0 hℓπ
  set α := Real.sin (ℓ - s) / Real.sin ℓ with hα
  set β := Real.sin s / Real.sin ℓ with hβ
  have iAB := inner_of_sphDist hAB
  have iAX := inner_of_sphDist hAX
  have iXB := inner_of_sphDist hXB
  have iBA : inner ℝ (B : E3) (A : E3) = Real.cos ℓ := by rw [real_inner_comm]; exact iAB
  have iXA : inner ℝ (X : E3) (A : E3) = Real.cos s := by rw [real_inner_comm]; exact iAX
  have iBX : inner ℝ (B : E3) (X : E3) = Real.cos (ℓ - s) := by rw [real_inner_comm]; exact iXB
  have iAA := inner_self_S2 A
  have iBB := inner_self_S2 B
  have iXX := inner_self_S2 X
  set W : E3 := (X : E3) - (α • (A : E3) + β • (B : E3)) with hW
  have e1 : Real.sin ℓ * Real.cos s = Real.sin (ℓ - s) + Real.sin s * Real.cos ℓ := by
    rw [Real.sin_sub]; ring
  have e2 : Real.sin ℓ * Real.cos (ℓ - s) = Real.sin (ℓ - s) * Real.cos ℓ + Real.sin s := by
    have h := Real.sin_sub ℓ (ℓ - s)
    rw [show ℓ - (ℓ - s) = s by ring] at h
    linear_combination -h
  have e3 : Real.sin ℓ = Real.sin (ℓ - s) * Real.cos s + Real.sin s * Real.cos (ℓ - s) := by
    have h := Real.sin_add (ℓ - s) s
    rw [show ℓ - s + s = ℓ by ring] at h
    linear_combination h
  have hWA : inner ℝ W (A : E3) = 0 := by
    rw [hW, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, iXA, iAA,
      iBA, hα, hβ]
    field_simp
    linear_combination e1
  have hWB : inner ℝ W (B : E3) = 0 := by
    rw [hW, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, iXB, iAB,
      iBB, hα, hβ]
    field_simp
    linear_combination e2
  have hWX : inner ℝ W (X : E3) = 0 := by
    rw [hW, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, iXX, iAX,
      iBX, hα, hβ]
    field_simp
    linear_combination e3
  have hWW : inner ℝ W W = 0 := by
    have : inner ℝ W W = inner ℝ W (X : E3) - (α * inner ℝ W (A : E3) + β * inner ℝ W (B : E3)) := by
      conv_lhs => rw [hW]
      rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [this, hWX, hWA, hWB]; ring
  have : W = 0 := inner_self_eq_zero.1 hWW
  rw [hW, sub_eq_zero] at this
  exact this

/-! ### Spherical Stewart from a CAT(0) cone -/

/-- The **spherical Stewart inequality** (no perimeter condition). -/
def SphStewart (Z : Type*) [MetricSpace Z] : Prop :=
  ∀ (p q r : Z) (σ : ℝ → Z), IsGeodesicPath σ q r → 0 < dist q r → dist q r < Real.pi →
    ∀ a ∈ Icc (0 : ℝ) (dist q r),
      Real.sin (dist q r - a) * Real.cos (dist p q) + Real.sin a * Real.cos (dist p r) ≤
        Real.sin (dist q r) * Real.cos (dist p (σ a))

section ConeSS

variable {Z : Type u} [MetricSpace Z] {K : Type v} [MetricSpace K] {ι : ℝ → Z → K}

/-- If the cone is CAT(0), its base satisfies the spherical Stewart inequality. -/
theorem sphStewart_of_cone_CAT0 (hK : IsCAT0 K) (hι : IsConeEmbedding ι) : SphStewart Z := by
  intro p q r σ hσ hL0 hLπ a ha
  set L := dist q r with hL
  have hsL : 0 < Real.sin L := Real.sin_pos_of_pos_of_lt_pi hL0 hLπ
  have hsa : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha.1 (by linarith [ha.2])
  have hsLa : 0 ≤ Real.sin (L - a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ha.2]) (by linarith [ha.1])
  set α := Real.sin (L - a) / Real.sin L with hα
  set β := Real.sin a / Real.sin L with hβ
  have hα0 : 0 ≤ α := div_nonneg hsLa hsL.le
  have hβ0 : 0 ≤ β := div_nonneg hsa hsL.le
  have hca : α + β * Real.cos L = Real.cos a := by
    rw [hα, hβ, Real.sin_sub]; field_simp; ring
  have hsa' : β * Real.sin L = Real.sin a := by rw [hβ]; field_simp
  have hunit : α ^ 2 + β ^ 2 + 2 * α * β * Real.cos L = 1 := by
    have h1 := Real.cos_sq_add_sin_sq a
    have h2 := Real.cos_sq_add_sin_sq L
    rw [← hca, ← hsa'] at h1
    linear_combination h1 + (-β ^ 2) * h2
  set T := α + β with hT
  have hTpos : 0 < T := by
    rcases eq_or_lt_of_le (add_nonneg hα0 hβ0) with h | h
    · exfalso
      have ha0 : α = 0 := by linarith
      have hb0 : β = 0 := by linarith
      rw [ha0, hb0] at hunit; norm_num at hunit
    · exact h
  set lam := β / T with hlam
  have hlT : lam * T = β := by rw [hlam]; field_simp
  have hlT' : (1 - lam) * T = α := by
    have : (1 - lam) * T = T - lam * T := by ring
    rw [this, hlT, hT]; ring
  have hl0 : 0 ≤ lam := div_nonneg hβ0 hTpos.le
  have hl1 : lam ≤ 1 := by rw [hlam, div_le_one hTpos]; linarith
  have hunit' : ((1 - lam) * T) ^ 2 + (lam * T) ^ 2 + 2 * ((1 - lam) * T) * (lam * T) * Real.cos L
      = 1 := by rw [hlT, hlT']; exact hunit
  have hcLa : Real.cos (L - a) = α * Real.cos L + β := by
    rw [Real.cos_sub, ← hca, ← hsa']
    linear_combination β * Real.sin_sq_add_cos_sq L
  -- the four cone points
  set Q := ι T q with hQ
  set R := ι T r with hR
  set X := ι 1 (σ a) with hX
  set P := ι 1 p with hP
  have dqa : dist q (σ a) = a := hσ.dist_start ha
  have dar : dist (σ a) r = L - a := hσ.dist_end ha
  have hQR2 : dist Q R ^ 2 = T ^ 2 + T ^ 2 - 2 * T * T * Real.cos L := by
    rw [hι T T q r hTpos.le hTpos.le, coneDist_sq hTpos.le hTpos.le]
  have hQX2 : dist Q X ^ 2 = T ^ 2 + 1 - 2 * T * 1 * Real.cos a := by
    rw [hι T 1 q (σ a) hTpos.le zero_le_one, coneDist_sq hTpos.le zero_le_one, dqa]; ring
  have hXR2 : dist X R ^ 2 = 1 + T ^ 2 - 2 * 1 * T * Real.cos (L - a) := by
    rw [hι 1 T (σ a) r zero_le_one hTpos.le, coneDist_sq zero_le_one hTpos.le, dar]; ring
  have hQX : dist Q X = lam * dist Q R := by
    have h : dist Q X ^ 2 = (lam * dist Q R) ^ 2 := by
      rw [mul_pow, hQX2, hQR2, ← hca]
      rw [← hlT, ← hlT']
      linear_combination -hunit'
    exact (pow_left_inj₀ dist_nonneg (mul_nonneg hl0 dist_nonneg) two_ne_zero).1 h
  have hXR : dist X R = (1 - lam) * dist Q R := by
    have h : dist X R ^ 2 = ((1 - lam) * dist Q R) ^ 2 := by
      rw [mul_pow, hXR2, hQR2, hcLa]
      rw [← hlT, ← hlT']
      linear_combination -hunit'
    exact (pow_left_inj₀ dist_nonneg (mul_nonneg (by linarith) dist_nonneg) two_ne_zero).1 h
  have hsum : dist Q X + dist X R = dist Q R := by rw [hQX, hXR]; ring
  obtain ⟨c, hc⟩ := hK.1 Q R
  have hcX : c (dist Q X) = X := eq_of_dist_add_eq (cat0_uniquelyGeodesic K hK) hc hsum
  have hst := cat0_stewart K hK Q R P c hc lam ⟨hl0, hl1⟩
  rw [← hQX, hcX] at hst
  have hPX2 : dist P X ^ 2 = 1 + 1 - 2 * 1 * 1 * Real.cos (dist p (σ a)) := by
    rw [hι 1 1 p (σ a) zero_le_one zero_le_one, coneDist_sq zero_le_one zero_le_one]; ring
  have hPQ2 : dist P Q ^ 2 = 1 + T ^ 2 - 2 * 1 * T * Real.cos (dist p q) := by
    rw [hι 1 T p q zero_le_one hTpos.le, coneDist_sq zero_le_one hTpos.le]; ring
  have hPR2 : dist P R ^ 2 = 1 + T ^ 2 - 2 * 1 * T * Real.cos (dist p r) := by
    rw [hι 1 T p r zero_le_one hTpos.le, coneDist_sq zero_le_one hTpos.le]; ring
  rw [hPX2, hPQ2, hPR2, hQR2] at hst
  have key : α * Real.cos (dist p q) + β * Real.cos (dist p r) ≤ Real.cos (dist p (σ a)) := by
    rw [← hlT, ← hlT']
    nlinarith [hunit']
  have : Real.sin L * (α * Real.cos (dist p q) + β * Real.cos (dist p r)) =
      Real.sin (L - a) * Real.cos (dist p q) + Real.sin a * Real.cos (dist p r) := by
    rw [hα, hβ]; field_simp
  rw [← this]
  exact mul_le_mul_of_nonneg_left key hsL.le

end ConeSS

/-! ### The CAT(1) inequality from spherical Stewart -/

section Comparison

variable {Z : Type u} [MetricSpace Z]

theorem le_of_cos_le_cos {d e : ℝ} (he0 : 0 ≤ e) (hdπ : d ≤ Real.pi)
    (h : Real.cos e ≤ Real.cos d) : d ≤ e := by
  by_contra hlt
  push Not at hlt
  have := Real.cos_lt_cos_of_nonneg_of_le_pi he0 hdπ hlt
  linarith

/-- Reversal of a geodesic path. -/
theorem IsGeodesicPath.reverse {c : ℝ → Z} {x y : Z} (hc : IsGeodesicPath c x y) :
    IsGeodesicPath (fun t => c (dist x y - t)) y x := by
  refine ⟨?_, ?_, ?_⟩
  · show c (dist x y - 0) = y
    rw [sub_zero]; exact hc.2.1
  · show c (dist x y - dist y x) = x
    rw [dist_comm y x, sub_self]; exact hc.1
  · intro s hs t ht
    rw [dist_comm y x] at hs ht
    show dist (c (dist x y - s)) (c (dist x y - t)) = |s - t|
    rw [hc.2.2 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    rw [show dist x y - s - (dist x y - t) = -(s - t) by ring, abs_neg]

/-- **Two sides from a common vertex.**  For geodesics `σ : p → q`, `τ : p → r` of length `< π`,
a comparison triangle `P, Q, R` in `S²` and comparison points `X̄` of `σ a`, `Ȳ` of `τ b`:
`d(σ a, τ b) ≤ d(X̄, Ȳ)`. -/
theorem two_sides_comparison (hSS : SphStewart Z) (hZ : DiamLePi Z) {p q r : Z} {σ τ : ℝ → Z}
    (hσ : IsGeodesicPath σ p q) (hτ : IsGeodesicPath τ p r) (hq : dist p q < Real.pi)
    (hr : dist p r < Real.pi) {P Q R : S2} (hPQ : sphDist P Q = dist p q)
    (hPR : sphDist P R = dist p r) (hQR : sphDist Q R = dist q r) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (dist p q)) (hb : b ∈ Icc (0 : ℝ) (dist p r)) {Xb Yb : S2}
    (hX1 : sphDist P Xb = a) (hX2 : sphDist Xb Q = dist p q - a) (hY1 : sphDist P Yb = b)
    (hY2 : sphDist Yb R = dist p r - b) :
    dist (σ a) (τ b) ≤ sphDist Xb Yb := by
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := q)) with h1 | h1
  · have ha0 : a = 0 := le_antisymm (by linarith [ha.2]) ha.1
    rw [ha0, hσ.1, hτ.dist_start hb]
    have := sphDist_triangle P Xb Yb
    rw [hX1, hY1] at this
    linarith
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := r)) with h2 | h2
  · have hb0 : b = 0 := le_antisymm (by linarith [hb.2]) hb.1
    rw [hb0, hτ.1, dist_comm, hσ.dist_start ha]
    have := sphDist_triangle P Yb Xb
    rw [hX1, hY1, sphDist_comm Yb Xb] at this
    linarith
  set ℓ₁ := dist p q with hℓ₁
  set ℓ₂ := dist p r with hℓ₂
  have hs1 : 0 < Real.sin ℓ₁ := Real.sin_pos_of_pos_of_lt_pi h1 hq
  have hs2 : 0 < Real.sin ℓ₂ := Real.sin_pos_of_pos_of_lt_pi h2 hr
  have eY := sph_point_eq hPR h2 hr hY1 hY2
  have eX := sph_point_eq hPQ h1 hq hX1 hX2
  have iPY : inner ℝ (P : E3) (Yb : E3) = Real.cos b := inner_of_sphDist hY1
  have iQP : inner ℝ (Q : E3) (P : E3) = Real.cos ℓ₁ := by
    rw [real_inner_comm]; exact inner_of_sphDist hPQ
  have iQR : inner ℝ (Q : E3) (R : E3) = Real.cos (dist q r) := inner_of_sphDist hQR
  have iQY : inner ℝ (Q : E3) (Yb : E3) =
      (Real.sin (ℓ₂ - b) * Real.cos ℓ₁ + Real.sin b * Real.cos (dist q r)) / Real.sin ℓ₂ := by
    rw [eY, inner_add_right, real_inner_smul_right, real_inner_smul_right, iQP, iQR]
    field_simp
  have iXY : inner ℝ (Xb : E3) (Yb : E3) =
      (Real.sin (ℓ₁ - a) * Real.cos b + Real.sin a * inner ℝ (Q : E3) (Yb : E3)) / Real.sin ℓ₁ := by
    rw [eX, inner_add_left, real_inner_smul_left, real_inner_smul_left, iPY]
    field_simp
  -- step 1: vertex `q`, side `τ`
  have s1 := hSS q p r τ hτ h2 hr b hb
  rw [dist_comm q p] at s1
  have c1 : inner ℝ (Q : E3) (Yb : E3) ≤ Real.cos (dist q (τ b)) := by
    rw [iQY, div_le_iff₀ hs2]; linarith
  -- step 2: vertex `τ b`, side `σ`
  have s2 := hSS (τ b) p q σ hσ h1 hq a ha
  have dbp : dist (τ b) p = b := by rw [dist_comm]; exact hτ.dist_start hb
  rw [dbp, dist_comm (τ b) q] at s2
  have hsa : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha.1 (by linarith [ha.2])
  have c2 : inner ℝ (Xb : E3) (Yb : E3) ≤ Real.cos (dist (τ b) (σ a)) := by
    rw [iXY, div_le_iff₀ hs1]
    nlinarith [mul_le_mul_of_nonneg_left c1 hsa]
  have hcos : Real.cos (sphDist Xb Yb) ≤ Real.cos (dist (σ a) (τ b)) := by
    rw [← inner_of_sphDist (A := Xb) (B := Yb) rfl, dist_comm]; exact c2
  exact le_of_cos_le_cos (sphDist_nonneg _ _) (hZ _ _) hcos

theorem fin3_add_three (k : Fin 3) : k + 1 + 1 + 1 = k := by fin_cases k <;> rfl

/-- **The CAT(1) inequality** for triangles of perimeter `< 2π`, from spherical Stewart. -/
theorem cat1_comparison_of_sphStewart (hSS : SphStewart Z) (hZ : DiamLePi Z)
    (T : GeodesicTriangle Z) (hT : T.perimeter < 2 * Real.pi) : T.SatisfiesComparison sphDist := by
  have L0 : T.sideLength 0 = dist (T.vtx 0) (T.vtx 1) := rfl
  have L1 : T.sideLength 1 = dist (T.vtx 1) (T.vtx 2) := rfl
  have L2 : T.sideLength 2 = dist (T.vtx 2) (T.vtx 0) := rfl
  have hP : T.perimeter = T.sideLength 0 + T.sideLength 1 + T.sideLength 2 := rfl
  have t0 := dist_triangle (T.vtx 0) (T.vtx 2) (T.vtx 1)
  have t1 := dist_triangle (T.vtx 1) (T.vtx 0) (T.vtx 2)
  have t2 := dist_triangle (T.vtx 2) (T.vtx 1) (T.vtx 0)
  have c01 := dist_comm (T.vtx 0) (T.vtx 1)
  have c12 := dist_comm (T.vtx 1) (T.vtx 2)
  have c20 := dist_comm (T.vtx 2) (T.vtx 0)
  have hlen : ∀ k : Fin 3, T.sideLength k < Real.pi := by
    intro k
    fin_cases k
    · show T.sideLength 0 < Real.pi; linarith
    · show T.sideLength 1 < Real.pi; linarith
    · show T.sideLength 2 < Real.pi; linarith
  intro v hv i j s t hs ht x y hx hy
  have same : ∀ (k : Fin 3) (s t : ℝ), s ∈ Icc (0 : ℝ) (T.sideLength k) →
      t ∈ Icc (0 : ℝ) (T.sideLength k) → ∀ x y : S2, T.IsComparisonPoint sphDist v k s x →
        T.IsComparisonPoint sphDist v k t y → dist (T.side k s) (T.side k t) ≤ sphDist x y := by
    intro k s t hs ht x y hx hy
    rw [(T.side_isGeodesic k).2.2 s hs t ht]
    have e1 := sphDist_triangle (v k) x y
    have e2 := sphDist_triangle (v k) y x
    rw [hx.1, hy.1] at e1 e2
    rw [sphDist_comm y x] at e2
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have adj : ∀ (k : Fin 3) (s t : ℝ), s ∈ Icc (0 : ℝ) (T.sideLength k) →
      t ∈ Icc (0 : ℝ) (T.sideLength (k + 1)) → ∀ x y : S2, T.IsComparisonPoint sphDist v k s x →
        T.IsComparisonPoint sphDist v (k + 1) t y →
          dist (T.side k s) (T.side (k + 1) t) ≤ sphDist x y := by
    intro k s t hs ht x y hx hy
    have hk := T.side_isGeodesic k
    have hk1 := T.side_isGeodesic (k + 1)
    have hrev := hk.reverse
    have hℓk : T.sideLength k = dist (T.vtx k) (T.vtx (k + 1)) := rfl
    have hℓk1 : T.sideLength (k + 1) = dist (T.vtx (k + 1)) (T.vtx (k + 1 + 1)) := rfl
    have hvk := hv k
    have hvk1 := hv (k + 1)
    have hvk2 := hv (k + 1 + 1)
    have hℓk2 : T.sideLength (k + 1 + 1) = dist (T.vtx (k + 1 + 1)) (T.vtx k) := by
      show dist (T.vtx (k + 1 + 1)) (T.vtx (k + 1 + 1 + 1)) = _
      rw [fin3_add_three]
    rw [fin3_add_three, hℓk2] at hvk2
    rw [hℓk] at hvk
    rw [hℓk1] at hvk1
    have key := two_sides_comparison hSS hZ hrev hk1
      (p := T.vtx (k + 1)) (q := T.vtx k) (r := T.vtx (k + 1 + 1))
      (by rw [dist_comm, ← hℓk]; exact hlen k) (by rw [← hℓk1]; exact hlen (k + 1))
      (P := v (k + 1)) (Q := v k) (R := v (k + 1 + 1))
      (by rw [sphDist_comm, hvk, dist_comm])
      hvk1
      (by rw [sphDist_comm, hvk2, dist_comm])
      (a := T.sideLength k - s) (b := t)
      ⟨by linarith [hs.2], by rw [dist_comm, ← hℓk]; linarith [hs.1]⟩
      (by rw [← hℓk1]; exact ht)
      (Xb := x) (Yb := y)
      (by rw [sphDist_comm]; exact hx.2)
      (by rw [sphDist_comm, hx.1, dist_comm, ← hℓk]; ring)
      hy.1
      (by rw [← hℓk1]; exact hy.2)
    have harg : T.side k (dist (T.vtx k) (T.vtx (k + 1)) - (T.sideLength k - s)) = T.side k s := by
      rw [← hℓk]; ring_nf
    rw [harg] at key
    exact key
  fin_cases i <;> fin_cases j
  · exact same 0 s t hs ht x y hx hy
  · exact adj 0 s t hs ht x y hx hy
  · rw [dist_comm, sphDist_comm]; exact adj 2 t s ht hs y x hy hx
  · rw [dist_comm, sphDist_comm]; exact adj 0 t s ht hs y x hy hx
  · exact same 1 s t hs ht x y hx hy
  · exact adj 1 s t hs ht x y hx hy
  · exact adj 2 s t hs ht x y hx hy
  · rw [dist_comm, sphDist_comm]; exact adj 1 t s ht hs y x hy hx
  · exact same 2 s t hs ht x y hx hy

end Comparison

/-! ### `π`-geodesics from cone geodesics -/

/-- Planar lemma: if the cone distances along three points (radii `ra, rm, rb > 0`, angles
`α = d(ξa, ξm)`, `β = d(ξm, ξb)`, `γ = d(ξa, ξb) ≤ α + β`) add up, and the outer distance is
`< ra + rb`, then `γ = α + β`. -/
theorem cone_flat {ra rm rb α β γ : ℝ} (hra : 0 < ra) (hrm : 0 < rm) (hrb : 0 < rb)
    (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) (hβπ : β ≤ Real.pi) (hγ0 : 0 ≤ γ)
    (hγπ : γ ≤ Real.pi) (hγ : γ ≤ α + β)
    (hsum : Real.sqrt (ra ^ 2 + rb ^ 2 - 2 * ra * rb * Real.cos γ) =
      Real.sqrt (ra ^ 2 + rm ^ 2 - 2 * ra * rm * Real.cos α) +
        Real.sqrt (rm ^ 2 + rb ^ 2 - 2 * rm * rb * Real.cos β))
    (hlt : Real.sqrt (ra ^ 2 + rb ^ 2 - 2 * ra * rb * Real.cos γ) < ra + rb) : γ = α + β := by
  have hAM : ‖(⟨ra, 0⟩ : ℂ) - ⟨rm * Real.cos α, rm * Real.sin α⟩‖ =
      Real.sqrt (ra ^ 2 + rm ^ 2 - 2 * ra * rm * Real.cos α) := by
    rw [cmk_sub, cnorm_mk]; congr 1
    linear_combination (rm ^ 2) * Real.sin_sq_add_cos_sq α
  have hrad : ∀ x y θ : ℝ, 0 < x → 0 < y → 0 ≤ x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ :=
    fun x y θ hx hy => by nlinarith [Real.cos_le_one θ, mul_pos hx hy, sq_nonneg (x - y)]
  rcases le_or_gt (α + β) Real.pi with hab | hab
  · have hc : Real.cos β = Real.cos (α + β) * Real.cos α + Real.sin (α + β) * Real.sin α := by
      have := Real.cos_sub (α + β) α
      rwa [show α + β - α = β by ring] at this
    have hMB : ‖(⟨rm * Real.cos α, rm * Real.sin α⟩ : ℂ) -
        ⟨rb * Real.cos (α + β), rb * Real.sin (α + β)⟩‖ =
          Real.sqrt (rm ^ 2 + rb ^ 2 - 2 * rm * rb * Real.cos β) := by
      rw [cmk_sub, cnorm_mk]; congr 1
      linear_combination rm ^ 2 * Real.sin_sq_add_cos_sq α +
        rb ^ 2 * Real.sin_sq_add_cos_sq (α + β) + 2 * rm * rb * hc
    have hAB : ‖(⟨ra, 0⟩ : ℂ) - ⟨rb * Real.cos (α + β), rb * Real.sin (α + β)⟩‖ =
        Real.sqrt (ra ^ 2 + rb ^ 2 - 2 * ra * rb * Real.cos (α + β)) := by
      rw [cmk_sub, cnorm_mk]; congr 1
      linear_combination rb ^ 2 * Real.sin_sq_add_cos_sq (α + β)
    have htri := norm_sub_le_norm_sub_add_norm_sub (⟨ra, 0⟩ : ℂ)
      ⟨rm * Real.cos α, rm * Real.sin α⟩ ⟨rb * Real.cos (α + β), rb * Real.sin (α + β)⟩
    rw [hAM, hMB, hAB, ← hsum] at htri
    have hcosle : Real.cos (α + β) ≤ Real.cos γ :=
      Real.cos_le_cos_of_nonneg_of_le_pi hγ0 hab hγ
    have h1 : Real.sqrt (ra ^ 2 + rb ^ 2 - 2 * ra * rb * Real.cos γ) ≤
        Real.sqrt (ra ^ 2 + rb ^ 2 - 2 * ra * rb * Real.cos (α + β)) :=
      Real.sqrt_le_sqrt (by nlinarith [mul_pos hra hrb])
    have heq := le_antisymm h1 htri
    rw [Real.sqrt_inj (hrad ra rb γ hra hrb) (hrad ra rb (α + β) hra hrb)] at heq
    have hcos : Real.cos γ = Real.cos (α + β) := by
      have hrr : 0 < 2 * ra * rb := by positivity
      have : 2 * ra * rb * (Real.cos γ - Real.cos (α + β)) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hrr.ne'
      linarith
    exact Real.injOn_cos ⟨hγ0, hγπ⟩ ⟨by linarith, hab⟩ hcos
  · exfalso
    have hcb : Real.cos β ≤ -Real.cos α := cos_le_neg_cos_of_ge_pi_sub hα0 hαπ hβπ hab.le
    have hMB' : ‖(⟨rm * Real.cos α, rm * Real.sin α⟩ : ℂ) - ⟨-rb, 0⟩‖ ≤
        Real.sqrt (rm ^ 2 + rb ^ 2 - 2 * rm * rb * Real.cos β) := by
      rw [cmk_sub, cnorm_mk]
      apply Real.sqrt_le_sqrt
      have e : (rm * Real.cos α - -rb) ^ 2 + (rm * Real.sin α - 0) ^ 2 =
          rm ^ 2 + rb ^ 2 + 2 * rm * rb * Real.cos α := by
        linear_combination rm ^ 2 * Real.sin_sq_add_cos_sq α
      rw [e]; nlinarith [mul_pos hrm hrb]
    have hAB' : ‖(⟨ra, 0⟩ : ℂ) - ⟨-rb, 0⟩‖ = ra + rb := by
      rw [cmk_sub, cnorm_mk]
      rw [show (ra - -rb) ^ 2 + ((0 : ℝ) - 0) ^ 2 = (ra + rb) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    have htri := norm_sub_le_norm_sub_add_norm_sub (⟨ra, 0⟩ : ℂ)
      ⟨rm * Real.cos α, rm * Real.sin α⟩ ⟨-rb, 0⟩
    rw [hAB', hAM] at htri
    linarith

section PiGeod

variable {Z : Type u} [MetricSpace Z] {K : Type v} [MetricSpace K] {ι : ℝ → Z → K}

/-- Equal positive radii: `ι t w = ι t w'` forces `w = w'`. -/
theorem cone_dir_eq (hι : IsConeEmbedding ι) (hZ : DiamLePi Z) {t : ℝ} {w w' : Z} (ht : 0 < t)
    (h : ι t w = ι t w') : w = w' := by
  have h0 : dist (ι t w) (ι t w') = 0 := by rw [h, dist_self]
  rw [hι t t w w' ht.le ht.le] at h0
  have h2 := coneDist_sq ht.le ht.le w w'
  rw [h0] at h2
  have hcos : Real.cos (dist w w') = 1 := by
    have htt : 2 * t * t ≠ 0 := by positivity
    have : 2 * t * t * (1 - Real.cos (dist w w')) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left htt
    linarith
  exact dist_eq_zero.1 (eq_zero_of_cos_eq_one dist_nonneg (hZ w w') hcos)

/-- If the cone is CAT(0), the base is `π`-geodesic. -/
theorem piGeodesic_of_cone_CAT0 (hK : IsCAT0 K) (hι : IsEuclideanCone ι) (hZ : DiamLePi Z) :
    IsDGeodesic Real.pi Z := by
  intro u v hθ
  set θ := dist u v with hθdef
  have hθ0 : 0 ≤ θ := dist_nonneg
  set o := ι 0 u with ho
  have hapex : ∀ (t : ℝ) (w : Z), 0 ≤ t → dist o (ι t w) = t := fun t w ht => by
    rw [ho, hι.1 0 t u w le_rfl ht, coneDist_zero_left u t w ht]
  set x₀ := ι 1 u with hx₀
  set x₁ := ι 1 v with hx₁
  set D := dist x₀ x₁ with hD
  have hD2 : D ^ 2 = 2 - 2 * Real.cos θ := by
    rw [hD, hι.1 1 1 u v zero_le_one zero_le_one, coneDist_sq zero_le_one zero_le_one]; ring
  have hcosθ : -1 < Real.cos θ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ0 le_rfl hθ
    rwa [Real.cos_pi] at this
  have hD0 : 0 ≤ D := dist_nonneg
  have hDlt : D < 2 := by nlinarith
  obtain ⟨c, hc⟩ := hK.1 x₀ x₁
  have hpol : ∀ s : ℝ, ∃ ρ : ℝ, 0 ≤ ρ ∧ ∃ w : Z, ι ρ w = c s := fun s => by
    have : c s ∈ coneImage ι := by rw [hι.2]; trivial
    exact this
  choose ρ hρ0 ξ hξ using hpol
  have hρ : ∀ s, ρ s = dist o (c s) := fun s => by rw [← hξ s, hapex _ _ (hρ0 s)]
  have hcd : ∀ s ∈ Icc (0 : ℝ) D, ∀ s' ∈ Icc (0 : ℝ) D, dist (c s) (c s') = |s - s'| := hc.2.2
  have hx₀s : ∀ s ∈ Icc (0 : ℝ) D, dist x₀ (c s) = s := fun s hs => hc.dist_start hs
  have hsx₁ : ∀ s ∈ Icc (0 : ℝ) D, dist (c s) x₁ = D - s := fun s hs => hc.dist_end hs
  have hox₀ : dist o x₀ = 1 := hapex 1 u zero_le_one
  have hox₁ : dist o x₁ = 1 := hapex 1 v zero_le_one
  set ρ₀ := 1 - D / 2 with hρ₀
  have hρ₀pos : 0 < ρ₀ := by linarith
  have hρlow : ∀ s ∈ Icc (0 : ℝ) D, ρ₀ ≤ ρ s := fun s hs => by
    have h1 := dist_triangle o (c s) x₀
    have h2 := dist_triangle o (c s) x₁
    have e1 := hx₀s s hs
    have e2 := hsx₁ s hs
    rw [dist_comm x₀ (c s)] at e1
    rw [hρ s]; linarith
  have hcone : ∀ s s', dist (c s) (c s') =
      Real.sqrt (ρ s ^ 2 + ρ s' ^ 2 - 2 * ρ s * ρ s' * Real.cos (dist (ξ s) (ξ s'))) :=
    fun s s' => by rw [← hξ s, ← hξ s', hι.1 _ _ _ _ (hρ0 s) (hρ0 s')]; rfl
  have hstrict : ∀ s₁ ∈ Icc (0 : ℝ) D, ∀ s₂ ∈ Icc (0 : ℝ) D, s₁ ≤ s₂ →
      dist (c s₁) (c s₂) < ρ s₁ + ρ s₂ := by
    intro s₁ h₁ s₂ h₂ h12
    by_contra hge
    push Not at hge
    have e1 := dist_triangle x₀ (c s₁) o
    have e2 := dist_triangle o (c s₂) x₁
    have f1 := hx₀s s₁ h₁
    have f2 := hsx₁ s₂ h₂
    have f3 : dist (c s₁) o = ρ s₁ := by rw [dist_comm, hρ]
    have f4 : dist o (c s₂) = ρ s₂ := (hρ s₂).symm
    have f5 : dist x₀ o = 1 := by rw [dist_comm]; exact hox₀
    have f6 := hcd s₁ h₁ s₂ h₂
    have f7 : |s₁ - s₂| = s₂ - s₁ := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  have hadd : ∀ s₁ ∈ Icc (0 : ℝ) D, ∀ s₃ ∈ Icc (0 : ℝ) D, ∀ s₂ ∈ Icc (0 : ℝ) D, s₁ ≤ s₃ →
      s₃ ≤ s₂ → dist (ξ s₁) (ξ s₂) = dist (ξ s₁) (ξ s₃) + dist (ξ s₃) (ξ s₂) := by
    intro s₁ h₁ s₃ h₃ s₂ h₂ h13 h32
    have hr1 := lt_of_lt_of_le hρ₀pos (hρlow s₁ h₁)
    have hr3 := lt_of_lt_of_le hρ₀pos (hρlow s₃ h₃)
    have hr2 := lt_of_lt_of_le hρ₀pos (hρlow s₂ h₂)
    apply cone_flat hr1 hr3 hr2 dist_nonneg (hZ _ _) (hZ _ _) dist_nonneg (hZ _ _)
      (dist_triangle _ _ _)
    · rw [← hcone, ← hcone, ← hcone, hcd s₁ h₁ s₂ h₂, hcd s₁ h₁ s₃ h₃, hcd s₃ h₃ s₂ h₂,
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
    · rw [← hcone]; exact hstrict s₁ h₁ s₂ h₂ (le_trans h13 h32)
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) D := ⟨le_rfl, hD0⟩
  have hDmem : D ∈ Icc (0 : ℝ) D := ⟨hD0, le_rfl⟩
  have hξ0 : ξ 0 = u := by
    have hρ0' : ρ 0 = 1 := by rw [hρ 0, hc.1, hox₀]
    have := hξ 0
    rw [hc.1, hρ0'] at this
    exact cone_dir_eq hι.1 hZ one_pos this
  have hξD : ξ D = v := by
    have hcD : c D = x₁ := hc.2.1
    have hρD : ρ D = 1 := by rw [hρ D, hcD, hox₁]
    have := hξ D
    rw [hcD, hρD] at this
    exact cone_dir_eq hι.1 hZ one_pos this
  set φ : ℝ → ℝ := fun s => dist u (ξ s) with hφdef
  have hφ : ∀ s ∈ Icc (0 : ℝ) D, ∀ s' ∈ Icc (0 : ℝ) D, s ≤ s' → dist (ξ s) (ξ s') = φ s' - φ s := by
    intro s hs s' hs' hss'
    have := hadd 0 h0mem s hs s' hs' hs.1 hss'
    rw [hξ0] at this
    show _ = dist u (ξ s') - dist u (ξ s)
    linarith
  have hlip : ∀ s ∈ Icc (0 : ℝ) D, ∀ s' ∈ Icc (0 : ℝ) D,
      dist (ξ s) (ξ s') ≤ Real.pi / (2 * ρ₀) * |s - s'| := by
    intro s hs s' hs'
    set d := dist (ξ s) (ξ s') with hd
    have hd0 : 0 ≤ d := dist_nonneg
    have hdπ : d ≤ Real.pi := hZ _ _
    have hjordan : 2 * (d ^ 2 / Real.pi ^ 2) ≤ 1 - Real.cos d := by
      have hs2 := Real.mul_le_sin (x := d / 2) (by linarith) (by linarith)
      have hcos2 : Real.cos d = 1 - 2 * Real.sin (d / 2) ^ 2 := by
        have h1 := Real.cos_sq (d / 2)
        rw [show 2 * (d / 2) = d by ring] at h1
        have h2 := Real.sin_sq_add_cos_sq (d / 2)
        linarith
      rw [hcos2]
      have hpos : 0 ≤ 2 / Real.pi * (d / 2) := by positivity
      have h3 : (2 / Real.pi * (d / 2)) ^ 2 ≤ Real.sin (d / 2) ^ 2 := pow_le_pow_left₀ hpos hs2 2
      have e : (2 / Real.pi * (d / 2)) ^ 2 = d ^ 2 / Real.pi ^ 2 := by
        field_simp
      rw [e] at h3
      linarith
    have hrad : 0 ≤ ρ s ^ 2 + ρ s' ^ 2 - 2 * ρ s * ρ s' * Real.cos d := by
      nlinarith [Real.cos_le_one d, mul_nonneg (hρ0 s) (hρ0 s'), sq_nonneg (ρ s - ρ s')]
    have hsq : (s - s') ^ 2 = ρ s ^ 2 + ρ s' ^ 2 - 2 * ρ s * ρ s' * Real.cos d := by
      have h := hcone s s'
      rw [hcd s hs s' hs'] at h
      rw [← sq_abs, h, Real.sq_sqrt hrad]
    have hr := hρlow s hs
    have hr' := hρlow s' hs'
    have hc1 : 0 ≤ 1 - Real.cos d := by linarith [Real.cos_le_one d]
    have hρρ : ρ₀ ^ 2 ≤ ρ s * ρ s' := by nlinarith
    have h1 : 2 * ρ₀ ^ 2 * (2 * (d ^ 2 / Real.pi ^ 2)) ≤ (s - s') ^ 2 := by
      rw [hsq]
      have := mul_le_mul hρρ hjordan (by positivity) (by nlinarith [hρ0 s, hρ0 s'])
      nlinarith [sq_nonneg (ρ s - ρ s')]
    have hπ := Real.pi_pos
    have h2 : (d * (2 * ρ₀)) ^ 2 ≤ (Real.pi * |s - s'|) ^ 2 := by
      have e1 : (d * (2 * ρ₀)) ^ 2 = d ^ 2 * (2 * ρ₀) ^ 2 := by ring
      have e2 : (Real.pi * |s - s'|) ^ 2 = Real.pi ^ 2 * (s - s') ^ 2 := by rw [mul_pow, sq_abs]
      have e3 : Real.pi ^ 2 * (2 * ρ₀ ^ 2 * (2 * (d ^ 2 / Real.pi ^ 2))) = d ^ 2 * (2 * ρ₀) ^ 2 := by
        field_simp
      rw [e1, e2]
      linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg Real.pi)]
    have h3 := le_of_sq_le_sq' (by positivity) h2
    rw [show Real.pi / (2 * ρ₀) * |s - s'| = Real.pi * |s - s'| / (2 * ρ₀) by ring,
      le_div_iff₀ (by positivity)]
    exact h3
  have hφcont : ContinuousOn φ (Icc (0 : ℝ) D) := by
    have : LipschitzOnWith (Real.toNNReal (Real.pi / (2 * ρ₀))) φ (Icc (0 : ℝ) D) := by
      apply LipschitzOnWith.of_dist_le'
      intro s hs s' hs'
      rw [Real.dist_eq, Real.dist_eq]
      have h1 : |φ s - φ s'| ≤ dist (ξ s) (ξ s') := by
        show |dist u (ξ s) - dist u (ξ s')| ≤ _
        rw [dist_comm u (ξ s), dist_comm u (ξ s')]
        exact abs_dist_sub_le _ _ _
      exact h1.trans (hlip s hs s' hs')
    exact this.continuousOn
  have hφ0 : φ 0 = 0 := by show dist u (ξ 0) = 0; rw [hξ0, dist_self]
  have hφD : φ D = θ := by show dist u (ξ D) = θ; rw [hξD]
  have hivt := intermediate_value_Icc hD0 hφcont
  rw [hφ0, hφD] at hivt
  have hpre : ∀ τ ∈ Icc (0 : ℝ) θ, ∃ s ∈ Icc (0 : ℝ) D, φ s = τ := fun τ hτ => hivt hτ
  choose! sτ hsτ hφsτ using hpre
  refine ⟨fun τ => ξ (sτ τ), ?_, ?_, ?_⟩
  · show ξ (sτ 0) = u
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) θ := ⟨le_rfl, hθ0⟩
    have := hφsτ 0 h0
    exact (dist_eq_zero.1 this).symm
  · show ξ (sτ θ) = v
    have hθm : θ ∈ Icc (0 : ℝ) θ := ⟨hθ0, le_rfl⟩
    have h1 := hφ (sτ θ) (hsτ θ hθm) D hDmem (hsτ θ hθm).2
    rw [hφD, hφsτ θ hθm, sub_self, hξD] at h1
    exact dist_eq_zero.1 h1
  · intro τ hτ τ' hτ'
    show dist (ξ (sτ τ)) (ξ (sτ τ')) = |τ - τ'|
    rcases le_total (sτ τ) (sτ τ') with h | h
    · have hd := dist_nonneg (x := ξ (sτ τ)) (y := ξ (sτ τ'))
      rw [hφ _ (hsτ τ hτ) _ (hsτ τ' hτ') h, hφsτ τ hτ, hφsτ τ' hτ'] at hd ⊢
      rw [abs_sub_comm, abs_of_nonneg hd]
    · have hd := dist_nonneg (x := ξ (sτ τ')) (y := ξ (sτ τ))
      rw [dist_comm, hφ _ (hsτ τ' hτ') _ (hsτ τ hτ) h, hφsτ τ hτ, hφsτ τ' hτ']
      rw [hφ _ (hsτ τ' hτ') _ (hsτ τ hτ) h, hφsτ τ hτ, hφsτ τ' hτ'] at hd
      rw [abs_of_nonneg hd]

end PiGeod

/-- **Berestovskii's theorem, `⇒`**: if the Euclidean cone over `Z` (`diam Z ≤ π`) is CAT(0),
then `Z` is CAT(1). -/
theorem cat1_of_cone_CAT0 {Z : Type u} [MetricSpace Z] {K : Type v} [MetricSpace K]
    {ι : ℝ → Z → K} (hK : IsCAT0 K) (hι : IsEuclideanCone ι) (hZ : DiamLePi Z) : IsCAT1 Z :=
  ⟨piGeodesic_of_cone_CAT0 hK hι hZ, fun T hT =>
    cat1_comparison_of_sphStewart (sphStewart_of_cone_CAT0 hK hι.1) hZ T hT⟩

/-- **Berestovskii's theorem** [BH, II.3.14]. -/
theorem berestovskii_proof : Berestovskii.{u, v} := by
  intro Z _ K _ ι hZ hι
  exact ⟨fun hK => cat1_of_cone_CAT0 hK hι hZ, fun hZ1 => cone_CAT0_of_CAT1 hZ1 hZ hι⟩

end CapsetPaper.Geom

end

#print axioms CapsetPaper.Geom.berestovskii_proof
