module

public import CapsetPaper.PartII.KsDecomp.Defs
public import CapsetPaper.Metric.Proof.CAT0Basic
public import CapsetPaper.Metric.Proof.L2Prod
public import Mathlib.Topology.Compactness.Compact

/-!
# Reshetnyak gluing for compact CAT(0) spaces and the cubical complex `K_H`

Purely algebraic proof of Reshetnyak's gluing theorem for two compact CAT(0) spaces `X₁, X₂`
glued along a common nonempty compact isometric convex subset `A`:
* `stewart_subdiv`: purely algebraic subdivision lemma for Stewart's inequality along a side split
  `dist x a + dist a y = dist x y` (zero `ℝ²` coordinates, zero comparison triangles);
* `glue_first_var`: first-variation lemma at a minimizing crossing point `b ∈ A`
  (via `√(P + Q) ≤ √P + Q / (2 √P)`, zero limits);
* `gluePt_isCAT0` and `gluePt_compact`: `GluePt G` is compact and `Geom.IsCAT0`;
* `cubicalData_of_fin`: induction on `n` via
  `K_H = K_{H \ {v}} ∪_{K_{H \ ({v} ∪ N(v))}} ([0, r] × K_{H \ ({v} ∪ N(v))})`
  proving `Proposition 3.1(1)`: every finite simple graph `H` and `r > 0` admits a CAT(0) space
  with points `p : W → Y` realizing exact distances `2 r` on edges and `r √2` on distinct non-edges.
-/

@[expose] public section

namespace CapsetPaper.PartII.KsDecomp

open Set Finset BigOperators CapsetPaper CapsetPaper.Geom

/-! ## Purely algebraic Stewart subdivision and concave square-root lemmas -/

/-- Concave square-root tangent bound: `√(P + Q) ≤ √P + Q / (2 √P)` for `0 < P` and `0 ≤ P + Q`. -/
theorem sqrt_le_tangent {P Q : ℝ} (hP : 0 < P) (hPQ : 0 ≤ P + Q) :
    Real.sqrt (P + Q) ≤ Real.sqrt P + Q / (2 * Real.sqrt P) := by
  have hsqP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  have hP2 : Real.sqrt P ^ 2 = P := Real.sq_sqrt (le_of_lt hP)
  have hrhs : 0 ≤ Real.sqrt P + Q / (2 * Real.sqrt P) := by
    have h1 : (Real.sqrt P + Q / (2 * Real.sqrt P)) * (2 * Real.sqrt P) = 2 * P + Q := by
      field_simp [ne_of_gt hsqP]; nlinarith
    nlinarith
  have hsq : Real.sqrt (P + Q) ^ 2 ≤ (Real.sqrt P + Q / (2 * Real.sqrt P)) ^ 2 := by
    rw [Real.sq_sqrt hPQ]
    have h1 : (Real.sqrt P + Q / (2 * Real.sqrt P)) ^ 2 =
        P + Q + (Q / (2 * Real.sqrt P)) ^ 2 := by
      field_simp [ne_of_gt hsqP]; nlinarith
    rw [h1]; linarith [sq_nonneg (Q / (2 * Real.sqrt P))]
  nlinarith [Real.sqrt_nonneg (P + Q)]

/-- Real-number Cauchy–Schwarz: `(a + b)² ≤ a² / λ + b² / (1 - λ)` for `0 < λ < 1`. -/
theorem sq_add_le_div_add_div {a b lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    (a + b) ^ 2 ≤ a ^ 2 / lam + b ^ 2 / (1 - lam) := by
  have h1m : 0 < 1 - lam := by linarith
  have hdiff : a ^ 2 / lam + b ^ 2 / (1 - lam) - (a + b) ^ 2 =
      ((1 - lam) * a - lam * b) ^ 2 / (lam * (1 - lam)) := by
    field_simp [ne_of_gt h0, ne_of_gt h1m]; ring
  have hnn : 0 ≤ ((1 - lam) * a - lam * b) ^ 2 / (lam * (1 - lam)) := by positivity
  linarith

/-- If `0 ≤ K + ε * C` for all `ε ∈ (0, 1]` with `0 ≤ C`, then `0 ≤ K`. -/
theorem nonneg_of_forall_pos_add_mul {K C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 ≤ K + ε * C) : 0 ≤ K := by
  by_contra hlt
  push Not at hlt
  let ε : ℝ := min 1 ((-K) / (2 * C + 1))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ (-K) / (2 * C + 1) := min_le_right _ _
  have hbound := h ε hε0 hε1
  have hmul : ε * C ≤ (-K) / (2 * C + 1) * C := mul_le_mul_of_nonneg_right hε2 hC
  have hfrac : (-K) / (2 * C + 1) * C < -K := by
    have hpos : 0 < 2 * C + 1 := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    nlinarith
  linarith

/-- Point `p` lies at fraction `t ∈ [0, 1]` between `a` and `b` in a metric space `X`. -/
def IsFracPt {X : Type*} [MetricSpace X] (p a b : X) (t : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧ dist a p = t * dist a b ∧ dist p b = (1 - t) * dist a b

/-- Stewart's inequality for apex `x` and fraction-`t` point `p` between `a` and `b`. -/
def StewartAt {X : Type*} [MetricSpace X] (x a b p : X) (t : ℝ) : Prop :=
  dist x p ^ 2 ≤ (1 - t) * dist x a ^ 2 + t * dist x b ^ 2 - t * (1 - t) * dist a b ^ 2

theorem isFracPt_symm {X : Type*} [MetricSpace X] {p a b : X} {t : ℝ}
    (hp : IsFracPt p a b t) : IsFracPt p b a (1 - t) := by
  refine ⟨by linarith [hp.2.1], by linarith [hp.1], ?_, ?_⟩
  · rw [dist_comm b p, dist_comm b a, hp.2.2.2]
  · rw [dist_comm p a, dist_comm b a, hp.2.2.1]; ring

theorem stewartAt_symm {X : Type*} [MetricSpace X] {x a b p : X} {t : ℝ}
    (h : StewartAt x a b p t) : StewartAt x b a p (1 - t) := by
  unfold StewartAt at h ⊢
  rw [dist_comm b a]
  linarith [show (1 - (1 - t)) * dist x b ^ 2 + (1 - t) * dist x a ^ 2 - (1 - t) * (1 - (1 - t)) * dist a b ^ 2 =
    (1 - t) * dist x a ^ 2 + t * dist x b ^ 2 - t * (1 - t) * dist a b ^ 2 by ring]

theorem stewartAt_of_symm {X : Type*} [MetricSpace X] {x a b p : X} {t : ℝ}
    (h : StewartAt x b a p (1 - t)) : StewartAt x a b p t := by
  simpa [sub_sub_cancel] using stewartAt_symm h

theorem isFracPt_of_geodPath {X : Type*} [MetricSpace X] {c : ℝ → X} {a b : X}
    (hc : IsGeodesicPath c a b) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsFracPt (c (t * dist a b)) a b t := by
  have hd : 0 ≤ dist a b := dist_nonneg
  have hmem : t * dist a b ∈ Icc (0 : ℝ) (dist a b) := ⟨by positivity, by nlinarith⟩
  refine ⟨ht0, ht1, ?_, ?_⟩
  · have h1 := hc.2.2 0 ⟨le_refl _, hd⟩ (t * dist a b) hmem
    rw [hc.1, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at h1
    exact h1
  · have h2 := hc.2.2 (t * dist a b) hmem (dist a b) ⟨hd, le_refl _⟩
    rw [hc.2.1, show t * dist a b - dist a b = -((1 - t) * dist a b) by ring,
      abs_neg, abs_of_nonneg (by nlinarith)] at h2
    exact h2

/-- Concatenation of two geodesic paths when `dist a p + dist p b = dist a b`. -/
theorem geodPath_concat {X : Type*} [MetricSpace X] {c1 c2 : ℝ → X} {a p b : X}
    (hc1 : IsGeodesicPath c1 a p) (hc2 : IsGeodesicPath c2 p b)
    (hsum : dist a p + dist p b = dist a b) :
    IsGeodesicPath (fun s => if s ≤ dist a p then c1 s else c2 (s - dist a p)) a b := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [dist_nonneg, ↓reduceIte, hc1.1]
  · by_cases hle : dist a b ≤ dist a p
    · have hpb0 : dist p b = 0 := by linarith [dist_nonneg (x := p) (y := b)]
      have hpeq : p = b := dist_eq_zero.mp hpb0
      have hdeq : dist a b = dist a p := by linarith
      simp only [hle, ↓reduceIte]
      rw [hdeq, hc1.2.1, hpeq]
    · simp only [hle, ↓reduceIte]
      rw [show dist a b - dist a p = dist p b by linarith, hc2.2.1]
  · intro s hs t' ht'
    wlog hst : s ≤ t' generalizing s t'
    · rw [dist_comm, abs_sub_comm]; exact this t' ht' s hs (le_of_not_ge hst)
    by_cases ht1 : t' ≤ dist a p
    · have hs1 : s ≤ dist a p := hst.trans ht1
      simp only [hs1, ht1, ↓reduceIte]
      exact hc1.2.2 s ⟨hs.1, hs1⟩ t' ⟨ht'.1, ht1⟩
    · by_cases hs1 : s ≤ dist a p
      · simp only [hs1, ht1, ↓reduceIte]
        have hub : dist (c1 s) (c2 (t' - dist a p)) ≤ t' - s := by
          have h1 : dist (c1 s) p = dist a p - s := by
            have := hc1.2.2 s ⟨hs.1, hs1⟩ (dist a p) ⟨dist_nonneg, le_refl _⟩
            rw [hc1.2.1, show s - dist a p = -(dist a p - s) by ring, abs_neg,
              abs_of_nonneg (by linarith)] at this; exact this
          have h2 : dist p (c2 (t' - dist a p)) = t' - dist a p := by
            have := hc2.2.2 0 ⟨le_refl _, dist_nonneg⟩ (t' - dist a p)
              ⟨by linarith, by linarith [ht'.2]⟩
            rw [hc2.1, zero_sub, abs_neg, abs_of_nonneg (by linarith)] at this; exact this
          linarith [dist_triangle (c1 s) p (c2 (t' - dist a p))]
        have hlb : t' - s ≤ dist (c1 s) (c2 (t' - dist a p)) := by
          have ha1 : dist a (c1 s) = s := by
            have := hc1.2.2 0 ⟨le_refl _, dist_nonneg⟩ s ⟨hs.1, hs1⟩
            rw [hc1.1, zero_sub, abs_neg, abs_of_nonneg hs.1] at this; exact this
          have hb2 : dist (c2 (t' - dist a p)) b = dist a b - t' := by
            have := hc2.2.2 (t' - dist a p) ⟨by linarith, by linarith [ht'.2]⟩ (dist p b)
              ⟨dist_nonneg, le_refl _⟩
            rw [hc2.2.1, show t' - dist a p - dist p b = -(dist a b - t') by linarith,
              abs_neg, abs_of_nonneg (by linarith [ht'.2])] at this; exact this
          have htri1 := dist_triangle a (c1 s) b
          have htri2 := dist_triangle (c1 s) (c2 (t' - dist a p)) b
          linarith
        rw [abs_of_nonpos (by linarith)]; linarith
      · simp only [hs1, ht1, ↓reduceIte]
        have := hc2.2.2 (s - dist a p) ⟨by linarith, by linarith [hs.2]⟩
          (t' - dist a p) ⟨by linarith, by linarith [ht'.2]⟩
        rw [show (s - dist a p) - (t' - dist a p) = s - t' by ring] at this
        exact this

/-- In a CAT(0) space, any point `p` with `dist a p + dist p b = dist a b` lies on every geodesic
from `a` to `b`, and satisfies Stewart's inequality. -/
theorem eq_geodPath_of_dist_add {X : Type*} [MetricSpace X] (hX : IsCAT0 X)
    {c : ℝ → X} {a b p : X} (hc : IsGeodesicPath c a b) (hsum : dist a p + dist p b = dist a b) :
    p = c (dist a p) := by
  obtain ⟨c1, hc1⟩ := hX.1 a p
  obtain ⟨c2, hc2⟩ := hX.1 p b
  have hc12 := geodPath_concat hc1 hc2 hsum
  have huniq := cat0_uniquelyGeodesic X hX
  have hmem : dist a p ∈ Icc (0 : ℝ) (dist a b) :=
    ⟨dist_nonneg, by linarith [dist_nonneg (x := p) (y := b)]⟩
  have heq := huniq.2 a b _ c hc12 hc hmem
  simp only [le_refl, ↓reduceIte, hc1.2.1] at heq
  exact heq

theorem stewartAt_of_cat0 {X : Type*} [MetricSpace X] (hX : IsCAT0 X)
    {x a b p : X} {t : ℝ} (hp : IsFracPt p a b t) : StewartAt x a b p t := by
  obtain ⟨c, hc⟩ := hX.1 a b
  have hsum : dist a p + dist p b = dist a b := by rw [hp.2.2.1, hp.2.2.2]; ring
  have hpeq : p = c (t * dist a b) := by
    rw [← hp.2.2.1]; exact eq_geodPath_of_dist_add hX hc hsum
  rw [StewartAt, hpeq]
  exact cat0_stewart X hX a b x c hc t ⟨hp.1, hp.2.1⟩

/-- **Subdivision Gluing Lemma** (purely algebraic, zero `ℝ²` coordinates). -/
theorem stewart_subdiv {X : Type*} [MetricSpace X] {x y z a m : X} {t : ℝ}
    (ha : dist x a + dist a y = dist x y)
    (hm : IsFracPt m y z t)
    (h_xaz : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ q : X, IsFracPt q a z s → StewartAt x a z q s)
    (h_ayz : StewartAt a y z m t)
    (h_maz : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∃ q : X, IsFracPt q a z s ∧ StewartAt m a z q s) :
    StewartAt x y z m t := by
  set u := dist x a
  set v := dist a y
  set w := dist y z
  set c := dist a z
  have hu : 0 ≤ u := dist_nonneg
  have hv : 0 ≤ v := dist_nonneg
  have ht0 : 0 ≤ t := hm.1
  have ht1 : t ≤ 1 := hm.2.1
  by_cases hu0 : u = 0
  · have hxa : x = a := dist_eq_zero.mp hu0
    subst hxa; exact h_ayz
  by_cases hv0 : v = 0
  · have hay : a = y := dist_eq_zero.mp hv0
    subst hay; exact h_xaz t ht0 ht1 m hm
  by_cases ht1eq : t = 1
  · subst ht1eq
    have hmz : m = z := dist_eq_zero.mp (by rw [hm.2.2.2]; ring)
    subst hmz; unfold StewartAt; ring_nf; exact le_refl _
  have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
  have h1mt : 0 < 1 - t := by linarith [lt_of_le_of_ne ht1 ht1eq]
  set D := u + (1 - t) * v
  have hD : 0 < D := by positivity
  set lam := u / D
  have hlam0 : 0 < lam := div_pos hupos hD
  have hlam1 : lam < 1 := by
    rw [div_lt_one hD]; linarith [mul_pos h1mt hvpos]
  set s := lam * t
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by nlinarith
  obtain ⟨q, hq, hmq⟩ := h_maz s hs0 hs1
  have hxq := h_xaz s hs0 hs1 q hq
  have hmq_bound :
      dist q m ^ 2 ≤
        (1 - s) * (1 - t) * v ^ 2 + (1 - s) * (t - s) * c ^ 2 + (1 - t) * (s - t) * w ^ 2 := by
    have h1 : dist q m = dist m q := dist_comm q m
    have h2 : dist m a = dist a m := dist_comm m a
    have h3 : dist m z = (1 - t) * w := hm.2.2.2
    unfold StewartAt at h_ayz hmq
    rw [h1]
    have h1ms : 0 ≤ 1 - s := by linarith
    have hmul : (1 - s) * dist m a ^ 2 ≤
        (1 - s) * ((1 - t) * v ^ 2 + t * c ^ 2 - t * (1 - t) * w ^ 2) := by
      rw [h2]; exact mul_le_mul_of_nonneg_left h_ayz h1ms
    rw [h3] at hmq
    nlinarith [show (1 - s) * ((1 - t) * v ^ 2 + t * c ^ 2 - t * (1 - t) * w ^ 2) +
        s * ((1 - t) * w) ^ 2 - s * (1 - s) * c ^ 2 =
        (1 - s) * (1 - t) * v ^ 2 + (1 - s) * (t - s) * c ^ 2 + (1 - t) * (s - t) * w ^ 2 by ring]
  have htri : dist x m ^ 2 ≤ (dist x q + dist q m) ^ 2 := by
    have h := dist_triangle x q m
    nlinarith [dist_nonneg (x := x) (y := m), dist_nonneg (x := x) (y := q), dist_nonneg (x := q) (y := m)]
  have hcs := sq_add_le_div_add_div (a := dist x q) (b := dist q m) hlam0 hlam1
  have h1mlam : 0 < 1 - lam := by linarith
  have hdiv1 : dist x q ^ 2 / lam ≤ ((1 - s) * u ^ 2 + s * dist x z ^ 2 - s * (1 - s) * c ^ 2) / lam :=
    div_le_div_of_nonneg_right hxq (le_of_lt hlam0)
  have hdiv2 : dist q m ^ 2 / (1 - lam) ≤
      ((1 - s) * (1 - t) * v ^ 2 + (1 - s) * (t - s) * c ^ 2 + (1 - t) * (s - t) * w ^ 2) / (1 - lam) :=
    div_le_div_of_nonneg_right hmq_bound (le_of_lt h1mlam)
  have hid :
      ((1 - s) * u ^ 2 + s * dist x z ^ 2 - s * (1 - s) * c ^ 2) / lam +
      ((1 - s) * (1 - t) * v ^ 2 + (1 - s) * (t - s) * c ^ 2 + (1 - t) * (s - t) * w ^ 2) / (1 - lam) =
      (1 - t) * (u + v) ^ 2 + t * dist x z ^ 2 - t * (1 - t) * w ^ 2 := by
    have h1mlam_eq : 1 - lam = (1 - t) * v / D := by
      dsimp only [lam, D]; field_simp [ne_of_gt hD]; ring
    have hne_u : u ≠ 0 := ne_of_gt hupos
    have hne_v : v ≠ 0 := ne_of_gt hvpos
    have hne_1mt : 1 - t ≠ 0 := ne_of_gt h1mt
    have hne_D : D ≠ 0 := ne_of_gt hD
    rw [h1mlam_eq]
    dsimp only [s, lam, D]
    field_simp [hne_u, hne_v, hne_1mt, hne_D]
    ring
  unfold StewartAt
  rw [← ha]
  linarith

/-! ## Gluing two compact CAT(0) spaces along a compact isometric convex subset -/

/-- Gluing specification for two compact CAT(0) spaces `X₁, X₂` along a nonempty compact metric
space `A` via isometric embeddings `ι₁ : A → X₁`, `ι₂ : A → X₂` with geodesically convex ranges. -/
structure GlueData where
  X₁ : Type
  X₂ : Type
  A : Type
  [m₁ : MetricSpace X₁]
  [m₂ : MetricSpace X₂]
  [mA : MetricSpace A]
  [c₁ : CompactSpace X₁]
  [c₂ : CompactSpace X₂]
  [cA : CompactSpace A]
  [neA : Nonempty A]
  cat₁ : IsCAT0 X₁
  cat₂ : IsCAT0 X₂
  ι₁ : A → X₁
  ι₂ : A → X₂
  iso₁ : Isometry ι₁
  iso₂ : Isometry ι₂
  conv₁ : IsGeodConvex (Set.range ι₁)
  conv₂ : IsGeodConvex (Set.range ι₂)

attribute [instance] GlueData.m₁ GlueData.m₂ GlueData.mA GlueData.c₁ GlueData.c₂ GlueData.cA GlueData.neA

section GlueSpace

variable (G : GlueData)

/-- Equivalence relation identifying `inl (ι₁ a)` with `inr (ι₂ a)` in `X₁ ⊕ X₂`. -/
def glueRel : (G.X₁ ⊕ G.X₂) → (G.X₁ ⊕ G.X₂) → Prop
  | Sum.inl x, Sum.inl y => x = y
  | Sum.inr x, Sum.inr y => x = y
  | Sum.inl x, Sum.inr y => ∃ a : G.A, G.ι₁ a = x ∧ G.ι₂ a = y
  | Sum.inr y, Sum.inl x => ∃ a : G.A, G.ι₁ a = x ∧ G.ι₂ a = y

theorem glueRel_equiv : Equivalence (glueRel G) where
  refl x := by cases x <;> rfl
  symm {x y} h := by
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  trans {x y z} hxy hyz := by
    cases x <;> cases y <;> cases z
    · exact hxy.trans hyz
    · subst hxy; exact hyz
    · obtain ⟨a, ha1, ha2⟩ := hxy
      obtain ⟨b, hb1, hb2⟩ := hyz
      have hab : a = b := G.iso₂.injective (ha2.trans hb2.symm)
      exact ha1.symm.trans (by rw [hab, hb1])
    · obtain ⟨a, ha1, ha2⟩ := hxy
      subst hyz; exact ⟨a, ha1, ha2⟩
    · subst hyz; exact hxy
    · obtain ⟨a, ha1, ha2⟩ := hxy
      obtain ⟨b, hb1, hb2⟩ := hyz
      have hab : a = b := G.iso₁.injective (ha1.trans hb1.symm)
      exact ha2.symm.trans (by rw [hab, hb2])
    · subst hxy; exact hyz
    · exact hxy.trans hyz

def glueSetoid : Setoid (G.X₁ ⊕ G.X₂) := ⟨glueRel G, glueRel_equiv G⟩

/-- The glued space `X₁ ∪_A X₂`. -/
def GluePt : Type := Quotient (glueSetoid G)

def glueIn₁ (x : G.X₁) : GluePt G := Quotient.mk (glueSetoid G) (Sum.inl x)
def glueIn₂ (y : G.X₂) : GluePt G := Quotient.mk (glueSetoid G) (Sum.inr y)

def glueMk : G.X₁ ⊕ G.X₂ → GluePt G
  | Sum.inl x => glueIn₁ G x
  | Sum.inr y => glueIn₂ G y

theorem glueIn_eq (a : G.A) : glueIn₁ G (G.ι₁ a) = glueIn₂ G (G.ι₂ a) :=
  Quotient.sound ⟨a, rfl, rfl⟩

theorem gluePt_cases (p : GluePt G) :
    (∃ x : G.X₁, p = glueIn₁ G x) ∨ (∃ y : G.X₂, p = glueIn₂ G y) :=
  Quotient.inductionOn p fun
    | Sum.inl x => Or.inl ⟨x, rfl⟩
    | Sum.inr y => Or.inr ⟨y, rfl⟩

/-- Cross-distance `inf_{a ∈ A} (d₁(x, ι₁ a) + d₂(ι₂ a, y))`. -/
noncomputable def crossDist (x : G.X₁) (y : G.X₂) : ℝ :=
  sInf (Set.range fun a : G.A => dist x (G.ι₁ a) + dist (G.ι₂ a) y)

theorem crossDist_exists_min (x : G.X₁) (y : G.X₂) :
    ∃ a : G.A, crossDist G x y = dist x (G.ι₁ a) + dist (G.ι₂ a) y ∧
      ∀ b : G.A, crossDist G x y ≤ dist x (G.ι₁ b) + dist (G.ι₂ b) y := by
  have hcont : Continuous (fun a : G.A => dist x (G.ι₁ a) + dist (G.ι₂ a) y) := by
    have h1 : Continuous G.ι₁ := G.iso₁.continuous
    have h2 : Continuous G.ι₂ := G.iso₂.continuous
    fun_prop
  obtain ⟨a, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hle : ∀ b : G.A, dist x (G.ι₁ a) + dist (G.ι₂ a) y ≤ dist x (G.ι₁ b) + dist (G.ι₂ b) y :=
    fun b => hmin (Set.mem_univ b)
  have heq : crossDist G x y = dist x (G.ι₁ a) + dist (G.ι₂ a) y := by
    unfold crossDist
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨b, rfl⟩; positivity⟩ ⟨a, rfl⟩
    · exact le_csInf ⟨_, ⟨a, rfl⟩⟩ (by rintro _ ⟨b, rfl⟩; exact hle b)
  exact ⟨a, heq, fun b => heq ▸ hle b⟩

theorem crossDist_le (x : G.X₁) (y : G.X₂) (b : G.A) :
    crossDist G x y ≤ dist x (G.ι₁ b) + dist (G.ι₂ b) y :=
  (crossDist_exists_min G x y).choose_spec.2 b

theorem crossDist_ι₁ (a₀ : G.A) (y : G.X₂) : crossDist G (G.ι₁ a₀) y = dist (G.ι₂ a₀) y := by
  obtain ⟨a, ha, hmin⟩ := crossDist_exists_min G (G.ι₁ a₀) y
  apply le_antisymm
  · have := hmin a₀; rw [dist_self, zero_add] at this; exact this
  · rw [ha, G.iso₁.dist_eq, ← G.iso₂.dist_eq]
    exact dist_triangle (G.ι₂ a₀) (G.ι₂ a) y

theorem crossDist_ι₂ (x : G.X₁) (a₀ : G.A) : crossDist G x (G.ι₂ a₀) = dist x (G.ι₁ a₀) := by
  obtain ⟨a, ha, hmin⟩ := crossDist_exists_min G x (G.ι₂ a₀)
  apply le_antisymm
  · have := hmin a₀; rw [dist_self, add_zero] at this; exact this
  · rw [ha, G.iso₂.dist_eq, ← G.iso₁.dist_eq]
    exact dist_triangle x (G.ι₁ a) (G.ι₁ a₀)

noncomputable def glueDistRaw : (G.X₁ ⊕ G.X₂) → (G.X₁ ⊕ G.X₂) → ℝ
  | Sum.inl x, Sum.inl y => dist x y
  | Sum.inr x, Sum.inr y => dist x y
  | Sum.inl x, Sum.inr y => crossDist G x y
  | Sum.inr y, Sum.inl x => crossDist G x y

theorem glueDistRaw_symm (p q : G.X₁ ⊕ G.X₂) : glueDistRaw G p q = glueDistRaw G q p := by
  cases p <;> cases q <;> simp [glueDistRaw, dist_comm]

theorem glueDistRaw_congr_left {p p' q : G.X₁ ⊕ G.X₂} (h : glueRel G p p') :
    glueDistRaw G p q = glueDistRaw G p' q := by
  cases p <;> cases p' <;> cases q
  · subst h; rfl
  · subst h; rfl
  · obtain ⟨a, rfl, rfl⟩ := h
    change dist (G.ι₁ a) _ = crossDist G _ (G.ι₂ a)
    rw [dist_comm]; exact (crossDist_ι₂ G _ a).symm
  · obtain ⟨a, rfl, rfl⟩ := h; exact crossDist_ι₁ G a _
  · obtain ⟨a, rfl, rfl⟩ := h
    change crossDist G _ (G.ι₂ a) = dist (G.ι₁ a) _
    rw [dist_comm]; exact crossDist_ι₂ G _ a
  · obtain ⟨a, rfl, rfl⟩ := h; exact (crossDist_ι₁ G a _).symm
  · subst h; rfl
  · subst h; rfl

noncomputable def glueDist : GluePt G → GluePt G → ℝ :=
  Quotient.lift₂ (glueDistRaw G) (fun _ _ _ _ h1 h2 =>
    (glueDistRaw_congr_left G h1).trans
      ((glueDistRaw_symm G _ _).trans
        ((glueDistRaw_congr_left G h2).trans (glueDistRaw_symm G _ _))))

theorem glueDist_triangle (p q r : GluePt G) :
    glueDist G p r ≤ glueDist G p q + glueDist G q r := by
  refine Quotient.inductionOn₃ p q r fun a b c => ?_
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      cases c with
      | inl z => exact dist_triangle x y z
      | inr z =>
        obtain ⟨a, ha, _⟩ := crossDist_exists_min G y z
        calc crossDist G x z ≤ dist x (G.ι₁ a) + dist (G.ι₂ a) z := crossDist_le G x z a
          _ ≤ dist x y + dist y (G.ι₁ a) + dist (G.ι₂ a) z := by linarith [dist_triangle x y (G.ι₁ a)]
          _ = dist x y + crossDist G y z := by linarith
    | inr y =>
      cases c with
      | inl z =>
        obtain ⟨a1, ha1, _⟩ := crossDist_exists_min G x y
        obtain ⟨a2, ha2, _⟩ := crossDist_exists_min G z y
        have h12 : dist (G.ι₁ a1) (G.ι₁ a2) = dist (G.ι₂ a1) (G.ι₂ a2) := by
          rw [G.iso₁.dist_eq, G.iso₂.dist_eq]
        have htri1 := dist_triangle x (G.ι₁ a1) z
        have htri2 := dist_triangle (G.ι₁ a1) (G.ι₁ a2) z
        have htri3 := dist_triangle (G.ι₂ a1) y (G.ι₂ a2)
        have h2' : dist (G.ι₁ a2) z = dist z (G.ι₁ a2) := dist_comm _ _
        have h3' : dist y (G.ι₂ a2) = dist (G.ι₂ a2) y := dist_comm _ _
        change dist x z ≤ crossDist G x y + crossDist G z y
        linarith
      | inr z =>
        obtain ⟨a, ha, _⟩ := crossDist_exists_min G x y
        calc crossDist G x z ≤ dist x (G.ι₁ a) + dist (G.ι₂ a) z := crossDist_le G x z a
          _ ≤ dist x (G.ι₁ a) + (dist (G.ι₂ a) y + dist y z) := by linarith [dist_triangle (G.ι₂ a) y z]
          _ = crossDist G x y + dist y z := by linarith
  | inr x =>
    cases b with
    | inl y =>
      cases c with
      | inl z =>
        obtain ⟨a, ha, _⟩ := crossDist_exists_min G y x
        calc crossDist G z x ≤ dist z (G.ι₁ a) + dist (G.ι₂ a) x := crossDist_le G z x a
          _ ≤ (dist z y + dist y (G.ι₁ a)) + dist (G.ι₂ a) x := by linarith [dist_triangle z y (G.ι₁ a)]
          _ = crossDist G y x + dist y z := by rw [dist_comm z y]; linarith
      | inr z =>
        obtain ⟨a1, ha1, _⟩ := crossDist_exists_min G y x
        obtain ⟨a2, ha2, _⟩ := crossDist_exists_min G y z
        have h12 : dist (G.ι₂ a1) (G.ι₂ a2) = dist (G.ι₁ a1) (G.ι₁ a2) := by
          rw [G.iso₁.dist_eq, G.iso₂.dist_eq]
        have htri1 := dist_triangle x (G.ι₂ a1) z
        have htri2 := dist_triangle (G.ι₂ a1) (G.ι₂ a2) z
        have htri3 := dist_triangle (G.ι₁ a1) y (G.ι₁ a2)
        have h1' : dist x (G.ι₂ a1) = dist (G.ι₂ a1) x := dist_comm _ _
        have h3' : dist (G.ι₁ a1) y = dist y (G.ι₁ a1) := dist_comm _ _
        change dist x z ≤ crossDist G y x + crossDist G y z
        linarith
    | inr y =>
      cases c with
      | inl z =>
        obtain ⟨a, ha, _⟩ := crossDist_exists_min G z y
        calc crossDist G z x ≤ dist z (G.ι₁ a) + dist (G.ι₂ a) x := crossDist_le G z x a
          _ ≤ dist z (G.ι₁ a) + (dist (G.ι₂ a) y + dist y x) := by linarith [dist_triangle (G.ι₂ a) y x]
          _ = dist x y + crossDist G z y := by rw [dist_comm y x]; linarith
      | inr z => exact dist_triangle x y z

noncomputable instance : MetricSpace (GluePt G) where
  dist := glueDist G
  dist_self p := Quotient.inductionOn p fun a => by cases a <;> exact dist_self _
  dist_comm p q := Quotient.inductionOn₂ p q fun a b => glueDistRaw_symm G a b
  dist_triangle := glueDist_triangle G
  eq_of_dist_eq_zero {p q} h := by
    refine Quotient.inductionOn₂ p q (fun a b hab => ?_) h
    cases a with
    | inl x =>
      cases b with
      | inl y => exact congrArg (Quotient.mk _) (congrArg Sum.inl (dist_eq_zero.mp hab))
      | inr y =>
        obtain ⟨c, hc, _⟩ := crossDist_exists_min G x y
        have h0 : dist x (G.ι₁ c) + dist (G.ι₂ c) y = 0 := hc.symm.trans hab
        have hx : x = G.ι₁ c := dist_eq_zero.mp (by linarith [dist_nonneg (x := x) (y := G.ι₁ c), dist_nonneg (x := G.ι₂ c) (y := y)])
        have hy : G.ι₂ c = y := dist_eq_zero.mp (by linarith [dist_nonneg (x := x) (y := G.ι₁ c), dist_nonneg (x := G.ι₂ c) (y := y)])
        exact Quotient.sound ⟨c, hx.symm, hy⟩
    | inr x =>
      cases b with
      | inl y =>
        obtain ⟨c, hc, _⟩ := crossDist_exists_min G y x
        have h0 : dist y (G.ι₁ c) + dist (G.ι₂ c) x = 0 := hc.symm.trans hab
        have hy : y = G.ι₁ c := dist_eq_zero.mp (by linarith [dist_nonneg (x := y) (y := G.ι₁ c), dist_nonneg (x := G.ι₂ c) (y := x)])
        have hx : G.ι₂ c = x := dist_eq_zero.mp (by linarith [dist_nonneg (x := y) (y := G.ι₁ c), dist_nonneg (x := G.ι₂ c) (y := x)])
        exact Quotient.sound ⟨c, hy.symm, hx⟩
      | inr y => exact congrArg (Quotient.mk _) (congrArg Sum.inr (dist_eq_zero.mp hab))

theorem dist_glueIn₁_in₁ (x y : G.X₁) : dist (glueIn₁ G x) (glueIn₁ G y) = dist x y := rfl
theorem dist_glueIn₂_in₂ (x y : G.X₂) : dist (glueIn₂ G x) (glueIn₂ G y) = dist x y := rfl
theorem dist_glueIn₁_in₂ (x : G.X₁) (y : G.X₂) :
    dist (glueIn₁ G x) (glueIn₂ G y) = crossDist G x y := rfl
theorem dist_glueIn₂_in₁ (y : G.X₂) (x : G.X₁) :
    dist (glueIn₂ G y) (glueIn₁ G x) = crossDist G x y := rfl

theorem glueIn₁_isometry : Isometry (glueIn₁ G) := isometry_iff_dist_eq.mpr (dist_glueIn₁_in₁ G)
theorem glueIn₂_isometry : Isometry (glueIn₂ G) := isometry_iff_dist_eq.mpr (dist_glueIn₂_in₂ G)

/-- `GluePt G` is compact (continuous image of compact `X₁ ⊕ X₂`). -/
instance gluePt_compact : CompactSpace (GluePt G) := by
  have hcont : Continuous (glueMk G) :=
    continuous_sum_dom.mpr ⟨(glueIn₁_isometry G).continuous, (glueIn₂_isometry G).continuous⟩
  refine ⟨?_⟩
  have hsurj : Function.Surjective (glueMk G) := fun p => by
    rcases gluePt_cases G p with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨Sum.inl x, rfl⟩
    · exact ⟨Sum.inr y, rfl⟩
  rw [← Set.range_eq_univ.mpr hsurj]
  exact isCompact_range hcont

/-- Geodesic path in `A` lifted from `X₁` via convexity of `Set.range ι₁`. -/
theorem glueA_geodesic (a b : G.A) : ∃ c : ℝ → G.A, IsGeodesicPath c a b := by
  obtain ⟨⟨c1, hc1⟩, hsub⟩ := G.conv₁ (G.ι₁ a) ⟨a, rfl⟩ (G.ι₁ b) ⟨b, rfl⟩
  classical
  let c : ℝ → G.A := fun t =>
    if ht : t ∈ Icc (0 : ℝ) (dist a b) then
      (hsub c1 hc1 ⟨t, by rwa [G.iso₁.dist_eq], rfl⟩).choose
    else a
  have hc_eq : ∀ t ∈ Icc (0 : ℝ) (dist a b), G.ι₁ (c t) = c1 t := fun t ht => by
    simp only [c, ht, ↓reduceDIte]
    exact (hsub c1 hc1 ⟨t, by rwa [G.iso₁.dist_eq], rfl⟩).choose_spec
  refine ⟨c, ?_, ?_, ?_⟩
  · apply G.iso₁.injective
    rw [hc_eq 0 ⟨le_refl _, dist_nonneg⟩, hc1.1]
  · apply G.iso₁.injective
    rw [hc_eq (dist a b) ⟨dist_nonneg, le_refl _⟩, ← G.iso₁.dist_eq, hc1.2.1]
  · intro s hs t ht
    rw [← G.iso₁.dist_eq, hc_eq s hs, hc_eq t ht]
    exact hc1.2.2 s (by rwa [G.iso₁.dist_eq]) t (by rwa [G.iso₁.dist_eq])

theorem geodPath_glueIn₁ {x y : G.X₁} {c : ℝ → G.X₁} (hc : IsGeodesicPath c x y) :
    IsGeodesicPath (fun t => glueIn₁ G (c t)) (glueIn₁ G x) (glueIn₁ G y) :=
  ⟨congrArg _ hc.1, by dsimp only; rw [dist_glueIn₁_in₁, hc.2.1], fun s hs t ht => by
    dsimp only; rw [dist_glueIn₁_in₁] at hs ht ⊢; exact hc.2.2 s hs t ht⟩

theorem geodPath_glueIn₂ {x y : G.X₂} {c : ℝ → G.X₂} (hc : IsGeodesicPath c x y) :
    IsGeodesicPath (fun t => glueIn₂ G (c t)) (glueIn₂ G x) (glueIn₂ G y) :=
  ⟨congrArg _ hc.1, by dsimp only; rw [dist_glueIn₂_in₂, hc.2.1], fun s hs t ht => by
    dsimp only; rw [dist_glueIn₂_in₂] at hs ht ⊢; exact hc.2.2 s hs t ht⟩

/-- `GluePt G` is a geodesic space. -/
theorem gluePt_geodesic : IsGeodesicSpace (GluePt G) := by
  intro p q
  rcases gluePt_cases G p with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
  rcases gluePt_cases G q with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨c, hc⟩ := G.cat₁.1 x y
    exact ⟨fun t => glueIn₁ G (c t), geodPath_glueIn₁ G hc⟩
  · obtain ⟨a0, ha0, _⟩ := crossDist_exists_min G x y
    obtain ⟨c1, hc1⟩ := G.cat₁.1 x (G.ι₁ a0)
    obtain ⟨c2, hc2⟩ := G.cat₂.1 (G.ι₂ a0) y
    have h1 := geodPath_glueIn₁ G hc1
    have h2 := geodPath_glueIn₂ G hc2
    rw [glueIn_eq G a0] at h1
    have hsum : dist (glueIn₁ G x) (glueIn₂ G (G.ι₂ a0)) + dist (glueIn₂ G (G.ι₂ a0)) (glueIn₂ G y) =
        dist (glueIn₁ G x) (glueIn₂ G y) := by
      rw [← glueIn_eq G a0, dist_glueIn₁_in₁, glueIn_eq G a0, dist_glueIn₂_in₂, dist_glueIn₁_in₂, ha0]
    exact ⟨_, geodPath_concat h1 h2 hsum⟩
  · obtain ⟨a0, ha0, _⟩ := crossDist_exists_min G y x
    obtain ⟨c1, hc1⟩ := G.cat₂.1 x (G.ι₂ a0)
    obtain ⟨c2, hc2⟩ := G.cat₁.1 (G.ι₁ a0) y
    have h1 := geodPath_glueIn₂ G hc1
    have h2 := geodPath_glueIn₁ G hc2
    rw [← glueIn_eq G a0] at h1
    have hsum : dist (glueIn₂ G x) (glueIn₁ G (G.ι₁ a0)) + dist (glueIn₁ G (G.ι₁ a0)) (glueIn₁ G y) =
        dist (glueIn₂ G x) (glueIn₁ G y) := by
      rw [glueIn_eq G a0, dist_glueIn₂_in₂, ← glueIn_eq G a0, dist_glueIn₁_in₁, dist_glueIn₂_in₁,
        ha0, dist_comm x (G.ι₂ a0), dist_comm (G.ι₁ a0) y, add_comm]
    exact ⟨_, geodPath_concat h1 h2 hsum⟩
  · obtain ⟨c, hc⟩ := G.cat₂.1 x y
    exact ⟨fun t => glueIn₂ G (c t), geodPath_glueIn₂ G hc⟩

/-- Every fraction-`t` point between `glueIn₁ x` and `glueIn₁ y` lies in `X₁`. -/
theorem fracPt_in₁_in₁ {x y : G.X₁} {p : GluePt G} {t : ℝ}
    (hp : IsFracPt p (glueIn₁ G x) (glueIn₁ G y) t) :
    ∃ p' : G.X₁, p = glueIn₁ G p' ∧ IsFracPt p' x y t := by
  rcases gluePt_cases G p with ⟨p', rfl⟩ | ⟨p', rfl⟩
  · exact ⟨p', rfl, hp⟩
  · obtain ⟨a, ha, _⟩ := crossDist_exists_min G x p'
    obtain ⟨b, hb, _⟩ := crossDist_exists_min G y p'
    have hsum : dist (glueIn₁ G x) (glueIn₂ G p') + dist (glueIn₂ G p') (glueIn₁ G y) = dist x y := by
      have h1 := hp.2.2.1; have h2 := hp.2.2.2
      rw [dist_glueIn₁_in₁] at h1 h2; linarith
    rw [dist_glueIn₁_in₂, dist_glueIn₂_in₁, ha, hb] at hsum
    have htri1 := dist_triangle x (G.ι₁ a) y
    have htri2 := dist_triangle (G.ι₁ a) (G.ι₁ b) y
    have htri3 := dist_triangle (G.ι₂ a) p' (G.ι₂ b)
    have hab : dist (G.ι₁ a) (G.ι₁ b) = dist (G.ι₂ a) (G.ι₂ b) := by
      rw [G.iso₁.dist_eq, G.iso₂.dist_eq]
    have h2' : dist (G.ι₁ b) y = dist y (G.ι₁ b) := dist_comm _ _
    have h3' : dist p' (G.ι₂ b) = dist (G.ι₂ b) p' := dist_comm _ _
    have hcol : dist (G.ι₂ a) p' + dist p' (G.ι₂ b) = dist (G.ι₂ a) (G.ι₂ b) := by linarith
    obtain ⟨⟨c2, hc2⟩, hsub⟩ := G.conv₂ (G.ι₂ a) ⟨a, rfl⟩ (G.ι₂ b) ⟨b, rfl⟩
    have hp_eq : p' = c2 (dist (G.ι₂ a) p') := eq_geodPath_of_dist_add G.cat₂ hc2 hcol
    have hp_mem : p' ∈ Set.range G.ι₂ := hsub c2 hc2 ⟨dist (G.ι₂ a) p',
      ⟨dist_nonneg, by linarith [dist_nonneg (x := p') (y := G.ι₂ b)]⟩, hp_eq.symm⟩
    obtain ⟨c0, hc0⟩ := hp_mem
    refine ⟨G.ι₁ c0, ?_, ?_⟩
    · rw [← hc0]; exact (glueIn_eq G c0).symm
    · have heq : glueIn₂ G p' = glueIn₁ G (G.ι₁ c0) := by rw [← hc0]; exact (glueIn_eq G c0).symm
      rw [heq] at hp; exact hp

/-- Symmetric version: every fraction-`t` point between `glueIn₂ x` and `glueIn₂ y` lies in `X₂`. -/
theorem fracPt_in₂_in₂ {x y : G.X₂} {p : GluePt G} {t : ℝ}
    (hp : IsFracPt p (glueIn₂ G x) (glueIn₂ G y) t) :
    ∃ p' : G.X₂, p = glueIn₂ G p' ∧ IsFracPt p' x y t := by
  rcases gluePt_cases G p with ⟨p', rfl⟩ | ⟨p', rfl⟩
  · obtain ⟨a, ha, _⟩ := crossDist_exists_min G p' x
    obtain ⟨b, hb, _⟩ := crossDist_exists_min G p' y
    have hsum : dist (glueIn₂ G x) (glueIn₁ G p') + dist (glueIn₁ G p') (glueIn₂ G y) = dist x y := by
      have h1 := hp.2.2.1; have h2 := hp.2.2.2
      rw [dist_glueIn₂_in₂] at h1 h2; linarith
    rw [dist_glueIn₂_in₁, dist_glueIn₁_in₂, ha, hb] at hsum
    have htri1 := dist_triangle x (G.ι₂ a) y
    have htri2 := dist_triangle (G.ι₂ a) (G.ι₂ b) y
    have htri3 := dist_triangle (G.ι₁ a) p' (G.ι₁ b)
    have hab : dist (G.ι₁ a) (G.ι₁ b) = dist (G.ι₂ a) (G.ι₂ b) := by
      rw [G.iso₁.dist_eq, G.iso₂.dist_eq]
    have h1' : dist x (G.ι₂ a) = dist (G.ι₂ a) x := dist_comm _ _
    have h3' : dist (G.ι₁ a) p' = dist p' (G.ι₁ a) := dist_comm _ _
    have hcol : dist (G.ι₁ a) p' + dist p' (G.ι₁ b) = dist (G.ι₁ a) (G.ι₁ b) := by linarith
    obtain ⟨⟨c1, hc1⟩, hsub⟩ := G.conv₁ (G.ι₁ a) ⟨a, rfl⟩ (G.ι₁ b) ⟨b, rfl⟩
    have hp_eq : p' = c1 (dist (G.ι₁ a) p') := eq_geodPath_of_dist_add G.cat₁ hc1 hcol
    have hp_mem : p' ∈ Set.range G.ι₁ := hsub c1 hc1 ⟨dist (G.ι₁ a) p',
      ⟨dist_nonneg, by linarith [dist_nonneg (x := p') (y := G.ι₁ b)]⟩, hp_eq.symm⟩
    obtain ⟨c0, hc0⟩ := hp_mem
    refine ⟨G.ι₂ c0, ?_, ?_⟩
    · rw [← hc0]; exact glueIn_eq G c0
    · have heq : glueIn₁ G p' = glueIn₂ G (G.ι₂ c0) := by rw [← hc0]; exact glueIn_eq G c0
      rw [heq] at hp; exact hp
  · exact ⟨p', rfl, hp⟩

/-- **Lemma B (First Variation on `A`)**. -/
theorem glue_first_var (y : G.X₁) (z : G.X₂) (a b : G.A)
    (hb : crossDist G y z = dist y (G.ι₁ b) + dist (G.ι₂ b) z) :
    let w := crossDist G y z
    ∀ α : ℝ, dist y (G.ι₁ b) = α * w → dist (G.ι₂ b) z = (1 - α) * w →
      dist a b ^ 2 ≤ (1 - α) * dist (G.ι₁ a) y ^ 2 + α * dist (G.ι₂ a) z ^ 2 -
        α * (1 - α) * w ^ 2 := by
  intro w α hα1 hα2
  set d1 := dist y (G.ι₁ b)
  set d2 := dist (G.ι₂ b) z
  have hd1 : 0 ≤ d1 := dist_nonneg
  have hd2 : 0 ≤ d2 := dist_nonneg
  by_cases hd1_0 : d1 = 0
  · have hyb : y = G.ι₁ b := dist_eq_zero.mp hd1_0
    subst hyb
    have hw : w = d2 := by linarith
    by_cases hw0 : w = 0
    · have hzb : G.ι₂ b = z := dist_eq_zero.mp (by linarith)
      rw [← hzb, G.iso₁.dist_eq, G.iso₂.dist_eq, hw0]; ring_nf; exact le_refl _
    · have hα0 : α = 0 := by
        have : α * w = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hw0
      rw [hα0, G.iso₁.dist_eq]; ring_nf; exact le_refl _
  by_cases hd2_0 : d2 = 0
  · have hzb : G.ι₂ b = z := dist_eq_zero.mp hd2_0
    rw [← hzb]
    have hw : w = d1 := by linarith
    have hw0 : w ≠ 0 := fun h => hd1_0 (by linarith)
    have hα1' : α = 1 := by
      have : (1 - α) * w = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_right hw0]
    rw [hα1', G.iso₂.dist_eq]; ring_nf; exact le_refl _
  have hd1_pos : 0 < d1 := lt_of_le_of_ne hd1 (Ne.symm hd1_0)
  have hd2_pos : 0 < d2 := lt_of_le_of_ne hd2 (Ne.symm hd2_0)
  have hw_pos : 0 < w := by linarith
  obtain ⟨γ, hγ⟩ := glueA_geodesic G b a
  set K := (dist y (G.ι₁ a) ^ 2 - d1 ^ 2 - dist b a ^ 2) / (2 * d1) +
           (dist z (G.ι₂ a) ^ 2 - d2 ^ 2 - dist b a ^ 2) / (2 * d2)
  set C := dist b a ^ 2 / (2 * d1) + dist b a ^ 2 / (2 * d2)
  have hK_nn : 0 ≤ K := by
    refine nonneg_of_forall_pos_add_mul (C := C) (by positivity) fun ε hε0 hε1 => ?_
    let cε := γ (ε * dist b a)
    have hfrac : IsFracPt cε b a ε := isFracPt_of_geodPath hγ (le_of_lt hε0) hε1
    have hfrac1 : IsFracPt (G.ι₁ cε) (G.ι₁ b) (G.ι₁ a) ε := by
      refine ⟨hfrac.1, hfrac.2.1, ?_, ?_⟩ <;> simp only [G.iso₁.dist_eq, hfrac.2.2.1, hfrac.2.2.2]
    have hfrac2 : IsFracPt (G.ι₂ cε) (G.ι₂ b) (G.ι₂ a) ε := by
      refine ⟨hfrac.1, hfrac.2.1, ?_, ?_⟩ <;> simp only [G.iso₂.dist_eq, hfrac.2.2.1, hfrac.2.2.2]
    have hst1 := stewartAt_of_cat0 G.cat₁ (x := y) hfrac1
    have hst2 := stewartAt_of_cat0 G.cat₂ (x := z) hfrac2
    unfold StewartAt at hst1 hst2
    rw [G.iso₁.dist_eq] at hst1
    rw [G.iso₂.dist_eq] at hst2
    have hQ1_eq : (1 - ε) * d1 ^ 2 + ε * dist y (G.ι₁ a) ^ 2 - ε * (1 - ε) * dist b a ^ 2 =
        d1 ^ 2 + (ε * (dist y (G.ι₁ a) ^ 2 - d1 ^ 2 - dist b a ^ 2) + ε ^ 2 * dist b a ^ 2) := by ring
    have hQ2_eq : (1 - ε) * dist z (G.ι₂ b) ^ 2 + ε * dist z (G.ι₂ a) ^ 2 - ε * (1 - ε) * dist b a ^ 2 =
        d2 ^ 2 + (ε * (dist z (G.ι₂ a) ^ 2 - d2 ^ 2 - dist b a ^ 2) + ε ^ 2 * dist b a ^ 2) := by
      rw [dist_comm z (G.ι₂ b)]; ring
    have hb1 : dist y (G.ι₁ cε) ≤ d1 +
        (ε * (dist y (G.ι₁ a) ^ 2 - d1 ^ 2 - dist b a ^ 2) + ε ^ 2 * dist b a ^ 2) / (2 * d1) := by
      calc dist y (G.ι₁ cε) = Real.sqrt (dist y (G.ι₁ cε) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
        _ ≤ Real.sqrt (d1 ^ 2 + (ε * (dist y (G.ι₁ a) ^ 2 - d1 ^ 2 - dist b a ^ 2) + ε ^ 2 * dist b a ^ 2)) := by
            rw [← hQ1_eq]; exact Real.sqrt_le_sqrt hst1
        _ ≤ Real.sqrt (d1 ^ 2) +
            (ε * (dist y (G.ι₁ a) ^ 2 - d1 ^ 2 - dist b a ^ 2) + ε ^ 2 * dist b a ^ 2) /
              (2 * Real.sqrt (d1 ^ 2)) :=
            sqrt_le_tangent (sq_pos_of_pos hd1_pos) (by linarith [sq_nonneg (dist y (G.ι₁ cε))])
        _ = d1 + (ε * (dist y (G.ι₁ a) ^ 2 - d1 ^ 2 - dist b a ^ 2) + ε ^ 2 * dist b a ^ 2) / (2 * d1) := by
            rw [Real.sqrt_sq hd1]
    have hb2 : dist (G.ι₂ cε) z ≤ d2 +
        (ε * (dist z (G.ι₂ a) ^ 2 - d2 ^ 2 - dist b a ^ 2) + ε ^ 2 * dist b a ^ 2) / (2 * d2) := by
      rw [dist_comm (G.ι₂ cε) z]
      calc dist z (G.ι₂ cε) = Real.sqrt (dist z (G.ι₂ cε) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
        _ ≤ Real.sqrt (d2 ^ 2 + (ε * (dist z (G.ι₂ a) ^ 2 - d2 ^ 2 - dist b a ^ 2) + ε ^ 2 * dist b a ^ 2)) := by
            rw [← hQ2_eq]; exact Real.sqrt_le_sqrt hst2
        _ ≤ Real.sqrt (d2 ^ 2) +
            (ε * (dist z (G.ι₂ a) ^ 2 - d2 ^ 2 - dist b a ^ 2) + ε ^ 2 * dist b a ^ 2) /
              (2 * Real.sqrt (d2 ^ 2)) :=
            sqrt_le_tangent (sq_pos_of_pos hd2_pos) (by linarith [sq_nonneg (dist z (G.ι₂ cε))])
        _ = d2 + (ε * (dist z (G.ι₂ a) ^ 2 - d2 ^ 2 - dist b a ^ 2) + ε ^ 2 * dist b a ^ 2) / (2 * d2) := by
            rw [Real.sqrt_sq hd2]
    have hmin : d1 + d2 ≤ dist y (G.ι₁ cε) + dist (G.ι₂ cε) z := by
      rw [← hb]; exact crossDist_le G y z cε
    have hεK : 0 ≤ ε * (K + ε * C) := by
      have hid : ε * (K + ε * C) =
          (ε * (dist y (G.ι₁ a) ^ 2 - d1 ^ 2 - dist b a ^ 2) + ε ^ 2 * dist b a ^ 2) / (2 * d1) +
          (ε * (dist z (G.ι₂ a) ^ 2 - d2 ^ 2 - dist b a ^ 2) + ε ^ 2 * dist b a ^ 2) / (2 * d2) := by
        dsimp only [K, C]; ring
      linarith
    exact nonneg_of_mul_nonneg_right hεK hε0
  have hmul : 0 ≤ (2 * d1 * d2 / w) * K := mul_nonneg (by positivity) hK_nn
  have hid : (2 * d1 * d2 / w) * K =
      (1 - α) * dist (G.ι₁ a) y ^ 2 + α * dist (G.ι₂ a) z ^ 2 - α * (1 - α) * w ^ 2 - dist a b ^ 2 := by
    dsimp only [K]
    rw [dist_comm y (G.ι₁ a), dist_comm z (G.ι₂ a), dist_comm b a]
    have hne1 : d1 ≠ 0 := ne_of_gt hd1_pos
    have hne2 : d2 ≠ 0 := ne_of_gt hd2_pos
    have hnew : w ≠ 0 := ne_of_gt hw_pos
    field_simp [hne1, hne2, hnew]
    rw [hα1, hα2]; ring
  linarith

/-- Full Lemma B: for `a ∈ A`, `y ∈ X₁`, `z ∈ X₂`, `Δ(ι a, y, z)` satisfies Stewart along `[y, z]`. -/
theorem stewart_crossing_apexA (a : G.A) (y : G.X₁) (z : G.X₂) {m : GluePt G} {t : ℝ}
    (hm : IsFracPt m (glueIn₁ G y) (glueIn₂ G z) t) :
    StewartAt (glueIn₁ G (G.ι₁ a)) (glueIn₁ G y) (glueIn₂ G z) m t := by
  set w := crossDist G y z
  have hdist_yz : dist (glueIn₁ G y) (glueIn₂ G z) = w := rfl
  by_cases hw0 : w = 0
  · have hyz : glueIn₁ G y = glueIn₂ G z := dist_eq_zero.mp hw0
    have hmy : m = glueIn₁ G y := (dist_eq_zero.mp (by rw [hm.2.2.1, hdist_yz, hw0, mul_zero])).symm
    subst hmy; unfold StewartAt; rw [hyz, dist_self]; ring_nf; exact le_refl _
  have hwpos : 0 < w := lt_of_le_of_ne (hdist_yz ▸ dist_nonneg) (Ne.symm hw0)
  rcases gluePt_cases G m with ⟨m1, rfl⟩ | ⟨m2, rfl⟩
  · have hq := hm
    obtain ⟨b, hb, _⟩ := crossDist_exists_min G m1 z
    have hsum : dist y m1 + (dist m1 (G.ι₁ b) + dist (G.ι₂ b) z) = w := by
      have h1 : dist y m1 = t * w := hq.2.2.1
      have h2 : dist m1 (G.ι₁ b) + dist (G.ι₂ b) z = (1 - t) * w := hb.symm.trans hq.2.2.2
      linarith
    have htri := dist_triangle y m1 (G.ι₁ b)
    have hle := crossDist_le G y z b
    have hcol : dist y m1 + dist m1 (G.ι₁ b) = dist y (G.ι₁ b) := by linarith
    have hb_min : w = dist y (G.ι₁ b) + dist (G.ι₂ b) z := by linarith
    set α := dist y (G.ι₁ b) / w
    have hα1 : dist y (G.ι₁ b) = α * w := by dsimp [α]; field_simp [hw0]
    have hα2 : dist (G.ι₂ b) z = (1 - α) * w := by linarith
    have hfv := glue_first_var G y z a b hb_min α hα1 hα2
    have ht_le_α : t ≤ α := by
      have h1 : t * w = dist y m1 := hq.2.2.1.symm
      have h2 : dist y m1 ≤ dist y (G.ι₁ b) := by linarith [dist_nonneg (x := m1) (y := G.ι₁ b)]
      nlinarith
    by_cases hα0 : α = 0
    · have ht0 : t = 0 := le_antisymm (hα0 ▸ ht_le_α) hq.1
      have hmy : m1 = y := (dist_eq_zero.mp (by
        have h1 : dist y m1 = t * w := hq.2.2.1; rw [ht0, zero_mul] at h1; exact h1)).symm
      subst hmy; unfold StewartAt; rw [ht0]; ring_nf; exact le_refl _
    have hαpos : 0 < α := lt_of_le_of_ne (div_nonneg dist_nonneg (le_of_lt hwpos)) (Ne.symm hα0)
    have hfrac1 : IsFracPt m1 y (G.ι₁ b) (t / α) := by
      refine ⟨div_nonneg hq.1 (le_of_lt hαpos), (div_le_one hαpos).mpr ht_le_α, ?_, ?_⟩
      · have h1 : dist y m1 = t * w := hq.2.2.1
        rw [h1, hα1]; field_simp [hα0]
      · have h1 : dist y m1 = t * w := hq.2.2.1
        rw [show dist m1 (G.ι₁ b) = dist y (G.ι₁ b) - dist y m1 by linarith, h1, hα1]
        field_simp [hα0]
    have hst1 := stewartAt_of_cat0 G.cat₁ (x := G.ι₁ a) hfrac1
    unfold StewartAt at hst1 ⊢
    rw [dist_glueIn₁_in₁, dist_glueIn₁_in₁, glueIn_eq G a, dist_glueIn₂_in₂, hdist_yz]
    rw [G.iso₁.dist_eq] at hst1
    have hcomb : (1 - t / α) * dist (G.ι₁ a) y ^ 2 +
        (t / α) * ((1 - α) * dist (G.ι₁ a) y ^ 2 + α * dist (G.ι₂ a) z ^ 2 - α * (1 - α) * w ^ 2) -
        (t / α) * (1 - t / α) * (α * w) ^ 2 =
        (1 - t) * dist (G.ι₁ a) y ^ 2 + t * dist (G.ι₂ a) z ^ 2 - t * (1 - t) * w ^ 2 := by
      field_simp [hα0]; ring
    have hmul := mul_le_mul_of_nonneg_left hfv (div_nonneg hq.1 (le_of_lt hαpos))
    rw [hα1] at hst1
    linarith
  · have hq := hm
    obtain ⟨b, hb, _⟩ := crossDist_exists_min G y m2
    have hsum : (dist y (G.ι₁ b) + dist (G.ι₂ b) m2) + dist m2 z = w := by
      have h1 : dist y (G.ι₁ b) + dist (G.ι₂ b) m2 = t * w := hb.symm.trans hq.2.2.1
      have h2 : dist m2 z = (1 - t) * w := hq.2.2.2
      linarith
    have htri := dist_triangle (G.ι₂ b) m2 z
    have hle := crossDist_le G y z b
    have hcol : dist (G.ι₂ b) m2 + dist m2 z = dist (G.ι₂ b) z := by linarith
    have hb_min : w = dist y (G.ι₁ b) + dist (G.ι₂ b) z := by linarith
    set α := dist y (G.ι₁ b) / w
    have hα1 : dist y (G.ι₁ b) = α * w := by dsimp [α]; field_simp [hw0]
    have hα2 : dist (G.ι₂ b) z = (1 - α) * w := by linarith
    have hfv := glue_first_var G y z a b hb_min α hα1 hα2
    have hα_le_t : α ≤ t := by
      have h1 : (1 - t) * w = dist m2 z := hq.2.2.2.symm
      have h2 : dist m2 z ≤ dist (G.ι₂ b) z := by linarith [dist_nonneg (x := G.ι₂ b) (y := m2)]
      nlinarith
    by_cases h1mα : 1 - α = 0
    · have ht1 : t = 1 := le_antisymm hq.2.1 (by linarith)
      have hmz : m2 = z := dist_eq_zero.mp (by
        have h1 : dist m2 z = (1 - t) * w := hq.2.2.2; rw [ht1] at h1; linarith)
      subst hmz; unfold StewartAt; rw [ht1]; ring_nf; exact le_refl _
    have h1mα_pos : 0 < 1 - α := lt_of_le_of_ne (by nlinarith [dist_nonneg (x := G.ι₂ b) (y := z)]) (Ne.symm h1mα)
    have hfrac2 : IsFracPt m2 (G.ι₂ b) z ((t - α) / (1 - α)) := by
      refine ⟨div_nonneg (by linarith) (le_of_lt h1mα_pos),
        (div_le_one h1mα_pos).mpr (by linarith [hq.2.1]), ?_, ?_⟩
      · have h1 : dist m2 z = (1 - t) * w := hq.2.2.2
        rw [show dist (G.ι₂ b) m2 = dist (G.ι₂ b) z - dist m2 z by linarith, h1, hα2]
        field_simp [h1mα]; ring
      · have h1 : dist m2 z = (1 - t) * w := hq.2.2.2
        rw [h1, hα2]; field_simp [h1mα]; ring
    have hst2 := stewartAt_of_cat0 G.cat₂ (x := G.ι₂ a) hfrac2
    unfold StewartAt at hst2 ⊢
    rw [dist_glueIn₁_in₁, glueIn_eq G a, dist_glueIn₂_in₂, dist_glueIn₂_in₂, hdist_yz]
    rw [G.iso₂.dist_eq] at hst2
    have hcomb : (1 - (t - α) / (1 - α)) *
        ((1 - α) * dist (G.ι₁ a) y ^ 2 + α * dist (G.ι₂ a) z ^ 2 - α * (1 - α) * w ^ 2) +
        (t - α) / (1 - α) * dist (G.ι₂ a) z ^ 2 -
        (t - α) / (1 - α) * (1 - (t - α) / (1 - α)) * ((1 - α) * w) ^ 2 =
        (1 - t) * dist (G.ι₁ a) y ^ 2 + t * dist (G.ι₂ a) z ^ 2 - t * (1 - t) * w ^ 2 := by
      field_simp [h1mα]; ring
    have hnn_coef : 0 ≤ 1 - (t - α) / (1 - α) := by
      have : (t - α) / (1 - α) ≤ 1 := (div_le_one h1mα_pos).mpr (by linarith [hq.2.1])
      linarith
    have hmul := mul_le_mul_of_nonneg_left hfv hnn_coef
    rw [hα2] at hst2
    linarith

/-- Case 1a: `x ∈ X₂` and `y, z ∈ X₁`. -/
theorem stewart_in₂_in₁_in₁ (x : G.X₂) (y z : G.X₁) {m : GluePt G} {t : ℝ}
    (hm : IsFracPt m (glueIn₁ G y) (glueIn₁ G z) t) :
    StewartAt (glueIn₂ G x) (glueIn₁ G y) (glueIn₁ G z) m t := by
  have hstep1 : ∀ (a : G.A) (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ q : GluePt G,
      IsFracPt q (glueIn₁ G (G.ι₁ a)) (glueIn₁ G z) s →
      StewartAt (glueIn₂ G x) (glueIn₁ G (G.ι₁ a)) (glueIn₁ G z) q s := by
    intro a s _ _ q hq
    obtain ⟨b, hb, _⟩ := crossDist_exists_min G z x
    have hsplit : dist (glueIn₂ G x) (glueIn₁ G (G.ι₁ b)) +
        dist (glueIn₁ G (G.ι₁ b)) (glueIn₁ G z) = dist (glueIn₂ G x) (glueIn₁ G z) := by
      rw [glueIn_eq G b, dist_glueIn₂_in₂, ← glueIn_eq G b, dist_glueIn₁_in₁, dist_glueIn₂_in₁, hb,
        dist_comm x (G.ι₂ b), dist_comm (G.ι₁ b) z, add_comm]
    refine stewartAt_of_symm (stewart_subdiv hsplit (isFracPt_symm hq) ?_ ?_ ?_)
    · intro u _ _ r hr
      rw [glueIn_eq G b, glueIn_eq G a] at hr ⊢
      obtain ⟨r', rfl, hr'⟩ := fracPt_in₂_in₂ G hr
      exact stewartAt_of_cat0 G.cat₂ hr'
    · obtain ⟨q', rfl, hq'⟩ := fracPt_in₁_in₁ G (isFracPt_symm hq)
      exact stewartAt_of_cat0 G.cat₁ hq'
    · intro u hu0 hu1
      obtain ⟨c, hc⟩ := G.cat₁.1 (G.ι₁ b) (G.ι₁ a)
      refine ⟨glueIn₁ G (c (u * dist (G.ι₁ b) (G.ι₁ a))),
        isFracPt_of_geodPath (geodPath_glueIn₁ G hc) hu0 hu1, ?_⟩
      obtain ⟨q', rfl, _⟩ := fracPt_in₁_in₁ G hq
      exact stewartAt_of_cat0 G.cat₁ (isFracPt_of_geodPath hc hu0 hu1)
  obtain ⟨a, ha, _⟩ := crossDist_exists_min G y x
  have hsplit : dist (glueIn₂ G x) (glueIn₁ G (G.ι₁ a)) +
      dist (glueIn₁ G (G.ι₁ a)) (glueIn₁ G y) = dist (glueIn₂ G x) (glueIn₁ G y) := by
    rw [glueIn_eq G a, dist_glueIn₂_in₂, ← glueIn_eq G a, dist_glueIn₁_in₁, dist_glueIn₂_in₁, ha,
      dist_comm x (G.ι₂ a), dist_comm (G.ι₁ a) y, add_comm]
  refine stewart_subdiv hsplit hm (hstep1 a) ?_ ?_
  · obtain ⟨m', rfl, hm'⟩ := fracPt_in₁_in₁ G hm
    exact stewartAt_of_cat0 G.cat₁ hm'
  · intro s hs0 hs1
    obtain ⟨c, hc⟩ := G.cat₁.1 (G.ι₁ a) z
    refine ⟨glueIn₁ G (c (s * dist (G.ι₁ a) z)),
      isFracPt_of_geodPath (geodPath_glueIn₁ G hc) hs0 hs1, ?_⟩
    obtain ⟨m', rfl, _⟩ := fracPt_in₁_in₁ G hm
    exact stewartAt_of_cat0 G.cat₁ (isFracPt_of_geodPath hc hs0 hs1)

/-- Case 1b: `x ∈ X₁` and `y, z ∈ X₂`. -/
theorem stewart_in₁_in₂_in₂ (x : G.X₁) (y z : G.X₂) {m : GluePt G} {t : ℝ}
    (hm : IsFracPt m (glueIn₂ G y) (glueIn₂ G z) t) :
    StewartAt (glueIn₁ G x) (glueIn₂ G y) (glueIn₂ G z) m t := by
  have hstep1 : ∀ (a : G.A) (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ q : GluePt G,
      IsFracPt q (glueIn₂ G (G.ι₂ a)) (glueIn₂ G z) s →
      StewartAt (glueIn₁ G x) (glueIn₂ G (G.ι₂ a)) (glueIn₂ G z) q s := by
    intro a s _ _ q hq
    obtain ⟨b, hb, _⟩ := crossDist_exists_min G x z
    have hsplit : dist (glueIn₁ G x) (glueIn₂ G (G.ι₂ b)) +
        dist (glueIn₂ G (G.ι₂ b)) (glueIn₂ G z) = dist (glueIn₁ G x) (glueIn₂ G z) := by
      rw [← glueIn_eq G b, dist_glueIn₁_in₁, glueIn_eq G b, dist_glueIn₂_in₂, dist_glueIn₁_in₂, hb]
    refine stewartAt_of_symm (stewart_subdiv hsplit (isFracPt_symm hq) ?_ ?_ ?_)
    · intro u _ _ r hr
      rw [← glueIn_eq G b, ← glueIn_eq G a] at hr ⊢
      obtain ⟨r', rfl, hr'⟩ := fracPt_in₁_in₁ G hr
      exact stewartAt_of_cat0 G.cat₁ hr'
    · obtain ⟨q', rfl, hq'⟩ := fracPt_in₂_in₂ G (isFracPt_symm hq)
      exact stewartAt_of_cat0 G.cat₂ hq'
    · intro u hu0 hu1
      obtain ⟨c, hc⟩ := G.cat₂.1 (G.ι₂ b) (G.ι₂ a)
      refine ⟨glueIn₂ G (c (u * dist (G.ι₂ b) (G.ι₂ a))),
        isFracPt_of_geodPath (geodPath_glueIn₂ G hc) hu0 hu1, ?_⟩
      obtain ⟨q', rfl, _⟩ := fracPt_in₂_in₂ G hq
      exact stewartAt_of_cat0 G.cat₂ (isFracPt_of_geodPath hc hu0 hu1)
  obtain ⟨a, ha, _⟩ := crossDist_exists_min G x y
  have hsplit : dist (glueIn₁ G x) (glueIn₂ G (G.ι₂ a)) +
      dist (glueIn₂ G (G.ι₂ a)) (glueIn₂ G y) = dist (glueIn₁ G x) (glueIn₂ G y) := by
    rw [← glueIn_eq G a, dist_glueIn₁_in₁, glueIn_eq G a, dist_glueIn₂_in₂, dist_glueIn₁_in₂, ha]
  refine stewart_subdiv hsplit hm (hstep1 a) ?_ ?_
  · obtain ⟨m', rfl, hm'⟩ := fracPt_in₂_in₂ G hm
    exact stewartAt_of_cat0 G.cat₂ hm'
  · intro s hs0 hs1
    obtain ⟨c, hc⟩ := G.cat₂.1 (G.ι₂ a) z
    refine ⟨glueIn₂ G (c (s * dist (G.ι₂ a) z)),
      isFracPt_of_geodPath (geodPath_glueIn₂ G hc) hs0 hs1, ?_⟩
    obtain ⟨m', rfl, _⟩ := fracPt_in₂_in₂ G hm
    exact stewartAt_of_cat0 G.cat₂ (isFracPt_of_geodPath hc hs0 hs1)

/-- Case 2a: `x, y ∈ X₁` and `z ∈ X₂`. -/
theorem stewart_in₁_in₁_in₂ (x y : G.X₁) (z : G.X₂) {m : GluePt G} {t : ℝ}
    (hm : IsFracPt m (glueIn₁ G y) (glueIn₂ G z) t) :
    StewartAt (glueIn₁ G x) (glueIn₁ G y) (glueIn₂ G z) m t := by
  obtain ⟨a, ha, _⟩ := crossDist_exists_min G x z
  have hsplit : dist (glueIn₁ G x) (glueIn₁ G (G.ι₁ a)) +
      dist (glueIn₁ G (G.ι₁ a)) (glueIn₂ G z) = dist (glueIn₁ G x) (glueIn₂ G z) := by
    rw [dist_glueIn₁_in₁, glueIn_eq G a, dist_glueIn₂_in₂, dist_glueIn₁_in₂, ha]
  refine stewartAt_of_symm (stewart_subdiv hsplit (isFracPt_symm hm) ?_ ?_ ?_)
  · intro s _ _ q hq
    obtain ⟨q', rfl, hq'⟩ := fracPt_in₁_in₁ G hq
    exact stewartAt_of_cat0 G.cat₁ hq'
  · exact stewartAt_symm (stewart_crossing_apexA G a y z hm)
  · intro s hs0 hs1
    obtain ⟨c, hc⟩ := G.cat₁.1 (G.ι₁ a) y
    refine ⟨glueIn₁ G (c (s * dist (G.ι₁ a) y)),
      isFracPt_of_geodPath (geodPath_glueIn₁ G hc) hs0 hs1, ?_⟩
    rcases gluePt_cases G m with ⟨m1, rfl⟩ | ⟨m2, rfl⟩
    · exact stewartAt_of_cat0 G.cat₁ (isFracPt_of_geodPath hc hs0 hs1)
    · exact stewart_in₂_in₁_in₁ G m2 (G.ι₁ a) y (isFracPt_of_geodPath (geodPath_glueIn₁ G hc) hs0 hs1)

/-- Case 2b: `x, z ∈ X₂` and `y ∈ X₁`. -/
theorem stewart_in₂_in₁_in₂ (x z : G.X₂) (y : G.X₁) {m : GluePt G} {t : ℝ}
    (hm : IsFracPt m (glueIn₁ G y) (glueIn₂ G z) t) :
    StewartAt (glueIn₂ G x) (glueIn₁ G y) (glueIn₂ G z) m t := by
  obtain ⟨a, ha, _⟩ := crossDist_exists_min G y x
  have hsplit : dist (glueIn₂ G x) (glueIn₂ G (G.ι₂ a)) +
      dist (glueIn₂ G (G.ι₂ a)) (glueIn₁ G y) = dist (glueIn₂ G x) (glueIn₁ G y) := by
    rw [dist_glueIn₂_in₂, ← glueIn_eq G a, dist_glueIn₁_in₁, dist_glueIn₂_in₁, ha,
      dist_comm x (G.ι₂ a), dist_comm (G.ι₁ a) y, add_comm]
  refine stewart_subdiv hsplit hm ?_ ?_ ?_
  · intro s _ _ q hq
    obtain ⟨q', rfl, hq'⟩ := fracPt_in₂_in₂ G hq
    exact stewartAt_of_cat0 G.cat₂ hq'
  · rw [← glueIn_eq G a]
    exact stewart_crossing_apexA G a y z hm
  · intro s hs0 hs1
    obtain ⟨c, hc⟩ := G.cat₂.1 (G.ι₂ a) z
    refine ⟨glueIn₂ G (c (s * dist (G.ι₂ a) z)),
      isFracPt_of_geodPath (geodPath_glueIn₂ G hc) hs0 hs1, ?_⟩
    rcases gluePt_cases G m with ⟨m1, rfl⟩ | ⟨m2, rfl⟩
    · exact stewart_in₁_in₂_in₂ G m1 (G.ι₂ a) z (isFracPt_of_geodPath (geodPath_glueIn₂ G hc) hs0 hs1)
    · exact stewartAt_of_cat0 G.cat₂ (isFracPt_of_geodPath hc hs0 hs1)

/-- **Reshetnyak's Gluing Theorem for compact CAT(0) spaces**: `GluePt G` is CAT(0). -/
theorem gluePt_isCAT0 : IsCAT0 (GluePt G) := by
  refine ⟨gluePt_geodesic G, fun x y z m hm => ?_⟩
  have hfrac : IsFracPt m y z (1 / 2) :=
    ⟨by norm_num, by norm_num, by rw [hm.1]; ring, by rw [hm.2]; ring⟩
  have hst : StewartAt x y z m (1 / 2) := by
    rcases gluePt_cases G x with ⟨x1, rfl⟩ | ⟨x2, rfl⟩ <;>
    rcases gluePt_cases G y with ⟨y1, rfl⟩ | ⟨y2, rfl⟩ <;>
    rcases gluePt_cases G z with ⟨z1, rfl⟩ | ⟨z2, rfl⟩
    · obtain ⟨m', rfl, hm'⟩ := fracPt_in₁_in₁ G hfrac
      exact stewartAt_of_cat0 G.cat₁ hm'
    · exact stewart_in₁_in₁_in₂ G x1 y1 z2 hfrac
    · exact stewartAt_of_symm (stewart_in₁_in₁_in₂ G x1 z1 y2 (isFracPt_symm hfrac))
    · exact stewart_in₁_in₂_in₂ G x1 y2 z2 hfrac
    · exact stewart_in₂_in₁_in₁ G x2 y1 z1 hfrac
    · exact stewart_in₂_in₁_in₂ G x2 z2 y1 hfrac
    · exact stewartAt_of_symm (stewart_in₂_in₁_in₂ G x2 y2 z1 (isFracPt_symm hfrac))
    · obtain ⟨m', rfl, hm'⟩ := fracPt_in₂_in₂ G hfrac
      exact stewartAt_of_cat0 G.cat₂ hm'
  unfold StewartAt at hst
  linarith

end GlueSpace

/-! ## Inductive CAT(0) cubical complex `K_H` realizing `{2 r, r √2}` -/

/-- Closed interval `[0, r]` is a CAT(0) space for `r > 0`. -/
theorem icc_isCAT0 {r : ℝ} (_hr : 0 < r) : IsCAT0 (Set.Icc (0 : ℝ) r) := by
  refine ⟨fun x y => ?_, fun x y z m hm => ?_⟩
  · let L := dist x y
    let γ : ℝ → Set.Icc (0 : ℝ) r := fun t =>
      if h0 : L = 0 then x
      else
        let s := max 0 (min t L) / L
        ⟨(1 - s) * x.1 + s * y.1, by
          have hLpos : 0 < L := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
          have hs0 : 0 ≤ s := div_nonneg (le_max_left _ _) (le_of_lt hLpos)
          have hs1 : s ≤ 1 := (div_le_one hLpos).mpr (max_le (le_of_lt hLpos) (min_le_right _ _))
          exact ⟨by nlinarith [x.2.1, y.2.1], by nlinarith [x.2.2, y.2.2]⟩⟩
    refine ⟨γ, ?_, ?_, ?_⟩
    · dsimp only [γ]
      by_cases h0 : L = 0
      · simp [h0]
      · simp only [h0, ↓reduceDIte]
        have hmin : min (0 : ℝ) L = 0 := min_eq_left dist_nonneg
        ext; simp [hmin]
    · dsimp only [γ]
      by_cases h0 : L = 0
      · simp only [h0, ↓reduceDIte]; exact dist_eq_zero.mp h0
      · simp only [h0, ↓reduceDIte]
        have hmax : max (0 : ℝ) (min L L) = L := by rw [min_self, max_eq_right dist_nonneg]
        ext
        change (1 - max 0 (min L L) / L) * x.1 + max 0 (min L L) / L * y.1 = y.1
        rw [hmax, div_self h0]; ring
    · intro s hs t ht
      dsimp only [γ]
      by_cases h0 : L = 0
      · have hs0 : s = 0 := le_antisymm (h0 ▸ hs.2) hs.1
        have ht0 : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1
        simp [h0, hs0, ht0]
      · simp only [h0, ↓reduceDIte]
        have hLpos : 0 < L := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
        have hms : max 0 (min s L) = s := by rw [min_eq_left hs.2, max_eq_right hs.1]
        have hmt : max 0 (min t L) = t := by rw [min_eq_left ht.2, max_eq_right ht.1]
        change |(1 - max 0 (min s L) / L) * x.1 + max 0 (min s L) / L * y.1 -
          ((1 - max 0 (min t L) / L) * x.1 + max 0 (min t L) / L * y.1)| = |s - t|
        rw [hms, hmt]
        have hid : (1 - s / L) * x.1 + s / L * y.1 - ((1 - t / L) * x.1 + t / L * y.1) =
            (s - t) * (y.1 - x.1) / L := by field_simp [h0]; ring
        have hL_eq : |y.1 - x.1| = L := by
          change |y.1 - x.1| = |x.1 - y.1|; rw [abs_sub_comm]
        rw [hid, abs_div, abs_mul, hL_eq, abs_of_pos hLpos, mul_div_cancel_right₀ _ h0]
  · have hm1 : |y.1 - m.1| = |y.1 - z.1| / 2 := hm.1
    have hm2 : |m.1 - z.1| = |y.1 - z.1| / 2 := hm.2
    have hmeq : m.1 = (y.1 + z.1) / 2 := by
      rcases le_total y.1 z.1 with hyz | hyz
      · have hdyz : |y.1 - z.1| = z.1 - y.1 := by rw [abs_of_nonpos (by linarith)]; ring
        rw [hdyz] at hm1 hm2
        have h1 : |y.1 - m.1| ≤ (z.1 - y.1) / 2 := le_of_eq hm1
        have h2 : |m.1 - z.1| ≤ (z.1 - y.1) / 2 := le_of_eq hm2
        rw [abs_le] at h1 h2; linarith
      · have hdyz : |y.1 - z.1| = y.1 - z.1 := abs_of_nonneg (by linarith)
        rw [hdyz] at hm1 hm2
        have h1 : |y.1 - m.1| ≤ (y.1 - z.1) / 2 := le_of_eq hm1
        have h2 : |m.1 - z.1| ≤ (y.1 - z.1) / 2 := le_of_eq hm2
        rw [abs_le] at h1 h2; linarith
    change |x.1 - m.1| ^ 2 ≤ |x.1 - y.1| ^ 2 / 2 + |x.1 - z.1| ^ 2 / 2 - |y.1 - z.1| ^ 2 / 4
    rw [sq_abs, sq_abs, sq_abs, sq_abs, hmeq]
    linarith [show (x.1 - (y.1 + z.1) / 2) ^ 2 =
      (x.1 - y.1) ^ 2 / 2 + (x.1 - z.1) ^ 2 / 2 - (y.1 - z.1) ^ 2 / 4 by ring]

/-- A `1`-Lipschitz retract of a CAT(0) space has geodesically convex image. -/
theorem retract_geodConvex {X A : Type*} [MetricSpace X] [MetricSpace A]
    (hX : IsCAT0 X) (ι : A → X) (hiso : Isometry ι) (ρ : X → A)
    (hfix : ∀ a, ρ (ι a) = a) (hlip : ∀ x y, dist (ρ x) (ρ y) ≤ dist x y) :
    IsGeodConvex (Set.range ι) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine ⟨hX.1 (ι a) (ι b), fun c hc y hy => ?_⟩
  obtain ⟨t, ht, rfl⟩ := hy
  refine ⟨ρ (c t), ?_⟩
  have h1 : dist (ι a) (ι (ρ (c t))) ≤ t := by
    calc dist (ι a) (ι (ρ (c t))) = dist a (ρ (c t)) := hiso.dist_eq _ _
      _ = dist (ρ (ι a)) (ρ (c t)) := by rw [hfix]
      _ ≤ dist (ι a) (c t) := hlip _ _
      _ = t := by
          have := hc.2.2 0 ⟨le_refl _, dist_nonneg⟩ t ht
          rw [hc.1, zero_sub, abs_neg, abs_of_nonneg ht.1] at this; exact this
  have h2 : dist (ι (ρ (c t))) (ι b) ≤ dist (ι a) (ι b) - t := by
    calc dist (ι (ρ (c t))) (ι b) = dist (ρ (c t)) b := hiso.dist_eq _ _
      _ = dist (ρ (c t)) (ρ (ι b)) := by rw [hfix]
      _ ≤ dist (c t) (ι b) := hlip _ _
      _ = dist (ι a) (ι b) - t := by
          have := hc.2.2 t ht (dist (ι a) (ι b)) ⟨dist_nonneg, le_refl _⟩
          rw [hc.2.1, show t - dist (ι a) (ι b) = -(dist (ι a) (ι b) - t) by ring, abs_neg,
            abs_of_nonneg (by linarith [ht.2])] at this; exact this
  have htri := dist_triangle (ι a) (ι (ρ (c t))) (ι b)
  have hcol : dist (ι a) (ι (ρ (c t))) + dist (ι (ρ (c t))) (ι b) = dist (ι a) (ι b) := by linarith
  have heqt : dist (ι a) (ι (ρ (c t))) = t := by linarith
  have heq := eq_geodPath_of_dist_add hX hc hcol
  rwa [heqt] at heq

/-- A geodesically convex subset of a CAT(0) space is itself CAT(0). -/
theorem geodConvex_isCAT0 {X : Type*} [MetricSpace X] (hX : IsCAT0 X)
    {S : Set X} (hS : IsGeodConvex S) : IsCAT0 S := by
  refine ⟨fun x y => ?_, fun x y z m hm => hX.2 x.1 y.1 z.1 m.1 hm⟩
  obtain ⟨⟨c, hc⟩, hsub⟩ := hS x.1 x.2 y.1 y.2
  refine ⟨fun t => if ht : t ∈ Icc (0 : ℝ) (dist x y) then ⟨c t, hsub c hc ⟨t, ht, rfl⟩⟩ else x,
    ?_, ?_, ?_⟩
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (dist x y) := ⟨le_refl _, dist_nonneg⟩
    simp only [h0, ↓reduceDIte]; exact Subtype.ext hc.1
  · have hd : dist x y ∈ Icc (0 : ℝ) (dist x y) := ⟨dist_nonneg, le_refl _⟩
    simp only [hd, ↓reduceDIte]; exact Subtype.ext hc.2.1
  · intro s hs t ht
    simp only [hs, ht, ↓reduceDIte]
    exact hc.2.2 s hs t ht

/-- Inductive bundle for the CAT(0) cubical complex `K_H` on `Fin n`. -/
structure CubicalData (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (r : ℝ) where
  Y : Type
  [mY : MetricSpace Y]
  [cY : CompactSpace Y]
  catY : IsCAT0 Y
  origin : Y
  pt : Fin n → Y
  coord : Y → Fin n → ℝ
  coord_lip : ∀ x y i, |coord x i - coord y i| ≤ dist x y
  coord_origin : ∀ i, coord origin i = 0
  coord_pt : ∀ u v, coord (pt u) v = if u = v then r else 0
  dist_origin_pt : ∀ u, dist origin (pt u) = r
  dist_pt : ∀ u v, dist (pt u) (pt v) =
    if u = v then 0 else if H.Adj u v then 2 * r else r * Real.sqrt 2
  retract : Finset (Fin n) → Y → Y
  retract_lip : ∀ S x y, dist (retract S x) (retract S y) ≤ dist x y
  retract_coord : ∀ S x i, coord (retract S x) i = if i ∈ S then coord x i else 0
  retract_fix : ∀ S x, (∀ i ∉ S, coord x i = 0) → retract S x = x

attribute [instance] CubicalData.mY CubicalData.cY

/-- Base case `n = 0`: `K_∅` is the one-point space `PUnit`. -/
noncomputable def cubicalData_zero (H : SimpleGraph (Fin 0)) [DecidableRel H.Adj] (r : ℝ) :
    CubicalData 0 H r where
  Y := PUnit.{1}
  catY := ⟨fun _ _ => ⟨fun _ => PUnit.unit, rfl, rfl, fun s hs t ht => by
      have h0 : dist (PUnit.unit : PUnit.{1}) PUnit.unit = 0 := dist_self _
      have hs0 : s = 0 := le_antisymm (h0 ▸ hs.2) hs.1
      have ht0 : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1
      simp [hs0, ht0]⟩,
    fun _ _ _ _ _ => by simp⟩
  origin := PUnit.unit
  pt := Fin.elim0
  coord := fun _ i => Fin.elim0 i
  coord_lip := fun _ _ i => Fin.elim0 i
  coord_origin := fun i => Fin.elim0 i
  coord_pt := fun u => Fin.elim0 u
  dist_origin_pt := fun u => Fin.elim0 u
  dist_pt := fun u => Fin.elim0 u
  retract := fun _ _ => PUnit.unit
  retract_lip := fun _ _ _ => by simp
  retract_coord := fun _ _ i => Fin.elim0 i
  retract_fix := fun _ _ _ => rfl

/-- Inductive step `n → n + 1`: `K_H = K_{H₁} ∪_{A} ([0, r] × A)` via Reshetnyak gluing. -/
noncomputable def cubicalData_succ {n : ℕ} (H : SimpleGraph (Fin (n + 1))) [DecidableRel H.Adj]
    {r : ℝ} (hr : 0 < r) [DecidableRel (H.comap Fin.castSucc).Adj]
    (D₁ : CubicalData n (H.comap Fin.castSucc) r) : CubicalData (n + 1) H r := by
  classical
  let v₀ : Fin (n + 1) := Fin.last n
  let S₀ : Finset (Fin n) := Finset.univ.filter (fun i => ¬ H.Adj i.castSucc v₀)
  let Aset : Set D₁.Y := {x | ∀ i ∉ S₀, D₁.coord x i = 0}
  have hA_closed : IsClosed Aset := by
    have heq : Aset = ⋂ i : {i : Fin n // i ∉ S₀}, {x : D₁.Y | D₁.coord x i.1 = 0} := by
      ext x; simp [Aset]
    rw [heq]
    refine isClosed_iInter fun i => isClosed_eq ?_ continuous_const
    exact (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using D₁.coord_lip x y i.1).continuous
  haveI : CompactSpace Aset := isCompact_iff_compactSpace.mp hA_closed.isCompact
  have horig_mem : D₁.origin ∈ Aset := fun i _ => D₁.coord_origin i
  haveI : Nonempty Aset := ⟨⟨D₁.origin, horig_mem⟩⟩
  let ι₁ : Aset → D₁.Y := Subtype.val
  have hiso₁ : Isometry ι₁ := isometry_subtype_coe
  let ρ₁ : D₁.Y → Aset := fun x => ⟨D₁.retract S₀ x, fun i hi => by
    rw [D₁.retract_coord]; simp [hi]⟩
  have hconv₁ : IsGeodConvex (Set.range ι₁) :=
    retract_geodConvex D₁.catY ι₁ hiso₁ ρ₁
      (fun a => Subtype.ext (D₁.retract_fix S₀ a.1 a.2))
      (fun x y => D₁.retract_lip S₀ x y)
  have hcatA : IsCAT0 Aset := geodConvex_isCAT0 D₁.catY (by
    simpa [ι₁, Subtype.range_coe] using hconv₁)
  let I : Type := Set.Icc (0 : ℝ) r
  haveI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let X₂ : Type := WithLp 2 (I × Aset)
  haveI : CompactSpace X₂ := by
    have hcont : Continuous (WithLp.toLp 2 : I × Aset → X₂) :=
      WithLp.prod_continuous_toLp 2 I Aset
    refine ⟨?_⟩
    have hrg : (Set.univ : Set X₂) = Set.range (WithLp.toLp 2) :=
      (Set.range_eq_univ.mpr fun x => ⟨(x.fst, x.snd), rfl⟩).symm
    rw [hrg]; exact isCompact_range hcont
  have hcat₂ : IsCAT0 X₂ := l2Prod_CAT0_proof I Aset (icc_isCAT0 hr) hcatA
  let zeroI : I := ⟨0, le_refl _, le_of_lt hr⟩
  let rI : I := ⟨r, le_of_lt hr, le_refl _⟩
  let ι₂ : Aset → X₂ := fun a => WithLp.toLp 2 (zeroI, a)
  have hiso₂ : Isometry ι₂ := isometry_iff_dist_eq.mpr fun a b => by
    rw [l2_dist]
    simp [ι₂, Real.sqrt_sq dist_nonneg]
  let ρ₂ : X₂ → Aset := fun p => p.snd
  have hlip₂ : ∀ p q : X₂, dist (ρ₂ p) (ρ₂ q) ≤ dist p q := fun p q => by
    rw [l2_dist]
    calc dist p.snd q.snd = Real.sqrt (dist p.snd q.snd ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg (dist p.fst q.fst)])
  have hconv₂ : IsGeodConvex (Set.range ι₂) :=
    retract_geodConvex hcat₂ ι₂ hiso₂ ρ₂ (fun _ => rfl) hlip₂
  let G : GlueData :=
    { X₁ := D₁.Y, X₂ := X₂, A := Aset,
      cat₁ := D₁.catY, cat₂ := hcat₂,
      ι₁ := ι₁, ι₂ := ι₂, iso₁ := hiso₁, iso₂ := hiso₂,
      conv₁ := hconv₁, conv₂ := hconv₂ }
  -- Coordinates on `GluePt G`
  let coordRaw : (G.X₁ ⊕ G.X₂) → Fin (n + 1) → ℝ
    | Sum.inl x, k => Fin.lastCases 0 (fun i => D₁.coord x i) k
    | Sum.inr p, k => Fin.lastCases p.fst.1 (fun i => D₁.coord p.snd.1 i) k
  have hcoord_wd : ∀ a b : G.X₁ ⊕ G.X₂, glueRel G a b → coordRaw a = coordRaw b := by
    intro a b hab
    cases a <;> cases b
    · subst hab; rfl
    · obtain ⟨c, rfl, rfl⟩ := hab
      funext k; refine Fin.lastCases ?_ (fun i => ?_) k <;> simp [coordRaw, G, ι₁, ι₂, zeroI]
    · obtain ⟨c, rfl, rfl⟩ := hab
      funext k; refine Fin.lastCases ?_ (fun i => ?_) k <;> simp [coordRaw, G, ι₁, ι₂, zeroI]
    · subst hab; rfl
  let coord : GluePt G → Fin (n + 1) → ℝ := Quotient.lift coordRaw hcoord_wd
  have hcoord1 : ∀ (x : G.X₁) (k : Fin (n + 1)),
      coord (glueIn₁ G x) k = Fin.lastCases 0 (fun i => D₁.coord x i) k := fun _ _ => rfl
  have hcoord2 : ∀ (p : G.X₂) (k : Fin (n + 1)),
      coord (glueIn₂ G p) k = Fin.lastCases p.fst.1 (fun i => D₁.coord p.snd.1 i) k := fun _ _ => rfl
  have hcoord_lip : ∀ p q : GluePt G, ∀ k : Fin (n + 1), |coord p k - coord q k| ≤ dist p q := by
    intro p q k
    rcases gluePt_cases G p with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases gluePt_cases G q with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [hcoord1, hcoord1, dist_glueIn₁_in₁]
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp
      · simp only [Fin.lastCases_castSucc]; exact D₁.coord_lip x y i
    · rw [hcoord1, hcoord2, dist_glueIn₁_in₂]
      obtain ⟨c, hc, _⟩ := crossDist_exists_min G x y
      rw [hc]
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [Fin.lastCases_last, zero_sub, abs_neg, abs_of_nonneg y.fst.2.1]
        have h1 : y.fst.1 ≤ dist (G.ι₂ c) y := by
          change y.fst.1 ≤ dist (WithLp.toLp 2 (zeroI, c) : X₂) y
          rw [l2_dist]
          have hfy : dist zeroI y.fst = y.fst.1 := by
            change |(0 : ℝ) - y.fst.1| = y.fst.1
            rw [zero_sub, abs_neg, abs_of_nonneg y.fst.2.1]
          calc y.fst.1 = Real.sqrt (dist zeroI y.fst ^ 2) := by rw [hfy, Real.sqrt_sq y.fst.2.1]
            _ ≤ Real.sqrt (dist zeroI y.fst ^ 2 + dist c y.snd ^ 2) :=
                Real.sqrt_le_sqrt (by linarith [sq_nonneg (dist c y.snd)])
        linarith [dist_nonneg (x := x) (y := G.ι₁ c)]
      · simp only [Fin.lastCases_castSucc]
        calc |D₁.coord x i - D₁.coord y.snd.1 i|
            ≤ |D₁.coord x i - D₁.coord c.1 i| + |D₁.coord c.1 i - D₁.coord y.snd.1 i| :=
              abs_sub_le _ _ _
          _ ≤ dist x c.1 + dist c.1 y.snd.1 := add_le_add (D₁.coord_lip _ _ _) (D₁.coord_lip _ _ _)
          _ ≤ dist x (G.ι₁ c) + dist (G.ι₂ c) y := by
              have h2 : dist c.1 y.snd.1 ≤ dist (G.ι₂ c) y := hlip₂ (G.ι₂ c) y
              linarith
    · rw [hcoord2, hcoord1, dist_glueIn₂_in₁, abs_sub_comm]
      obtain ⟨c, hc, _⟩ := crossDist_exists_min G y x
      rw [hc]
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [Fin.lastCases_last, zero_sub, abs_neg, abs_of_nonneg x.fst.2.1]
        have h1 : x.fst.1 ≤ dist (G.ι₂ c) x := by
          change x.fst.1 ≤ dist (WithLp.toLp 2 (zeroI, c) : X₂) x
          rw [l2_dist]
          have hfx : dist zeroI x.fst = x.fst.1 := by
            change |(0 : ℝ) - x.fst.1| = x.fst.1
            rw [zero_sub, abs_neg, abs_of_nonneg x.fst.2.1]
          calc x.fst.1 = Real.sqrt (dist zeroI x.fst ^ 2) := by rw [hfx, Real.sqrt_sq x.fst.2.1]
            _ ≤ Real.sqrt (dist zeroI x.fst ^ 2 + dist c x.snd ^ 2) :=
                Real.sqrt_le_sqrt (by linarith [sq_nonneg (dist c x.snd)])
        linarith [dist_nonneg (x := y) (y := G.ι₁ c)]
      · simp only [Fin.lastCases_castSucc]
        calc |D₁.coord y i - D₁.coord x.snd.1 i|
            ≤ |D₁.coord y i - D₁.coord c.1 i| + |D₁.coord c.1 i - D₁.coord x.snd.1 i| :=
              abs_sub_le _ _ _
          _ ≤ dist y c.1 + dist c.1 x.snd.1 := add_le_add (D₁.coord_lip _ _ _) (D₁.coord_lip _ _ _)
          _ ≤ dist y (G.ι₁ c) + dist (G.ι₂ c) x := by
              have h2 : dist c.1 x.snd.1 ≤ dist (G.ι₂ c) x := hlip₂ (G.ι₂ c) x
              linarith
    · rw [hcoord2, hcoord2, dist_glueIn₂_in₂]
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [Fin.lastCases_last]
        change |x.fst.1 - y.fst.1| ≤ dist x y
        rw [l2_dist]
        calc |x.fst.1 - y.fst.1| = Real.sqrt (dist x.fst y.fst ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
          _ ≤ Real.sqrt (dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) :=
              Real.sqrt_le_sqrt (by linarith [sq_nonneg (dist x.snd y.snd)])
      · simp only [Fin.lastCases_castSucc]
        exact (D₁.coord_lip x.snd.1 y.snd.1 i).trans (hlip₂ x y)
  -- Subset retraction on `GluePt G`
  let retA (S : Finset (Fin (n + 1))) (a : Aset) : Aset :=
    let S' : Finset (Fin n) := Finset.univ.filter (fun i => i.castSucc ∈ S)
    ⟨D₁.retract S' a.1, fun i hi => by
      rw [D₁.retract_coord]; split_ifs
      · exact a.2 i hi
      · rfl⟩
  let retractOf (S : Finset (Fin (n + 1))) : GluePt G → GluePt G :=
    let S' : Finset (Fin n) := Finset.univ.filter (fun i => i.castSucc ∈ S)
    let raw : (G.X₁ ⊕ G.X₂) → GluePt G
      | Sum.inl x => glueIn₁ G (D₁.retract S' x)
      | Sum.inr p =>
        if v₀ ∈ S then glueIn₂ G (WithLp.toLp 2 (p.fst, retA S p.snd))
        else glueIn₁ G (D₁.retract S' p.snd.1)
    Quotient.lift raw (fun a b hab => by
      cases a <;> cases b
      · subst hab; rfl
      · obtain ⟨c, rfl, rfl⟩ := hab
        dsimp only [raw]; split_ifs
        · exact glueIn_eq G (retA S c)
        · rfl
      · obtain ⟨c, rfl, rfl⟩ := hab
        dsimp only [raw]; split_ifs
        · exact (glueIn_eq G (retA S c)).symm
        · rfl
      · subst hab; rfl)
  have hret1 : ∀ S (x : G.X₁),
      retractOf S (glueIn₁ G x) = glueIn₁ G (D₁.retract (Finset.univ.filter fun i => i.castSucc ∈ S) x) :=
    fun _ _ => rfl
  have hret2_pos : ∀ S (p : G.X₂), v₀ ∈ S →
      retractOf S (glueIn₂ G p) = glueIn₂ G (WithLp.toLp 2 (p.fst, retA S p.snd)) := fun S p hv => by
    change (if v₀ ∈ S then _ else _) = _; simp only [hv, ↓reduceIte]
  have hret2_neg : ∀ S (p : G.X₂), v₀ ∉ S →
      retractOf S (glueIn₂ G p) = glueIn₁ G (D₁.retract (Finset.univ.filter fun i => i.castSucc ∈ S) p.snd.1) :=
    fun S p hv => by change (if v₀ ∈ S then _ else _) = _; simp only [hv, ↓reduceIte]
  let origA : Aset := ⟨D₁.origin, horig_mem⟩
  let pt : Fin (n + 1) → GluePt G :=
    Fin.lastCases (glueIn₂ G (WithLp.toLp 2 (rI, origA))) (fun i => glueIn₁ G (D₁.pt i))
  refine
    { Y := GluePt G
      catY := gluePt_isCAT0 G
      origin := glueIn₁ G D₁.origin
      pt := pt
      coord := coord
      coord_lip := hcoord_lip
      coord_origin := fun k => by
        rw [hcoord1]
        refine Fin.lastCases ?_ (fun i => ?_) k
        · simp only [Fin.lastCases_last]
        · simp only [Fin.lastCases_castSucc]; exact D₁.coord_origin i
      coord_pt := fun u v => ?_
      dist_origin_pt := fun u => ?_
      dist_pt := fun u v => ?_
      retract := retractOf
      retract_lip := fun S p q => ?_
      retract_coord := fun S p k => ?_
      retract_fix := fun S p hp => ?_ }
  · -- `coord_pt`
    refine Fin.lastCases ?_ (fun i => ?_) u
    · simp only [pt, Fin.lastCases_last, hcoord2]
      refine Fin.lastCases ?_ (fun j => ?_) v
      · simp [rI]
      · simp [origA, D₁.coord_origin, Fin.ne_of_gt (Fin.castSucc_lt_last j)]
    · simp only [pt, Fin.lastCases_castSucc, hcoord1]
      refine Fin.lastCases ?_ (fun j => ?_) v
      · simp [Fin.ne_of_lt (Fin.castSucc_lt_last i)]
      · simp only [Fin.lastCases_castSucc, D₁.coord_pt]
        by_cases hij : i = j
        · subst hij; simp
        · have : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_injective _ h)
          simp [hij, this]
  · -- `dist_origin_pt`
    refine Fin.lastCases ?_ (fun i => ?_) u
    · simp only [pt, Fin.lastCases_last]
      rw [show glueIn₁ G D₁.origin = glueIn₂ G (G.ι₂ origA) from glueIn_eq G origA,
        dist_glueIn₂_in₂, l2_dist]
      change Real.sqrt (dist zeroI rI ^ 2 + dist origA origA ^ 2) = r
      have hfr : dist zeroI rI = r := by
        change |(0 : ℝ) - r| = r; rw [zero_sub, abs_neg, abs_of_pos hr]
      rw [hfr, dist_self, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq (le_of_lt hr)]
    · simp only [pt, Fin.lastCases_castSucc, dist_glueIn₁_in₁]
      exact D₁.dist_origin_pt i
  · -- `dist_pt`
    have hlast_cast : ∀ j : Fin n,
        dist (glueIn₂ G (WithLp.toLp 2 (rI, origA))) (glueIn₁ G (D₁.pt j)) =
        if H.Adj (Fin.last n) j.castSucc then 2 * r else r * Real.sqrt 2 := fun j => by
      by_cases hadj : H.Adj (Fin.last n) j.castSucc
      · simp only [hadj, ↓reduceIte, dist_glueIn₂_in₁]
        have hj_not : j ∉ S₀ := by
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          exact hadj.symm
        apply le_antisymm
        · have hle := crossDist_le G (D₁.pt j) (WithLp.toLp 2 (rI, origA)) origA
          have h1 : dist (D₁.pt j) (G.ι₁ origA) = r := by
            rw [dist_comm]; exact D₁.dist_origin_pt j
          have h2 : dist (G.ι₂ origA) (WithLp.toLp 2 (rI, origA) : X₂) = r := by
            rw [l2_dist]
            change Real.sqrt (dist zeroI rI ^ 2 + dist origA origA ^ 2) = r
            have hfr : dist zeroI rI = r := by
              change |(0 : ℝ) - r| = r; rw [zero_sub, abs_neg, abs_of_pos hr]
            rw [hfr, dist_self, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq (le_of_lt hr)]
          linarith
        · obtain ⟨c, hc, _⟩ := crossDist_exists_min G (D₁.pt j) (WithLp.toLp 2 (rI, origA))
          rw [hc]
          have h1 : r ≤ dist (D₁.pt j) (G.ι₁ c) := by
            have hlip := D₁.coord_lip (D₁.pt j) c.1 j
            simp only [D₁.coord_pt, ↓reduceIte, c.2 j hj_not, sub_zero, abs_of_pos hr] at hlip
            exact hlip
          have h2 : r ≤ dist (G.ι₂ c) (WithLp.toLp 2 (rI, origA) : X₂) := by
            rw [l2_dist]
            have hfr : dist zeroI rI = r := by
              change |(0 : ℝ) - r| = r; rw [zero_sub, abs_neg, abs_of_pos hr]
            calc r = Real.sqrt (dist zeroI rI ^ 2) := by rw [hfr, Real.sqrt_sq (le_of_lt hr)]
              _ ≤ Real.sqrt (dist zeroI rI ^ 2 + dist c origA ^ 2) :=
                  Real.sqrt_le_sqrt (by linarith [sq_nonneg (dist c origA)])
          linarith
      · simp only [hadj, ↓reduceIte]
        have hj_mem : j ∈ S₀ := by
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun h => hadj h.symm
        let ptjA : Aset := ⟨D₁.pt j, fun m hm => by
          rw [D₁.coord_pt]; split_ifs with hjm
          · subst hjm; exact absurd hj_mem hm
          · rfl⟩
        rw [show glueIn₁ G (D₁.pt j) = glueIn₂ G (G.ι₂ ptjA) from glueIn_eq G ptjA,
          dist_glueIn₂_in₂, l2_dist]
        have hfr : dist rI zeroI = r := by
          change |r - 0| = r; rw [sub_zero, abs_of_pos hr]
        have hda : dist origA ptjA = r := D₁.dist_origin_pt j
        change Real.sqrt (dist rI zeroI ^ 2 + dist origA ptjA ^ 2) = r * Real.sqrt 2
        rw [hfr, hda, show r ^ 2 + r ^ 2 = r ^ 2 * 2 by ring,
          Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq (le_of_lt hr)]
    refine Fin.lastCases ?_ (fun i => ?_) u <;> refine Fin.lastCases ?_ (fun j => ?_) v
    · simp
    · simp only [pt, Fin.lastCases_last, Fin.lastCases_castSucc,
        Fin.ne_of_gt (Fin.castSucc_lt_last j), ↓reduceIte]
      exact hlast_cast j
    · rw [dist_comm]
      simp only [pt, Fin.lastCases_last, Fin.lastCases_castSucc,
        Fin.ne_of_lt (Fin.castSucc_lt_last i), ↓reduceIte]
      rw [hlast_cast i]
      by_cases hadj : H.Adj i.castSucc (Fin.last n)
      · simp [hadj, hadj.symm]
      · have hns : ¬ H.Adj (Fin.last n) i.castSucc := fun h => hadj h.symm
        simp [hadj, hns]
    · simp only [pt, Fin.lastCases_castSucc, dist_glueIn₁_in₁, D₁.dist_pt]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_injective _ h)
        simp [hij, hne]
  · -- `retract_lip`
    let S' : Finset (Fin n) := Finset.univ.filter (fun i => i.castSucc ∈ S)
    have hcross_lip : ∀ (x : G.X₁) (y : G.X₂),
        dist (retractOf S (glueIn₁ G x)) (retractOf S (glueIn₂ G y)) ≤ crossDist G x y := by
      intro x y
      obtain ⟨c, hc, _⟩ := crossDist_exists_min G x y
      rw [hc, hret1]
      by_cases hv : v₀ ∈ S
      · rw [hret2_pos S y hv, dist_glueIn₁_in₂]
        have hle := crossDist_le G (D₁.retract S' x) (WithLp.toLp 2 (y.fst, retA S y.snd)) (retA S c)
        have h1 : dist (D₁.retract S' x) (G.ι₁ (retA S c)) ≤ dist x (G.ι₁ c) :=
          D₁.retract_lip S' x c.1
        have h2 : dist (G.ι₂ (retA S c)) (WithLp.toLp 2 (y.fst, retA S y.snd) : X₂) ≤ dist (G.ι₂ c) y := by
          rw [l2_dist, l2_dist]
          refine Real.sqrt_le_sqrt (add_le_add (le_refl _) ?_)
          have hl : dist (D₁.retract S' c.1) (D₁.retract S' y.snd.1) ≤ dist c.1 y.snd.1 :=
            D₁.retract_lip S' c.1 y.snd.1
          change dist (D₁.retract S' c.1) (D₁.retract S' y.snd.1) ^ 2 ≤ dist c.1 y.snd.1 ^ 2
          nlinarith [dist_nonneg (x := D₁.retract S' c.1) (y := D₁.retract S' y.snd.1)]
        exact hle.trans (add_le_add h1 h2)
      · rw [hret2_neg S y hv, dist_glueIn₁_in₁]
        calc dist (D₁.retract S' x) (D₁.retract S' y.snd.1) ≤ dist x y.snd.1 := D₁.retract_lip S' _ _
          _ ≤ dist x c.1 + dist c.1 y.snd.1 := dist_triangle _ _ _
          _ ≤ dist x (G.ι₁ c) + dist (G.ι₂ c) y := add_le_add (le_refl _) (hlip₂ (G.ι₂ c) y)
    rcases gluePt_cases G p with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases gluePt_cases G q with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [hret1, hret1, dist_glueIn₁_in₁, dist_glueIn₁_in₁]; exact D₁.retract_lip S' x y
    · exact hcross_lip x y
    · rw [dist_comm, dist_glueIn₂_in₁]; exact hcross_lip y x
    · rw [dist_glueIn₂_in₂]
      by_cases hv : v₀ ∈ S
      · rw [hret2_pos S x hv, hret2_pos S y hv, dist_glueIn₂_in₂, l2_dist, l2_dist]
        refine Real.sqrt_le_sqrt (add_le_add (le_refl _) ?_)
        have hl : dist (D₁.retract S' x.snd.1) (D₁.retract S' y.snd.1) ≤ dist x.snd.1 y.snd.1 :=
          D₁.retract_lip S' _ _
        change dist (D₁.retract S' x.snd.1) (D₁.retract S' y.snd.1) ^ 2 ≤ dist x.snd.1 y.snd.1 ^ 2
        nlinarith [dist_nonneg (x := D₁.retract S' x.snd.1) (y := D₁.retract S' y.snd.1)]
      · rw [hret2_neg S x hv, hret2_neg S y hv, dist_glueIn₁_in₁]
        exact (D₁.retract_lip S' _ _).trans (hlip₂ x y)
  · -- `retract_coord`
    rcases gluePt_cases G p with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [hret1, hcoord1, hcoord1]
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp
      · simp only [Fin.lastCases_castSucc, D₁.retract_coord, Finset.mem_filter, Finset.mem_univ, true_and]
    · by_cases hv : v₀ ∈ S
      · rw [hret2_pos S x hv, hcoord2, hcoord2]
        refine Fin.lastCases ?_ (fun i => ?_) k
        · simp [hv, v₀]
        · simp only [Fin.lastCases_castSucc]
          change D₁.coord (D₁.retract (Finset.univ.filter fun j => j.castSucc ∈ S) x.snd.1) i = _
          rw [D₁.retract_coord]; simp
      · rw [hret2_neg S x hv, hcoord1, hcoord2]
        refine Fin.lastCases ?_ (fun i => ?_) k
        · simp [hv, v₀]
        · simp only [Fin.lastCases_castSucc, D₁.retract_coord, Finset.mem_filter,
            Finset.mem_univ, true_and]
  · -- `retract_fix`
    rcases gluePt_cases G p with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [hret1]
      congr 1
      refine D₁.retract_fix _ x fun i hi => ?_
      have hi' : i.castSucc ∉ S := by simpa using hi
      simpa only [hcoord1, Fin.lastCases_castSucc] using hp i.castSucc hi'
    · by_cases hv : v₀ ∈ S
      · rw [hret2_pos S x hv]
        congr 1
        apply WithLp.ofLp_injective
        refine Prod.ext rfl (Subtype.ext ?_)
        refine D₁.retract_fix _ x.snd.1 fun i hi => ?_
        have hi' : i.castSucc ∉ S := by simpa using hi
        simpa only [hcoord2, Fin.lastCases_castSucc] using hp i.castSucc hi'
      · rw [hret2_neg S x hv]
        have hx0 : x.fst = zeroI := Subtype.ext (by
          simpa only [hcoord2, v₀, Fin.lastCases_last] using hp v₀ hv)
        have hfix : D₁.retract (Finset.univ.filter fun i : Fin n => i.castSucc ∈ S) x.snd.1 = x.snd.1 :=
          D₁.retract_fix _ x.snd.1 fun i hi => by
            simpa only [hcoord2, Fin.lastCases_castSucc] using hp i.castSucc (by simpa using hi)
        rw [hfix]
        have hxeq : x = G.ι₂ x.snd := by
          apply WithLp.ofLp_injective
          exact Prod.ext hx0 rfl
        rw [hxeq]
        exact glueIn_eq G x.snd

/-- Inductive existence of `CubicalData n H r` for every `n : ℕ`, `H : SimpleGraph (Fin n)`,
and `r > 0`. -/
noncomputable def cubicalData_of_fin : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {r : ℝ}, 0 < r → CubicalData n H r
  | 0, H, _, _, _ => cubicalData_zero H _
  | n + 1, H, _, _, hr =>
      letI : DecidableRel (H.comap Fin.castSucc).Adj := fun _ _ => inferInstanceAs (Decidable (H.Adj _ _))
      cubicalData_succ H hr (cubicalData_of_fin n (H.comap Fin.castSucc) hr)

/-- **Proposition 3.1(1)**: for every finite simple graph `H` on `W` and `r > 0`, there is a
CAT(0) space `(Y, dist)` and points `p : W → Y` realizing exact two-distance values `2 r` on edges
and `r √2` on distinct non-edges. -/
theorem proposition_ks_cubicalCAT0_part1
    (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (r : ℝ) (hr : 0 < r) :
    ∃ (Y : Type) (_ : MetricSpace Y), Geom.IsCAT0 Y ∧
      ∃ p : W → Y, ∀ u v : W,
        dist (p u) (p v) = if u = v then 0 else if H.Adj u v then 2 * r else r * Real.sqrt 2 := by
  classical
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.comap e.symm
  let D := cubicalData_of_fin (Fintype.card W) H' hr
  refine ⟨D.Y, D.mY, D.catY, fun w => D.pt (e w), fun u v => ?_⟩
  rw [D.dist_pt]
  by_cases huv : u = v
  · subst huv; simp
  · have heuv : e u ≠ e v := fun h => huv (e.injective h)
    have hadj : H'.Adj (e u) (e v) ↔ H.Adj u v := by simp [H']
    simp only [huv, heuv, ↓reduceIte]
    by_cases h : H.Adj u v
    · simp [hadj.mpr h, h]
    · simp [mt hadj.mp h, h]

end CapsetPaper.PartII.KsDecomp
