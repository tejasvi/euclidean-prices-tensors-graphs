module

public import CapsetPaper.PartII.Theorem814
public import CapsetPaper.Metric.Proof.RTree
public import CapsetPaper.Metric.Proof.L2Prod

/-!
# The metric stars are CAT(0); Theorem 8.15 unconditionally

* `cn_of_tripod` (any metric space): if `m` is a midpoint of `y, z` and `m` lies between `x`
  and `y` or between `x` and `z`, the CN inequality holds at `x, y, z, m`.
* `tripod_of_hyp` (any metric space): if the space is `0`-hyperbolic at a base point `o`
  (Gromov products `(a|b)_o ≥ min((a|c)_o, (c|b)_o)`), every point `m` between `y` and `z` lies
  between `x` and `y` or between `x` and `z`.
* `metricStar_CAT0`: the metric star is geodesic (leg geodesics, concatenated at the center
  with `IsGeodesicPath.concat`) and `0`-hyperbolic at its center (Gromov product `min t s`
  on one leg, `0` across legs), hence CAT(0).  (It is an ℝ-tree; we prove CAT(0) directly.)
* `XStar_CAT0` ( `l2Prod_CAT0_proof`) and `theorem_8_14 : Theorem_8_14`.
-/

@[expose] public section

namespace CapsetPaper.PartII

open Set Geom

section General

variable {X : Type*} [MetricSpace X]

/-- The Gromov product `(a|b)_o`. -/
noncomputable def gprod (o a b : X) : ℝ := (dist a o + dist b o - dist a b) / 2

/-- CN at a midpoint `m` of `y, z` when `m` lies between `x` and `y` or between `x` and `z`. -/
theorem cn_of_tripod {x y z m : X} (hm : IsMidpoint m y z)
    (h : dist x m + dist m y ≤ dist x y ∨ dist x m + dist m z ≤ dist x z) :
    dist x m ^ 2 ≤ dist x y ^ 2 / 2 + dist x z ^ 2 / 2 - dist y z ^ 2 / 4 := by
  obtain ⟨h1, h2⟩ := hm
  have hmy : dist m y = dist y z / 2 := by rw [dist_comm]; exact h1
  have t1 := dist_triangle x z y
  have t2 := dist_triangle y x z
  have t3 := dist_triangle x y z
  have hxm : 0 ≤ dist x m := dist_nonneg
  rw [dist_comm z y] at t1
  rw [dist_comm y x] at t2
  rcases h with h | h
  · have hle : dist x m ≤ dist x y - dist y z / 2 := by linarith
    have hsq : dist x m ^ 2 ≤ (dist x y - dist y z / 2) ^ 2 := pow_le_pow_left₀ hxm hle 2
    nlinarith [mul_nonneg (show 0 ≤ dist x z + dist y z - dist x y by linarith)
      (show 0 ≤ dist x y + dist x z - dist y z by linarith)]
  · have hle : dist x m ≤ dist x z - dist y z / 2 := by linarith
    have hsq : dist x m ^ 2 ≤ (dist x z - dist y z / 2) ^ 2 := pow_le_pow_left₀ hxm hle 2
    nlinarith [mul_nonneg (show 0 ≤ dist x y + dist y z - dist x z by linarith)
      (show 0 ≤ dist x y + dist x z - dist y z by linarith)]

/-- In a space that is `0`-hyperbolic at `o`, a point `m` between `y` and `z` lies between `x`
and `y` or between `x` and `z`. -/
theorem tripod_of_hyp (o : X)
    (hyp : ∀ a b c : X, gprod o a c ≤ gprod o a b ∨ gprod o c b ≤ gprod o a b)
    {x y z m : X} (hm : dist y m + dist m z = dist y z) :
    dist x m + dist m y ≤ dist x y ∨ dist x m + dist m z ≤ dist x z := by
  have up1 : ∀ a b : X, gprod o a b ≤ dist a o := fun a b => by
    unfold gprod; linarith [dist_triangle b a o, dist_comm a b]
  have up2 : ∀ a b : X, gprod o a b ≤ dist b o := fun a b => by
    unfold gprod; linarith [dist_triangle a b o]
  have sy : ∀ a b : X, gprod o a b = gprod o b a := fun a b => by
    unfold gprod; rw [dist_comm a b]; ring
  have hm' : gprod o y m + gprod o m z = dist m o + gprod o y z := by
    unfold gprod; linarith
  suffices H : dist m o + gprod o x y ≤ gprod o x m + gprod o m y ∨
      dist m o + gprod o x z ≤ gprod o x m + gprod o m z by
    rcases H with H | H
    · left; unfold gprod at H; linarith
    · right; unfold gprod at H; linarith
  have a1 := up1 m z
  have a2 := up2 y m
  have a3 := up2 z m
  have a4 := up1 m y
  rcases hyp y z m with h1 | h1
  · -- `z` is beyond `m`: `(m|z) = d(m,o)`
    by_cases hxz : gprod o x z ≤ gprod o x m
    · right; linarith
    · rcases hyp x m z with h2 | h2
      · exact absurd h2 hxz
      · rcases hyp z y x with h3 | h3
        · exfalso; linarith [sy z x, sy z y, sy z m]
        · left; linarith [sy z x, sy z y, sy z m, sy m y]
  · -- `y` is beyond `m`: `(y|m) = d(m,o)`
    by_cases hxy : gprod o x y ≤ gprod o x m
    · left; linarith [sy m y]
    · rcases hyp x m y with h2 | h2
      · exact absurd h2 hxy
      · rcases hyp y z x with h3 | h3
        · exfalso; linarith [sy y x, sy m y]
        · right; linarith [sy y x, sy m y]

end General

section Star

variable {k : ℕ} {ℓ : ℝ}

theorem dist_starPt' (i j : Fin k) (t s : ℝ) (ht : t ∈ Icc (0 : ℝ) ℓ) (hs : s ∈ Icc (0 : ℝ) ℓ) :
    dist (starPt i t ht : metricStar k ℓ) (starPt j s hs) = if i = j then |t - s| else t + s :=
  dist_starPt i j t s ht hs

theorem metricStar_eq_starPt (a : metricStar k ℓ) :
    ∃ (i : Fin k) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) ℓ), a = starPt i t ht := by
  obtain ⟨v, i, t, ht, hv⟩ := a
  exact ⟨i, t, ht, Subtype.ext hv⟩

theorem starPt_congr {i : Fin k} {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) ℓ) (hs : s ∈ Icc (0 : ℝ) ℓ)
    (h : t = s) : starPt i t ht = starPt i s hs := by
  subst h; rfl

/-- All legs meet at the center. -/
theorem starPt_zero (i j : Fin k) (h : (0 : ℝ) ∈ Icc (0 : ℝ) ℓ) :
    (starPt i 0 h : metricStar k ℓ) = starPt j 0 h := by
  apply Subtype.ext
  simp [starPt]

theorem dist_starPt_center (i j : Fin k) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) ℓ)
    (h0 : (0 : ℝ) ∈ Icc (0 : ℝ) ℓ) : dist (starPt i t ht : metricStar k ℓ) (starPt j 0 h0) = t := by
  rw [dist_starPt']
  split_ifs
  · rw [sub_zero, abs_of_nonneg ht.1]
  · rw [add_zero]

theorem gprod_starPt (i₀ i j : Fin k) (h0 : (0 : ℝ) ∈ Icc (0 : ℝ) ℓ) (t s : ℝ)
    (ht : t ∈ Icc (0 : ℝ) ℓ) (hs : s ∈ Icc (0 : ℝ) ℓ) :
    gprod (starPt i₀ 0 h0 : metricStar k ℓ) (starPt i t ht) (starPt j s hs) =
      if i = j then min t s else 0 := by
  unfold gprod
  rw [dist_starPt_center, dist_starPt_center, dist_starPt']
  split_ifs
  · rcases le_total t s with h | h
    · rw [abs_of_nonpos (by linarith), min_eq_left h]; ring
    · rw [abs_of_nonneg (by linarith), min_eq_right h]; ring
  · ring

theorem star_hyp_aux (i j l : Fin k) (t s r : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (if i = l then min t r else 0) ≤ (if i = j then min t s else 0) ∨
      (if l = j then min r s else 0) ≤ (if i = j then min t s else 0) := by
  by_cases hij : i = j
  · subst hij
    by_cases hil : i = l
    · subst hil
      simp only [↓reduceIte]
      rcases le_total r s with h | h
      · left; exact min_le_min_left _ h
      · rcases le_total s t with h' | h'
        · right; rw [min_eq_right h, min_eq_right h']
        · left; rw [min_eq_left h', min_eq_left (h'.trans h)]
    · left
      rw [ite_eq_right hil, ite_eq_left rfl]
      exact le_min ht hs
  · rw [ite_eq_right hij]
    by_cases hil : i = l
    · right; rw [ite_eq_right (fun h => hij (hil.trans h))]
    · left; rw [ite_eq_right hil]

/-- The metric star is `0`-hyperbolic at its center. -/
theorem metricStar_hyp (i₀ : Fin k) (h0 : (0 : ℝ) ∈ Icc (0 : ℝ) ℓ) (a b c : metricStar k ℓ) :
    gprod (starPt i₀ 0 h0) a c ≤ gprod (starPt i₀ 0 h0) a b ∨
      gprod (starPt i₀ 0 h0) c b ≤ gprod (starPt i₀ 0 h0) a b := by
  obtain ⟨i, t, ht, rfl⟩ := metricStar_eq_starPt a
  obtain ⟨j, s, hs, rfl⟩ := metricStar_eq_starPt b
  obtain ⟨l, r, hr, rfl⟩ := metricStar_eq_starPt c
  rw [gprod_starPt, gprod_starPt, gprod_starPt]
  exact star_hyp_aux i j l t s r ht.1 hs.1

/-- The point at (clamped) distance `v` on leg `i`. -/
noncomputable def clampPt (i : Fin k) (hℓ : 0 ≤ ℓ) (v : ℝ) : metricStar k ℓ :=
  starPt i (max 0 (min ℓ v)) ⟨le_max_left _ _, max_le hℓ (min_le_left _ _)⟩

theorem clampPt_of_mem (i : Fin k) (hℓ : 0 ≤ ℓ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) ℓ) :
    clampPt i hℓ v = starPt i v hv :=
  starPt_congr _ _ (by rw [min_eq_right hv.2, max_eq_right hv.1])

/-- Geodesic along one leg. -/
theorem star_geod_leg (i : Fin k) (t s : ℝ) (ht : t ∈ Icc (0 : ℝ) ℓ) (hs : s ∈ Icc (0 : ℝ) ℓ) :
    ∃ c : ℝ → metricStar k ℓ, IsGeodesicPath c (starPt i t ht) (starPt i s hs) := by
  have hℓ : (0 : ℝ) ≤ ℓ := ht.1.trans ht.2
  have hD : dist (starPt i t ht : metricStar k ℓ) (starPt i s hs) = |t - s| := by
    rw [dist_starPt', ite_eq_left rfl]
  set σ : ℝ := if t ≤ s then 1 else -1 with hσ
  have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  have hend : t + σ * |t - s| = s := by
    rw [hσ]; split_ifs with h
    · rw [abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith)]; ring
  have hmem : ∀ u ∈ Icc (0 : ℝ) |t - s|, t + σ * u ∈ Icc (0 : ℝ) ℓ := by
    rintro u ⟨hu0, hu1⟩
    rw [hσ]; split_ifs with h
    · rw [abs_of_nonpos (by linarith)] at hu1
      exact ⟨by linarith [ht.1], by linarith [hs.2]⟩
    · rw [abs_of_nonneg (by linarith)] at hu1
      exact ⟨by linarith [hs.1], by linarith [ht.2]⟩
  refine ⟨fun u => clampPt i hℓ (t + σ * u), ?_, ?_, ?_⟩
  · show clampPt i hℓ (t + σ * 0) = _
    rw [clampPt_of_mem i hℓ (by rw [mul_zero, add_zero]; exact ht)]
    exact starPt_congr _ _ (by ring)
  · show clampPt i hℓ (t + σ * dist (starPt i t ht : metricStar k ℓ) (starPt i s hs)) = _
    rw [hD, clampPt_of_mem i hℓ (by rw [hend]; exact hs)]
    exact starPt_congr _ _ hend
  · intro u hu v hv
    rw [hD] at hu hv
    show dist (clampPt i hℓ (t + σ * u)) (clampPt i hℓ (t + σ * v)) = |u - v|
    rw [clampPt_of_mem i hℓ (hmem u hu), clampPt_of_mem i hℓ (hmem v hv), dist_starPt',
      ite_eq_left rfl, show t + σ * u - (t + σ * v) = σ * (u - v) by ring, abs_mul, hσ1, one_mul]

theorem metricStar_geodesic : IsGeodesicSpace (metricStar k ℓ) := by
  intro a b
  obtain ⟨i, t, ht, rfl⟩ := metricStar_eq_starPt a
  obtain ⟨j, s, hs, rfl⟩ := metricStar_eq_starPt b
  by_cases hij : i = j
  · subst hij; exact star_geod_leg i t s ht hs
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) ℓ := ⟨le_rfl, ht.1.trans ht.2⟩
    obtain ⟨c₁, hc₁⟩ := star_geod_leg i t 0 ht h0
    obtain ⟨c₂, hc₂⟩ := star_geod_leg j 0 s h0 hs
    rw [starPt_zero j i h0] at hc₂
    refine ⟨_, hc₁.concat hc₂ ?_⟩
    rw [dist_starPt', dist_starPt', dist_starPt', ite_eq_left rfl, ite_eq_right hij,
      ite_eq_right hij, sub_zero, abs_of_nonneg ht.1, zero_add]

/-- **The metric star is CAT(0)** (it is an ℝ-tree). -/
theorem metricStar_CAT0 (k : ℕ) (ℓ : ℝ) : IsCAT0 (metricStar k ℓ) := by
  refine ⟨metricStar_geodesic, fun x y z m hm => ?_⟩
  obtain ⟨i, t, ht, -⟩ := metricStar_eq_starPt x
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) ℓ := ⟨le_rfl, ht.1.trans ht.2⟩
  exact cn_of_tripod hm (tripod_of_hyp _ (metricStar_hyp i h0) (by rw [hm.1, hm.2]; ring))

end Star

/-- The space `X = T₄ × T₃` of Theorem 8.15 is CAT(0). -/
theorem XStar_CAT0 : IsCAT0 XStar :=
  l2Prod_CAT0_proof (metricStar 4 1000) (metricStar 3 1000) (metricStar_CAT0 4 1000)
    (metricStar_CAT0 3 1000)

/-- **Theorem 8.15** (unconditional). -/
theorem theorem_8_14 : Theorem_8_14 := theorem_8_14_of_cat0 XStar_CAT0

end CapsetPaper.PartII

end
