module

public import CapsetPaper.PartI.Proof.Lemma5_4
public import CapsetPaper.PartI.Euclid.Charts
public import CapsetPaper.PartI.Euclid.Tripod
public import CapsetPaper.Metric.Proof.RTree

/-!
# The cone inequality at the points of Table 2 (assembly of §6.1)

`coneInequality_of_coneCert`: from `ConeCert`, the first part of Lemma 5.2 and Proposition 5.5,
the cone inequality (9) holds for the verified weights `(1, â, b̂)` of every point of `certTable`.

For a `w`-admissible cone configuration with `w = (1, a, b)`:
* (8) at `u₁, u₂, u₃` puts the angles in the domain of `ConeCert` (`domain_bounds`), and (8) at
  `u_k` and at the points of the geodesics `[uᵢ, uⱼ]` excludes leaf type (a) (`not_infeasible`);
* the normalization `Euclid.certified_radii` gives leaf type (b) or (c) at the radii of the
  configuration;
* (b): Lemmas 5.1 and 5.2 (`fw_le_of_dstarBoundR`); (c): Proposition 5.5 (`fw_le_of_sideFg`).
  The radius form `SideFg` of the side certificate is guarded by `h > 0`.  When the actual `h`
  vanishes, `p_k` is the side point and `FW ≤ wᵢRᵢ + wⱼRⱼ ≤ dᵢⱼ ≤ δ` by (8) and Lemma 5.1
  (`fw_le_of_h_zero`); when it does not, no adversary datum has `h = 0`: (A1) at `ζ = 0` puts `u_k`
  on the geodesic `[uᵢ, uⱼ]` at the side point's direction (`guard_of_actual`).
-/

@[expose] public section

namespace CapsetPaper.PartI

open Set Filter Topology CapsetPaper.Geom
open CapsetPaper.CompHyp.ConeCert

universe u

/-! ### Cone distances -/

section ConeDist

variable {Sig : Type} [MetricSpace Sig] {T : Type} [MetricSpace T] {ι : ℝ → Sig → T}

theorem tri_eq_dist (hι : IsConeEmbedding ι) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (v v' : Sig) :
    dist (ι s v) (ι t v') = tri s t (Real.cos (dist v v')) := by
  rw [hι _ _ _ _ hs ht, coneDist]
  unfold tri
  congr 1
  ring

/-- `|ρv, tv'| ≥ t - ρ cos d(v, v')`. -/
theorem cone_lower (hι : IsConeEmbedding ι) {ρ t : ℝ} (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (v v' : Sig) :
    t - ρ * Real.cos (dist v v') ≤ dist (ι ρ v) (ι t v') := by
  rw [hι _ _ _ _ hρ ht, coneDist]
  apply Real.le_sqrt_of_sq_le
  have h1 := mul_nonneg (sq_nonneg ρ) (sub_nonneg.2 (Real.cos_sq_le_one (dist v v')))
  nlinarith [h1]

end ConeDist

/-- In a CAT(1) space, a point `m` with `d(a,m) + d(m,b) = d(a,b) < π` lies on every geodesic
path from `a` to `b`, at parameter `d(a,m)`. -/
theorem eq_of_dist_add_eq_cat1 {Z : Type} [MetricSpace Z] (hZ : IsCAT1 Z) {a b m : Z}
    {c : ℝ → Z} (hc : IsGeodesicPath c a b) (hab : dist a b < Real.pi)
    (hsum : dist a m + dist m b = dist a b) : c (dist a m) = m := by
  obtain ⟨c₁, h₁⟩ := hZ.1 a m (by linarith [dist_nonneg (x := m) (y := b)])
  obtain ⟨c₂, h₂⟩ := hZ.1 m b (by linarith [dist_nonneg (x := a) (y := m)])
  have h₃ := h₁.concat h₂ hsum
  have hmem : dist a m ∈ Icc (0 : ℝ) (dist a b) :=
    ⟨dist_nonneg, by linarith [dist_nonneg (x := m) (y := b)]⟩
  rw [CAT1_unique_geodesic_proof Z hZ a b hab c _ hc h₃ hmem]
  simp only [le_refl, ite_true]
  exact h₁.2.1

variable {k : Type u} [Field k]

/-! ### First variation (8) -/

section FirstVariation

variable {w : Fin 3 → ℝ} {T : Type} [MetricSpace T] {P : SpectralSpace k T} {Sig : Type}
  [MetricSpace Sig] {ι : ℝ → Sig → T} {u : Fin 3 → Sig} {r : Fin 3 → ℝ}

theorem fv3 (h : IsConeConfig w P ι u r) (v : Sig) :
    w 0 * Real.cos (dist v (u 0)) + w 1 * Real.cos (dist v (u 1)) +
      w 2 * Real.cos (dist v (u 2)) ≤ 0 := by
  have := h.2.2 v
  rwa [Fin.sum_univ_three] at this

/-- (10) at the three sites, weights `(1, a, b)`. -/
theorem fv_sites {a b : ℝ} (h : IsConeConfig ![1, a, b] P ι u r) :
    1 + a * Real.cos (dist (u 0) (u 1)) + b * Real.cos (dist (u 0) (u 2)) ≤ 0 ∧
      Real.cos (dist (u 0) (u 1)) + a + b * Real.cos (dist (u 1) (u 2)) ≤ 0 ∧
      Real.cos (dist (u 0) (u 2)) + a * Real.cos (dist (u 1) (u 2)) + b ≤ 0 := by
  have h0 := fv3 h (u 0)
  have h1 := fv3 h (u 1)
  have h2 := fv3 h (u 2)
  simp only [dist_self, Real.cos_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, one_mul] at h0 h1 h2
  rw [dist_comm (u 1) (u 0)] at h1
  rw [dist_comm (u 2) (u 0), dist_comm (u 2) (u 1)] at h2
  exact ⟨by linarith, by linarith, by linarith⟩

theorem not_N1Fails {a b : ℝ} (h : IsConeConfig ![1, a, b] P ι u r) :
    ¬ N1Fails a b (dist (u 0) (u 1)) (dist (u 1) (u 2)) (dist (u 0) (u 2)) := by
  obtain ⟨h0, h1, h2⟩ := fv_sites h
  rintro (h' | h' | h') <;> linarith

/-- (11) holds along every side of link length `< π`. -/
theorem not_N2Fails (h : IsConeConfig w P ι u r) {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ¬ N2Fails (w i) (w j) (w l) (dist (u i) (u j)) (dist (u i) (u l)) (dist (u j) (u l)) s := by
  rintro ⟨hθ, hpos⟩
  obtain ⟨hdata, hw, hFV⟩ := h
  obtain ⟨_, _, hcat1, hdiam, _, _⟩ := hdata
  obtain ⟨c, hc⟩ := hcat1.1 (u i) (u j) hθ
  have hθ0 : 0 ≤ dist (u i) (u j) := dist_nonneg
  have hsθ : s * dist (u i) (u j) ∈ Icc (0 : ℝ) (dist (u i) (u j)) :=
    ⟨mul_nonneg hs.1 hθ0, by nlinarith [hs.2]⟩
  have hvi : dist (u i) (c (s * dist (u i) (u j))) = s * dist (u i) (u j) := hc.dist_start hsθ
  have hvj : dist (c (s * dist (u i) (u j))) (u j) = dist (u i) (u j) - s * dist (u i) (u j) :=
    hc.dist_end hsθ
  have hF := hFV (c (s * dist (u i) (u j)))
  rw [sum_fin3_distinct (fun m => w m * Real.cos (dist (c (s * dist (u i) (u j))) (u m))) hij hil
    hjl] at hF
  rw [dist_comm (c (s * dist (u i) (u j))) (u i), hvi, hvj] at hF
  have hz1 : dist (c (s * dist (u i) (u j))) (u l) ≤ s * dist (u i) (u j) + dist (u i) (u l) :=
    calc dist (c (s * dist (u i) (u j))) (u l)
        ≤ dist (c (s * dist (u i) (u j))) (u i) + dist (u i) (u l) := dist_triangle _ _ _
      _ = s * dist (u i) (u j) + dist (u i) (u l) := by
        rw [dist_comm (c (s * dist (u i) (u j))) (u i), hvi]
  have hz2 : dist (c (s * dist (u i) (u j))) (u l) ≤
      dist (u i) (u j) - s * dist (u i) (u j) + dist (u j) (u l) :=
    calc dist (c (s * dist (u i) (u j))) (u l)
        ≤ dist (c (s * dist (u i) (u j))) (u j) + dist (u j) (u l) := dist_triangle _ _ _
      _ = dist (u i) (u j) - s * dist (u i) (u j) + dist (u j) (u l) := by rw [hvj]
  have hz3 : dist (c (s * dist (u i) (u j))) (u l) ≤ Real.pi := hdiam _ _
  have hcos : Real.cos (min (min (s * dist (u i) (u j) + dist (u i) (u l))
      (dist (u i) (u j) - s * dist (u i) (u j) + dist (u j) (u l))) Real.pi) ≤
      Real.cos (dist (c (s * dist (u i) (u j))) (u l)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi dist_nonneg (min_le_right _ _)
      (le_min (le_min hz1 hz2) hz3)
  have := mul_le_mul_of_nonneg_left hcos (hw l)
  linarith

theorem feasS_mem : ∀ s ∈ feasS, ((s : ℝ) ∈ Icc (0 : ℝ) 1) := by
  have h : ∀ s ∈ feasS, 0 ≤ s ∧ s ≤ 1 := by decide +kernel
  intro s hs
  obtain ⟨h0, h1⟩ := h s hs
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

/-- Leaf type (a) never applies to an admissible configuration. -/
theorem not_infeasible {a b : ℝ} (h : IsConeConfig ![1, a, b] P ι u r) :
    ¬ Infeasible a b (dist (u 0) (u 1)) (dist (u 1) (u 2)) (dist (u 0) (u 2)) := by
  rintro (h1 | ⟨s, hs, h2 | h2 | h2⟩)
  · exact not_N1Fails h h1
  · exact not_N2Fails h (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
      (feasS_mem s hs) h2
  · have := not_N2Fails h (i := 1) (j := 2) (l := 0) (by decide) (by decide) (by decide)
      (feasS_mem s hs)
    rw [dist_comm (u 1) (u 0), dist_comm (u 2) (u 0)] at this
    exact this h2
  · have := not_N2Fails h (i := 0) (j := 2) (l := 1) (by decide) (by decide) (by decide)
      (feasS_mem s hs)
    rw [dist_comm (u 2) (u 1)] at this
    exact this h2

/-- (12): the link angles of an admissible configuration lie in the domain of `ConeCert`. -/
theorem domain_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : IsConeConfig ![1, a, b] P ι u r) :
    dist (u 0) (u 1) ∈ Icc (th12min a b) Real.pi ∧ dist (u 1) (u 2) ∈ Icc (th23min a b) Real.pi ∧
      dist (u 0) (u 2) ∈ Icc (th13min a b) Real.pi := by
  obtain ⟨h0, h1, h2⟩ := fv_sites h
  have hdiam := h.1.2.2.2.1
  have c12 := Real.neg_one_le_cos (dist (u 0) (u 1))
  have c13 := Real.neg_one_le_cos (dist (u 0) (u 2))
  have c23 := Real.neg_one_le_cos (dist (u 1) (u 2))
  have key : ∀ (θ x : ℝ), θ ∈ Icc 0 Real.pi → Real.cos θ ≤ x → Real.arccos x ≤ θ := by
    intro θ x hθ hx
    calc Real.arccos x ≤ Real.arccos (Real.cos θ) := Real.arccos_le_arccos hx
      _ = θ := Real.arccos_cos hθ.1 hθ.2
  refine ⟨⟨key _ _ ⟨dist_nonneg, hdiam _ _⟩ ?_, hdiam _ _⟩,
    ⟨key _ _ ⟨dist_nonneg, hdiam _ _⟩ ?_, hdiam _ _⟩,
    ⟨key _ _ ⟨dist_nonneg, hdiam _ _⟩ ?_, hdiam _ _⟩⟩
  · rw [le_div_iff₀ ha]; nlinarith
  · refine le_min (le_min ?_ ?_) (Real.cos_le_one _)
    · rw [le_div_iff₀ hb]; linarith
    · rw [le_div_iff₀ ha]; linarith
  · rw [le_div_iff₀ hb]; nlinarith

end FirstVariation

/-! ### Leaf type (b): Lemmas 5.1 and 5.2 -/

section Dstar

variable {T : Type} [MetricSpace T] {P : SpectralSpace k T} {Sig : Type}
  [MetricSpace Sig] {ι : ℝ → Sig → T} {u : Fin 3 → Sig} {r : Fin 3 → ℝ}

theorem fw_le_of_dstarBoundR {a b : ℝ} (hι : IsConeEmbedding ι) (hr : ∀ i, 0 < r i)
    (h52 : CapsetPaper.Dstar (fun i => Metric.gromovProduct (conePt ι u r i)
      (conePt ι u r (i + 1)) (conePt ι u r (i + 2))) ≤ δ3 P (conePt ι u r))
    (hD : Euclid.DstarBoundR a b (dist (u 0) (u 1)) (dist (u 1) (u 2)) (dist (u 0) (u 2))
      (r 0) (r 1) (r 2)) :
    r 0 + a * r 1 + b * r 2 ≤ δ3 P (conePt ι u r) := by
  set p := conePt ι u r with hp
  have d01 : tri (r 0) (r 1) (Real.cos (dist (u 0) (u 1))) = dist (p 0) (p 1) :=
    (tri_eq_dist hι (hr 0).le (hr 1).le _ _).symm
  have d02 : tri (r 0) (r 2) (Real.cos (dist (u 0) (u 2))) = dist (p 0) (p 2) :=
    (tri_eq_dist hι (hr 0).le (hr 2).le _ _).symm
  have d12 : tri (r 1) (r 2) (Real.cos (dist (u 1) (u 2))) = dist (p 1) (p 2) :=
    (tri_eq_dist hι (hr 1).le (hr 2).le _ _).symm
  unfold Euclid.DstarBoundR at hD
  rw [d01, d02, d12] at hD
  have g0 : Euclid.gromovArms p 0 = (dist (p 0) (p 1) + dist (p 0) (p 2) - dist (p 1) (p 2)) / 2 := by
    rw [Euclid.gromovArms, Metric.gromovProduct_eq]; rfl
  have g1 : Euclid.gromovArms p 1 = (dist (p 0) (p 1) + dist (p 1) (p 2) - dist (p 0) (p 2)) / 2 := by
    rw [Euclid.gromovArms, Metric.gromovProduct_eq]
    show (dist (p 1) (p 2) + dist (p 1) (p 0) - dist (p 2) (p 0)) / 2 = _
    rw [dist_comm (p 1) (p 0), dist_comm (p 2) (p 0)]; ring
  have g2 : Euclid.gromovArms p 2 = (dist (p 0) (p 2) + dist (p 1) (p 2) - dist (p 0) (p 1)) / 2 := by
    rw [Euclid.gromovArms, Metric.gromovProduct_eq]
    show (dist (p 2) (p 0) + dist (p 2) (p 1) - dist (p 0) (p 1)) / 2 = _
    rw [dist_comm (p 2) (p 0), dist_comm (p 2) (p 1)]
  rw [← g0, ← g1, ← g2, Euclid.harm3_bridge (Euclid.gromovArms_nonneg p 0)
    (Euclid.gromovArms_nonneg p 1) (Euclid.gromovArms_nonneg p 2)] at hD
  have harms : (![Euclid.gromovArms p 0, Euclid.gromovArms p 1, Euclid.gromovArms p 2] : Fin 3 → ℝ) =
      fun i => Metric.gromovProduct (p i) (p (i + 1)) (p (i + 2)) := by
    funext i
    fin_cases i <;> rfl
  rw [harms] at hD
  refine hD.trans (max_le (max_le h52 (Euclid.dist_le_delta3 P p 0 1))
    (max_le (Euclid.dist_le_delta3 P p 0 2) (Euclid.dist_le_delta3 P p 1 2)))

end Dstar

/-! ### Leaf type (c): Proposition 5.5 -/

section Side

variable {w : Fin 3 → ℝ} {T : Type} [MetricSpace T] {P : SpectralSpace k T} {Sig : Type}
  [MetricSpace Sig] {ι : ℝ → Sig → T} {u : Fin 3 → Sig} {r : Fin 3 → ℝ}

/-- **Degenerate side point** (`h = 0`): if `p_l` is a point `ρv` of the cone with
`|ρv, pᵢ| + |ρv, pⱼ| = dᵢⱼ`, then `FW ≤ wᵢRᵢ + wⱼRⱼ ≤ dᵢⱼ ≤ δ` (by (8) at `v` and Lemma 5.1). -/
theorem fw_le_of_h_zero (h : IsConeConfig w P ι u r) (hw1 : ∀ m, w m ≤ 1) {i j l : Fin 3}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) {ρ : ℝ} (hρ : 0 ≤ ρ) (v : Sig)
    (hsum : dist (ι ρ v) (conePt ι u r i) + dist (ι ρ v) (conePt ι u r j) =
      dist (conePt ι u r i) (conePt ι u r j))
    (hh0 : dist (ι ρ v) (conePt ι u r l) = 0) :
    ∑ m, w m * r m ≤ δ3 P (conePt ι u r) := by
  obtain ⟨hdata, hw, hFV⟩ := h
  have hι := hdata.2.2.2.2.1.1
  have hr := hdata.2.2.2.2.2
  have h1 : ∑ m, w m * r m ≤ ∑ m, w m * dist (ι ρ v) (conePt ι u r m) := by
    have h2 : ∑ m, w m * (r m - ρ * Real.cos (dist v (u m))) ≤
        ∑ m, w m * dist (ι ρ v) (conePt ι u r m) :=
      Finset.sum_le_sum fun m _ =>
        mul_le_mul_of_nonneg_left (cone_lower hι hρ (hr m).le v (u m)) (hw m)
    have h3 : ∑ m, w m * (r m - ρ * Real.cos (dist v (u m))) =
        ∑ m, w m * r m - ρ * ∑ m, w m * Real.cos (dist v (u m)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    have h4 : ρ * ∑ m, w m * Real.cos (dist v (u m)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hρ (hFV v)
    linarith
  rw [sum_fin3_distinct (fun m => w m * dist (ι ρ v) (conePt ι u r m)) hij hil hjl, hh0,
    mul_zero, add_zero] at h1
  have hd := Euclid.dist_le_delta3 P (conePt ι u r) i j
  have hi := mul_le_of_le_one_left (dist_nonneg (x := ι ρ v) (y := conePt ι u r i)) (hw1 i)
  have hj := mul_le_of_le_one_left (dist_nonneg (x := ι ρ v) (y := conePt ι u r j)) (hw1 j)
  linarith

/-- **The guard.**  If an adversary datum `ζ` has `h = tri(ρ, r_l, cos ζ) = 0`, then `ζ = 0`, `ρ = r_l`
and, by (A1), `d(uᵢ, u_l) = φ`, `d(u_l, uⱼ) = θ - φ`; so `u_l` is the point at `φ` on the geodesic
`[uᵢ, uⱼ]` and the actual side point is `p_l`. -/
theorem guard_of_actual (hcat1 : IsCAT1 Sig) {i j l : Fin 3} {c : ℝ → Sig}
    (hc : IsGeodesicPath c (u i) (u j)) (hθ : dist (u i) (u j) < Real.pi) {φ ρ ζ : ℝ}
    (hρ : 0 < ρ) (hrl : 0 < r l)
    (hζ : ζ ∈ Icc 0 Real.pi)
    (hA1 : AdvA1 (dist (u i) (u j)) (dist (u i) (u l)) (dist (u j) (u l)) φ ζ)
    (hh : ¬ 0 < tri ρ (r l) (Real.cos ζ)) : ρ = r l ∧ c φ = u l := by
  have h0 : tri ρ (r l) (Real.cos ζ) = 0 :=
    le_antisymm (not_lt.1 hh) (Euclid.tri_nonneg _ _ _)
  unfold tri at h0
  have hle := Real.sqrt_eq_zero'.1 h0
  have hc1 : 0 ≤ 1 - Real.cos ζ := sub_nonneg.2 (Real.cos_le_one ζ)
  have hpr : 0 ≤ 2 * ρ * r l * (1 - Real.cos ζ) := by positivity
  have hsq : (ρ - r l) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (ρ - r l)]) (sq_nonneg _)
  have hρl : ρ = r l := by nlinarith [sq_eq_zero_iff.1 hsq]
  have hcos : Real.cos ζ = 1 := by
    have : 2 * ρ * r l * (1 - Real.cos ζ) = 0 := le_antisymm (by linarith [sq_nonneg (ρ - r l)]) hpr
    have h2 : 2 * ρ * r l ≠ 0 := by positivity
    have := (mul_eq_zero.1 this).resolve_left h2
    linarith
  have hζ0 : ζ = 0 := by
    by_contra hne
    have hpos : 0 < ζ := lt_of_le_of_ne hζ.1 (Ne.symm hne)
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hζ.2 hpos
    rw [Real.cos_zero] at this
    linarith
  refine ⟨hρl, ?_⟩
  obtain ⟨hA1l, -⟩ := hA1
  rw [hζ0] at hA1l
  have e1 : dist (u i) (u l) = φ := by
    have := (abs_nonpos_iff.1 (le_trans (le_max_left _ _) hA1l))
    linarith
  have e2 : dist (u j) (u l) = dist (u i) (u j) - φ := by
    have := (abs_nonpos_iff.1 (le_trans (le_max_right _ _) hA1l))
    linarith
  have hsum : dist (u i) (u l) + dist (u l) (u j) = dist (u i) (u j) := by
    rw [dist_comm (u l) (u j), e1, e2]; ring
  have := eq_of_dist_add_eq_cat1 hcat1 hc hθ hsum
  rwa [e1] at this

/-- **Leaf type (c)**: the (guarded) chart-F side certificate on the side `[pᵢ, pⱼ]` at link
position `s ∈ (0, 1)` gives `FW ≤ δ`: Proposition 5.5 when `h > 0` (no adversary datum then has
`h = 0`, `guard_of_actual`), and `fw_le_of_h_zero` when the side point is `p_l`. -/
theorem fw_le_of_sideFg (h55 : Prop5_5.{u}) (hcalc : H_calc k) (hlim : H_limits k)
    (hgeod : H_geod k) (hcat : H_cat k) (hpatch : H_patch k) (hconf : IsConeConfig w P ι u r)
    (hw1 : ∀ m, w m ≤ 1) {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hθ0 : 0 < dist (u i) (u j))
    (hS : Euclid.SideFg (dist (u i) (u j)) (dist (u i) (u l)) (dist (u j) (u l)) (w i) (w j)
      (w l) (r i) (r j) (r l) s (∑ m, w m * r m)) :
    ∑ m, w m * r m ≤ δ3 P (conePt ι u r) := by
  obtain ⟨hθπ, hall⟩ := hS
  have hconf' := hconf
  obtain ⟨⟨_, _, hcat1, _, hconv, hr⟩, _, _⟩ := hconf'
  have hι := hconv.1
  obtain ⟨c, hc⟩ := hcat1.1 (u i) (u j) hθπ
  have hφ0 : 0 < s * dist (u i) (u j) := mul_pos hs0 hθ0
  have hφθ : s * dist (u i) (u j) < dist (u i) (u j) := by nlinarith
  have hb := (h55 k hcalc hlim hgeod hcat hpatch w T P Sig ι u r hconf i j l hij hil hjl hθπ
    (s * dist (u i) (u j)) hφ0 hφθ c hc).2
  obtain ⟨-, -, -, hρ, -, hRi, hRj, -, -, -, -⟩ :=
    side_point_algebra (hr i) (hr j) hφ0 hφθ hθπ
  set θ := dist (u i) (u j) with hθdef
  have hφI : s * θ ∈ Icc 0 θ := ⟨hφ0.le, hφθ.le⟩
  have hvi : dist (c (s * θ)) (u i) = s * θ := by rw [dist_comm]; exact hc.dist_start hφI
  have hvj : dist (c (s * θ)) (u j) = θ - s * θ := hc.dist_end hφI
  set ρ := r i * r j * Real.sin θ / (r i * Real.sin (s * θ) + r j * Real.sin (θ - s * θ))
    with hρdef
  set lam := r i * Real.sin (s * θ) / (r i * Real.sin (s * θ) + r j * Real.sin (θ - s * θ))
    with hlamdef
  set d := Real.sqrt (r i ^ 2 + r j ^ 2 - 2 * r i * r j * Real.cos θ) with hddef
  have eRi : dist (ι ρ (c (s * θ))) (conePt ι u r i) = tri ρ (r i) (Real.cos (s * θ)) := by
    show dist (ι ρ (c (s * θ))) (ι (r i) (u i)) = _
    rw [tri_eq_dist hι hρ.le (hr i).le, hvi]
  have eRj : dist (ι ρ (c (s * θ))) (conePt ι u r j) = tri ρ (r j) (Real.cos (θ - s * θ)) := by
    show dist (ι ρ (c (s * θ))) (ι (r j) (u j)) = _
    rw [tri_eq_dist hι hρ.le (hr j).le, hvj]
  have eD : dist (conePt ι u r i) (conePt ι u r j) = tri (r i) (r j) (Real.cos θ) :=
    tri_eq_dist hι (hr i).le (hr j).le _ _
  have hsum : dist (ι ρ (c (s * θ))) (conePt ι u r i) + dist (ι ρ (c (s * θ))) (conePt ι u r j) =
      dist (conePt ι u r i) (conePt ι u r j) := by
    have e1 : dist (ι ρ (c (s * θ))) (conePt ι u r i) = lam * d := by
      show dist (ι ρ (c (s * θ))) (ι (r i) (u i)) = _
      rw [hι _ _ _ _ hρ.le (hr i).le, coneDist, hvi, ← hRi]
      congr 1; ring
    have e2 : dist (ι ρ (c (s * θ))) (conePt ι u r j) = (1 - lam) * d := by
      show dist (ι ρ (c (s * θ))) (ι (r j) (u j)) = _
      rw [hι _ _ _ _ hρ.le (hr j).le, coneDist, hvj, ← hRj]
    have e3 : dist (conePt ι u r i) (conePt ι u r j) = d := by
      show dist (ι (r i) (u i)) (ι (r j) (u j)) = d
      rw [hι _ _ _ _ (hr i).le (hr j).le, coneDist]
    rw [e1, e2, e3]; ring
  by_cases hh0 : dist (ι ρ (c (s * θ))) (conePt ι u r l) = 0
  · exact fw_le_of_h_zero hconf hw1 hij hil hjl hρ.le (c (s * θ)) hsum hh0
  refine hb _ ?_
  intro ζ ψi ψj hζ hψi hψj hadv
  have hguard : 0 < tri ρ (r l) (Real.cos ζ) := by
    by_contra hng
    obtain ⟨hρl, hcl⟩ := guard_of_actual hcat1 hc hθπ hρ (hr l) hζ hadv.1 hng
    apply hh0
    rw [hcl, hρl]
    exact dist_self _
  have H := hall ζ ψi ψj hζ hψi hψj hadv hguard
  have eh : Real.sqrt (ρ ^ 2 + r l ^ 2 - 2 * ρ * r l * Real.cos ζ) = tri ρ (r l) (Real.cos ζ) := by
    unfold tri; congr 1; ring
  simp only
  rw [eRi, eRj, eD, eh]
  exact H

end Side

/-! ### The 23 points of Table 2 -/

/-- Rational facts about the verified weights `(â, b̂)` of Table 1. -/
theorem certTable_facts : ∀ p ∈ certTable, 0 < p.2.2.1 ∧ p.2.2.1 ≤ 1 ∧ 0 < p.2.2.2 ∧
    p.2.2.2 ≤ 1 ∧ 1 < p.2.2.1 + p.2.2.2 ∧ p.2.2.1 ^ 2 + p.2.2.2 ^ 2 ≤ 1 := by
  decide +kernel

theorem sideS_pos : ∀ s ∈ sideS, (0 : ℝ) < s ∧ (s : ℝ) < 1 := by
  have h : ∀ s ∈ sideS, 0 < s ∧ s < 1 := by decide +kernel
  intro s hs
  obtain ⟨h0, h1⟩ := h s hs
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

/-- **The cone inequality at the points of Table 2** (§6.1, proof of Theorems A and B): from
`ConeCert`, Proposition 5.5 and the first part of Lemma 5.2 (`h52`), the cone inequality (9)
holds for the verified weights `(1, â, b̂)` of every point of `certTable`. -/
theorem coneInequality_of_coneCert (hcc : CompHyp.ConeCert) (h55 : Prop5_5.{u})
    (hcalc : H_calc k) (hlim : H_limits k) (hgeod : H_geod k) (hcat : H_cat k)
    (hpatch : H_patch k)
    (h52 : ∀ (T : Type) [MetricSpace T] (P : SpectralSpace k T) (Sig : Type) [MetricSpace Sig]
      (ι : ℝ → Sig → T) (u : Fin 3 → Sig) (r : Fin 3 → ℝ), IsConeConfigData P ι u r →
        CapsetPaper.Dstar (fun i => Metric.gromovProduct (conePt ι u r i)
          (conePt ι u r (i + 1)) (conePt ι u r (i + 2))) ≤ δ3 P (conePt ι u r))
    {p : ℚ × ℚ × ℚ × ℚ} (hp : p ∈ certTable) :
    ConeInequality k ![1, (p.2.2.1 : ℝ), (p.2.2.2 : ℝ)] := by
  intro T _ P Sig _ ι u r hconf
  obtain ⟨ha0, ha1, hb0, hb1, hab, -⟩ := certTable_facts p hp
  have ha : (0 : ℝ) < p.2.2.1 := by exact_mod_cast ha0
  have hb : (0 : ℝ) < p.2.2.2 := by exact_mod_cast hb0
  have ha1' : (p.2.2.1 : ℝ) ≤ 1 := by exact_mod_cast ha1
  have hb1' : (p.2.2.2 : ℝ) ≤ 1 := by exact_mod_cast hb1
  have hab' : (1 : ℝ) < p.2.2.1 + p.2.2.2 := by exact_mod_cast hab
  set a : ℝ := (p.2.2.1 : ℝ) with hadef
  set b : ℝ := (p.2.2.2 : ℝ) with hbdef
  have hr := hconf.1.2.2.2.2.2
  have hι := hconf.1.2.2.2.2.1.1
  have hw1 : ∀ m, (![1, a, b] : Fin 3 → ℝ) m ≤ 1 := by
    intro m; fin_cases m
    · exact le_rfl
    · exact ha1'
    · exact hb1'
  have hFW : ∑ m, (![1, a, b] : Fin 3 → ℝ) m * r m = r 0 + a * r 1 + b * r 2 := by
    simp [Fin.sum_univ_three]
  obtain ⟨h12, h23, h13⟩ := domain_bounds ha hb hconf
  have h12pos : 0 < dist (u 0) (u 1) :=
    lt_of_lt_of_le (Euclid.th12min_pos ha (by linarith)) h12.1
  have h13pos : 0 < dist (u 0) (u 2) :=
    lt_of_lt_of_le (Euclid.th13min_pos hb (by linarith)) h13.1
  have h23pos : 0 < dist (u 1) (u 2) := by
    refine lt_of_lt_of_le ?_ h23.1
    unfold th23min
    rw [Real.arccos_pos]
    refine lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) ?_)
    rw [div_lt_one hb]; linarith
  have hcert : ∀ (c : Chart) (σ ν : ℝ), σ ∈ Icc (0 : ℝ) 1 → ν ∈ Icc (0 : ℝ) 1 →
      Certified c a b (dist (u 0) (u 1)) (dist (u 1) (u 2)) (dist (u 0) (u 2)) σ ν :=
    fun c σ ν hσ hν => hcc p hp c _ _ _ σ ν h12 h23 h13 hσ hν
  rcases Euclid.certified_radii hcert ⟨dist_nonneg, h12.2⟩ ⟨dist_nonneg, h23.2⟩
      ⟨dist_nonneg, h13.2⟩ h12pos h13pos (hr 0) (hr 1) (hr 2) with hinf | hD | ⟨i, s, hs, hside⟩
  · exact absurd hinf (not_infeasible hconf)
  · rw [hFW]
    exact fw_le_of_dstarBoundR hι hr (h52 T P Sig ι u r hconf.1) hD
  · obtain ⟨hs0, hs1⟩ := sideS_pos s hs
    fin_cases i <;>
      simp only [Euclid.SideCertR] at hside
    · -- side `[p₂, p₃]`, far point `p₁`
      refine fw_le_of_sideFg h55 hcalc hlim hgeod hcat hpatch hconf hw1 (i := 1) (j := 2) (l := 0)
        (by decide) (by decide) (by decide) hs0 hs1 h23pos ?_
      rw [hFW, dist_comm (u 1) (u 0), dist_comm (u 2) (u 0)]
      exact hside
    · -- side `[p₂, p₁]`, far point `p₃`
      refine fw_le_of_sideFg h55 hcalc hlim hgeod hcat hpatch hconf hw1 (i := 1) (j := 0) (l := 2)
        (by decide) (by decide) (by decide) hs0 hs1 (by rw [dist_comm]; exact h12pos) ?_
      rw [hFW, dist_comm (u 1) (u 0)]
      exact hside
    · -- side `[p₃, p₁]`, far point `p₂`
      refine fw_le_of_sideFg h55 hcalc hlim hgeod hcat hpatch hconf hw1 (i := 2) (j := 0) (l := 1)
        (by decide) (by decide) (by decide) hs0 hs1 (by rw [dist_comm]; exact h13pos) ?_
      rw [hFW, dist_comm (u 2) (u 0), dist_comm (u 2) (u 1)]
      exact hside

end CapsetPaper.PartI

end

#print axioms CapsetPaper.PartI.coneInequality_of_coneCert
