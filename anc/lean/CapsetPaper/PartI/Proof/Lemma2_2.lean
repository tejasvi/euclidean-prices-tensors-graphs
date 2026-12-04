module

public import CapsetPaper.Metric.Proof.Tangent
public import CapsetPaper.PartI.Statements

/-!
# Lemma 2.2 (blow-up): proof

`lemma2_2 : Lemma2_2`.
* (i) prices on the tangent space from (H2) (`H_limits_ultralimit` at the constant family with
  scale `n + 1`); `L` is Hadamard: CAT(0) (`Geom.ultralimit_CAT0`) and complete.
* (ii) `Geom.tangent_cone_embedding`.
* (iii) the point `r_m u_m` is the class of `(c_m(r_m/(n+1)))_n` with `c_m = [y, p_m]`; along the
  simultaneous constant-speed geodesics `τ ↦ c_m(τ r_m)` the price is convex (H5) and vanishes at
  `τ = 0` (all legs at `y`), so `(n+1) H(T; c_m(r_m/(n+1))) ≤ H(T; p)`; pass to the limit (H2).
-/

@[expose] public section

namespace CapsetPaper.PartI

open Set Filter Topology CapsetPaper.Geom

universe u

/-- **The price inequality of Lemma 2.2 (iii)** for any cone embedding `emb` of `Σ̄_y Y` into the
tangent space with `emb t [c] = cls(c(t/(n+1)))`. -/
theorem tangent_price_le {k : Type u} [Field k] (hgeod : H_geod k) {Y : Type} [MetricSpace Y]
    (P : SpectralSpace k Y) (hY : IsCAT0 Y) {y : Y} {ω : Ultrafilter ℕ} {L : Type} [MetricSpace L]
    {cls : (ℕ → Y) → L} {Sig : Type} [MetricSpace Sig] {dir : (ℝ → Y) → Sig}
    (hdir : IsDirectionsCompletion y dir) {emb : ℝ → Sig → L} (hemb : IsConeEmbedding emb)
    (hchar : ∀ c : ℝ → Y, IsGeodesicFrom c y → ∀ t : ℝ, 0 ≤ t →
      emb t (dir c) = cls (fun n => c (t / tangentScale n)))
    {PL : SpectralSpace k L} (hPL : IsTangentPrices P ω y cls PL) {ι : Type} [Fintype ι]
    [DecidableEq ι] (T : Tensor k ι) (hT : T.Nonzero) (p : ι → Y) :
    PL.price T (fun m => emb (dist y (p m)) (directionOf dir y (p m))) ≤ P.price T p := by
  have hs1 : ∀ n, 1 ≤ tangentScale n := fun n => by
    show (1 : ℝ) ≤ (n : ℝ) + 1; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨c₀, hc₀, -⟩ := hdir.2.2 (dir fun _ => y) 1 one_pos
  have hgp : ∀ m, IsGeodesicPath (geodPath y (p m)) y (p m) := fun m =>
    geodPath_spec (hY.1 y (p m))
  set x : ι → ℕ → Y := fun m n => geodPath y (p m) (dist y (p m) / tangentScale n) with hx
  have hplace : ∀ m, emb (dist y (p m)) (directionOf dir y (p m)) = cls (x m) := by
    intro m
    by_cases hpm : p m = y
    · have h0 : dist y (p m) = 0 := by rw [hpm, dist_self]
      rw [h0]
      have happ : emb 0 (directionOf dir y (p m)) = emb 0 (dir c₀) := by
        apply dist_eq_zero.1
        rw [hemb 0 0 _ _ le_rfl le_rfl, coneDist_zero_left _ 0 _ le_rfl]
      rw [happ, hchar c₀ hc₀ 0 le_rfl]
      congr 1
      funext n
      show c₀ (0 / tangentScale n) = geodPath y (p m) (dist y (p m) / tangentScale n)
      rw [h0, zero_div, (hgp m).1, hc₀.1]
    · have hpos : 0 < dist y (p m) := dist_pos.2 (Ne.symm hpm)
      exact hchar _ ⟨(hgp m).1, dist y (p m), hpos, (hgp m).2.2⟩ _ dist_nonneg
  have hadm : ∀ m, IsScaledBounded (Y := fun _ => Y) (fun _ => y) tangentScale (x m) := by
    intro m
    refine ⟨dist y (p m), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hk : 0 < tangentScale n := lt_of_lt_of_le one_pos (hs1 n)
    have hmem : dist y (p m) / tangentScale n ∈ Icc (0 : ℝ) (dist y (p m)) :=
      ⟨div_nonneg dist_nonneg hk.le, div_le_self dist_nonneg (hs1 n)⟩
    show tangentScale n * dist (x m n) y ≤ dist y (p m)
    rw [dist_comm, (hgp m).dist_start hmem, mul_div_cancel₀ _ hk.ne']
  have hlimP := hPL ι T hT x hadm
  have hleft : (fun m => emb (dist y (p m)) (directionOf dir y (p m))) = fun m => cls (x m) :=
    funext hplace
  rw [hleft]
  apply le_of_tendsto' hlimP
  intro n
  set γ : ι → ℝ → Y := fun m τ => geodPath y (p m) (τ * dist y (p m)) with hγ
  have hγc : ∀ m, IsConstSpeedGeodesic (γ m) y (p m) := fun m =>
    ⟨(hgp m).frac_zero, (hgp m).frac_one, fun s hs t ht => (hgp m).dist_frac hs ht⟩
  have hconv := hgeod.2 Y P ι T hT γ (fun _ => y) p hγc
  have hk : 0 < tangentScale n := lt_of_lt_of_le one_pos (hs1 n)
  have hb0 : 0 ≤ 1 / tangentScale n := by positivity
  have hb1 : 1 / tangentScale n ≤ 1 := by rw [div_le_one hk]; exact hs1 n
  have hc := hconv.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
    (by linarith : (0 : ℝ) ≤ 1 - 1 / tangentScale n)
    hb0 (by ring : 1 - 1 / tangentScale n + 1 / tangentScale n = 1)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hc
  have hf0 : P.price T (fun m => γ m 0) = 0 :=
    P.price_site ι T _ hT fun i j => by simp only [hγ, zero_mul, (hgp i).1, (hgp j).1]
  have hf1 : P.price T (fun m => γ m 1) = P.price T p := by
    congr 1; funext m; exact (hgp m).frac_one
  have hfx : P.price T (fun m => γ m (1 / tangentScale n)) = P.price T (fun m => x m n) := by
    congr 1; funext m
    show geodPath y (p m) (1 / tangentScale n * dist y (p m)) =
      geodPath y (p m) (dist y (p m) / tangentScale n)
    congr 1; ring
  rw [hf0, hf1, hfx, mul_zero, zero_add] at hc
  calc tangentScale n * P.price T (fun i => x i n)
      ≤ tangentScale n * (1 / tangentScale n * P.price T p) := mul_le_mul_of_nonneg_left hc hk.le
    _ = P.price T p := by field_simp

theorem lemma2_2 : Lemma2_2.{u} := by
  intro k _ _hcalc hlim hgeod _hcat Y _ P hHad y ω L _ cls htan
  have hY : IsCAT0 Y := hHad.1
  have hs : ∀ n, 0 ≤ tangentScale n := fun n => by show (0 : ℝ) ≤ (n : ℝ) + 1; positivity
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨P', hP'⟩ := hlim.2 ω (fun _ => Y) (fun _ => P) (fun _ => y) tangentScale
      (fun n => by show (0 : ℝ) < (n : ℝ) + 1; positivity) L cls htan.2
    exact ⟨P', fun ι _ _ T hT x hx => hP' ι T hT x hx⟩
  · exact ⟨ultralimit_CAT0 (Y := fun _ => Y) ω (fun _ => y) tangentScale cls htan.1 hs htan.2
      (fun _ => hY),
      (ultralimit_complete_geodesic_proof (fun _ => Y) ω (fun _ => y) tangentScale L cls htan.1 hs
        htan.2).1⟩
  · intro Sig _ dir hdir
    obtain ⟨emb, hemb, hchar⟩ := tangent_cone_embedding hY htan hdir
    exact ⟨emb, hemb, hchar, fun PL hPL ι _ _ T hT p =>
      tangent_price_le hgeod P hY hdir hemb.1 hchar hPL T hT p⟩

end CapsetPaper.PartI

end

#print axioms CapsetPaper.PartI.lemma2_2
