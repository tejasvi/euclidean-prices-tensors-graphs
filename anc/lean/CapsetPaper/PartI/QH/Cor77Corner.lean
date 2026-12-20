import CapsetPaper.PartI.QH.AsympAndM0
import CapsetPaper.PartI.Euclid.Outside

/-!
# Corollary 7.7 (`cor:eps`) and Proposition 7.10 (`prop:corner`)

Source: Paper II v7 (`FINAL_8`), §7.7 (`cor:eps`, `prop:corner`).

* `worstExpEps K ε`: the worst exponent `e(ε)` of the format `(D, D, D^ε)`, the infimum of all `e`
  with `R̃(T) ≤ D^{e + o(1)}` for all 3-tensors over `K` with local ranks at most `D, D, D^ε`.
* `cor77_eps_upper`: assuming `(H1)` (at `K` and `AlgebraicClosure K`), `(H2)`, `(H3)`, `(H5)`,
  `(H6)`, `(H9)` and `(H10)` (without `H_zhou` or `H_rect`), for `0 < ε ≤ g₀/3`, every `D ≥ 1` and
  every 3-tensor `T` with local ranks at most `D, D, D^ε` satisfies
  `R̃(T) ≤ D^{1 + (3 / (4 g₀)) ε²}`, and hence `e(ε) ≤ 1 + (3 / (4 g₀)) ε²`.
* `cor77_eps_lower` and `cor77_eps` (**Corollary 7.7**): adding `H_rect K` (`(H13)`), for
  `0 < ε ≤ g₀/3`, `1 + ε² / (16 - 8 ε) ≤ e(ε) ≤ 1 + (3 / (4 g₀)) ε²`.
* `prop78_corner_exp`: `e(ε) ≤ 1 + (5/16 + C √ε) ε²` for `0 < ε ≤ ε₀` (cor. of `prop78_corner`).
* `prop710_corner_in` and `prop710_corner` (**Proposition 7.10**): under `(H1)`–`(H3)`, `(H5)`,
  `(H6)`, `(H9)`, `(H10)` (without `H_zhou`), `(a, b) ∈ ExactRegion K` whenever `a ∈ [0, 1]`,
  `0 ≤ b ≤ g₀/8`, and `1 - a ≥ (2 / g₀) b²`; if moreover `K` is infinite and `(H4), (H7), (H8), (H11)`
  hold, `(a, b) ∉ ExactRegion K` whenever `a, b ∈ (0, 1]` and `a² + b² > 1` (by v2.4's `Euclid.prop_1_1`).
-/

namespace CapsetPaper.PartI.QH

open Set Filter Topology Finset CapsetPaper.Geom CapsetPaper.PartI CapsetPaper.Tensor

universe u

/-! ### Helper: local rank ≤ index dimension, and spectral realization on `Fin 3` -/

theorem localRank_le_card_idx {K : Type u} [Field K] {J : Type} [Fintype J] [DecidableEq J]
    (T : Tensor K J) (j : J) : T.localRank j ≤ Fintype.card (T.idx j) := by
  classical
  unfold Tensor.localRank Tensor.flatRank
  have h1 := Matrix.rank_le_card_height (T.flatten {j})
  have e : ((l : ({j} : Finset J)) → T.idx l) ≃ T.idx j :=
    { toFun := fun f => f ⟨j, Finset.mem_singleton_self j⟩
      invFun := fun a l => cast (congrArg T.idx (Finset.mem_singleton.1 l.2).symm) a
      left_inv := fun f => by
        funext ⟨l, hl⟩
        have hlj : l = j := Finset.mem_singleton.1 hl
        subst hlj; rfl
      right_inv := fun a => rfl }
  rwa [Fintype.card_congr e] at h1

/-- From a three-site exponent bound `d(p, x₀) + a d(p, x₁) + b d(p, x₂) ≤ E` (at the nearest point
`p ∈ [x₀, x₁]` to `x₂`) in every Hadamard spectral space with `δ(x) = 1`, derive `R̃(T) ≤ D ^ E`
for every 3-tensor `T` with local ranks at most `D, D^a, D^b` (`D ≥ 1`). -/
theorem asymptoticRank_le_rpow_of_three_site {K : Type u} [Field K] (hcalc : H_calc K)
    (hgeod : H_geod K) (hcat : H_cat K) {a b E : ℝ}
    (hgeo : ∀ (Y : Type) [MetricSpace Y] (P : SpectralSpace K Y), IsHadamard Y →
      ∀ x : Fin 3 → Y, δ3 P x = 1 →
      ∀ p ∈ geodSeg (x 0) (x 1), (∀ w ∈ geodSeg (x 0) (x 1), dist (x 2) p ≤ dist (x 2) w) →
        dist p (x 0) + a * dist p (x 1) + b * dist p (x 2) ≤ E)
    {D : ℝ} (hD1 : 1 ≤ D) (T : Tensor K (Fin 3))
    (hT0 : (T.localRank 0 : ℝ) ≤ D) (hT1 : (T.localRank 1 : ℝ) ≤ D ^ a)
    (hT2 : (T.localRank 2 : ℝ) ≤ D ^ b) :
    T.asymptoticRank ≤ D ^ E := by
  by_cases hT : T.Nonzero
  · obtain ⟨n, f, hn, hTle⟩ := exists_le_ofArray_localRank T
    set T' : Tensor K (Fin 3) := Tensor.ofArray n f
    have hT'nz : T'.Nonzero := by
      by_contra h0
      have hle0 : T' ≤ (Tensor.unit 0 : Tensor K (Fin 3)) := by
        refine ⟨fun _ _ => Fin.elim0, fun i => ?_⟩
        have : T'.coeff i = 0 := by by_contra hne; exact h0 ⟨i, hne⟩
        rw [this]; exact (Finset.sum_eq_zero fun g _ => Fin.elim0 (g 0)).symm
      have h1 : T.asymptoticRank ≤ (Tensor.unit 0 : Tensor K (Fin 3)).asymptoticRank :=
        asymptoticRank_mono (le_trans' hTle hle0)
      obtain ⟨⟨F, hF0⟩, -⟩ := strassenDuality K (Fin 3) (by simp) (Tensor.unit 0)
      dsimp only at hF0
      have h2 : (Tensor.unit 0 : Tensor K (Fin 3)).asymptoticRank = 0 := by
        rw [← hF0, F.map_unit' 0]; simp
      linarith [one_le_asymptoticRank hT]
    obtain ⟨⟨F, hFT'⟩, -⟩ := strassenDuality K (Fin 3) (by simp) T'
    obtain ⟨Q, _, PQ, π, -, -, hπp⟩ := hcalc.2.2.2 (Fin 3) F
    obtain ⟨Y, _, P, e, hYc, hYu, -, hep⟩ := hgeod.1 Q PQ
    have hHad : IsHadamard Y := ⟨hcat Y ⟨P⟩ hYc hYu.1, hYc⟩
    set x : Fin 3 → Y := fun i => e (π i)
    have hδ1 : δ3 P x = 1 := by
      have h1 := hep (Fin 3) (Tensor.unit 2) (unit2_nonzero K) π
      have h2 := hπp (Fin 3) (Tensor.unit 2) (unit2_nonzero K) id
      show P.price (Tensor.unit 2) (e ∘ π) = 1
      rw [h1, show π = π ∘ id from rfl, h2, SpectralPoint.priceAt, SpectralPoint.price,
        spectralPoint_group_id_eq]
      have hF2 : (F (Tensor.unit 2) : ℝ) = 2 := by have := F.map_unit' 2; exact_mod_cast this
      rw [hF2, Real.logb_self_eq_one one_lt_two]
    obtain ⟨p, hpseg, hpnear⟩ := exists_nearest_on_geodSeg hHad (x 0) (x 1) (x 2)
    have hexp := hgeo Y P hHad x hδ1 p hpseg hpnear
    have hlogD : 0 ≤ Real.logb 2 D := Real.logb_nonneg (by norm_num) hD1
    have hlogT' : Real.logb 2 (F T' : ℝ) ≤ E * Real.logb 2 D := by
      have hpm := price_move_le hcalc.2.1 P T' hT'nz x (fun _ => p)
      have hsite : P.price T' (fun _ => p) = 0 :=
        P.price_site (Fin 3) T' (fun _ => p) hT'nz (fun _ _ => rfl)
      have hpx : P.price T' x = Real.logb 2 (F T' : ℝ) := by
        have h1 := hep (Fin 3) T' hT'nz π
        have h2 := hπp (Fin 3) T' hT'nz id
        show P.price T' (e ∘ π) = _
        rw [h1, show π = π ∘ id from rfl, h2, SpectralPoint.priceAt, SpectralPoint.price,
          spectralPoint_group_id_eq]
      rw [hsite, sub_zero, hpx] at hpm
      have h1 := (le_abs_self _).trans hpm
      rw [Fin.sum_univ_three, dist_comm (x 0) p, dist_comm (x 1) p, dist_comm (x 2) p] at h1
      have hcard_pos : ∀ j : Fin 3, (0 : ℝ) < (Fintype.card (T'.idx j) : ℝ) := fun j => by
        obtain ⟨g, -⟩ := hT'nz; exact_mod_cast Fintype.card_pos_iff.2 ⟨g j⟩
      have hlogpow : ∀ c : ℝ, Real.logb 2 (D ^ c) = c * Real.logb 2 D := fun c => by
        unfold Real.logb; rw [Real.log_rpow (by linarith), mul_div_assoc]
      have hl0 : Real.logb 2 (Fintype.card (T'.idx 0) : ℝ) ≤ Real.logb 2 D :=
        Real.logb_le_logb_of_le (by norm_num) (hcard_pos 0)
          ((by exact_mod_cast (by simpa [T', Tensor.ofArray] using hn 0) :
            (Fintype.card (T'.idx 0) : ℝ) ≤ (T.localRank 0 : ℝ)).trans hT0)
      have hl1 : Real.logb 2 (Fintype.card (T'.idx 1) : ℝ) ≤ a * Real.logb 2 D := by
        have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (hcard_pos 1)
          ((by exact_mod_cast (by simpa [T', Tensor.ofArray] using hn 1) :
            (Fintype.card (T'.idx 1) : ℝ) ≤ (T.localRank 1 : ℝ)).trans hT1)
        rwa [hlogpow a] at hle
      have hl2 : Real.logb 2 (Fintype.card (T'.idx 2) : ℝ) ≤ b * Real.logb 2 D := by
        have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (hcard_pos 2)
          ((by exact_mod_cast (by simpa [T', Tensor.ofArray] using hn 2) :
            (Fintype.card (T'.idx 2) : ℝ) ≤ (T.localRank 2 : ℝ)).trans hT2)
        rwa [hlogpow b] at hle
      have hm0 := mul_le_mul_of_nonneg_left hl0 (dist_nonneg (x := p) (y := x 0))
      have hm1 := mul_le_mul_of_nonneg_left hl1 (dist_nonneg (x := p) (y := x 1))
      have hm2 := mul_le_mul_of_nonneg_left hl2 (dist_nonneg (x := p) (y := x 2))
      have hlin : (dist p (x 0) + a * dist p (x 1) + b * dist p (x 2)) * Real.logb 2 D =
          dist p (x 0) * Real.logb 2 D + dist p (x 1) * (a * Real.logb 2 D) +
            dist p (x 2) * (b * Real.logb 2 D) := by ring
      have hmul := mul_le_mul_of_nonneg_right hexp hlogD
      linarith
    have hT'pos : 0 < T'.asymptoticRank := lt_of_lt_of_le zero_lt_one (one_le_asymptoticRank hT'nz)
    dsimp only at hFT'
    rw [hFT'] at hlogT'
    calc T.asymptoticRank ≤ T'.asymptoticRank := asymptoticRank_mono hTle
      _ = (2 : ℝ) ^ Real.logb 2 T'.asymptoticRank :=
          (Real.rpow_logb (by norm_num) (by norm_num) hT'pos).symm
      _ ≤ (2 : ℝ) ^ (E * Real.logb 2 D) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlogT'
      _ = ((2 : ℝ) ^ Real.logb 2 D) ^ E := by rw [mul_comm, Real.rpow_mul (by norm_num)]
      _ = D ^ E := by rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
  · have h0 : T.asymptoticRank = 0 := by
      have hle : T ≤ (Tensor.unit 0 : Tensor K (Fin 3)) := by
        refine ⟨fun _ _ => Fin.elim0, fun i => ?_⟩
        have hTi : T.coeff i = 0 := by by_contra hne; exact hT ⟨i, hne⟩
        rw [hTi]; exact (Finset.sum_eq_zero fun g _ => Fin.elim0 (g 0)).symm
      have h1 := asymptoticRank_mono hle
      obtain ⟨⟨F, hF0⟩, -⟩ := strassenDuality K (Fin 3) (by simp) (Tensor.unit 0)
      dsimp only at hF0
      have h2 : (Tensor.unit 0 : Tensor K (Fin 3)).asymptoticRank = 0 := by
        rw [← hF0, F.map_unit' 0]; simp
      exact le_antisymm (h1.trans h2.le) (asymptoticRank_nonneg T)
    rw [h0]; exact Real.rpow_nonneg (by linarith) E

/-! ### Corollary 7.7 (`cor:eps`): worst exponent `e(ε)` of format `(D, D, D^ε)` -/

/-- The admissible exponents `e` for `(D, D, D^ε)`: for every `δ > 0`, eventually in `D`, every
3-tensor over `K` with local ranks at most `D, D, D^ε` has `R̃(T) ≤ D^{e + δ}`. -/
def worstExpEpsSet (K : Type u) [Field K] (ε : ℝ) : Set ℝ :=
  {e : ℝ | ∀ δ : ℝ, 0 < δ → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
    ∀ T : Tensor K (Fin 3),
      (T.localRank 0 : ℝ) ≤ D → (T.localRank 1 : ℝ) ≤ D → (T.localRank 2 : ℝ) ≤ D ^ ε →
      T.asymptoticRank ≤ D ^ (e + δ)}

/-- `e(ε)`: the worst exponent of the format `(D, D, D^ε)` (Corollary 7.7). -/
noncomputable def worstExpEps (K : Type u) [Field K] (ε : ℝ) : ℝ :=
  sInf (worstExpEpsSet K ε)

/-- Every `e ∈ worstExpEpsSet K ε` satisfies `1 ≤ e` (witnessed by rank-`m` identity matrices). -/
theorem one_le_of_mem_worstExpEpsSet {K : Type u} [Field K] {ε e : ℝ} (hε : 0 ≤ ε)
    (he : e ∈ worstExpEpsSet K ε) : 1 ≤ e := by
  apply le_of_forall_pos_le_add'
  intro δ hδ
  obtain ⟨D₀, hD₀⟩ := he (δ / 2) (by positivity)
  have h1 : ∃ m : ℕ, 2 ≤ m ∧ D₀ ≤ (m : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max D₀ 2)
    exact ⟨N, by exact_mod_cast (le_max_right D₀ 2).trans hN.le, (le_max_left D₀ 2).trans hN.le⟩
  obtain ⟨m, hm2, hmD⟩ := h1
  -- rank-`m` matrix on legs `0, 1`, trivial leg `2`
  let T : Tensor K (Fin 3) := Tensor.ofArray ![m, m, 1] (fun g => if (g 0 : ℕ) = (g 1 : ℕ) then 1 else 0)
  have hlr0 : T.localRank 0 = m := by
    have hle : T.localRank 0 ≤ m := (localRank_le_card_idx T 0).trans_eq (Fintype.card_fin m)
    have hge : m ≤ T.localRank 0 := by
      let r : Fin m → ((l : ({(0 : Fin 3)} : Finset (Fin 3))) → T.idx l) :=
        fun a l => cast (congrArg T.idx (Finset.mem_singleton.1 l.2).symm) a
      let c : Fin m → ((l : {l : Fin 3 // l ∉ ({(0 : Fin 3)} : Finset (Fin 3))}) → T.idx l) :=
        fun b l => match l with
          | ⟨0, h⟩ => absurd (Finset.mem_singleton_self 0) h
          | ⟨1, _⟩ => b
          | ⟨2, _⟩ => ⟨0, Nat.zero_lt_one⟩
      have hsub : (T.flatten {0}).submatrix r c = (1 : Matrix (Fin m) (Fin m) K) := by
        ext a b
        show (if (a : ℕ) = (b : ℕ) then (1 : K) else 0) = (1 : Matrix (Fin m) (Fin m) K) a b
        simp [Matrix.one_apply, Fin.ext_iff]
      unfold Tensor.localRank Tensor.flatRank
      have h1 := Matrix.rank_submatrix_le (T.flatten {0}) r c
      rw [hsub, Matrix.rank_one, Fintype.card_fin] at h1
      exact h1
    exact le_antisymm hle hge
  have hlr1 : (T.localRank 1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast ((localRank_le_card_idx T 1).trans_eq (Fintype.card_fin m))
  have hlr2 : (T.localRank 2 : ℝ) ≤ (m : ℝ) ^ ε := by
    have h1 : T.localRank 2 ≤ 1 := (localRank_le_card_idx T 2).trans_eq (Fintype.card_fin 1)
    have h2 : (T.localRank 2 : ℝ) ≤ 1 := by exact_mod_cast h1
    have h3 : (1 : ℝ) ≤ (m : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m)) hε
    exact h2.trans h3
  have hup := hD₀ (m : ℝ) hmD T (by rw [hlr0]) hlr1 hlr2
  have hlo : (m : ℝ) ≤ T.asymptoticRank := by
    have := localRank_le_asymptoticRank T; rwa [hlr0] at this
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have h1r : (m : ℝ) ^ (1 : ℝ) ≤ (m : ℝ) ^ (e + δ / 2) := by
    rw [Real.rpow_one]; exact hlo.trans hup
  have hexp : (1 : ℝ) ≤ e + δ / 2 := (Real.rpow_le_rpow_left_iff hm1).1 h1r
  linarith

/-- **Corollary 7.7, finite-`D` upper bound** (without `H_zhou` or `H_rect`): for `0 < ε ≤ g₀/3`,
every `D ≥ 1`, and every 3-tensor `T` with local ranks at most `D, D, D^ε`,
`R̃(T) ≤ D^{1 + (3 / (4 g₀)) ε²}`. -/
theorem cor77_eps_finiteD (K : Type u) [Field K] (hcalc : H_calc K)
    (hcalcK : H_calc (AlgebraicClosure K)) (hlim : H_limits K)
    (hfield : H_field K (AlgebraicClosure K)) (hgeod : H_geod K) (hcat : H_cat K)
    (hpatch : H_patch K) (htri : H_tripod (AlgebraicClosure K))
    {ε : ℝ} (hε0 : 0 < ε) (hεle : ε ≤ g0 / 3) {D : ℝ} (hD1 : 1 ≤ D) (T : Tensor K (Fin 3))
    (hT0 : (T.localRank 0 : ℝ) ≤ D) (hT1 : (T.localRank 1 : ℝ) ≤ D)
    (hT2 : (T.localRank 2 : ℝ) ≤ D ^ ε) :
    T.asymptoticRank ≤ D ^ (1 + (3 / (4 * g0)) * ε ^ 2) := by
  have hT1' : (T.localRank 1 : ℝ) ≤ D ^ (1 : ℝ) := by rwa [Real.rpow_one]
  refine asymptoticRank_le_rpow_of_three_site hcalc hgeod hcat ?_ hD1 T hT0 hT1' hT2
  intro Y _ P hHad x hδ1 p hpseg hpnear
  set d := dist (x 0) (x 1)
  set h := dist p (x 2)
  have hd_eq : dist p (x 0) + 1 * dist p (x 1) = d := by
    rw [one_mul]; have := dist_add_of_mem_geodSeg hpseg; rwa [dist_comm (x 0) p] at this
  rw [hd_eq]
  have hd_le1 : d ≤ 1 := by rw [← hδ1]; exact Euclid.dist_le_delta3 P x 0 1
  have hqh := quadratic_height hcalc hcalcK hlim hfield hgeod hcat hpatch htri P hHad x hpseg hpnear
  have hqh1 : d + g0 * h ^ 2 / (d + 2 * h) ≤ 1 := by
    have h' := hqh.1.trans hqh.2; rwa [hδ1] at h'
  rcases le_or_gt d h with hge | hlt
  · rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := x 2)) with hh0 | hhpos
    · have hh0' : h = 0 := hh0.symm
      rw [hh0', mul_zero, add_zero]
      have : 0 ≤ (3 / (4 * g0)) * ε ^ 2 := by have := g0_pos; positivity
      linarith
    · have h1 : g0 * h ^ 2 / (3 * h) ≤ g0 * h ^ 2 / (d + 2 * h) :=
        div_le_div_of_nonneg_left (by have := g0_pos; positivity) (by linarith [dist_nonneg (x := x 0) (y := x 1)]) (by linarith)
      have h2 : g0 * h ^ 2 / (3 * h) = (g0 / 3) * h := by field_simp
      have h3 : ε * h ≤ (g0 / 3) * h := mul_le_mul_of_nonneg_right hεle hhpos.le
      have h4 : 0 ≤ (3 / (4 * g0)) * ε ^ 2 := by have := g0_pos; positivity
      linarith
  · have hdpos : 0 < d := lt_of_le_of_lt dist_nonneg hlt
    have h1 : g0 * h ^ 2 / (3 * d) ≤ g0 * h ^ 2 / (d + 2 * h) :=
      div_le_div_of_nonneg_left (by have := g0_pos; positivity)
        (by linarith [dist_nonneg (x := p) (y := x 2)]) (by linarith)
    have hcsq : ε * h - g0 * h ^ 2 / (3 * d) ≤ 3 * ε ^ 2 * d / (4 * g0) := by
      have hid : 3 * ε ^ 2 * d / (4 * g0) - (ε * h - g0 * h ^ 2 / (3 * d)) =
          (g0 / (3 * d)) * (h - 3 * ε * d / (2 * g0)) ^ 2 := by
        have hg00 : g0 ≠ 0 := g0_pos.ne'
        have hd0 : d ≠ 0 := hdpos.ne'
        field_simp; ring
      have hnn : 0 ≤ (g0 / (3 * d)) * (h - 3 * ε * d / (2 * g0)) ^ 2 := by
        have := g0_pos; positivity
      linarith
    have hd_bound : 3 * ε ^ 2 * d / (4 * g0) ≤ (3 / (4 * g0)) * ε ^ 2 := by
      have h2 : 3 * ε ^ 2 * d / (4 * g0) = (3 / (4 * g0)) * ε ^ 2 * d := by ring
      rw [h2]
      have hnn : 0 ≤ (3 / (4 * g0)) * ε ^ 2 := by have := g0_pos; positivity
      nlinarith
    linarith

/-- **Corollary 7.7, upper bound**: `e(ε) ≤ 1 + (3 / (4 g₀)) ε²` for `0 < ε ≤ g₀/3` (without
`H_zhou` or `H_rect`). -/
theorem cor77_eps_upper (K : Type u) [Field K] (hcalc : H_calc K)
    (hcalcK : H_calc (AlgebraicClosure K)) (hlim : H_limits K)
    (hfield : H_field K (AlgebraicClosure K)) (hgeod : H_geod K) (hcat : H_cat K)
    (hpatch : H_patch K) (htri : H_tripod (AlgebraicClosure K))
    {ε : ℝ} (hε0 : 0 < ε) (hεle : ε ≤ g0 / 3) :
    worstExpEps K ε ≤ 1 + (3 / (4 * g0)) * ε ^ 2 := by
  apply csInf_le ⟨1, fun e he => one_le_of_mem_worstExpEpsSet hε0.le he⟩
  intro δ hδ
  refine ⟨1, fun D hD1 T hT0 hT1 hT2 => ?_⟩
  have h1 := cor77_eps_finiteD K hcalc hcalcK hlim hfield hgeod hcat hpatch htri hε0 hεle hD1 T hT0 hT1 hT2
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le hD1 (by linarith))

/-- Explicit value of `PartII.ω x y y` when `0 < y < x`: `(2 x + y)² / (4 x)`. -/
theorem omega_eq_of_two_equal {x y : ℝ} (hy : 0 < y) (hyx : y < x) :
    PartII.ω x y y = (2 * x + y) ^ 2 / (4 * x) := by
  unfold PartII.ω
  have hmax : max x (max y y) = x := by rw [max_self, max_eq_left hyx.le]
  have hmin : min x (min y y) = y := by rw [min_self, min_eq_right hyx.le]
  simp only [hmax, hmin]
  have hb : x + y + y - x - y = y := by ring
  rw [hb]
  have hcond : (x + y) * y > x * y := by nlinarith
  rw [ite_eq_left hcond]
  have hx0 : x ≠ 0 := (hy.trans hyx).ne'
  have hy0 : y ≠ 0 := hy.ne'
  field_simp; ring

/-- **Corollary 7.7, lower bound** (from `H_rect K`): for `0 < ε < 1`,
`1 + ε² / (16 - 8 ε) ≤ e(ε)`. -/
theorem cor77_eps_lower (K : Type u) [Field K] (hrect : H_rect K)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 + ε ^ 2 / (16 - 8 * ε) ≤ worstExpEps K ε := by
  -- first show the set is nonempty (bounded above by `3`)
  have hne : (worstExpEpsSet K ε).Nonempty := by
    refine ⟨3, fun δ hδ => ⟨1, fun D hD1 T hT0 hT1 hT2 => ?_⟩⟩
    obtain ⟨n, f, hn, hTle⟩ := exists_le_ofArray_localRank T
    set T' : Tensor K (Fin 3) := Tensor.ofArray n f
    have hprod : (T'.rank : ℝ) ≤ (n 0 : ℝ) * (n 1 : ℝ) * (n 2 : ℝ) := by
      have hrk : T'.rank ≤ ∏ i : Fin 3, n i := by
        let eG : ((i : Fin 3) → Fin (n i)) ≃ Fin (∏ i, n i) := Fintype.equivFinOfCardEq (by simp)
        let v : Fin (∏ i, n i) → (i : Fin 3) → Fin (n i) → K :=
          fun s i a => if i = 0 then f (eG.symm s) * (if a = eG.symm s i then 1 else 0)
            else if a = eG.symm s i then 1 else 0
        refine rank_le_of_hasDecomp ⟨v, fun (g : (i : Fin 3) → Fin (n i)) => ?_⟩
        show f g = ∑ s : Fin (∏ i, n i), ∏ i : Fin 3, v s i (g i)
        rw [Finset.sum_eq_single (eG g)]
        · have hterm : ∀ i : Fin 3, v (eG g) i (g i) = if i = 0 then f g else 1 := by
            intro i; dsimp only [v]; rw [Equiv.symm_apply_apply]; simp
          rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_eq_single (0 : Fin 3)]
          · simp
          · intro i _ hi; simp [hi]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro s _ hsg
          have hne : eG.symm s ≠ g := fun h => hsg (by rw [← h, Equiv.apply_symm_apply])
          obtain ⟨i, hi⟩ : ∃ i, g i ≠ eG.symm s i := by
            by_contra hall; push Not at hall; exact hne (funext fun i => (hall i).symm)
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          dsimp only [v]; by_cases h0 : i = 0 <;> simp [h0, hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Fin.prod_univ_three] at hrk
      exact_mod_cast hrk
    have hark : T.asymptoticRank ≤ (T'.rank : ℝ) := by
      have h1 := asymptoticRank_le_rpow T' (m := 1) one_ne_zero
      have ht1 : (T'.tpow 1).rank ≤ T'.rank :=
        rank_mono (le_of_maps (X := T'.tpow 1) (Y := T') (fun _ (a : Fin 1 → _) => a 0)
          (fun _ => by simp [Tensor.tpow]))
      have h2 : (((T'.tpow 1).rank : ℝ) ^ ((1 : ℕ) : ℝ)⁻¹) = ((T'.tpow 1).rank : ℝ) := by simp
      rw [h2] at h1
      exact (asymptoticRank_mono hTle).trans (h1.trans (by exact_mod_cast ht1))
    have hn0 : (n 0 : ℝ) ≤ D := (by exact_mod_cast hn 0 : (n 0 : ℝ) ≤ (T.localRank 0 : ℝ)).trans hT0
    have hn1 : (n 1 : ℝ) ≤ D := (by exact_mod_cast hn 1 : (n 1 : ℝ) ≤ (T.localRank 1 : ℝ)).trans hT1
    have hn2 : (n 2 : ℝ) ≤ D := ((by exact_mod_cast hn 2 : (n 2 : ℝ) ≤ (T.localRank 2 : ℝ)).trans hT2).trans
      (by calc D ^ ε ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 hε1.le
          _ = D := Real.rpow_one D)
    have hD3 : (n 0 : ℝ) * (n 1 : ℝ) * (n 2 : ℝ) ≤ D ^ (3 : ℝ) := by
      have h1 : (n 0 : ℝ) * (n 1 : ℝ) * (n 2 : ℝ) ≤ D * D * D :=
        mul_le_mul (mul_le_mul hn0 hn1 (Nat.cast_nonneg _) (by linarith)) hn2 (Nat.cast_nonneg _)
          (by positivity)
      have h2 : D * D * D = D ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [← h2]; exact h1
    exact (hark.trans (hprod.trans hD3)).trans (Real.rpow_le_rpow_of_exponent_le hD1 (by linarith))
  apply le_csInf hne
  intro e he
  apply le_of_forall_pos_le_add'
  intro δ hδ
  obtain ⟨D₀, hD₀⟩ := he (δ / 2) (by positivity)
  -- sequences `i_N = ⌊N^(1 - ε/2)⌋`, `j_N = ⌊N^(ε/2)⌋`
  let xN : ℕ → ℝ := fun N => Real.log ((⌊(N : ℝ) ^ (1 - ε / 2)⌋₊ : ℕ) : ℝ) / Real.log (N : ℝ)
  let yN : ℕ → ℝ := fun N => Real.log ((⌊(N : ℝ) ^ (ε / 2)⌋₊ : ℕ) : ℝ) / Real.log (N : ℝ)
  -- helper: `log ⌊N^α⌋ / log N → α` for `α > 0`
  have hlim_pow : ∀ α : ℝ, 0 < α →
      Tendsto (fun N : ℕ => Real.log ((⌊(N : ℝ) ^ α⌋₊ : ℕ) : ℝ) / Real.log (N : ℝ)) atTop (𝓝 α) := by
    intro α hα
    have hlogN : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h2div : Tendsto (fun N : ℕ => Real.log 2 / Real.log (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogN
    have hlo : Tendsto (fun N : ℕ => α - Real.log 2 / Real.log (N : ℝ)) atTop (𝓝 α) := by
      simpa using tendsto_const_nhds.sub h2div
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    · have hev1 : ∀ᶠ N : ℕ in atTop, 2 ≤ (N : ℝ) ^ α :=
        ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
      have hev2 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop 2)
      filter_upwards [hev1, hev2] with N hNa hN2
      have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
      have hfl_ge : (N : ℝ) ^ α / 2 ≤ (⌊(N : ℝ) ^ α⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one ((N : ℝ) ^ α)
        linarith
      have hfl_pos : (0 : ℝ) < (⌊(N : ℝ) ^ α⌋₊ : ℝ) := by linarith
      have hlog_ge : Real.log ((N : ℝ) ^ α / 2) ≤ Real.log ((⌊(N : ℝ) ^ α⌋₊ : ℝ)) :=
        Real.log_le_log (by positivity) hfl_ge
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by linarith)] at hlog_ge
      rw [le_div_iff₀ hlogpos, sub_mul, div_mul_cancel₀ _ hlogpos.ne']
      exact hlog_ge
    · have hev1 : ∀ᶠ N : ℕ in atTop, 1 ≤ (N : ℝ) ^ α :=
        ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
      have hev2 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop 2)
      filter_upwards [hev1, hev2] with N hNa hN2
      have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
      have hfl_pos : (0 : ℝ) < (⌊(N : ℝ) ^ α⌋₊ : ℝ) := by
        have : 1 ≤ ⌊(N : ℝ) ^ α⌋₊ := (Nat.one_le_floor_iff _).2 hNa
        exact_mod_cast (by omega : 0 < ⌊(N : ℝ) ^ α⌋₊)
      have hlog_le : Real.log ((⌊(N : ℝ) ^ α⌋₊ : ℝ)) ≤ Real.log ((N : ℝ) ^ α) :=
        Real.log_le_log hfl_pos (Nat.floor_le (by positivity))
      rw [Real.log_rpow (by linarith)] at hlog_le
      rwa [div_le_iff₀ hlogpos]
  have hx_lim : Tendsto xN atTop (𝓝 (1 - ε / 2)) := hlim_pow (1 - ε / 2) (by linarith)
  have hy_lim : Tendsto yN atTop (𝓝 (ε / 2)) := hlim_pow (ε / 2) (by positivity)
  have hval_lim : Tendsto (fun N => (2 * xN N + yN N) ^ 2 / (4 * xN N)) atTop
      (𝓝 ((2 * (1 - ε / 2) + ε / 2) ^ 2 / (4 * (1 - ε / 2)))) :=
    (((hx_lim.const_mul 2).add hy_lim).pow 2).div (hx_lim.const_mul 4) (by linarith)
  have hval_eq : (2 * (1 - ε / 2) + ε / 2) ^ 2 / (4 * (1 - ε / 2)) = 1 + ε ^ 2 / (16 - 8 * ε) := by
    have h1 : 16 - 8 * ε ≠ 0 := by linarith
    have h2 : 2 - ε ≠ 0 := by linarith
    have h3 : 4 * (1 - ε / 2) = 2 * (2 - ε) := by ring
    rw [show 16 - 8 * ε = 8 * (2 - ε) by ring, h3]; field_simp; ring
  rw [hval_eq] at hval_lim
  -- eventually `(2 xN + yN)² / (4 xN) ≤ e + δ/2`
  have hev_le : ∀ᶠ N : ℕ in atTop, (2 * xN N + yN N) ^ 2 / (4 * xN N) ≤ e + δ / 2 := by
    have h1 : ∀ᶠ N : ℕ in atTop, max D₀ 2 ≤ (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max D₀ 2))
    have h2 : ∀ᶠ N : ℕ in atTop, 0 < yN N :=
      hy_lim.eventually (Ioi_mem_nhds (by positivity : 0 < ε / 2))
    have h3 : ∀ᶠ N : ℕ in atTop, yN N < xN N :=
      (hx_lim.sub hy_lim).eventually (Ioi_mem_nhds (by linarith : 0 < (1 - ε / 2) - ε / 2)) |>.mono
        fun _ h => sub_pos.1 h
    have h4 : ∀ᶠ N : ℕ in atTop, 1 ≤ (N : ℝ) ^ (ε / 2) :=
      ((tendsto_rpow_atTop (by positivity : 0 < ε / 2)).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop 1)
    have h5 : ∀ᶠ N : ℕ in atTop, 1 ≤ (N : ℝ) ^ (1 - ε / 2) :=
      ((tendsto_rpow_atTop (by linarith : 0 < 1 - ε / 2)).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop 1)
    filter_upwards [h1, h2, h3, h4, h5] with N hND hypos hyx hj1 hi1
    have hND0 : D₀ ≤ (N : ℝ) := (le_max_left _ _).trans hND
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := (le_max_right _ _).trans hND
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    set i : ℕ := ⌊(N : ℝ) ^ (1 - ε / 2)⌋₊
    set j : ℕ := ⌊(N : ℝ) ^ (ε / 2)⌋₊
    have hi_pos : 0 < i := Nat.floor_pos.2 hi1
    have hj_pos : 0 < j := Nat.floor_pos.2 hj1
    set T : Tensor K (Fin 3) := Tensor.mmTensor i j j
    -- local ranks of `mmTensor i j j` are at most `N, N, N^ε`
    have hcard0 : Fintype.card (T.idx 0) = i * j := by
      show Fintype.card ((Fin (if (0 : Fin 3) ∈ s(0, 1) then i else 1) ×
        Fin (if (0 : Fin 3) ∈ s(0, 2) then j else 1)) ×
        Fin (if (0 : Fin 3) ∈ s(1, 2) then j else 1)) = i * j
      simp [Fintype.card_prod]
    have hcard1 : Fintype.card (T.idx 1) = i * j := by
      show Fintype.card ((Fin (if (1 : Fin 3) ∈ s(0, 1) then i else 1) ×
        Fin (if (1 : Fin 3) ∈ s(0, 2) then j else 1)) ×
        Fin (if (1 : Fin 3) ∈ s(1, 2) then j else 1)) = i * j
      simp [Fintype.card_prod]
    have hcard2 : Fintype.card (T.idx 2) = j * j := by
      show Fintype.card ((Fin (if (2 : Fin 3) ∈ s(0, 1) then i else 1) ×
        Fin (if (2 : Fin 3) ∈ s(0, 2) then j else 1)) ×
        Fin (if (2 : Fin 3) ∈ s(1, 2) then j else 1)) = j * j
      simp [Fintype.card_prod]
    have hij_le : (i : ℝ) * (j : ℝ) ≤ (N : ℝ) := by
      calc (i : ℝ) * (j : ℝ) ≤ (N : ℝ) ^ (1 - ε / 2) * (N : ℝ) ^ (ε / 2) :=
            mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
              (Nat.cast_nonneg _) (by positivity)
        _ = (N : ℝ) ^ ((1 - ε / 2) + ε / 2) := (Real.rpow_add (by linarith) _ _).symm
        _ = (N : ℝ) := by rw [show (1 - ε / 2) + ε / 2 = 1 by ring, Real.rpow_one]
    have hjj_le : (j : ℝ) * (j : ℝ) ≤ (N : ℝ) ^ ε := by
      calc (j : ℝ) * (j : ℝ) ≤ (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) :=
            mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
              (Nat.cast_nonneg _) (by positivity)
        _ = (N : ℝ) ^ (ε / 2 + ε / 2) := (Real.rpow_add (by linarith) _ _).symm
        _ = (N : ℝ) ^ ε := by rw [show ε / 2 + ε / 2 = ε by ring]
    have hlr0 : (T.localRank 0 : ℝ) ≤ (N : ℝ) := by
      have h1 : (T.localRank 0 : ℝ) ≤ (Fintype.card (T.idx 0) : ℝ) := by
        exact_mod_cast localRank_le_card_idx T 0
      rw [hcard0, Nat.cast_mul] at h1; exact h1.trans hij_le
    have hlr1 : (T.localRank 1 : ℝ) ≤ (N : ℝ) := by
      have h1 : (T.localRank 1 : ℝ) ≤ (Fintype.card (T.idx 1) : ℝ) := by
        exact_mod_cast localRank_le_card_idx T 1
      rw [hcard1, Nat.cast_mul] at h1; exact h1.trans hij_le
    have hlr2 : (T.localRank 2 : ℝ) ≤ (N : ℝ) ^ ε := by
      have h1 : (T.localRank 2 : ℝ) ≤ (Fintype.card (T.idx 2) : ℝ) := by
        exact_mod_cast localRank_le_card_idx T 2
      rw [hcard2, Nat.cast_mul] at h1; exact h1.trans hjj_le
    have hup : T.asymptoticRank ≤ (N : ℝ) ^ (e + δ / 2) := hD₀ (N : ℝ) hND0 T hlr0 hlr1 hlr2
    have hlo : Real.exp (PartII.ω (Real.log i) (Real.log j) (Real.log j)) ≤ T.asymptoticRank :=
      hrect i j j hi_pos hj_pos hj_pos
    have hlog_le : PartII.ω (Real.log i) (Real.log j) (Real.log j) ≤ (e + δ / 2) * Real.log (N : ℝ) := by
      have h1 : Real.exp (PartII.ω (Real.log i) (Real.log j) (Real.log j)) ≤
          Real.exp ((e + δ / 2) * Real.log (N : ℝ)) := by
        rw [Real.rpow_def_of_pos (by linarith), mul_comm] at hup
        exact hlo.trans hup
      exact Real.exp_le_exp.1 h1
    have hlogj_pos : 0 < Real.log (j : ℝ) := by
      have : 0 < yN N * Real.log (N : ℝ) := mul_pos hypos hlogN
      rwa [show yN N * Real.log (N : ℝ) = Real.log (j : ℝ) from div_mul_cancel₀ _ hlogN.ne'] at this
    have hlogji : Real.log (j : ℝ) < Real.log (i : ℝ) := by
      have : yN N * Real.log (N : ℝ) < xN N * Real.log (N : ℝ) := mul_lt_mul_of_pos_right hyx hlogN
      rwa [show yN N * Real.log (N : ℝ) = Real.log (j : ℝ) from div_mul_cancel₀ _ hlogN.ne',
           show xN N * Real.log (N : ℝ) = Real.log (i : ℝ) from div_mul_cancel₀ _ hlogN.ne'] at this
    rw [omega_eq_of_two_equal hlogj_pos hlogji] at hlog_le
    rw [← div_le_iff₀ hlogN] at hlog_le
    have hhom : (2 * Real.log (i : ℝ) + Real.log (j : ℝ)) ^ 2 / (4 * Real.log (i : ℝ)) / Real.log (N : ℝ) =
        (2 * xN N + yN N) ^ 2 / (4 * xN N) := by
      have hx_eq : xN N = Real.log (i : ℝ) / Real.log (N : ℝ) := rfl
      have hy_eq : yN N = Real.log (j : ℝ) / Real.log (N : ℝ) := rfl
      rw [hx_eq, hy_eq]
      have hli0 : Real.log (i : ℝ) ≠ 0 := (hlogj_pos.trans hlogji).ne'
      have hlN0 : Real.log (N : ℝ) ≠ 0 := hlogN.ne'
      field_simp
    rwa [← hhom]
  have hlim_le : 1 + ε ^ 2 / (16 - 8 * ε) ≤ e + δ / 2 := le_of_tendsto hval_lim hev_le
  linarith

/-- **Corollary 7.7 (`cor:eps`, combined)**: assuming `(H1)` (at `K` and `AlgebraicClosure K`),
`(H2)`, `(H3)`, `(H5)`, `(H6)`, `(H9)`, `(H10)` and `H_rect K` (`(H13)`), for `0 < ε ≤ g₀/3`,
`1 + ε² / (16 - 8 ε) ≤ e(ε) ≤ 1 + (3 / (4 g₀)) ε²`. -/
theorem cor77_eps (K : Type u) [Field K] (hcalc : H_calc K)
    (hcalcK : H_calc (AlgebraicClosure K)) (hlim : H_limits K)
    (hfield : H_field K (AlgebraicClosure K)) (hgeod : H_geod K) (hcat : H_cat K)
    (hpatch : H_patch K) (htri : H_tripod (AlgebraicClosure K)) (hrect : H_rect K)
    {ε : ℝ} (hε0 : 0 < ε) (hεle : ε ≤ g0 / 3) :
    1 + ε ^ 2 / (16 - 8 * ε) ≤ worstExpEps K ε ∧
      worstExpEps K ε ≤ 1 + (3 / (4 * g0)) * ε ^ 2 :=
  ⟨cor77_eps_lower K hrect hε0 (lt_of_le_of_lt hεle (by linarith [g0_lt_one])),
   cor77_eps_upper K hcalc hcalcK hlim hfield hgeod hcat hpatch htri hε0 hεle⟩

/-- **Proposition 7.8, third bound on `worstExpEps` (`e(ε)`)**: assuming `(H1)` (at `K` and
`AlgebraicClosure K`), `(H2)`, `(H3)`, `(H5)`, `(H6)`, `(H9)` and `(H10)`, there exist absolute
`ε₀ > 0` and `C > 0` such that `e(ε) ≤ 1 + (5/16 + C √ε) ε²` for all `0 < ε ≤ ε₀`. -/
theorem prop78_corner_exp :
    ∃ (ε₀ C : ℝ), 0 < ε₀ ∧ 0 < C ∧
      ∀ (K : Type u) [Field K], H_calc K → H_calc (AlgebraicClosure K) → H_limits K →
        H_field K (AlgebraicClosure K) → H_geod K → H_cat K → H_patch K →
        H_tripod (AlgebraicClosure K) →
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          worstExpEps K ε ≤ 1 + (5 / 16 + C * Real.sqrt ε) * ε ^ 2 := by
  obtain ⟨ε₀, C, hε₀, hC, H⟩ := prop78_corner
  refine ⟨ε₀, C, hε₀, hC, fun K _ hcalc hcalcK hlim hfield hgeod hcat hpatch htri ε hε0 hεle => ?_⟩
  apply csInf_le ⟨1, fun e he => one_le_of_mem_worstExpEpsSet hε0.le he⟩
  intro δ hδ
  refine ⟨1, fun D hD1 T hT0 hT1 hT2 => ?_⟩
  exact (H K hcalc hcalcK hlim hfield hgeod hcat hpatch htri ε hε0 hεle D hD1 T hT0 hT1 hT2).trans
    (Real.rpow_le_rpow_of_exponent_le hD1 (by linarith))

/-! ### Proposition 7.10 (`prop:corner`): exact-rank region near the corner -/

/-- **Proposition 7.10, inner bound**: assuming `(H1)` (at `K` and `AlgebraicClosure K`), `(H2)`,
`(H3)`, `(H5)`, `(H6)`, `(H9)` and `(H10)` (without `H_zhou`), if `a ∈ [0, 1]`, `0 ≤ b ≤ g₀/8`, and
`1 - a ≥ (2 / g₀) b²`, then `(a, b) ∈ ExactRegion K`. -/
theorem prop710_corner_in (K : Type u) [Field K] (hcalc : H_calc K)
    (hcalcK : H_calc (AlgebraicClosure K)) (hlim : H_limits K)
    (hfield : H_field K (AlgebraicClosure K)) (hgeod : H_geod K) (hcat : H_cat K)
    (hpatch : H_patch K) (htri : H_tripod (AlgebraicClosure K))
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb8 : b ≤ g0 / 8)
    (hquad : (2 / g0) * b ^ 2 ≤ 1 - a) :
    (a, b) ∈ ExactRegion K := by
  have hb1 : b ≤ 1 := hb8.trans (by linarith [g0_lt_one])
  refine ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, fun T hD2 hT1 hT2 => ?_⟩
  have hD1 : (1 : ℝ) ≤ (T.localRank 0 : ℝ) := by exact_mod_cast (by omega : 1 ≤ T.localRank 0)
  have hlo : (T.localRank 0 : ℝ) ≤ T.asymptoticRank := localRank_le_asymptoticRank T
  have hup : T.asymptoticRank ≤ (T.localRank 0 : ℝ) := by
    rw [← Real.rpow_one (T.localRank 0 : ℝ)]
    refine asymptoticRank_le_rpow_of_three_site hcalc hgeod hcat ?_ hD1 T le_rfl hT1 hT2
    intro Y _ P hHad x hδ1 p hpseg hpnear
    set R₁ := dist p (x 0)
    set R₂ := dist p (x 1)
    set h := dist p (x 2)
    set d := dist (x 0) (x 1)
    have hd_eq : R₁ + R₂ = d := by
      have := dist_add_of_mem_geodSeg hpseg; rwa [dist_comm (x 0) p] at this
    have hqh := (quadratic_height hcalc hcalcK hlim hfield hgeod hcat hpatch htri P hHad x hpseg hpnear).2
    rw [hδ1] at hqh
    have hqh_R2 : d + (g0 / 4) * h ^ 2 / (R₂ + h) ≤ 1 := by
      have h1 : 0 ≤ 1 / (R₁ + h) := by
        have : 0 ≤ R₁ + h := by linarith [dist_nonneg (x := p) (y := x 0), dist_nonneg (x := p) (y := x 2)]
        positivity
      have h2 : (g0 / 4) * h ^ 2 * (1 / (R₂ + h)) ≤
          (g0 / 4) * h ^ 2 * (1 / (R₁ + h) + 1 / (R₂ + h)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by have := g0_pos; positivity)
      have h3 : (g0 / 4) * h ^ 2 * (1 / (R₂ + h)) = (g0 / 4) * h ^ 2 / (R₂ + h) := by ring
      linarith
    have hneed : b * h ≤ (1 - a) * R₂ + (g0 / 4) * h ^ 2 / (R₂ + h) := by
      rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := x 2)) with hh0 | hhpos
      · have hh0' : h = 0 := hh0.symm
        rw [hh0', mul_zero]
        have : 0 ≤ (1 - a) * R₂ := mul_nonneg (by linarith) dist_nonneg
        have : 0 ≤ (g0 / 4) * (0 : ℝ) ^ 2 / (R₂ + 0) := by simp
        linarith
      · rcases le_or_gt R₂ h with hge | hlt
        · have h1 : (g0 / 4) * h ^ 2 / (2 * h) ≤ (g0 / 4) * h ^ 2 / (R₂ + h) :=
            div_le_div_of_nonneg_left (by have := g0_pos; positivity)
              (by linarith [dist_nonneg (x := p) (y := x 1)]) (by linarith)
          have h2 : (g0 / 4) * h ^ 2 / (2 * h) = (g0 / 8) * h := by field_simp; ring
          have h3 : b * h ≤ (g0 / 8) * h := mul_le_mul_of_nonneg_right hb8 hhpos.le
          have h4 : 0 ≤ (1 - a) * R₂ := mul_nonneg (by linarith) dist_nonneg
          linarith
        · have hR2pos : 0 < R₂ := lt_of_le_of_lt dist_nonneg hlt
          have h1 : (g0 / 4) * h ^ 2 / (2 * R₂) ≤ (g0 / 4) * h ^ 2 / (R₂ + h) :=
            div_le_div_of_nonneg_left (by have := g0_pos; positivity) (by linarith) (by linarith)
          have h2 : (g0 / 4) * h ^ 2 / (2 * R₂) = (g0 / 8) * h ^ 2 / R₂ := by ring
          -- AM-GM: `(1 - a) R₂ + (g₀/8) h² / R₂ ≥ b h` since `(1 - a) (g₀/2) ≥ b²`
          have ham : b * h ≤ (1 - a) * R₂ + (g0 / 8) * h ^ 2 / R₂ := by
            have hbg : b ^ 2 ≤ (1 - a) * g0 / 2 := by
              rw [div_mul_eq_mul_div, div_le_iff₀ g0_pos] at hquad
              linarith
            have h1' : (b * h) ^ 2 ≤ ((1 - a) * R₂ + (g0 / 8) * h ^ 2 / R₂) ^ 2 := by
              have hdiff : ((1 - a) * R₂ + (g0 / 8) * h ^ 2 / R₂) ^ 2 -
                  4 * ((1 - a) * R₂) * ((g0 / 8) * h ^ 2 / R₂) =
                  ((1 - a) * R₂ - (g0 / 8) * h ^ 2 / R₂) ^ 2 := by ring
              have hprod : 4 * ((1 - a) * R₂) * ((g0 / 8) * h ^ 2 / R₂) =
                  ((1 - a) * g0 / 2) * h ^ 2 := by field_simp; ring
              have hsq : b ^ 2 * h ^ 2 ≤ ((1 - a) * g0 / 2) * h ^ 2 :=
                mul_le_mul_of_nonneg_right hbg (sq_nonneg h)
              nlinarith [sq_nonneg ((1 - a) * R₂ - (g0 / 8) * h ^ 2 / R₂)]
            exact le_of_sq_le_sq' (by
              have hnn1 : 0 ≤ (1 - a) * R₂ := mul_nonneg (by linarith) hR2pos.le
              have hnn2 : 0 ≤ (g0 / 8) * h ^ 2 / R₂ := by have := g0_pos; positivity
              linarith) h1'
          linarith
    linarith
  exact le_antisymm hup hlo

/-- **Proposition 7.10 (`prop:corner`, combined)**: near the corner `a → 1`, `(a, b) ∈ ExactRegion K`
whenever `0 ≤ b ≤ g₀/8` and `1 - a ≥ (2 / g₀) b²` (`a ∈ [0, 1]`), and over an infinite field with
`(H4), (H7), (H8), (H11)`, `(a, b) ∉ ExactRegion K` whenever `a, b ∈ (0, 1]` and `a² + b² > 1`
(v2.4's `Euclid.prop_1_1`). -/
theorem prop710_corner (K : Type u) [Field K] (hcalc : H_calc K)
    (hcalcK : H_calc (AlgebraicClosure K)) (hlim : H_limits K)
    (hfield : H_field K (AlgebraicClosure K)) (hgeod : H_geod K) (hcat : H_cat K)
    (hpatch : H_patch K) (htri : H_tripod (AlgebraicClosure K)) :
    (∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ g0 / 8 → (2 / g0) * b ^ 2 ≤ 1 - a →
      (a, b) ∈ ExactRegion K) ∧
    (Infinite K → H_star K → H_euclid K → H_zariski K → H_hull K →
      ∀ a b : ℝ, 0 < a → a ≤ 1 → 0 < b → b ≤ 1 → 1 < a ^ 2 + b ^ 2 →
        (a, b) ∉ ExactRegion K) :=
  ⟨fun _ _ ha0 ha1 hb0 hb8 hq =>
    prop710_corner_in K hcalc hcalcK hlim hfield hgeod hcat hpatch htri ha0 ha1 hb0 hb8 hq,
   fun hinf hstar heuclid hzar hhull a b ha0 ha1 hb0 hb1 hab =>
    (@Euclid.prop_1_1 K _ hinf hcalc hstar hgeod hcat heuclid hzar hhull a b ha0 ha1 hb0 hb1 hab).2⟩

end CapsetPaper.PartI.QH
