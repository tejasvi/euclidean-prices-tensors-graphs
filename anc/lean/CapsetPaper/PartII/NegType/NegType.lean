module

public import CapsetPaper.PartII.NegType.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Order.Compact

/-!
# Theorem 8.18: prices of negative type and `SDP(G)` (proof)

Self-contained proof of Theorem 8.18 without Sion's minimax theorem or Hahn–Banach separation:
* `psd_gram_factor`: any real symmetric positive semidefinite matrix `M : Matrix V V ℝ` factors as
  `M u v = ∑ k, x u k * x v k` (`Matrix.IsHermitian.spectral_theorem` + `PosSemidef.eigenvalues_nonneg`).
* `schoenberg_finite`: any pseudometric `d` of negative type embeds as `d u v = ∑ k, (x u k - x v k)²`
  on `V → ℝ` (applying `psd_gram_factor` to `G_{u,v} = (d(u,v₀) + d(v,v₀) - d(u,v)) / 2`).
* `smallest_ball_cq`: minimizing `f(c) = max_u ‖x_u - c‖²` on a compact box gives a global minimizer
  `c*` of radius `R`; minimizing `‖∑_u λ_u x_u - c*‖²` over the compact simplex on tight points
  `S = {u : ‖x_u - c*‖² = R²}` forces the minimum to be `0` (otherwise nudging `c*` toward `p`
  strictly shrinks `f`), giving `4 R² ≤ Cq d`.
* `negType_edgeSum_le_SDP`: normalizing `y_u = (x_u - c*) / R` (`‖y_u‖ ≤ 1`), lifting the Gram
  matrix to diagonal `1` via `psd_gram_factor` gives unit vectors `z : V → V → ℝ` with
  `edgeSum G d ≤ 4 R² · sdpVal G z ≤ Cq d · SDP G`.
* `SDP_le_eig` & `theorem_8_18`: spectral decomposition of `G.adjMatrix ℝ` gives
  `xᵀ A_G x ≥ λ_min(G) ‖x‖²` on each coordinate of the unit vectors, yielding
  `SDP(G) ≤ |E|/2 - (n/4) λ_min(G) = (|E|/2)(1 - λ_min(G)/r)`.
-/

@[expose] public section

namespace CapsetPaper.PartII.NegType

open Finset Matrix CapsetPaper CapsetPaper.PartII CapsetPaper.PartII.Colour

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Spectral Gram factorization for real PSD matrices -/

/-- Every real symmetric positive semidefinite matrix `M : Matrix V V ℝ` admits a Gram
factorization `M u v = ∑ k : V, B u k * B v k`. -/
theorem psd_gram_factor {M : Matrix V V ℝ} (hM : M.PosSemidef) :
    ∃ B : V → V → ℝ, ∀ u v : V, M u v = ∑ k : V, B u k * B v k := by
  have hH : M.IsHermitian := hM.1
  let U : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ)
  let lam : V → ℝ := hH.eigenvalues
  have hlam : ∀ k, 0 ≤ lam k := fun k => hM.eigenvalues_nonneg k
  refine ⟨fun u k => U u k * Real.sqrt (lam k), fun u v => ?_⟩
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hent := congrFun (congrFun hspec u) v
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, star_trivial, Function.comp_apply, RCLike.ofReal_real_eq_id,
    id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hent
  rw [hent]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsq : Real.sqrt (lam k) * Real.sqrt (lam k) = lam k := Real.mul_self_sqrt (hlam k)
  change U u k * lam k * U v k = U u k * Real.sqrt (lam k) * (U v k * Real.sqrt (lam k))
  calc U u k * lam k * U v k = U u k * (Real.sqrt (lam k) * Real.sqrt (lam k)) * U v k := by rw [hsq]
    _ = U u k * Real.sqrt (lam k) * (U v k * Real.sqrt (lam k)) := by ring

/-! ## Finite Schoenberg theorem -/

/-- Every pseudometric `d` of negative type on a finite type `V` admits an embedding `x : V → V → ℝ`
such that `d u v = ∑ k, (x u k - x v k)²`. -/
theorem schoenberg_finite {d : V → V → ℝ} (hd : IsPseudometric d) (hnt : IsNegType d) :
    ∃ x : V → V → ℝ, ∀ u v : V, d u v = ∑ k : V, (x u k - x v k) ^ 2 := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · exact ⟨fun _ _ => 0, fun u => isEmptyElim u⟩
  · obtain ⟨v₀⟩ := hNE
    let M : Matrix V V ℝ := Matrix.of fun u v => (d u v₀ + d v v₀ - d u v) / 2
    have hH : M.IsHermitian := by
      ext u v
      simp only [Matrix.conjTranspose_apply, star_trivial, M, Matrix.of_apply, hd.symm v u]
      ring
    have hPSD : M.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hH, fun c => ?_⟩
      let a : V → ℝ := fun u => if u = v₀ then -(∑ w ∈ Finset.univ.erase v₀, c w) else c u
      have hasum : ∑ u : V, a u = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
        have hrest : ∑ w ∈ Finset.univ.erase v₀, a w = ∑ w ∈ Finset.univ.erase v₀, c w :=
          Finset.sum_congr rfl fun w hw => by simp [a, (Finset.mem_erase.mp hw).1]
        rw [hrest]; simp [a]
      have hle := hnt a hasum
      have hquad : ∑ u : V, ∑ v : V, a u * a v * d u v =
          -2 * (star c ⬝ᵥ (M *ᵥ c)) := by
        have hS : ∑ u : V, c u * d u v₀ = ∑ u ∈ Finset.univ.erase v₀, c u * d u v₀ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), hd.self_eq_zero, mul_zero, zero_add]
        have hC : ∑ u : V, a u * d u v₀ = ∑ u : V, c u * d u v₀ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), hd.self_eq_zero, mul_zero, zero_add, hS]
          exact Finset.sum_congr rfl fun u hu => by simp [a, (Finset.mem_erase.mp hu).1]
        have hC2 : ∑ u : V, a u * d v₀ u = ∑ u : V, c u * d u v₀ := by
          simpa only [hd.symm v₀] using hC
        have hLHS : ∑ u : V, ∑ v : V, a u * a v * d u v =
            ∑ u ∈ Finset.univ.erase v₀, ∑ v ∈ Finset.univ.erase v₀, c u * c v * d u v -
              2 * (∑ u ∈ Finset.univ.erase v₀, c u) * (∑ u ∈ Finset.univ.erase v₀, c u * d u v₀) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
          have ht1 : ∑ v : V, a v₀ * a v * d v₀ v = a v₀ * ∑ v : V, a v * d v₀ v := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
          rw [ht1, hC2, hS]
          have ht2 : ∑ u ∈ Finset.univ.erase v₀, ∑ v : V, a u * a v * d u v =
              ∑ u ∈ Finset.univ.erase v₀, (a u * a v₀ * d u v₀ +
                ∑ v ∈ Finset.univ.erase v₀, c u * c v * d u v) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
            congr 1
            refine Finset.sum_congr rfl fun v hv => by
              simp [a, (Finset.mem_erase.mp hu).1, (Finset.mem_erase.mp hv).1]
          rw [ht2, Finset.sum_add_distrib]
          have ht3 : ∑ u ∈ Finset.univ.erase v₀, a u * a v₀ * d u v₀ =
              a v₀ * ∑ u ∈ Finset.univ.erase v₀, c u * d u v₀ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u hu => by simp [a, (Finset.mem_erase.mp hu).1]; ring
          rw [ht3]
          simp only [a, ↓reduceIte]; ring
        have hRHS : -2 * (star c ⬝ᵥ (M *ᵥ c)) =
            ∑ u ∈ Finset.univ.erase v₀, ∑ v ∈ Finset.univ.erase v₀, c u * c v * d u v -
              2 * (∑ u ∈ Finset.univ.erase v₀, c u) * (∑ u ∈ Finset.univ.erase v₀, c u * d u v₀) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, M, Matrix.of_apply]
          have hzero : ∀ u v : V, (u = v₀ ∨ v = v₀) → d u v₀ + d v v₀ - d u v = 0 := by
            rintro u v (hu | hv)
            · rw [hu, hd.self_eq_zero, hd.symm v₀ v]; ring
            · rw [hv, hd.self_eq_zero]; ring
          have hfilt : ∑ u : V, c u * ∑ v : V, (d u v₀ + d v v₀ - d u v) / 2 * c v =
              ∑ u ∈ Finset.univ.erase v₀, ∑ v ∈ Finset.univ.erase v₀,
                c u * c v * ((d u v₀ + d v v₀ - d u v) / 2) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
            have h0 : c v₀ * ∑ v : V, (d v₀ v₀ + d v v₀ - d v₀ v) / 2 * c v = 0 := by
              have : ∑ v : V, (d v₀ v₀ + d v v₀ - d v₀ v) / 2 * c v = 0 :=
                Finset.sum_eq_zero fun v _ => by rw [hzero v₀ v (Or.inl rfl)]; ring
              rw [this, mul_zero]
            rw [h0, zero_add]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), hzero u v₀ (Or.inr rfl),
              zero_div, zero_mul, zero_add, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by ring
          rw [hfilt, Finset.mul_sum]
          trans ∑ u ∈ Finset.univ.erase v₀, ∑ v ∈ Finset.univ.erase v₀,
              (c u * c v * d u v - c u * c v * d u v₀ - c u * c v * d v v₀)
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
          · simp_rw [Finset.sum_sub_distrib]
            have hA : ∑ u ∈ Finset.univ.erase v₀, ∑ v ∈ Finset.univ.erase v₀, c u * c v * d u v₀ =
                (∑ u ∈ Finset.univ.erase v₀, c u * d u v₀) * (∑ v ∈ Finset.univ.erase v₀, c v) := by
              rw [Finset.sum_mul_sum]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
            have hB : ∑ u ∈ Finset.univ.erase v₀, ∑ v ∈ Finset.univ.erase v₀, c u * c v * d v v₀ =
                (∑ u ∈ Finset.univ.erase v₀, c u) * (∑ v ∈ Finset.univ.erase v₀, c v * d v v₀) := by
              rw [Finset.sum_mul_sum]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
            rw [hA, hB]; ring
        rw [hLHS, hRHS]
      linarith
    obtain ⟨x, hx⟩ := psd_gram_factor hPSD
    refine ⟨x, fun u v => ?_⟩
    have huu := hx u u
    have hvv := hx v v
    have huv := hx u v
    simp only [M, Matrix.of_apply, hd.self_eq_zero] at huu hvv huv
    have hexp : ∑ k : V, (x u k - x v k) ^ 2 =
        (∑ k : V, x u k * x u k) + (∑ k : V, x v k * x v k) - 2 * (∑ k : V, x u k * x v k) := by
      have : ∀ k, (x u k - x v k) ^ 2 = x u k * x u k + x v k * x v k - 2 * (x u k * x v k) :=
        fun _ => by ring
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, ← huu, ← hvv, ← huv]
    ring

/-! ## Smallest enclosing ball: `4 R² ≤ C(d)` -/

/-- Squared Euclidean distance on `V → ℝ`. -/
def sqDist (a b : V → ℝ) : ℝ := ∑ i : V, (a i - b i) ^ 2

omit [DecidableEq V] in
theorem sqDist_nonneg (a b : V → ℝ) : 0 ≤ sqDist a b :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- For any finite point set `x : V → (V → ℝ)` (`Nonempty V`), there exist a centre `c* : V → ℝ`
and radius squared `R2 ≥ 0` such that `sqDist (x u) c* ≤ R2` for every `u`, and `4 R2 ≤ Cq d`
where `d u v = sqDist (x u) (x v)`. -/
theorem smallest_ball_cq [Nonempty V] (x : V → V → ℝ) :
    ∃ (c : V → ℝ) (R2 : ℝ), 0 ≤ R2 ∧ (∀ u : V, sqDist (x u) c ≤ R2) ∧
      4 * R2 ≤ Cq (fun u v => sqDist (x u) (x v)) := by
  let f : (V → ℝ) → ℝ := fun c => Finset.univ.sup' Finset.univ_nonempty (fun u => sqDist (x u) c)
  have hf_cont : Continuous f := by
    refine Continuous.finset_sup'_apply Finset.univ_nonempty fun u _ => ?_
    unfold sqDist
    exact continuous_finsetSum _ fun i _ => ((continuous_const.sub (continuous_apply i)).pow 2)
  let M0 : ℝ := 1 + ∑ u : V, ∑ i : V, |x u i| + ∑ u : V, sqDist (x u) 0
  have hM0 : 0 ≤ M0 := by
    dsimp only [M0]
    have h1 : 0 ≤ ∑ u : V, ∑ i : V, |x u i| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ u : V, sqDist (x u) 0 := Finset.sum_nonneg fun _ _ => sqDist_nonneg _ _
    linarith
  let box : Set (V → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-M0) M0
  have hbox_cpt : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have h0_mem : (0 : V → ℝ) ∈ box := fun _ _ => ⟨by simp [hM0], by simp [hM0]⟩
  obtain ⟨c, hc_mem, hc_min⟩ := hbox_cpt.exists_isMinOn ⟨0, h0_mem⟩ hf_cont.continuousOn
  have hc_global : ∀ c' : V → ℝ, f c ≤ f c' := by
    intro c'
    by_cases hmem : c' ∈ box
    · exact hc_min hmem
    · have hf0 : f c ≤ f 0 := hc_min h0_mem
      have hout : ∃ i : V, M0 < |c' i| := by
        by_contra hall; push Not at hall
        apply hmem; intro i _; exact abs_le.mp (hall i)
      obtain ⟨i, hi⟩ := hout
      obtain ⟨u₀⟩ := ‹Nonempty V›
      have hxui : |x u₀ i| ≤ ∑ u : V, ∑ j : V, |x u j| := by
        have h1 : |x u₀ i| ≤ ∑ j : V, |x u₀ j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (x u₀ j)) (Finset.mem_univ i)
        have h2 : ∑ j : V, |x u₀ j| ≤ ∑ u : V, ∑ j : V, |x u j| :=
          Finset.single_le_sum (f := fun u => ∑ j : V, |x u j|)
            (fun u _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ u₀)
        linarith
      have hf0_le : f 0 ≤ ∑ u : V, sqDist (x u) 0 := by
        refine Finset.sup'_le _ _ fun u _ =>
          Finset.single_le_sum (fun w _ => sqDist_nonneg (x w) 0) (Finset.mem_univ u)
      have hgap : 1 + ∑ u : V, sqDist (x u) 0 < |x u₀ i - c' i| := by
        have htri : |c' i| - |x u₀ i| ≤ |x u₀ i - c' i| := by
          have := abs_sub_abs_le_abs_sub (c' i) (x u₀ i)
          rwa [abs_sub_comm] at this
        dsimp only [M0] at hi; linarith
      have hsq_gt : f 0 < sqDist (x u₀) c' := by
        have h1 : (x u₀ i - c' i) ^ 2 ≤ sqDist (x u₀) c' :=
          Finset.single_le_sum (fun j _ => sq_nonneg (x u₀ j - c' j)) (Finset.mem_univ i)
        have h2 : |x u₀ i - c' i| ^ 2 = (x u₀ i - c' i) ^ 2 := sq_abs _
        have hsum_nn : 0 ≤ ∑ u : V, sqDist (x u) 0 := Finset.sum_nonneg fun _ _ => sqDist_nonneg _ _
        nlinarith
      have hle_fc' : sqDist (x u₀) c' ≤ f c' := Finset.le_sup' (fun u => sqDist (x u) c') (Finset.mem_univ u₀)
      linarith
  let R2 : ℝ := f c
  have hR2_le : ∀ u : V, sqDist (x u) c ≤ R2 := fun u =>
    Finset.le_sup' (fun u => sqDist (x u) c) (Finset.mem_univ u)
  have hR2_nn : 0 ≤ R2 := by
    obtain ⟨u₀⟩ := ‹Nonempty V›
    exact le_trans (sqDist_nonneg (x u₀) c) (hR2_le u₀)
  let S : Finset V := Finset.univ.filter (fun u => sqDist (x u) c = R2)
  have hS_ne : S.Nonempty := by
    obtain ⟨u₀, -, hu₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun u => sqDist (x u) c)
    exact ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀.symm⟩⟩
  let Δ : Set (V → ℝ) := {w | w ∈ probVec V ∧ ∀ u, u ∉ S → w u = 0}
  have hΔ_ne : Δ.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hS_ne
    refine ⟨fun u => if u = u₀ then 1 else 0, ⟨⟨fun u => by dsimp only; split_ifs <;> norm_num, by simp⟩,
      fun u hu => ite_eq_right (fun (h : u = u₀) => hu (h ▸ hu₀))⟩⟩
  have hΔ_sub : Δ ⊆ Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1 := fun w ⟨hw, _⟩ u _ =>
    ⟨hw.1 u, probVec_le_one hw u⟩
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed (⋂ u : V, {w : V → ℝ | 0 ≤ w u}) :=
      isClosed_iInter fun u => isClosed_le continuous_const (continuous_apply u)
    have h2 : IsClosed {w : V → ℝ | ∑ u : V, w u = 1} :=
      isClosed_eq (continuous_finsetSum _ fun u _ => continuous_apply u) continuous_const
    have h3 : IsClosed (⋂ u : V, ⋂ (_ : u ∉ S), {w : V → ℝ | w u = 0}) :=
      isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_eq (continuous_apply u) continuous_const
    have heq : Δ = (⋂ u : V, {w : V → ℝ | 0 ≤ w u}) ∩ {w : V → ℝ | ∑ u : V, w u = 1} ∩
        (⋂ u : V, ⋂ (_ : u ∉ S), {w : V → ℝ | w u = 0}) := by
      ext w; simp [Δ, probVec, and_assoc]
    rw [heq]; exact (h1.inter h2).inter h3
  have hΔ_cpt : IsCompact Δ := (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  let bary : (V → ℝ) → (V → ℝ) := fun w i => ∑ u : V, w u * x u i
  let g : (V → ℝ) → ℝ := fun w => sqDist (bary w) c
  have hg_cont : Continuous g := by
    unfold g sqDist bary
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_finsetSum _ fun u _ => (continuous_apply u).mul continuous_const).sub continuous_const).pow 2
  obtain ⟨w, hw_mem, hw_min⟩ := hΔ_cpt.exists_isMinOn hΔ_ne hg_cont.continuousOn
  have hgw0 : g w = 0 := by
    by_contra hne
    have hpos : 0 < g w := lt_of_le_of_ne (sqDist_nonneg _ _) (Ne.symm hne)
    let p : V → ℝ := bary w
    let dir : V → ℝ := fun i => p i - c i
    have hdir2 : ∑ i : V, (dir i) ^ 2 = g w := rfl
    have hinner : ∀ u ∈ S, g w ≤ ∑ i : V, dir i * (x u i - c i) := by
      intro u hu
      have hge0 : 0 ≤ ∑ i : V, dir i * (x u i - p i) := by
        by_contra hlt; push Not at hlt
        set A : ℝ := ∑ i : V, dir i * (x u i - p i)
        set B : ℝ := sqDist (x u) p
        let t : ℝ := min 1 (-A / (B + 1))
        have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith [sqDist_nonneg (x u) p]))
        have ht_le1 : t ≤ 1 := min_le_left _ _
        let wt : V → ℝ := fun v => (1 - t) * w v + t * (if v = u then 1 else 0)
        have hwt_mem : wt ∈ Δ := by
          refine ⟨⟨fun v => by
            dsimp only [wt]
            have hwv := hw_mem.1.1 v
            have h1t : 0 ≤ 1 - t := by linarith
            split_ifs <;> nlinarith, ?_⟩,
            fun v hv => by
              dsimp only [wt]
              rw [hw_mem.2 v hv, ite_eq_right (fun (h : v = u) => hv (h ▸ hu))]
              ring⟩
          simp only [wt, Finset.sum_add_distrib, ← Finset.mul_sum, hw_mem.1.2,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        have hbary_t : ∀ i, bary wt i - c i = dir i + t * (x u i - p i) := by
          intro i
          simp only [bary, wt, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
            ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          dsimp only [dir, p, bary]; ring
        have hgt : g wt = g w + 2 * t * A + t ^ 2 * B := by
          dsimp only [g, sqDist, A, B]
          simp_rw [hbary_t, show ∀ i, (dir i + t * (x u i - p i)) ^ 2 =
            (dir i) ^ 2 + 2 * t * (dir i * (x u i - p i)) + t ^ 2 * (x u i - p i) ^ 2 by intro i; ring,
            Finset.sum_add_distrib, ← Finset.mul_sum]
          rfl
        have ht_bound : t * B ≤ -A := by
          have ht2 : t ≤ -A / (B + 1) := min_le_right _ _
          have hBp : 0 < B + 1 := by linarith [sqDist_nonneg (x u) p]
          have h1 : t * (B + 1) ≤ -A := (le_div_iff₀ hBp).mp ht2
          nlinarith [sqDist_nonneg (x u) p]
        have hlt_gw : g wt < g w := by nlinarith
        have hmin_wt : g w ≤ g wt := hw_min hwt_mem
        linarith
      have hsplit : ∑ i : V, dir i * (x u i - c i) =
          (∑ i : V, dir i * (x u i - p i)) + ∑ i : V, (dir i) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by dsimp only [dir]; ring
      linarith
    let slack : ℝ :=
      if h : (Finset.univ \ S).Nonempty then
        (Finset.univ \ S).inf' h (fun u => R2 - sqDist (x u) c)
      else 1
    have hslack_pos : 0 < slack := by
      dsimp only [slack]
      split_ifs with hne'
      · rw [Finset.lt_inf'_iff]
        intro u hu
        have hnotS : u ∉ S := (Finset.mem_sdiff.mp hu).2
        have hneR : sqDist (x u) c ≠ R2 := fun h => hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact sub_pos.mpr (lt_of_le_of_ne (hR2_le u) hneR)
      · norm_num
    let L : ℝ := 1 + ∑ u : V, (2 * ∑ i : V, |dir i * (x u i - c i)| + g w)
    have hL_pos : 0 < L := by
      dsimp only [L]
      have h1 : 0 ≤ ∑ u : V, (2 * ∑ i : V, |dir i * (x u i - c i)| + g w) :=
        Finset.sum_nonneg fun u _ => by
          have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (dir i * (x u i - c i))
          linarith
      linarith
    let ε : ℝ := min (1 / 2) (slack / (2 * L))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hslack_pos (by linarith))
    have hε_le : ε ≤ 1 / 2 := min_le_left _ _
    have hε_sl : ε * L ≤ slack / 2 := by
      have h1 : ε ≤ slack / (2 * L) := min_le_right _ _
      have h2 := (le_div_iff₀ (by linarith : 0 < 2 * L)).mp h1
      linarith
    let c' : V → ℝ := fun i => c i + ε * dir i
    have hfc'_lt : f c' < R2 := by
      rw [Finset.sup'_lt_iff]
      intro u _
      have hexp : sqDist (x u) c' =
          sqDist (x u) c - 2 * ε * (∑ i : V, dir i * (x u i - c i)) + ε ^ 2 * g w := by
        dsimp only [sqDist, c']
        have : ∀ i, (x u i - (c i + ε * dir i)) ^ 2 =
            (x u i - c i) ^ 2 - 2 * ε * (dir i * (x u i - c i)) + ε ^ 2 * (dir i) ^ 2 :=
          fun _ => by ring
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hdir2]
      by_cases huS : u ∈ S
      · have heqR : sqDist (x u) c = R2 := (Finset.mem_filter.mp huS).2
        have hin := hinner u huS
        have hstep1 : ε ^ 2 * g w ≤ (1 / 2) * ε * g w := by
          have hε2 : ε ^ 2 ≤ (1 / 2) * ε := by nlinarith
          exact mul_le_mul_of_nonneg_right hε2 hpos.le
        have hstep2 : 2 * ε * g w ≤ 2 * ε * ∑ i : V, dir i * (x u i - c i) := by nlinarith
        rw [hexp, heqR]
        nlinarith
      · have hsl_le : slack ≤ R2 - sqDist (x u) c := by
          have hu_sdiff : u ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huS⟩
          dsimp only [slack]
          rw [dite_eq_left ⟨u, hu_sdiff⟩]
          exact Finset.inf'_le (fun v => R2 - sqDist (x v) c) hu_sdiff
        have hterm_le : 2 * ∑ i : V, |dir i * (x u i - c i)| + g w ≤ L := by
          have h1 : 2 * ∑ i : V, |dir i * (x u i - c i)| + g w ≤
              ∑ v : V, (2 * ∑ i : V, |dir i * (x v i - c i)| + g w) :=
            Finset.single_le_sum (f := fun v => 2 * ∑ i : V, |dir i * (x v i - c i)| + g w)
              (fun v _ => by
                have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (dir i * (x v i - c i))
                linarith) (Finset.mem_univ u)
          dsimp only [L]; linarith
        have habs_le : -(∑ i : V, dir i * (x u i - c i)) ≤ ∑ i : V, |dir i * (x u i - c i)| := by
          calc -(∑ i : V, dir i * (x u i - c i))
              = ∑ i : V, -(dir i * (x u i - c i)) := by rw [Finset.sum_neg_distrib]
            _ ≤ ∑ i : V, |dir i * (x u i - c i)| :=
                Finset.sum_le_sum fun i _ => neg_le_abs _
        have hε2_le : ε ^ 2 * g w ≤ ε * g w := by
          have hε2 : ε ^ 2 ≤ ε := by nlinarith
          exact mul_le_mul_of_nonneg_right hε2 hpos.le
        have h1 : -2 * ε * (∑ i : V, dir i * (x u i - c i)) + ε ^ 2 * g w ≤ ε * L := by
          have ha : -2 * ε * (∑ i : V, dir i * (x u i - c i)) ≤
              2 * ε * (∑ i : V, |dir i * (x u i - c i)|) := by nlinarith
          nlinarith
        rw [hexp]
        linarith
    linarith [hc_global c']
  have hbary_eq : ∀ i : V, bary w i = c i := by
    intro i
    have h1 : (bary w i - c i) ^ 2 ≤ g w :=
      Finset.single_le_sum (f := fun j => (bary w j - c j) ^ 2)
        (fun j _ => sq_nonneg (bary w j - c j)) (Finset.mem_univ i)
    have h0 : (bary w i - c i) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hvar : ∑ u : V, ∑ v : V, w u * w v * sqDist (x u) (x v) =
      2 * ∑ u : V, w u * sqDist (x u) c := by
    have hcoord : ∀ i : V, ∑ u : V, ∑ v : V, w u * w v * (x u i - x v i) ^ 2 =
        2 * ∑ u : V, w u * (x u i - c i) ^ 2 := by
      intro i
      have h1 : ∀ u v, w u * w v * (x u i - x v i) ^ 2 =
          w u * w v * (x u i - c i) ^ 2 + w u * w v * (x v i - c i) ^ 2 -
          2 * (w u * (x u i - c i)) * (w v * (x v i - c i)) := fun _ _ => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hA : ∑ u : V, ∑ v : V, w u * w v * (x u i - c i) ^ 2 = ∑ u : V, w u * (x u i - c i) ^ 2 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        calc ∑ v : V, w u * w v * (x u i - c i) ^ 2
            = w u * (x u i - c i) ^ 2 * ∑ v : V, w v := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
          _ = w u * (x u i - c i) ^ 2 := by rw [hw_mem.1.2, mul_one]
      have hB : ∑ u : V, ∑ v : V, w u * w v * (x v i - c i) ^ 2 = ∑ v : V, w v * (x v i - c i) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        calc ∑ u : V, w u * w v * (x v i - c i) ^ 2
            = w v * (x v i - c i) ^ 2 * ∑ u : V, w u := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
          _ = w v * (x v i - c i) ^ 2 := by rw [hw_mem.1.2, mul_one]
      have hC : ∑ u : V, ∑ v : V, 2 * (w u * (x u i - c i)) * (w v * (x v i - c i)) = 0 := by
        have hz : ∑ u : V, w u * (x u i - c i) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_mem.1.2, one_mul]
          exact sub_eq_zero.mpr (hbary_eq i)
        calc ∑ u : V, ∑ v : V, 2 * (w u * (x u i - c i)) * (w v * (x v i - c i))
            = ∑ u : V, (2 * (w u * (x u i - c i))) * ∑ v : V, w v * (x v i - c i) :=
              Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
          _ = 0 := by simp [hz]
      rw [hA, hB, hC]; ring
    dsimp only [sqDist]
    simp_rw [Finset.mul_sum]
    trans ∑ i : V, ∑ u : V, ∑ v : V, w u * w v * (x u i - x v i) ^ 2
    · trans ∑ u : V, ∑ i : V, ∑ v : V, w u * w v * (x u i - x v i) ^ 2
      · refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      · exact Finset.sum_comm
    · simp_rw [hcoord, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  have hsum_R2 : ∑ u : V, w u * sqDist (x u) c = R2 := by
    trans ∑ u : V, w u * R2
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u ∈ S
      · rw [(Finset.mem_filter.mp hu).2]
      · rw [hw_mem.2 u hu, zero_mul, zero_mul]
    · rw [← Finset.sum_mul, hw_mem.1.2, one_mul]
  have hCq := le_Cq (fun u v => sqDist (x u) (x v)) hw_mem.1
  rw [hvar, hsum_R2] at hCq
  exact ⟨c, R2, hR2_nn, hR2_le, by linarith⟩

/-! ## First assertion of Theorem 8.18: `∑_E d ≤ SDP(G) C(d)` -/

theorem sdp_bddAbove (G : SimpleGraph V) [DecidableRel G.Adj] :
    BddAbove {r : ℝ | ∃ y : V → V → ℝ, (∀ u, ∑ i : V, (y u i) ^ 2 = 1) ∧ r = sdpVal G y} := by
  refine ⟨(G.edgeFinset.card : ℝ), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [sdpVal]
  calc ∑ e ∈ G.edgeFinset, _
      ≤ ∑ _e ∈ G.edgeFinset, (1 : ℝ) := by
        refine Finset.sum_le_sum fun e _ => ?_
        induction e using Sym2.ind with
        | h u v =>
          simp only [Sym2.lift_mk]
          have hcs : -(1 : ℝ) ≤ ∑ i : V, y u i * y v i := by
            have hnn : 0 ≤ ∑ i : V, (y u i + y v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hexp : ∑ i : V, (y u i + y v i) ^ 2 =
                (∑ i : V, (y u i) ^ 2) + (∑ i : V, (y v i) ^ 2) + 2 * ∑ i : V, y u i * y v i := by
              have : ∀ i, (y u i + y v i) ^ 2 = (y u i) ^ 2 + (y v i) ^ 2 + 2 * (y u i * y v i) :=
                fun _ => by ring
              simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hexp, hy u, hy v] at hnn; linarith
          linarith
    _ = (G.edgeFinset.card : ℝ) := by simp

theorem negType_edgeSum_le_SDP (G : SimpleGraph V) [DecidableRel G.Adj] {d : V → V → ℝ}
    (hd : IsPseudometric d) (hnt : IsNegType d) : edgeSum G d ≤ SDP G * Cq d := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · have hE0 : G.edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
    have hCq0 : Cq d = 0 := by
      unfold Cq
      have : probVec V = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw => by
        have := hw.2; simp at this
      rw [this, Set.image_empty, Real.sSup_empty, mul_zero]
    rw [edgeSum, hE0, Finset.sum_empty, hCq0, mul_zero]
  · obtain ⟨x, hx⟩ := schoenberg_finite hd hnt
    obtain ⟨c, R2, hR2_nn, hR2_le, hCq_ge⟩ := smallest_ball_cq x
    have hdx : d = fun u v => sqDist (x u) (x v) := by
      funext u v; exact hx u v
    rw [← hdx] at hCq_ge
    rcases eq_or_lt_of_le hR2_nn with hR0 | hRpos
    · have hd0 : ∀ u v, d u v = 0 := fun u v => by
        have hu : sqDist (x u) c = 0 := le_antisymm (by linarith [hR2_le u]) (sqDist_nonneg _ _)
        have hv : sqDist (x v) c = 0 := le_antisymm (by linarith [hR2_le v]) (sqDist_nonneg _ _)
        have hxu : ∀ i, x u i = c i := fun i => sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
          (by
            have hle : (x u i - c i) ^ 2 ≤ sqDist (x u) c :=
              Finset.single_le_sum (f := fun j => (x u j - c j) ^ 2)
                (fun j _ => sq_nonneg _) (Finset.mem_univ i)
            linarith)
          (sq_nonneg _)))
        have hxv : ∀ i, x v i = c i := fun i => sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
          (by
            have hle : (x v i - c i) ^ 2 ≤ sqDist (x v) c :=
              Finset.single_le_sum (f := fun j => (x v j - c j) ^ 2)
                (fun j _ => sq_nonneg _) (Finset.mem_univ i)
            linarith)
          (sq_nonneg _)))
        rw [hx u v]; exact Finset.sum_eq_zero fun i _ => by rw [hxu i, hxv i, sub_self, zero_pow (by norm_num)]
      have hes : edgeSum G d = 0 := by
        rw [edgeSum]; refine Finset.sum_eq_zero fun e _ => ?_
        induction e using Sym2.ind with | h u v => simp [hd0 u v, hd0 v u]
      have hCq0 : Cq d = 0 := by
        refine le_antisymm ?_ (Cq_nonneg hd.nonneg)
        exact Cq_le_of_quad_le le_rfl fun w _ => by simp [hd0]
      rw [hes, hCq0, mul_zero]
    · let R : ℝ := Real.sqrt R2
      have hRpos' : 0 < R := Real.sqrt_pos.mpr hRpos
      have hRsq : R ^ 2 = R2 := Real.sq_sqrt hR2_nn
      let y : V → V → ℝ := fun u i => (x u i - c i) / R
      have hy_norm : ∀ u : V, ∑ i : V, (y u i) ^ 2 ≤ 1 := by
        intro u
        have h1 : ∑ i : V, (y u i) ^ 2 = sqDist (x u) c / R2 := by
          dsimp only [y, sqDist]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => by rw [div_pow, hRsq]
        rw [h1, div_le_one hRpos]
        exact hR2_le u
      let Z : Matrix V V ℝ := Matrix.of fun u v =>
        (∑ i : V, y u i * y v i) + if u = v then 1 - ∑ i : V, (y u i) ^ 2 else 0
      have hZH : Z.IsHermitian := by
        ext u v
        simp only [Matrix.conjTranspose_apply, star_trivial, Z, Matrix.of_apply]
        have hs : ∑ i : V, y v i * y u i = ∑ i : V, y u i * y v i :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hs]
        by_cases huv : u = v
        · subst huv; simp
        · simp [huv, Ne.symm huv]
      have hZPSD : Z.PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨hZH, fun a => ?_⟩
        have hcalc : star a ⬝ᵥ (Z *ᵥ a) =
            (∑ i : V, (∑ u : V, a u * y u i) ^ 2) +
              ∑ u : V, (a u) ^ 2 * (1 - ∑ i : V, (y u i) ^ 2) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Z, Matrix.of_apply]
          have h1 : ∑ u : V, a u * ∑ v : V,
              ((∑ i : V, y u i * y v i) + if u = v then 1 - ∑ i : V, (y u i) ^ 2 else 0) * a v =
              (∑ u : V, ∑ v : V, ∑ i : V, (a u * y u i) * (a v * y v i)) +
              ∑ u : V, (a u) ^ 2 * (1 - ∑ i : V, (y u i) ^ 2) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => ?_
            have hinner : ∑ v : V,
                ((∑ i : V, y u i * y v i) + if u = v then 1 - ∑ i : V, (y u i) ^ 2 else 0) * a v =
                (∑ v : V, (∑ i : V, y u i * y v i) * a v) + (1 - ∑ i : V, (y u i) ^ 2) * a u := by
              simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
              rw [Finset.sum_ite_eq]
              simp
            rw [hinner, mul_add, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
            · ring
          rw [h1]
          congr 1
          trans ∑ i : V, ∑ u : V, ∑ v : V, (a u * y u i) * (a v * y v i)
          · trans ∑ u : V, ∑ i : V, ∑ v : V, (a u * y u i) * (a v * y v i)
            · refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
            · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun i _ => by rw [sq, Finset.sum_mul_sum]
        rw [hcalc]
        exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.sum_nonneg fun u _ => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hy_norm u)))
      obtain ⟨z, hz⟩ := psd_gram_factor hZPSD
      have hz_unit : ∀ u : V, ∑ i : V, (z u i) ^ 2 = 1 := fun u => by
        have h := hz u u
        simp only [Z, Matrix.of_apply, ↓reduceIte] at h
        have hsq : ∑ i : V, (z u i) ^ 2 = ∑ i : V, z u i * z u i :=
          Finset.sum_congr rfl fun i _ => sq _
        rw [hsq, ← h]
        have hsqy : ∑ i : V, (y u i) ^ 2 = ∑ i : V, y u i * y u i :=
          Finset.sum_congr rfl fun i _ => sq _
        linarith
      have hz_off : ∀ u v : V, u ≠ v → ∑ i : V, z u i * z v i = ∑ i : V, y u i * y v i :=
        fun u v huv => by
          have h := hz u v
          simp only [Z, Matrix.of_apply, ite_eq_right huv, add_zero] at h
          exact h.symm
      have hes_le : edgeSum G d ≤ 4 * R2 * sdpVal G z := by
        rw [edgeSum, sdpVal, Finset.mul_sum]
        refine Finset.sum_le_sum fun e he => ?_
        induction e using Sym2.ind with
        | h u v =>
          have huv : u ≠ v := (SimpleGraph.mem_edgeFinset.mp he).ne
          simp only [Sym2.lift_mk, hd.symm v u]
          have hmid : (d u v + d u v) / 2 = d u v := by ring
          rw [hmid, hz_off u v huv, hx u v]
          have hd_eq : sqDist (x u) (x v) =
              R2 * ((∑ i : V, (y u i) ^ 2) + (∑ i : V, (y v i) ^ 2) - 2 * ∑ i : V, y u i * y v i) := by
            dsimp only [sqDist, y]
            have hstep : ∀ i, (x u i - x v i) ^ 2 =
                R2 * (((x u i - c i) / R) ^ 2 + ((x v i - c i) / R) ^ 2 -
                  2 * ((x u i - c i) / R * ((x v i - c i) / R))) := fun i => by
              field_simp [hRpos'.ne']
              rw [← hRsq]; ring
            simp_rw [hstep, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum]
          change sqDist (x u) (x v) ≤ _
          rw [hd_eq]
          nlinarith [hy_norm u, hy_norm v]
      have hsdp_le : sdpVal G z ≤ SDP G :=
        le_csSup (sdp_bddAbove G) ⟨z, hz_unit, rfl⟩
      have hsdp_nn : 0 ≤ sdpVal G z := by
        rw [sdpVal]
        refine Finset.sum_nonneg fun e _ => ?_
        induction e using Sym2.ind with
        | h u v =>
          simp only [Sym2.lift_mk]
          have hcs : ∑ i : V, z u i * z v i ≤ 1 := by
            have hnn : 0 ≤ ∑ i : V, (z u i - z v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hexp : ∑ i : V, (z u i - z v i) ^ 2 =
                (∑ i : V, (z u i) ^ 2) + (∑ i : V, (z v i) ^ 2) - 2 * ∑ i : V, z u i * z v i := by
              have : ∀ i, (z u i - z v i) ^ 2 = (z u i) ^ 2 + (z v i) ^ 2 - 2 * (z u i * z v i) :=
                fun _ => by ring
              simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hexp, hz_unit u, hz_unit v] at hnn; linarith
          linarith
      calc edgeSum G d ≤ 4 * R2 * sdpVal G z := hes_le
        _ ≤ Cq d * sdpVal G z := mul_le_mul_of_nonneg_right hCq_ge hsdp_nn
        _ ≤ Cq d * SDP G := mul_le_mul_of_nonneg_left hsdp_le (Cq_nonneg hd.nonneg)
        _ = SDP G * Cq d := mul_comm _ _

/-! ## Second and third assertions of Theorem 8.18: eigenvalue bound -/

/-- For every real vector `v : V → ℝ`, `λ_min(G) * ∑_u v_u² ≤ ∑_u ∑_w v_u v_w (A_G)_{u,w}`. -/
theorem adjMatrix_rayleigh_ge (G : SimpleGraph V) [DecidableRel G.Adj] (v : V → ℝ) :
    adjMinEig G * ∑ u : V, (v u) ^ 2 ≤ ∑ u : V, ∑ w : V, v u * v w * G.adjMatrix ℝ u w := by
  by_cases hne : (Finset.univ : Finset V).Nonempty
  · have hH := G.isHermitian_adjMatrix ℝ
    have hlam : ∀ k : V, adjMinEig G ≤ hH.eigenvalues k := fun k => by
      unfold adjMinEig; rw [dite_eq_left hne]
      exact Finset.inf'_le hH.eigenvalues (Finset.mem_univ k)
    let U : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ)
    let c : V → ℝ := fun k => ∑ u : V, U u k * v u
    have hU_ortho' : U * Uᵀ = 1 := by
      have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hnorm : ∑ k : V, (c k) ^ 2 = ∑ u : V, (v u) ^ 2 := by
      have h1 : ∑ k : V, (c k) ^ 2 = ∑ u : V, ∑ w : V, v u * v w * (U * Uᵀ) u w := by
        simp only [c, sq, Finset.sum_mul_sum]
        trans ∑ u : V, ∑ w : V, ∑ k : V, v u * v w * (U u k * U w k)
        · trans ∑ u : V, ∑ k : V, ∑ w : V, (U u k * v u) * (U w k * v w)
          · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun k _ => by ring
        · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
          rw [← Finset.mul_sum, Matrix.mul_apply]
          rfl
      rw [h1, hU_ortho']
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [Matrix.one_apply, sq]
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hquad : ∑ u : V, ∑ w : V, v u * v w * G.adjMatrix ℝ u w =
        ∑ k : V, hH.eigenvalues k * (c k) ^ 2 := by
      have hent : ∀ u w, G.adjMatrix ℝ u w = ∑ k : V, U u k * hH.eigenvalues k * U w k := by
        intro u w
        have h := congrFun (congrFun hspec u) w
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply, star_trivial, Function.comp_apply, RCLike.ofReal_real_eq_id,
          id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
        exact h
      simp_rw [hent, Finset.mul_sum]
      trans ∑ k : V, ∑ u : V, ∑ w : V, hH.eigenvalues k * ((U u k * v u) * (U w k * v w))
      · trans ∑ u : V, ∑ k : V, ∑ w : V, hH.eigenvalues k * ((U u k * v u) * (U w k * v w))
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w _ => by ring
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    rw [hquad, ← hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hlam k) (sq_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

theorem SDP_le_eig (G : SimpleGraph V) [DecidableRel G.Adj] :
    SDP G ≤ (G.edgeFinset.card : ℝ) / 2 - (Fintype.card V : ℝ) / 4 * adjMinEig G := by
  unfold SDP
  rcases Set.eq_empty_or_nonempty
      {r : ℝ | ∃ y : V → V → ℝ, (∀ u, ∑ i : V, (y u i) ^ 2 = 1) ∧ r = sdpVal G y} with he | hne
  · rw [he, Real.sSup_empty]
    by_cases hV : (Finset.univ : Finset V).Nonempty
    · obtain ⟨u₀, _⟩ := hV
      have h0 := adjMatrix_rayleigh_ge G (fun u => if u = u₀ then 1 else 0)
      have h1 : ∑ u : V, ((if u = u₀ then (1 : ℝ) else 0) ^ 2) = 1 := by simp
      have h2 : ∑ u : V, ∑ w : V, (if u = u₀ then (1 : ℝ) else 0) * (if w = u₀ then (1 : ℝ) else 0) *
          G.adjMatrix ℝ u w = 0 := by
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => ?_
        by_cases hu : u = u₀
        · subst hu
          by_cases hw : w = u
          · subst hw; simp [SimpleGraph.adjMatrix_apply]
          · simp [hw]
        · simp [hu]
      rw [h1, h2, mul_one] at h0
      have hnn : 0 ≤ (Fintype.card V : ℝ) / 4 * (-adjMinEig G) :=
        mul_nonneg (by positivity) (by linarith)
      linarith [show (0 : ℝ) ≤ (G.edgeFinset.card : ℝ) / 2 by positivity]
    · have hEmpty : IsEmpty V := by
        rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hV; exact hV
      have h0 : Fintype.card V = 0 := Fintype.card_eq_zero
      rw [h0]; norm_num; positivity
  · refine csSup_le hne ?_
    rintro _ ⟨y, hy, rfl⟩
    have hdouble : ∑ u : V, ∑ w : V, (∑ i : V, y u i * y w i) * G.adjMatrix ℝ u w =
        2 * ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u w => ∑ i : V, y u i * y w i,
            fun u w => by
              dsimp only; exact Finset.sum_congr rfl fun i _ => mul_comm _ _⟩ e := by
      have hfib : ∑ u : V, ∑ w : V, (∑ i : V, y u i * y w i) * G.adjMatrix ℝ u w =
          ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2),
            ∑ i : V, y p.1 i * y p.2 i := by
        rw [← Finset.sum_product', Finset.sum_filter]
        refine Finset.sum_congr rfl fun ⟨u, w⟩ _ => by
          simp only [SimpleGraph.adjMatrix_apply]
          split_ifs <;> ring
      rw [hfib]
      have hmaps : ∀ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2),
          s(p.1, p.2) ∈ G.edgeFinset := fun p hp =>
        SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      induction e using Sym2.ind with
      | h a b =>
        have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
        have hfilt : ((Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)).filter
            (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨u, w⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
        rw [hfilt, Finset.sum_pair (by intro h; exact hab.ne (Prod.mk.inj h).1), Sym2.lift_mk]
        have hsym : ∑ i : V, y b i * y a i = ∑ i : V, y a i * y b i :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hsym]; ring
    have hray : (Fintype.card V : ℝ) * adjMinEig G ≤
        ∑ u : V, ∑ w : V, (∑ i : V, y u i * y w i) * G.adjMatrix ℝ u w := by
      have h1 : ∀ i : V, adjMinEig G * ∑ u : V, (y u i) ^ 2 ≤
          ∑ u : V, ∑ w : V, y u i * y w i * G.adjMatrix ℝ u w :=
        fun i => adjMatrix_rayleigh_ge G (fun u => y u i)
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
      rw [← Finset.mul_sum] at hsum
      have hnorm_tot : ∑ i : V, ∑ u : V, (y u i) ^ 2 = (Fintype.card V : ℝ) := by
        rw [Finset.sum_comm]
        simp [hy]
      rw [hnorm_tot, mul_comm] at hsum
      have hrhs : ∑ i : V, ∑ u : V, ∑ w : V, y u i * y w i * G.adjMatrix ℝ u w =
          ∑ u : V, ∑ w : V, (∑ i : V, y u i * y w i) * G.adjMatrix ℝ u w := by
        trans ∑ u : V, ∑ i : V, ∑ w : V, y u i * y w i * G.adjMatrix ℝ u w
        · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => (Finset.sum_mul _ _ _).symm
      rwa [hrhs] at hsum
    have hsdp_eq : sdpVal G y = (G.edgeFinset.card : ℝ) / 2 -
        (1 / 2) * ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u w => ∑ i : V, y u i * y w i,
            fun u w => by
              dsimp only; exact Finset.sum_congr rfl fun i _ => mul_comm _ _⟩ e := by
      rw [sdpVal]
      have hterm : ∀ e : Sym2 V,
          Sym2.lift ⟨fun u v => (1 - ∑ i : V, y u i * y v i) / 2,
            fun u v => by
              dsimp only
              have : ∑ i : V, y u i * y v i = ∑ i : V, y v i * y u i :=
                Finset.sum_congr rfl fun i _ => mul_comm _ _
              rw [this]⟩ e =
          1 / 2 - (1 / 2) * Sym2.lift ⟨fun u w => ∑ i : V, y u i * y w i,
            fun u w => by dsimp only; exact Finset.sum_congr rfl fun i _ => mul_comm _ _⟩ e := by
        intro e; induction e using Sym2.ind with | h u v => simp only [Sym2.lift_mk]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    linarith

end CapsetPaper.PartII.NegType

namespace CapsetPaper.PartII

open NegType

/-- **Theorem 8.18**. -/
theorem theorem_8_18 : Theorem_8_18 := by
  intro V _ _ G _
  refine ⟨fun d hd hnt => negType_edgeSum_le_SDP G hd hnt, SDP_le_eig G, fun r hr hreg => ?_⟩
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v = Fintype.card V * r := by
    simp [hreg.degree_eq]
  have h2E : (2 * G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) := by
    exact_mod_cast (hhand.symm.trans hdeg)
  have hrpos : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hmul : (Fintype.card V : ℝ) * adjMinEig G * (r : ℝ) =
      2 * (G.edgeFinset.card : ℝ) * adjMinEig G := by
    calc (Fintype.card V : ℝ) * adjMinEig G * (r : ℝ)
        = (Fintype.card V : ℝ) * (r : ℝ) * adjMinEig G := by ring
      _ = 2 * (G.edgeFinset.card : ℝ) * adjMinEig G := by rw [← h2E]
  field_simp [hrpos]
  linarith

end CapsetPaper.PartII
