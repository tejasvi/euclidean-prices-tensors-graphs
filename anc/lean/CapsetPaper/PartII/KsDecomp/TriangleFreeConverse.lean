module

public import CapsetPaper.PartII.KsDecomp.Defs
public import CapsetPaper.PartII.KsDecomp.GlueCAT0
public import CapsetPaper.PartII.Clique.CoverRainbow
public import CapsetPaper.PartII.LineHard.EulerPetersen
public import CapsetPaper.PartII.LineHard.ClassTwo
public import CapsetPaper.PartII.StarCAT0
public import CapsetPaper.Metric.Proof.Ptolemy
public import Mathlib.Topology.Compactness.Compact

/-!
# Triangle-free quadratic incidence lemma, CAT(0)/Ptolemaic attainment (`s ≥ 5`), star products (`s ≥ 7`), and Construction 3.3 (`X_s`)

Proves:
* `lemma_ks_triangleFreeQuad` (Lemma 2.1): `incQuad X β lam ≤ 1 - (β - 1) / s` for triangle-free
  graphs of max degree `≤ s` and `1 < β ≤ s`, with equality on degree-`s` stars.
* `two_dist_Cq_eq_one`: exact `Cq d = 1` and `edgeSum Λ(X) d = (s² / 4) |W|` for two-distance
  metrics on `Λ(X)` whenever `s ≥ β = 2 + d₁ / (d₂ - d₁)`.
* `proposition_ks_cubicalCAT0` (Proposition 3.1): `K_H` + universal `κ(Λ(X)) = κ_P(Λ(X)) = (s²/4)|W|`
  for all triangle-free `s`-regular `X` (`s ≥ 5`).
* `proposition_ks_starProd` (Proposition 3.2): attainment inside `WithLp 2 (W → metricStar s r)`
  for all `s ≥ 7`.
* `exists_noOddKFactorGraph` (Construction 3.3): for every odd `s ≥ 5`, explicit connected simple
  triangle-free `s`-regular graph `X_s` on `Fin (noOddKFactorOrder s)` with no odd `k`-factor
  for `1 ≤ k < s`.
-/

@[expose] public section

namespace CapsetPaper.PartII.KsDecomp

open Finset BigOperators Set CapsetPaper CapsetPaper.PartII CapsetPaper.Geom

/-! ## Lemma 2.1: Triangle-free quadratic incidence bound -/

theorem sym2_eq_of_mem_ne {W : Type*} {u v : W} {e : Sym2 W}
    (huv : u ≠ v) (hu : u ∈ e) (hv : v ∈ e) : e = s(u, v) := by
  induction e using Sym2.ind with
  | h a b =>
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact absurd rfl huv
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl huv

theorem sum_edgeMarginal {W : Type} [Fintype W] [DecidableEq W]
    (X : SimpleGraph W) [DecidableRel X.Adj] (lam : X.edgeSet → ℝ) :
    ∑ v : W, edgeMarginal X lam v = 2 * ∑ e : X.edgeSet, lam e := by
  classical
  unfold edgeMarginal
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h u v =>
    have huv : u ≠ v := X.ne_of_adj he
    have hfilt : (Finset.univ : Finset W).filter (fun w => w ∈ s(u, v)) = {u, v} := by
      ext w; simp [Sym2.mem_iff]
    rw [← Finset.sum_filter, hfilt, Finset.sum_pair huv]; ring

theorem edgeMarginal_le_one {W : Type} [Fintype W] [DecidableEq W]
    (X : SimpleGraph W) [DecidableRel X.Adj] {lam : X.edgeSet → ℝ}
    (hlam : lam ∈ probVec X.edgeSet) (v : W) : edgeMarginal X lam v ≤ 1 := by
  calc edgeMarginal X lam v
      = ∑ e ∈ (Finset.univ : Finset X.edgeSet).filter (fun e => v ∈ e.1), lam e := rfl
    _ ≤ ∑ e : X.edgeSet, lam e := Finset.sum_le_univ_sum_of_nonneg hlam.1
    _ = 1 := hlam.2

theorem edgeMarginal_nonneg {W : Type} [Fintype W] [DecidableEq W]
    (X : SimpleGraph W) [DecidableRel X.Adj] {lam : X.edgeSet → ℝ}
    (hlam : lam ∈ probVec X.edgeSet) (v : W) : 0 ≤ edgeMarginal X lam v :=
  Finset.sum_nonneg fun e _ => hlam.1 e

theorem edgeMarginal_add_smul {W : Type} [Fintype W] [DecidableEq W]
    (X : SimpleGraph W) [DecidableRel X.Adj] (lam₁ lam₂ : X.edgeSet → ℝ) (a b : ℝ) (v : W) :
    edgeMarginal X (fun e => a * lam₁ e + b * lam₂ e) v =
      a * edgeMarginal X lam₁ v + b * edgeMarginal X lam₂ v := by
  unfold edgeMarginal
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem sum_lam_mul_endpt_marginals {W : Type} [Fintype W] [DecidableEq W]
    (X : SimpleGraph W) [DecidableRel X.Adj] (lam : X.edgeSet → ℝ) :
    ∑ e : X.edgeSet, lam e * (∑ v ∈ (Finset.univ : Finset W).filter (fun v => v ∈ e.1), edgeMarginal X lam v) =
      ∑ v : W, edgeMarginal X lam v ^ 2 := by
  classical
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : ∑ e : X.edgeSet, (if v ∈ e.1 then lam e * edgeMarginal X lam v else 0) =
      (∑ e ∈ (Finset.univ : Finset X.edgeSet).filter (fun e => v ∈ e.1), lam e) * edgeMarginal X lam v := by
    rw [Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  rw [h1]; unfold edgeMarginal; ring

/-- **Lemma 2.1 (Triangle-free quadratic incidence bound)**. -/
theorem _root_.CapsetPaper.PartII.lemma_ks_triangleFreeQuad : Lemma_Ks_TriangleFreeQuad := by
  classical
  intro W _ _ X _ s β htf hEne hdeg hβ1 hβs
  have _ : Nonempty X.edgeSet := by
    obtain ⟨e, he⟩ := hEne
    exact ⟨⟨e, X.mem_edgeFinset.mp he⟩⟩
  have hcomp : IsCompact (probVec X.edgeSet) := by
    have hclosed : IsClosed (probVec X.edgeSet) := by
      have heq : probVec X.edgeSet =
          (⋂ e : X.edgeSet, {lam : X.edgeSet → ℝ | 0 ≤ lam e}) ∩
          {lam : X.edgeSet → ℝ | ∑ e : X.edgeSet, lam e = 1} := by
        ext lam; simp [probVec]
      rw [heq]
      exact (isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)).inter
        (isClosed_eq (continuous_finsetSum _ fun e _ => continuous_apply e) continuous_const)
    have hsub : probVec X.edgeSet ⊆ Set.pi Set.univ (fun _ : X.edgeSet => Icc (0 : ℝ) 1) := by
      intro lam hlam e _
      exact ⟨hlam.1 e, by
        calc lam e ≤ ∑ f : X.edgeSet, lam f := Finset.single_le_sum (fun f _ => hlam.1 f) (Finset.mem_univ e)
          _ = 1 := hlam.2⟩
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hne : (probVec X.edgeSet).Nonempty := by
    obtain ⟨e, he⟩ := hEne
    let e0 : X.edgeSet := ⟨e, X.mem_edgeFinset.mp he⟩
    refine ⟨fun f => if f = e0 then 1 else 0, fun f => ?_, by simp⟩
    by_cases hf : f = e0 <;> simp [hf]
  have hcont : Continuous (incQuad X β) := by
    unfold incQuad edgeMarginal
    refine Continuous.sub
      (continuous_finsetSum _ fun v _ => (continuous_finsetSum _ fun e _ => continuous_apply e).pow 2)
      (continuous_const.mul (continuous_finsetSum _ fun e _ => (continuous_apply e).pow 2))
  -- Global maximizer `lam*` on `probVec X.edgeSet`
  obtain ⟨lamS, hlamS, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  set M := incQuad X β lamS
  set y : W → ℝ := edgeMarginal X lamS
  let endSum : X.edgeSet → ℝ := fun e => ∑ v ∈ (Finset.univ : Finset W).filter (fun v => v ∈ e.1), y v
  have hendSum_pair : ∀ (e : X.edgeSet) (u v : W), e.1 = s(u, v) → endSum e = y u + y v := by
    intro e u v heq
    have huv : u ≠ v := X.ne_of_adj (by have h := e.2; rw [heq] at h; exact h)
    have hfilt : (Finset.univ : Finset W).filter (fun w => w ∈ e.1) = {u, v} := by
      ext w; rw [heq]; simp [Sym2.mem_iff]
    dsimp only [endSum]; rw [hfilt, Finset.sum_pair huv]
  -- First-order optimality: for every `f : X.edgeSet`, `endSum f - β * lamS f ≤ M`
  have hKKT : ∀ f : X.edgeSet, endSum f - β * lamS f ≤ M := by
    intro f
    let δ : X.edgeSet → ℝ := fun e => if e = f then 1 else 0
    have hδ_prob : δ ∈ probVec X.edgeSet := ⟨fun e => by dsimp [δ]; split_ifs <;> norm_num, by simp [δ]⟩
    have hδ_marg : ∀ v : W, edgeMarginal X δ v = if v ∈ f.1 then 1 else 0 := fun v => by
      unfold edgeMarginal
      by_cases hv : v ∈ f.1
      · simp only [hv, ↓reduceIte]
        rw [Finset.sum_eq_single f]
        · simp [δ]
        · intro e _ hef; simp [δ, hef]
        · intro hnf; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hv⟩) hnf
      · simp only [hv, ↓reduceIte]
        exact Finset.sum_eq_zero fun e he => by
          have hef : e ≠ f := fun h => hv (h ▸ (Finset.mem_filter.mp he).2)
          simp [δ, hef]
    -- Expand `incQuad ((1 - ε) lamS + ε δ) ≤ M` for all `ε ∈ (0, 1]`
    set C0 : ℝ := ∑ v : W, (edgeMarginal X δ v - y v) ^ 2 + β * ∑ e : X.edgeSet, (δ e - lamS e) ^ 2
    have hC0_nn : 0 ≤ C0 := by
      have hβ0 : 0 ≤ β := by linarith
      exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg hβ0 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hkey : 0 ≤ 2 * (M - (endSum f - β * lamS f)) := by
      refine nonneg_of_forall_pos_add_mul (C := C0) hC0_nn fun ε hε0 hε1 => ?_
      let lamε : X.edgeSet → ℝ := fun e => (1 - ε) * lamS e + ε * δ e
      have hlamε : lamε ∈ probVec X.edgeSet := by
        refine ⟨fun e => add_nonneg (mul_nonneg (by linarith) (hlamS.1 e))
            (mul_nonneg (le_of_lt hε0) (hδ_prob.1 e)), ?_⟩
        dsimp only [lamε]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlamS.2, hδ_prob.2]; ring
      have hle : incQuad X β lamε ≤ M := hmax hlamε
      have hexp : incQuad X β lamε - M =
          2 * ε * (endSum f - β * lamS f - M) +
          ε ^ 2 * ((∑ v : W, (edgeMarginal X δ v - y v) ^ 2) - β * ∑ e : X.edgeSet, (δ e - lamS e) ^ 2) := by
        have hm1 : ∑ v : W, edgeMarginal X lamε v ^ 2 - ∑ v : W, y v ^ 2 =
            2 * ε * (endSum f - ∑ v : W, y v ^ 2) + ε ^ 2 * ∑ v : W, (edgeMarginal X δ v - y v) ^ 2 := by
          have hmv : ∀ v : W, edgeMarginal X lamε v = y v + ε * (edgeMarginal X δ v - y v) := fun v => by
            dsimp only [lamε]; rw [edgeMarginal_add_smul]; dsimp only [y]; ring
          have hend_eq : ∑ v : W, y v * edgeMarginal X δ v = endSum f := by
            simp_rw [hδ_marg]; dsimp only [endSum]; rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
          rw [← Finset.sum_sub_distrib]
          have hterm : ∑ v : W, (edgeMarginal X lamε v ^ 2 - y v ^ 2) =
              2 * ε * (∑ v : W, y v * edgeMarginal X δ v - ∑ v : W, y v ^ 2) +
              ε ^ 2 * ∑ v : W, (edgeMarginal X δ v - y v) ^ 2 := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => by rw [hmv v]; ring
          rw [hterm, hend_eq]
        have hm2 : ∑ e : X.edgeSet, lamε e ^ 2 - ∑ e : X.edgeSet, lamS e ^ 2 =
            2 * ε * (lamS f - ∑ e : X.edgeSet, lamS e ^ 2) + ε ^ 2 * ∑ e : X.edgeSet, (δ e - lamS e) ^ 2 := by
          have hle_e : ∀ e : X.edgeSet, lamε e = lamS e + ε * (δ e - lamS e) := fun e => by
            dsimp only [lamε]; ring
          have hdot : ∑ e : X.edgeSet, lamS e * δ e = lamS f := by
            rw [Finset.sum_eq_single f]
            · simp [δ]
            · intro e _ hef; simp [δ, hef]
            · intro h; exact absurd (Finset.mem_univ f) h
          rw [← Finset.sum_sub_distrib]
          have hterm : ∑ e : X.edgeSet, (lamε e ^ 2 - lamS e ^ 2) =
              2 * ε * (∑ e : X.edgeSet, lamS e * δ e - ∑ e : X.edgeSet, lamS e ^ 2) +
              ε ^ 2 * ∑ e : X.edgeSet, (δ e - lamS e) ^ 2 := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e _ => by rw [hle_e e]; ring
          rw [hterm, hdot]
        have hM_def : M = (∑ v : W, y v ^ 2) - β * ∑ e : X.edgeSet, lamS e ^ 2 := rfl
        have hlamε_def : incQuad X β lamε =
            (∑ v : W, edgeMarginal X lamε v ^ 2) - β * ∑ e : X.edgeSet, lamε e ^ 2 := rfl
        rw [hlamε_def, hM_def]
        have h1 : (∑ v : W, edgeMarginal X lamε v ^ 2) - β * ∑ e : X.edgeSet, lamε e ^ 2 -
            ((∑ v : W, y v ^ 2) - β * ∑ e : X.edgeSet, lamS e ^ 2) =
            (∑ v : W, edgeMarginal X lamε v ^ 2 - ∑ v : W, y v ^ 2) -
            β * (∑ e : X.edgeSet, lamε e ^ 2 - ∑ e : X.edgeSet, lamS e ^ 2) := by ring
        rw [h1, hm1, hm2]; ring
      have hC_ge : (∑ v : W, (edgeMarginal X δ v - y v) ^ 2) - β * ∑ e : X.edgeSet, (δ e - lamS e) ^ 2 ≥ -C0 := by
        dsimp only [C0]
        have h1 : 0 ≤ ∑ v : W, (edgeMarginal X δ v - y v) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      have hε_ineq : 0 ≤ ε * (2 * (M - (endSum f - β * lamS f)) + ε * C0) := by
        have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
        have h1 : ε ^ 2 * (-C0) ≤ ε ^ 2 * ((∑ v : W, (edgeMarginal X δ v - y v) ^ 2) - β * ∑ e : X.edgeSet, (δ e - lamS e) ^ 2) :=
          mul_le_mul_of_nonneg_left hC_ge hε2
        nlinarith
      exact nonneg_of_mul_nonneg_right hε_ineq hε0
    linarith
  -- Complementary slackness: `endSum f - β * lamS f = M` whenever `0 < lamS f`
  have hKKT_eq : ∀ f : X.edgeSet, 0 < lamS f → endSum f - β * lamS f = M := by
    intro f hf
    have hsum_eq : ∑ e : X.edgeSet, lamS e * (M - (endSum e - β * lamS e)) = 0 := by
      have hexp : ∑ e : X.edgeSet, lamS e * (M - (endSum e - β * lamS e)) =
          M * (∑ e : X.edgeSet, lamS e) -
          (∑ e : X.edgeSet, lamS e * endSum e) +
          β * ∑ e : X.edgeSet, lamS e ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => by ring
      rw [hexp, hlamS.2, sum_lam_mul_endpt_marginals]
      dsimp only [M, incQuad, y]; ring
    have hterm_nn : ∀ e : X.edgeSet, 0 ≤ lamS e * (M - (endSum e - β * lamS e)) := fun e =>
      mul_nonneg (hlamS.1 e) (sub_nonneg.mpr (hKKT e))
    have hf0 : lamS f * (M - (endSum f - β * lamS f)) = 0 :=
      le_antisymm (hsum_eq ▸ Finset.single_le_sum (fun e _ => hterm_nn e) (Finset.mem_univ f)) (hterm_nn f)
    linarith [(mul_eq_zero.mp hf0).resolve_left (ne_of_gt hf)]
  have hWne : (Finset.univ : Finset W).Nonempty := by
    obtain ⟨e, he⟩ := hEne
    induction e using Sym2.ind with | h u _ => exact ⟨u, Finset.mem_univ u⟩
  obtain ⟨v₀, -, hv0_max⟩ := Finset.univ.exists_max_image y hWne
  have hy_sum : ∑ v : W, y v = 2 := by
    dsimp only [y]; rw [sum_edgeMarginal, hlamS.2]; ring
  have hv0_pos : 0 < y v₀ := by
    by_contra hle
    push Not at hle
    have hall : ∑ v : W, y v ≤ 0 := Finset.sum_nonpos fun v _ => (hv0_max v (Finset.mem_univ v)).trans hle
    linarith
  let S_act : Finset X.edgeSet := Finset.univ.filter (fun e => v₀ ∈ e.1 ∧ 0 < lamS e)
  let N_act : Finset W := (X.neighborFinset v₀).filter (fun u =>
    ∃ e ∈ S_act, e.1 = s(v₀, u))
  have hbij_card : N_act.card = S_act.card := by
    refine Finset.card_bij (fun u hu => ⟨s(v₀, u), (X.mem_neighborFinset v₀ u).mp (Finset.mem_filter.mp hu).1⟩)
      (fun u hu => ?_) (fun u₁ _ u₂ _ h => ?_) (fun e he => ?_)
    · obtain ⟨e, heS, heq⟩ := (Finset.mem_filter.mp hu).2
      have : (⟨s(v₀, u), (X.mem_neighborFinset v₀ u).mp (Finset.mem_filter.mp hu).1⟩ : X.edgeSet) = e :=
        Subtype.ext heq.symm
      rw [this]; exact heS
    · have hpair := congrArg Subtype.val h
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hpair
      rcases hpair with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
    · have ⟨hv0e, _⟩ := (Finset.mem_filter.mp he).2
      rcases e with ⟨e, heX⟩
      induction e using Sym2.ind with
      | h a b =>
        rcases Sym2.mem_iff.mp hv0e with h1 | h1
        · subst h1
          exact ⟨b, Finset.mem_filter.mpr ⟨(X.mem_neighborFinset v₀ b).mpr heX,
            ⟨⟨s(v₀, b), heX⟩, he, rfl⟩⟩, rfl⟩
        · subst h1
          exact ⟨a, Finset.mem_filter.mpr ⟨(X.mem_neighborFinset v₀ a).mpr heX.symm,
            ⟨⟨s(a, v₀), heX⟩, he, Sym2.eq_swap⟩⟩, Subtype.ext Sym2.eq_swap⟩
  have hsum_act_lam : ∑ e ∈ S_act, lamS e = y v₀ := by
    dsimp only [y, edgeMarginal, S_act]
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hv : v₀ ∈ e.1
    · by_cases hp : 0 < lamS e
      · simp [hv, hp]
      · have h0 : lamS e = 0 := le_antisymm (le_of_not_gt hp) (hlamS.1 e)
        simp [hv, h0]
    · simp [hv]
  have hS_ne : S_act.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_act_lam; linarith
  set d := S_act.card
  have hd1 : 1 ≤ d := Finset.card_pos.mpr hS_ne
  have hds : d ≤ s := by
    calc d = N_act.card := hbij_card.symm
      _ ≤ (X.neighborFinset v₀).card := Finset.card_filter_le _ _
      _ = X.degree v₀ := rfl
      _ ≤ s := hdeg v₀
  -- Sum KKT equality over `e ∈ S_act`: `d * M = (d - β) * y v₀ + ∑ u ∈ N_act, y u`
  have hsum_end : ∑ e ∈ S_act, endSum e = (d : ℝ) * y v₀ + ∑ u ∈ N_act, y u := by
    have hbij_sum : ∑ u ∈ N_act, (y v₀ + y u) = ∑ e ∈ S_act, endSum e := by
      refine Finset.sum_bij (fun u hu => ⟨s(v₀, u), (X.mem_neighborFinset v₀ u).mp (Finset.mem_filter.mp hu).1⟩)
        (fun u hu => by
          obtain ⟨e, heS, heq⟩ := (Finset.mem_filter.mp hu).2
          have he_eq : (⟨s(v₀, u), (X.mem_neighborFinset v₀ u).mp (Finset.mem_filter.mp hu).1⟩ : X.edgeSet) = e :=
            Subtype.ext heq.symm
          rw [he_eq]; exact heS)
        (fun u₁ _ u₂ _ h => by
          have hpair := congrArg Subtype.val h
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hpair
          rcases hpair with ⟨_, h2⟩ | ⟨h1, h2⟩
          · exact h2
          · exact h2.trans h1)
        (fun e he => by
          have ⟨hv0e, _⟩ := (Finset.mem_filter.mp he).2
          rcases e with ⟨e, heX⟩
          induction e using Sym2.ind with
          | h a b =>
            rcases Sym2.mem_iff.mp hv0e with h1 | h1
            · subst h1
              exact ⟨b, Finset.mem_filter.mpr ⟨(X.mem_neighborFinset v₀ b).mpr heX, ⟨⟨s(v₀, b), heX⟩, he, rfl⟩⟩, rfl⟩
            · subst h1
              exact ⟨a, Finset.mem_filter.mpr ⟨(X.mem_neighborFinset v₀ a).mpr heX.symm, ⟨⟨s(a, v₀), heX⟩, he, Sym2.eq_swap⟩⟩,
                Subtype.ext Sym2.eq_swap⟩)
        (fun u hu => (hendSum_pair _ v₀ u rfl).symm)
    rw [← hbij_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hbij_card]
  have hdM_eq : (d : ℝ) * M = ((d : ℝ) - β) * y v₀ + ∑ u ∈ N_act, y u := by
    have h1 : ∑ e ∈ S_act, (endSum e - β * lamS e) = (d : ℝ) * M := by
      rw [Finset.sum_congr rfl fun e he => hKKT_eq e (Finset.mem_filter.mp he).2.2,
        Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_end, hsum_act_lam] at h1
    linarith
  -- Triangle-freeness: `N_act` is an independent set, so `∑ u ∈ N_act, y u ≤ 1`!
  have hindep : ∀ u ∈ N_act, ∀ v ∈ N_act, ¬ X.Adj u v := by
    intro u hu v hv huv
    have huN := (X.mem_neighborFinset v₀ u).mp (Finset.mem_filter.mp hu).1
    have hvN := (X.mem_neighborFinset v₀ v).mp (Finset.mem_filter.mp hv).1
    have htri : X.IsNClique 3 {v₀, u, v} := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact huN
        · exact hvN
        · exact huN.symm
        · exact absurd rfl hab
        · exact huv
        · exact hvN.symm
        · exact huv.symm
        · exact absurd rfl hab
      · rw [Finset.card_insert_of_notMem (by simp [X.ne_of_adj huN, X.ne_of_adj hvN]),
          Finset.card_pair (X.ne_of_adj huv)]
    exact htf {v₀, u, v} htri
  have hsum_Nact_le_one : ∑ u ∈ N_act, y u ≤ 1 := by
    dsimp only [y, edgeMarginal]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    calc ∑ e : X.edgeSet, ∑ u ∈ N_act, (if u ∈ e.1 then lamS e else 0)
        ≤ ∑ e : X.edgeSet, lamS e := by
          refine Finset.sum_le_sum fun e _ => ?_
          have hcard : (N_act.filter (fun u => u ∈ e.1)).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun u hu v hv => ?_
            by_contra huv
            have ⟨huN, hue⟩ := Finset.mem_filter.mp hu
            have ⟨hvN, hve⟩ := Finset.mem_filter.mp hv
            have hadj : X.Adj u v := by
              rcases e with ⟨e, heX⟩
              induction e using Sym2.ind with
              | h a b =>
                rcases Sym2.mem_iff.mp hue with rfl | rfl <;>
                rcases Sym2.mem_iff.mp hve with rfl | rfl
                · exact absurd rfl huv
                · exact heX
                · exact heX.symm
                · exact absurd rfl huv
            exact hindep u huN v hvN hadj
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hle1 : ((N_act.filter (fun u => u ∈ e.1)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
          nlinarith [hlamS.1 e]
      _ = 1 := hlamS.2
  -- Prove `M ≤ 1 - (β - 1) / s` by the two cases `β ≤ d` and `d < β`
  have hM_le : M ≤ 1 - (β - 1) / (s : ℝ) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
    have hds_r : (d : ℝ) ≤ (s : ℝ) := by exact_mod_cast hds
    have h1 : (d : ℝ) * M ≤ ((d : ℝ) - β) * y v₀ + 1 := by linarith
    by_cases hcase : β ≤ (d : ℝ)
    · have hy1 : y v₀ ≤ 1 := edgeMarginal_le_one X hlamS v₀
      have h2 : (d : ℝ) * M ≤ (d : ℝ) - β + 1 := by nlinarith
      have h3 : M ≤ 1 - (β - 1) / (d : ℝ) := by
        rw [show 1 - (β - 1) / (d : ℝ) = ((d : ℝ) - β + 1) / (d : ℝ) by field_simp [ne_of_gt hd_pos]; ring,
          le_div_iff₀ hd_pos]
        linarith
      have h4 : (β - 1) / (s : ℝ) ≤ (β - 1) / (d : ℝ) :=
        div_le_div_of_nonneg_left (by linarith) hd_pos hds_r
      linarith
    · push Not at hcase
      have hsum_le_d : ∑ u ∈ N_act, y u ≤ (d : ℝ) * y v₀ := by
        calc ∑ u ∈ N_act, y u ≤ ∑ _u ∈ N_act, y v₀ :=
              Finset.sum_le_sum fun u _ => hv0_max u (Finset.mem_univ u)
          _ = (N_act.card : ℝ) * y v₀ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (d : ℝ) * y v₀ := by rw [hbij_card]
      have hdM_le : (d : ℝ) * M ≤ (2 * (d : ℝ) - β) * y v₀ := by linarith
      by_cases h2d : 2 * (d : ℝ) - β ≤ 0
      · have hM0 : M ≤ 0 := by nlinarith
        have hpos_rhs : 0 ≤ 1 - (β - 1) / (s : ℝ) := by
          rw [sub_nonneg, div_le_one hs_pos]; linarith
        linarith
      · push Not at h2d
        have hkey_mul : (d : ℝ) ^ 2 * M ≤ 2 * (d : ℝ) - β := by
          have hmul1 : (2 * (d : ℝ) - β) * ((d : ℝ) * M) ≤ (2 * (d : ℝ) - β) * (((d : ℝ) - β) * y v₀ + 1) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt h2d)
          have hmul2 : (β - (d : ℝ)) * ((d : ℝ) * M) ≤ (β - (d : ℝ)) * ((2 * (d : ℝ) - β) * y v₀) :=
            mul_le_mul_of_nonneg_left hdM_le (by linarith)
          nlinarith
        have hβpos : 0 < β := by linarith
        have hM_inv : M ≤ 1 / β := by
          rw [le_div_iff₀ hβpos]
          have hsq : 0 ≤ (β - (d : ℝ)) ^ 2 := sq_nonneg _
          have h1' : (d : ℝ) ^ 2 * (M * β) ≤ (d : ℝ) ^ 2 := by nlinarith
          have hd2_pos : 0 < (d : ℝ) ^ 2 := sq_pos_of_pos hd_pos
          nlinarith
        have hinv_le : 1 / β ≤ 1 - (β - 1) / (s : ℝ) := by
          rw [show (1 : ℝ) / β = 1 - (β - 1) / β by field_simp [ne_of_gt hβpos]; ring]
          have : (β - 1) / (s : ℝ) ≤ (β - 1) / β :=
            div_le_div_of_nonneg_left (by linarith) hβpos hβs
          linarith
        linarith
  refine ⟨fun lam hlam => (hmax hlam).trans hM_le, fun v₀ hv0 => ?_⟩
  -- Equality witness: uniform distribution on the degree-`s` star of `v₀`
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hstar_card : ((Finset.univ : Finset X.edgeSet).filter (fun e => v₀ ∈ e.1)).card = s := by
    rw [← hv0, ← SimpleGraph.card_incidenceFinset_eq_degree]
    refine Finset.card_bij (fun e _ => e.1)
      (fun e he => SimpleGraph.mem_incidenceFinset.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun e he => ⟨⟨e, (SimpleGraph.mem_incidenceFinset.mp he).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.mem_incidenceFinset.mp he).2⟩, rfl⟩)
  let lam0 : X.edgeSet → ℝ := fun e => if v₀ ∈ e.1 then 1 / (s : ℝ) else 0
  have hlam0 : lam0 ∈ probVec X.edgeSet := by
    refine ⟨fun e => by dsimp [lam0]; split_ifs; positivity; rfl, ?_⟩
    dsimp only [lam0]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hstar_card]
    field_simp [ne_of_gt hs_pos]
  refine ⟨lam0, hlam0, ?_⟩
  have hmarg_v0 : edgeMarginal X lam0 v₀ = 1 := by
    unfold edgeMarginal; dsimp only [lam0]
    have h1 : ∑ e ∈ (Finset.univ : Finset X.edgeSet).filter (fun e => v₀ ∈ e.1),
        (if v₀ ∈ e.1 then 1 / (s : ℝ) else 0) =
        ∑ _e ∈ (Finset.univ : Finset X.edgeSet).filter (fun e => v₀ ∈ e.1), (1 / (s : ℝ)) :=
      Finset.sum_congr rfl fun e he => ite_eq_left (Finset.mem_filter.mp he).2
    rw [h1, Finset.sum_const, nsmul_eq_mul, hstar_card]
    field_simp [ne_of_gt hs_pos]
  have hmarg_other : ∀ w : W, w ≠ v₀ → edgeMarginal X lam0 w = if X.Adj v₀ w then 1 / (s : ℝ) else 0 := by
    intro w hw
    unfold edgeMarginal; dsimp only [lam0]
    by_cases hadj : X.Adj v₀ w
    · simp only [hadj, ↓reduceIte]
      let e0 : X.edgeSet := ⟨s(v₀, w), hadj⟩
      rw [Finset.sum_eq_single e0]
      · simp [e0]
      · intro e he hee0
        have hw_e := (Finset.mem_filter.mp he).2
        by_cases hv_e : v₀ ∈ e.1
        · exfalso; apply hee0; apply Subtype.ext
          rcases e with ⟨e, heX⟩
          induction e using Sym2.ind with
          | h a b =>
            rcases Sym2.mem_iff.mp hv_e with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hw_e with rfl | rfl
            · exact absurd rfl hw
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hw
        · simp [hv_e]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ e0, by simp [e0]⟩) h
    · simp only [hadj, ↓reduceIte]
      refine Finset.sum_eq_zero fun e he => ?_
      have hw_e := (Finset.mem_filter.mp he).2
      by_cases hv_e : v₀ ∈ e.1
      · exfalso; apply hadj
        rcases e with ⟨e, heX⟩
        induction e using Sym2.ind with
        | h a b =>
          rcases Sym2.mem_iff.mp hv_e with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hw_e with rfl | rfl
          · exact absurd rfl hw
          · exact heX
          · exact heX.symm
          · exact absurd rfl hw
      · simp [hv_e]
  have hsum_y2 : ∑ w : W, edgeMarginal X lam0 w ^ 2 = 1 + 1 / (s : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), hmarg_v0]
    have hrest : ∑ w ∈ Finset.univ.erase v₀, edgeMarginal X lam0 w ^ 2 = 1 / (s : ℝ) := by
      have h1 : ∑ w ∈ Finset.univ.erase v₀, edgeMarginal X lam0 w ^ 2 =
          ∑ w ∈ X.neighborFinset v₀, (1 / (s : ℝ)) ^ 2 := by
        rw [Finset.sum_congr rfl fun w hw => by rw [hmarg_other w (Finset.mem_erase.mp hw).1]]
        have hsub : X.neighborFinset v₀ ⊆ Finset.univ.erase v₀ := fun w hw =>
          Finset.mem_erase.mpr ⟨(X.ne_of_adj ((X.mem_neighborFinset v₀ w).mp hw)).symm, Finset.mem_univ w⟩
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun w hw => by
            simp [(X.mem_neighborFinset v₀ w).mp hw]
        · intro w _ hwn
          have hna : ¬ X.Adj v₀ w := fun h => hwn ((X.mem_neighborFinset v₀ w).mpr h)
          simp [hna]
      rw [h1, Finset.sum_const, nsmul_eq_mul, show (X.neighborFinset v₀).card = s from hv0]
      field_simp [ne_of_gt hs_pos]
    rw [hrest]; ring
  have hsum_lam2 : ∑ e : X.edgeSet, lam0 e ^ 2 = 1 / (s : ℝ) := by
    dsimp only [lam0]
    have h1 : ∑ e : X.edgeSet, (if v₀ ∈ e.1 then 1 / (s : ℝ) else 0) ^ 2 =
        ∑ e ∈ (Finset.univ : Finset X.edgeSet).filter (fun e => v₀ ∈ e.1), (1 / (s : ℝ)) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    rw [h1, Finset.sum_const, nsmul_eq_mul, hstar_card]
    field_simp [ne_of_gt hs_pos]
  unfold incQuad
  rw [hsum_y2, hsum_lam2]
  field_simp [ne_of_gt hs_pos]; ring

/-! ## Shared two-distance identity on triangle-free `s`-regular line graphs -/

/-- Exact `Cq d = 1` and `edgeSum Λ(X) d = (s² / 4) |W|` for any two-distance metric on `Λ(X)`
with `d2 = s / (2 (s - 1))`, `0 < d1 < d2`, and `2 + d1 / (d2 - d1) ≤ s`. -/
theorem two_dist_Cq_eq_one {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (X : SimpleGraph W) [DecidableRel X.Adj] [DecidableRel X.lineGraph.Adj]
    {s : ℕ} (hs : 3 ≤ s) (htf : X.CliqueFree 3) (hreg : X.IsRegularOfDegree s)
    {d1 d2 : ℝ} (hd1 : 0 < d1) (hd12 : d1 < d2)
    (hd2_eq : d2 = (s : ℝ) / (2 * ((s : ℝ) - 1)))
    (hβs : 2 + d1 / (d2 - d1) ≤ (s : ℝ))
    (d : X.edgeSet → X.edgeSet → ℝ)
    (hd_eq : ∀ e f : X.edgeSet, d e f = if e = f then 0 else if X.lineGraph.Adj e f then d2 else d1) :
    d ≠ 0 ∧ Cq d = 1 ∧ edgeSum X.lineGraph d = (s : ℝ) ^ 2 / 4 * (Fintype.card W : ℝ) := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty W›
  have hv0_deg : X.degree v₀ = s := hreg.degree_eq v₀
  have hEne : X.edgeFinset.Nonempty := by
    have hpos : 0 < (X.neighborFinset v₀).card := by rw [show (X.neighborFinset v₀).card = s from hv0_deg]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨s(v₀, u), X.mem_edgeFinset.mpr ((X.mem_neighborFinset v₀ u).mp hu)⟩
  have hs_r : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hd2_pos : 0 < d2 := by linarith
  set β : ℝ := 2 + d1 / (d2 - d1)
  have hβ1 : 1 < β := by
    dsimp only [β]; linarith [div_pos hd1 (sub_pos.mpr hd12)]
  -- Quadratic identity: `2 ∑_{e,f} lam e lam f d e f = 2 d1 + 2 (d2 - d1) incQuad X β lam`!
  have hquad_id : ∀ lam ∈ probVec X.edgeSet,
      2 * ∑ e : X.edgeSet, ∑ f : X.edgeSet, lam e * lam f * d e f =
        2 * d1 + 2 * (d2 - d1) * incQuad X β lam := by
    intro lam hlam
    -- Identity: `∑_{e,f: Λ(X).Adj e f} lam e lam f = ∑_v y_v² - 2 ∑_e lam e²`
    have hadj_sum : ∑ e : X.edgeSet, ∑ f : X.edgeSet,
        (if X.lineGraph.Adj e f then lam e * lam f else 0) =
        (∑ v : W, edgeMarginal X lam v ^ 2) - 2 * ∑ e : X.edgeSet, lam e ^ 2 := by
      have h1 : ∑ v : W, edgeMarginal X lam v ^ 2 =
          ∑ e : X.edgeSet, ∑ f : X.edgeSet,
            lam e * lam f * ((Finset.univ.filter fun v : W => v ∈ e.1 ∧ v ∈ f.1).card : ℝ) := by
        have hstep : ∀ v : W, edgeMarginal X lam v ^ 2 =
            ∑ e : X.edgeSet, ∑ f : X.edgeSet,
              if v ∈ e.1 ∧ v ∈ f.1 then lam e * lam f else 0 := fun v => by
          unfold edgeMarginal
          rw [sq, Finset.sum_mul]
          simp_rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hve : v ∈ e.1
          · simp only [hve, ↓reduceIte, true_and]
          · simp [hve]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hcard_inter : ∀ e f : X.edgeSet,
          ((Finset.univ.filter fun v : W => v ∈ e.1 ∧ v ∈ f.1).card : ℝ) =
            if e = f then 2 else if X.lineGraph.Adj e f then 1 else 0 := by
        intro e f
        by_cases hef : e = f
        · subst hef
          simp only [↓reduceIte, and_self]
          rcases e with ⟨e, heX⟩
          induction e using Sym2.ind with
          | h u v =>
            have hfilt : (Finset.univ.filter fun w : W => w ∈ s(u, v)) = {u, v} := by
              ext w; simp [Sym2.mem_iff]
            rw [hfilt, Finset.card_pair (X.ne_of_adj heX)]; norm_num
        · simp only [hef, ↓reduceIte]
          by_cases hadj : X.lineGraph.Adj e f
          · simp only [hadj, ↓reduceIte]
            obtain ⟨_, v0, hv0e, hv0f⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
            have hfilt : (Finset.univ.filter fun v : W => v ∈ e.1 ∧ v ∈ f.1) = {v0} := by
              ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              refine ⟨fun ⟨hve, hvf⟩ => ?_, fun h => h ▸ ⟨hv0e, hv0f⟩⟩
              by_contra hne
              apply hef; apply Subtype.ext
              exact (sym2_eq_of_mem_ne hne hve hv0e).trans (sym2_eq_of_mem_ne hne hvf hv0f).symm
            rw [hfilt, Finset.card_singleton]; norm_num
          · simp only [hadj, ↓reduceIte]
            have hemp : (Finset.univ.filter fun v : W => v ∈ e.1 ∧ v ∈ f.1) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              rintro v _ ⟨hve, hvf⟩
              exact hadj (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hef, v, hve, hvf⟩)
            rw [hemp, Finset.card_empty]; norm_num
      rw [h1]
      have hsplit : ∑ e : X.edgeSet, ∑ f : X.edgeSet,
          lam e * lam f * (if e = f then (2 : ℝ) else if X.lineGraph.Adj e f then 1 else 0) =
          2 * (∑ e : X.edgeSet, lam e ^ 2) +
          ∑ e : X.edgeSet, ∑ f : X.edgeSet, (if X.lineGraph.Adj e f then lam e * lam f else 0) := by
        have hterm : ∀ e f : X.edgeSet,
            lam e * lam f * (if e = f then (2 : ℝ) else if X.lineGraph.Adj e f then 1 else 0) =
            (if e = f then 2 * lam e ^ 2 else 0) + (if X.lineGraph.Adj e f then lam e * lam f else 0) := fun e f => by
          by_cases hef : e = f
          · subst hef; simp; ring
          · by_cases ha : X.lineGraph.Adj e f <;> simp [hef, ha]
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_eq_single e]
        · simp
        · intro f _ hfe; simp [Ne.symm hfe]
        · intro h; exact absurd (Finset.mem_univ e) h
      simp_rw [hcard_inter]
      linarith
    -- Now expand `∑_{e,f} lam e lam f d e f`
    have hsum_all : ∑ e : X.edgeSet, ∑ f : X.edgeSet, lam e * lam f = 1 := by
      have h1 : ∑ e : X.edgeSet, ∑ f : X.edgeSet, lam e * lam f =
          (∑ e : X.edgeSet, lam e) * (∑ f : X.edgeSet, lam f) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
      rw [h1, hlam.2, mul_one]
    have hsum_d : ∑ e : X.edgeSet, ∑ f : X.edgeSet, lam e * lam f * d e f =
        d1 * (1 - ∑ e : X.edgeSet, lam e ^ 2) +
        (d2 - d1) * ∑ e : X.edgeSet, ∑ f : X.edgeSet, (if X.lineGraph.Adj e f then lam e * lam f else 0) := by
      have hterm : ∀ e f : X.edgeSet,
          lam e * lam f * d e f =
          d1 * (lam e * lam f) - d1 * (if e = f then lam e ^ 2 else 0) +
          (d2 - d1) * (if X.lineGraph.Adj e f then lam e * lam f else 0) := fun e f => by
        rw [hd_eq]
        by_cases hef : e = f
        · subst hef; simp; ring
        · by_cases ha : X.lineGraph.Adj e f <;> simp [hef, ha] <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hdiag : ∑ e : X.edgeSet, ∑ f : X.edgeSet, (if e = f then lam e ^ 2 else 0) =
          ∑ e : X.edgeSet, lam e ^ 2 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_eq_single e]
        · simp
        · intro f _ hfe; simp [Ne.symm hfe]
        · intro h; exact absurd (Finset.mem_univ e) h
      have hprod1 : ∑ e : X.edgeSet, lam e * ∑ f : X.edgeSet, lam f = 1 := by
        simp_rw [← Finset.sum_mul, hlam.2, mul_one]
      rw [hdiag, hprod1]; ring
    rw [hsum_d, hadj_sum]
    unfold incQuad
    dsimp only [β]
    have hdne : d2 - d1 ≠ 0 := ne_of_gt (sub_pos.mpr hd12)
    field_simp [hdne]; ring
  -- Apply Lemma 2.1!
  obtain ⟨h21_ub, h21_eq⟩ := lemma_ks_triangleFreeQuad W X s β htf hEne (fun v => le_of_eq (hreg.degree_eq v)) hβ1 hβs
  have hval_one : 2 * d1 + 2 * (d2 - d1) * (1 - (β - 1) / (s : ℝ)) = 1 := by
    have hdne : d2 - d1 ≠ 0 := ne_of_gt (sub_pos.mpr hd12)
    have h1 : 2 * d1 + 2 * (d2 - d1) * (1 - (β - 1) / (s : ℝ)) = 2 * d2 * (1 - 1 / (s : ℝ)) := by
      dsimp only [β]; field_simp [hdne, ne_of_gt hs_pos]; ring
    rw [h1, hd2_eq]
    field_simp [ne_of_gt hs_pos, ne_of_gt hs1_pos]
  have hCq_eq : Cq d = 1 := by
    unfold Cq
    have hle_half : sSup ((fun w : X.edgeSet → ℝ => ∑ e, ∑ f, w e * w f * d e f) '' probVec X.edgeSet) ≤ 1 / 2 := by
      refine csSup_le ?_ ?_
      · obtain ⟨lam0, hlam0, _⟩ := h21_eq v₀ hv0_deg
        exact ⟨_, lam0, hlam0, rfl⟩
      · rintro _ ⟨lam, hlam, rfl⟩
        have hq := hquad_id lam hlam
        have hle := h21_ub lam hlam
        nlinarith
    have hge_half : 1 / 2 ≤ sSup ((fun w : X.edgeSet → ℝ => ∑ e, ∑ f, w e * w f * d e f) '' probVec X.edgeSet) := by
      obtain ⟨lam0, hlam0, heq0⟩ := h21_eq v₀ hv0_deg
      have hbdd : BddAbove ((fun w : X.edgeSet → ℝ => ∑ e, ∑ f, w e * w f * d e f) '' probVec X.edgeSet) := by
        refine ⟨1 / 2, ?_⟩
        rintro _ ⟨lam, hlam, rfl⟩
        nlinarith [hquad_id lam hlam, h21_ub lam hlam]
      have hmem : (1 / 2 : ℝ) ∈ (fun w : X.edgeSet → ℝ => ∑ e, ∑ f, w e * w f * d e f) '' probVec X.edgeSet := by
        refine ⟨lam0, hlam0, ?_⟩
        have := hquad_id lam0 hlam0
        rw [heq0, hval_one] at this; linarith
      exact le_csSup hbdd hmem
    linarith
  have hd_ne : d ≠ 0 := by
    intro h0
    have hCq0 : Cq d = 0 := by
      rw [h0]; unfold Cq
      have hset : ((fun w : X.edgeSet → ℝ => ∑ e, ∑ f, w e * w f * (0 : X.edgeSet → X.edgeSet → ℝ) e f) ''
          probVec X.edgeSet) = {0} := by
        ext r; simp only [Set.mem_image, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
          Set.mem_singleton_iff]
        obtain ⟨lam0, hlam0, _⟩ := h21_eq v₀ hv0_deg
        exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨lam0, hlam0, h.symm⟩⟩
      rw [hset, csSup_singleton, mul_zero]
    linarith
  -- Compute `edgeSum X.lineGraph d = |E(Λ(X))| * d2 = |W| * (s (s - 1) / 2) * (s / (2 (s - 1))) = (s²/4) |W|`
  have hedge : edgeSum X.lineGraph d = (s : ℝ) ^ 2 / 4 * (Fintype.card W : ℝ) := by
    have hcard_E : (X.lineGraph.edgeFinset.card : ℝ) = (Fintype.card W : ℝ) * (s : ℝ) * ((s : ℝ) - 1) / 2 := by
      have hhand := X.lineGraph.sum_degrees_eq_twice_card_edges
      have hdeg_L : ∀ e : X.edgeSet, X.lineGraph.degree e = 2 * (s - 1) := by
        intro e
        rcases e with ⟨e, heX⟩
        induction e using Sym2.ind with
        | h u v =>
          have huv : u ≠ v := X.ne_of_adj heX
          have hN : X.lineGraph.neighborFinset ⟨s(u, v), heX⟩ =
              ((X.incidenceFinset u).subtype (· ∈ X.edgeSet) ∪
               (X.incidenceFinset v).subtype (· ∈ X.edgeSet)).erase ⟨s(u, v), heX⟩ := by
            ext f
            rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_union,
              Finset.mem_subtype, Finset.mem_subtype, SimpleGraph.mem_incidenceFinset,
              SimpleGraph.mem_incidenceFinset, SimpleGraph.lineGraph_adj_iff_exists]
            constructor
            · rintro ⟨hne, w, hw1, hw2⟩
              refine ⟨hne.symm, ?_⟩
              rcases Sym2.mem_iff.mp hw1 with rfl | rfl
              · exact Or.inl ⟨f.2, hw2⟩
              · exact Or.inr ⟨f.2, hw2⟩
            · rintro ⟨hne, ⟨_, hwu⟩ | ⟨_, hwv⟩⟩
              · exact ⟨hne.symm, u, Sym2.mem_mk_left u v, hwu⟩
              · exact ⟨hne.symm, v, Sym2.mem_mk_right u v, hwv⟩
          have hmem_u : (⟨s(u, v), heX⟩ : X.edgeSet) ∈ (X.incidenceFinset u).subtype (· ∈ X.edgeSet) :=
            Finset.mem_subtype.mpr (SimpleGraph.mem_incidenceFinset.mpr ⟨heX, Sym2.mem_mk_left u v⟩)
          have hmem_v : (⟨s(u, v), heX⟩ : X.edgeSet) ∈ (X.incidenceFinset v).subtype (· ∈ X.edgeSet) :=
            Finset.mem_subtype.mpr (SimpleGraph.mem_incidenceFinset.mpr ⟨heX, Sym2.mem_mk_right u v⟩)
          have hinter : (X.incidenceFinset u).subtype (· ∈ X.edgeSet) ∩
              (X.incidenceFinset v).subtype (· ∈ X.edgeSet) = {⟨s(u, v), heX⟩} := by
            ext f
            simp only [Finset.mem_inter, Finset.mem_subtype, SimpleGraph.mem_incidenceFinset,
              Finset.mem_singleton]
            constructor
            · rintro ⟨⟨_, hu⟩, ⟨_, hv⟩⟩
              exact Subtype.ext (sym2_eq_of_mem_ne huv hu hv)
            · rintro rfl; exact ⟨⟨heX, Sym2.mem_mk_left u v⟩, ⟨heX, Sym2.mem_mk_right u v⟩⟩
          have hcu : ((X.incidenceFinset u).subtype (· ∈ X.edgeSet)).card = s := by
            rw [← hreg.degree_eq u, ← SimpleGraph.card_incidenceFinset_eq_degree]
            refine Finset.card_bij (fun f _ => f.1) (fun _ hf => (Finset.mem_subtype.mp hf))
              (fun _ _ _ _ h => Subtype.ext h) (fun f hf => ⟨⟨f, (SimpleGraph.mem_incidenceFinset.mp hf).1⟩,
                Finset.mem_subtype.mpr hf, rfl⟩)
          have hcv : ((X.incidenceFinset v).subtype (· ∈ X.edgeSet)).card = s := by
            rw [← hreg.degree_eq v, ← SimpleGraph.card_incidenceFinset_eq_degree]
            refine Finset.card_bij (fun f _ => f.1) (fun _ hf => (Finset.mem_subtype.mp hf))
              (fun _ _ _ _ h => Subtype.ext h) (fun f hf => ⟨⟨f, (SimpleGraph.mem_incidenceFinset.mp hf).1⟩,
                Finset.mem_subtype.mpr hf, rfl⟩)
          change (X.lineGraph.neighborFinset ⟨s(u, v), heX⟩).card = 2 * (s - 1)
          rw [hN, Finset.card_erase_of_mem (Finset.mem_union_left _ hmem_u)]
          have hu_card := Finset.card_union_add_card_inter
            ((X.incidenceFinset u).subtype (· ∈ X.edgeSet))
            ((X.incidenceFinset v).subtype (· ∈ X.edgeSet))
          rw [hcu, hcv, hinter, Finset.card_singleton] at hu_card
          omega
      have hcard_EX : 2 * X.edgeFinset.card = Fintype.card W * s := by
        have h := X.sum_degrees_eq_twice_card_edges
        simp_rw [hreg.degree_eq] at h
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
        omega
      have hcard_type : Fintype.card X.edgeSet = X.edgeFinset.card := by
        rw [← Set.toFinset_card]; rfl
      simp_rw [hdeg_L] at hhand
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_type] at hhand
      have hhand_r : (X.edgeFinset.card : ℝ) * (2 * ((s : ℝ) - 1)) = 2 * (X.lineGraph.edgeFinset.card : ℝ) := by
        have hs1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
        have := congrArg (Nat.cast (R := ℝ)) hhand
        push_cast at this
        rw [hs1] at this; linarith
      have hEX_r : 2 * (X.edgeFinset.card : ℝ) = (Fintype.card W : ℝ) * (s : ℝ) := by
        exact_mod_cast hcard_EX
      nlinarith
    have hsum_edge : edgeSum X.lineGraph d = (X.lineGraph.edgeFinset.card : ℝ) * d2 := by
      unfold edgeSum
      have hconst : ∑ e ∈ X.lineGraph.edgeFinset,
          Sym2.lift ⟨fun a b => (d a b + d b a) / 2, fun _ _ => by ring⟩ e =
          ∑ _e ∈ X.lineGraph.edgeFinset, d2 := by
        refine Finset.sum_congr rfl fun e he => ?_
        induction e using Sym2.ind with
        | h a b =>
          have hadj : X.lineGraph.Adj a b := X.lineGraph.mem_edgeFinset.mp he
          have hab : a ≠ b := X.lineGraph.ne_of_adj hadj
          simp only [Sym2.lift_mk, hd_eq, hab, hab.symm, ↓reduceIte, hadj, hadj.symm]
          ring
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_edge, hcard_E, hd2_eq]
    field_simp [ne_of_gt hs1_pos]; ring
  exact ⟨hd_ne, hCq_eq, hedge⟩

/-! ## Proposition 3.1: Universal CAT(0) and Ptolemaic attainment for all `s ≥ 5` -/

/-- **Proposition 3.1 (`Proposition_Ks_CubicalCAT0`)**. -/
theorem _root_.CapsetPaper.PartII.proposition_ks_cubicalCAT0 : Proposition_Ks_CubicalCAT0 := by
  classical
  refine ⟨proposition_ks_cubicalCAT0_part1, fun W _ _ _ X _ _ s hs htf hreg => ?_⟩
  have hs_r : (5 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  set r := (s : ℝ) / (4 * ((s : ℝ) - 1))
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  obtain ⟨Y, _, hcat, p, hp⟩ := proposition_ks_cubicalCAT0_part1 X.edgeSet X.lineGraph r hr_pos
  let d : X.edgeSet → X.edgeSet → ℝ := fun e f => dist (p e) (p f)
  have hd1_pos : 0 < r * Real.sqrt 2 := mul_pos hr_pos (Real.sqrt_pos.mpr (by norm_num))
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    have : Real.sqrt 2 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hd12 : r * Real.sqrt 2 < 2 * r := by nlinarith
  have hd2_eq : 2 * r = (s : ℝ) / (2 * ((s : ℝ) - 1)) := by
    dsimp only [r]; field_simp [ne_of_gt hs1_pos]; ring
  have hβs : 2 + (r * Real.sqrt 2) / (2 * r - r * Real.sqrt 2) ≤ (s : ℝ) := by
    have hdenom : 0 < 2 * r - r * Real.sqrt 2 := by linarith
    have hsimp : (r * Real.sqrt 2) / (2 * r - r * Real.sqrt 2) = 1 + Real.sqrt 2 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [ne_of_gt hdenom]; nlinarith
    rw [hsimp]
    linarith
  obtain ⟨hd_ne, hCq, hedge⟩ := two_dist_Cq_eq_one X (by omega) htf hreg hd1_pos hd12 hd2_eq hβs d hp
  -- Upper bound `kappaM X.lineGraph ≤ (s² / 4) * |W|` via `kappaM_le_cliquePartition` on vertex stars
  obtain ⟨hpart, hTcard⟩ := CapsetPaper.PartII.LineHard.lineGraph_star_partition X (by omega : 2 ≤ s) hreg
  have hKM_le : kappaM X.lineGraph ≤ (s : ℝ) ^ 2 / 4 * (Fintype.card W : ℝ) := by
    have hcov := CapsetPaper.PartII.Clique.kappaM_le_cliquePartition hpart
    rw [hTcard] at hcov; linarith
  have hcat_cfg : IsCAT0Config d := ⟨Y, inferInstance, hcat, p, fun _ _ => rfl⟩
  have hcat_pseudo : ∀ d' : X.edgeSet → X.edgeSet → ℝ, IsCAT0Config d' → IsPseudometric d' := by
    rintro d' ⟨Z, _, _, q, hq⟩
    exact ⟨fun u => by rw [hq, dist_self], fun u v => by rw [hq, hq, dist_comm],
      fun u v w => by rw [hq, hq, hq]; exact dist_triangle _ _ _⟩
  have hK_ge : (s : ℝ) ^ 2 / 4 * (Fintype.card W : ℝ) ≤ kappa X.lineGraph := by
    have hle := CapsetPaper.PartII.Colour.edgeSum_le_kappaOver_of X.lineGraph IsCAT0Config hcat_pseudo hcat_cfg
    rw [hedge, hCq, mul_one] at hle
    exact hle
  have hcat_ptol : ∀ d' : X.edgeSet → X.edgeSet → ℝ, IsCAT0Config d' → IsPseudometric d' ∧ IsPtolemaic d' := by
    intro d' hd'
    refine ⟨hcat_pseudo d' hd', ?_⟩
    obtain ⟨Z, _, hZ, q, hq⟩ := hd'
    intro a b c e
    simp only [hq]
    exact cat0_Ptolemaic Z hZ (q a) (q b) (q c) (q e)
  have hK_le_KP : kappa X.lineGraph ≤ kappaP X.lineGraph :=
    CapsetPaper.PartII.Colour.kappaOver_le_of X.lineGraph IsCAT0Config hcat_pseudo
      (CapsetPaper.PartII.Colour.kappaOver_nonneg_of X.lineGraph _ fun _ h => h.1)
      fun _ hd' => CapsetPaper.PartII.Colour.edgeSum_le_kappaOver_of X.lineGraph _ (fun _ h => h.1) (hcat_ptol _ hd')
  have hKP_le_KM : kappaP X.lineGraph ≤ kappaM X.lineGraph :=
    CapsetPaper.PartII.Clique.kappaP_le_kappaM_direct X.lineGraph
  exact ⟨le_antisymm (hK_le_KP.trans (hKP_le_KM.trans hKM_le)) hK_ge,
         le_antisymm (hKP_le_KM.trans hKM_le) (hK_ge.trans hK_le_KP)⟩

/-! ## Proposition 3.2: Finite `ℓ₂`-product of metric stars (`s ≥ 7`) -/

/-- Helper: squared `L²` distance on `WithLp 2 (W → X)` for any `MetricSpace X` (no norm needed). -/
theorem piLp_dist_sq_metric {W X : Type*} [Fintype W] [MetricSpace X]
    (a b : WithLp 2 (W → X)) :
    dist a b ^ 2 = ∑ w : W, dist (a w) (b w) ^ 2 := by
  have h1 : dist a b = (∑ w : W, dist (a w) (b w) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    simpa only [ENNReal.toReal_ofNat] using
      PiLp.dist_eq_sum (p := (2 : ENNReal)) (by norm_num : 0 < (2 : ENNReal).toReal) a b
  have h2 : ∑ w : W, dist (a w) (b w) ^ (2 : ℝ) = ∑ w : W, dist (a w) (b w) ^ 2 :=
    Finset.sum_congr rfl fun w _ => Real.rpow_two (dist (a w) (b w))
  rw [h1, h2, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Any finite `ℓ₂`-product `WithLp 2 (W → X)` of a CAT(0) space `X` is CAT(0). -/
theorem piLp_isCAT0 {W X : Type*} [Fintype W] [MetricSpace X] (hX : IsCAT0 X) :
    IsCAT0 (WithLp 2 (W → X)) := by
  have hdist_sq : ∀ (a b : WithLp 2 (W → X)), dist a b ^ 2 = ∑ w : W, dist (a w) (b w) ^ 2 :=
    piLp_dist_sq_metric
  refine ⟨fun a b => ?_, fun a b c m hm => ?_⟩
  · -- Coordinatewise constant-speed geodesics
    choose γ hγ using fun w : W => hX.1 (a w) (b w)
    let L := dist a b
    let c : ℝ → WithLp 2 (W → X) := fun t =>
      WithLp.toLp 2 (fun w : W => if L = 0 then a w else γ w ((t / L) * dist (a w) (b w)))
    refine ⟨c, ?_, ?_, ?_⟩
    · apply WithLp.ofLp_injective; funext w
      dsimp only [c]; split_ifs
      · rfl
      · simp [(hγ w).1]
    · apply WithLp.ofLp_injective; funext w
      dsimp only [c]; split_ifs with h0
      · have hab : a = b := dist_eq_zero.mp h0
        rw [hab]
      · rw [div_self h0, one_mul, (hγ w).2.1]
    · intro s hs t ht
      by_cases h0 : L = 0
      · have hs0 : s = 0 := le_antisymm (h0 ▸ hs.2) hs.1
        have ht0 : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1
        simp [hs0, ht0]
      · have hLpos : 0 < L := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
        have hsq : dist (c s) (c t) ^ 2 = |s - t| ^ 2 := by
          rw [hdist_sq]
          have hcoord : ∀ w : W, dist (c s w) (c t w) ^ 2 = ((s - t) / L) ^ 2 * dist (a w) (b w) ^ 2 := by
            intro w
            dsimp only [c]; simp only [h0, ↓reduceIte]
            have hsw : s / L * dist (a w) (b w) ∈ Icc 0 (dist (a w) (b w)) :=
              ⟨mul_nonneg (div_nonneg hs.1 (le_of_lt hLpos)) dist_nonneg,
               mul_le_of_le_one_left dist_nonneg ((div_le_one hLpos).mpr hs.2)⟩
            have htw : t / L * dist (a w) (b w) ∈ Icc 0 (dist (a w) (b w)) :=
              ⟨mul_nonneg (div_nonneg ht.1 (le_of_lt hLpos)) dist_nonneg,
               mul_le_of_le_one_left dist_nonneg ((div_le_one hLpos).mpr ht.2)⟩
            rw [(hγ w).2.2 _ hsw _ htw, ← sub_mul, ← sub_div, sq_abs, mul_pow]
          simp_rw [hcoord, ← Finset.mul_sum, ← hdist_sq a b]
          rw [sq_abs]
          change ((s - t) / L) ^ 2 * L ^ 2 = (s - t) ^ 2
          field_simp [h0]
        nlinarith [dist_nonneg (x := c s) (y := c t), abs_nonneg (s - t)]
  · -- Coordinatewise midpoints via Cauchy–Schwarz: if `IsMidpoint m b c`, then `∀ w, IsMidpoint (m w) (b w) (c w)`!
    have hmid_w : ∀ w : W, IsMidpoint (m w) (b w) (c w) := by
      -- Sum `2 (d(b w, m w)² + d(m w, c w)²) - d(b w, c w)² = 0`, and each term is `≥ 0`!
      have hterm_nn : ∀ w : W, 0 ≤ 2 * (dist (b w) (m w) ^ 2 + dist (m w) (c w) ^ 2) - dist (b w) (c w) ^ 2 := fun w => by
        have htri := dist_triangle (b w) (m w) (c w)
        nlinarith [sq_nonneg (dist (b w) (m w) - dist (m w) (c w)), dist_nonneg (x := b w) (y := c w)]
      have hsum0 : ∑ w : W, (2 * (dist (b w) (m w) ^ 2 + dist (m w) (c w) ^ 2) - dist (b w) (c w) ^ 2) = 0 := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← hdist_sq]
        rw [hm.1, hm.2]; ring
      intro w
      have hw0 : 2 * (dist (b w) (m w) ^ 2 + dist (m w) (c w) ^ 2) - dist (b w) (c w) ^ 2 = 0 :=
        le_antisymm (hsum0 ▸ Finset.single_le_sum (fun u _ => hterm_nn u) (Finset.mem_univ w)) (hterm_nn w)
      have htri := dist_triangle (b w) (m w) (c w)
      have heq : dist (b w) (m w) = dist (m w) (c w) := by
        have hsq : (dist (b w) (m w) - dist (m w) (c w)) ^ 2 ≤ 0 := by
          nlinarith [dist_nonneg (x := b w) (y := c w)]
        have := le_antisymm hsq (sq_nonneg _)
        linarith [sq_eq_zero_iff.mp this]
      have hsum : dist (b w) (m w) + dist (m w) (c w) = dist (b w) (c w) := by
        have : (dist (b w) (m w) + dist (m w) (c w)) ^ 2 = dist (b w) (c w) ^ 2 := by nlinarith
        nlinarith [dist_nonneg (x := b w) (y := m w), dist_nonneg (x := m w) (y := c w),
          dist_nonneg (x := b w) (y := c w)]
      exact ⟨by linarith, by linarith⟩
    rw [hdist_sq, hdist_sq, hdist_sq, hdist_sq]
    have hcn := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hX.2 (a w) (b w) (c w) (m w) (hmid_w w)
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div] at hcn
    exact hcn

/-- **Proposition 3.2 (`Proposition_Ks_StarProd`)**: attainment inside `WithLp 2 (W → metricStar s r)`
for every nonempty triangle-free `s`-regular graph `X` (`s ≥ 7`). -/
theorem _root_.CapsetPaper.PartII.proposition_ks_starProd : Proposition_Ks_StarProd := by
  classical
  intro W _ _ _ X _ _ s hs htf hreg r
  have hs_r : (7 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  refine ⟨piLp_isCAT0 (metricStar_CAT0 s r), ?_⟩
  -- For each vertex `w`, enumerate its `s` incident edges by `Fin s`
  have hcard_inc : ∀ w : W, Fintype.card {e : X.edgeSet // w ∈ e.1} = s := fun w => by
    rw [← hreg.degree_eq w, ← SimpleGraph.card_incidenceFinset_eq_degree, Fintype.card_subtype]
    refine Finset.card_bij (fun e _ => e.1)
      (fun e he => SimpleGraph.mem_incidenceFinset.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun e he => ⟨⟨e, (SimpleGraph.mem_incidenceFinset.mp he).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.mem_incidenceFinset.mp he).2⟩, rfl⟩)
  let legIdx : ∀ (w : W), {e : X.edgeSet // w ∈ e.1} ≃ Fin s :=
    fun w => Fintype.equivFinOfCardEq (hcard_inc w)
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) r := ⟨le_refl _, le_of_lt hr_pos⟩
  have hr_mem : r ∈ Icc (0 : ℝ) r := ⟨le_of_lt hr_pos, le_refl _⟩
  let i0 : Fin s := ⟨0, by omega⟩
  let center : metricStar s r := starPt i0 0 h0_mem
  let p : X.edgeSet → WithLp 2 (W → metricStar s r) := fun e =>
    WithLp.toLp 2 (fun w : W =>
      if hw : w ∈ e.1 then starPt (legIdx w ⟨e, hw⟩) r hr_mem else center)
  have hp_dist : ∀ e f : X.edgeSet,
      dist (p e) (p f) = if e = f then 0 else if X.lineGraph.Adj e f then r * Real.sqrt 6 else 2 * r := by
    intro e f
    by_cases hef : e = f
    · subst hef; simp
    · simp only [hef, ↓reduceIte]
      have hsq : dist (p e) (p f) ^ 2 =
          ∑ w : W, dist (p e w) (p f w) ^ 2 := piLp_dist_sq_metric (p e) (p f)
      -- Compute coordinatewise squared distance at every `w : W`
      have hcoord : ∀ w : W, dist (p e w) (p f w) ^ 2 =
          if w ∈ e.1 ∧ w ∈ f.1 then 4 * r ^ 2
          else if w ∈ e.1 ∨ w ∈ f.1 then r ^ 2
          else 0 := by
        intro w
        dsimp only [p]
        by_cases hwe : w ∈ e.1 <;> by_cases hwf : w ∈ f.1
        · simp only [hwe, hwf, ↓reduceDIte, and_self, ↓reduceIte]
          have hne_leg : legIdx w ⟨e, hwe⟩ ≠ legIdx w ⟨f, hwf⟩ := fun h =>
            hef (congrArg Subtype.val ((legIdx w).injective h))
          rw [dist_starPt' _ _ _ _ hr_mem hr_mem, ite_eq_right hne_leg]; ring
        · simp only [hwe, hwf, ↓reduceDIte, and_false, true_or, ↓reduceIte, center]
          rw [dist_starPt_center _ _ _ hr_mem]
        · simp only [hwe, hwf, ↓reduceDIte, false_and, or_true, ↓reduceIte, center]
          rw [dist_comm, dist_starPt_center _ _ _ hr_mem]
        · simp only [hwe, hwf, ↓reduceDIte, and_false, or_self, ↓reduceIte, dist_self,
            zero_pow (by norm_num : 2 ≠ 0)]
      -- Every edge `e` has `2` vertices, and `e, f` share `1` vertex iff `X.lineGraph.Adj e f` else `0`
      have hcard_e : (Finset.univ.filter fun w : W => w ∈ e.1).card = 2 := by
        rcases e with ⟨e, heX⟩
        induction e using Sym2.ind with
        | h u v =>
          have : (Finset.univ.filter fun w : W => w ∈ s(u, v)) = {u, v} := by ext w; simp [Sym2.mem_iff]
          rw [this, Finset.card_pair (X.ne_of_adj heX)]
      have hcard_f : (Finset.univ.filter fun w : W => w ∈ f.1).card = 2 := by
        rcases f with ⟨f, hfX⟩
        induction f using Sym2.ind with
        | h u v =>
          have : (Finset.univ.filter fun w : W => w ∈ s(u, v)) = {u, v} := by ext w; simp [Sym2.mem_iff]
          rw [this, Finset.card_pair (X.ne_of_adj hfX)]
      have hsum_split : ∑ w : W, dist (p e w) (p f w) ^ 2 =
          4 * r ^ 2 * ((Finset.univ.filter fun w : W => w ∈ e.1 ∧ w ∈ f.1).card : ℝ) +
          r ^ 2 * ((Finset.univ.filter fun w : W => (w ∈ e.1 ∨ w ∈ f.1) ∧ ¬ (w ∈ e.1 ∧ w ∈ f.1)).card : ℝ) := by
        simp_rw [hcoord]
        have hterm : ∀ w : W,
            (if w ∈ e.1 ∧ w ∈ f.1 then 4 * r ^ 2 else if w ∈ e.1 ∨ w ∈ f.1 then r ^ 2 else 0) =
            (if w ∈ e.1 ∧ w ∈ f.1 then 4 * r ^ 2 else 0) +
            (if (w ∈ e.1 ∨ w ∈ f.1) ∧ ¬ (w ∈ e.1 ∧ w ∈ f.1) then r ^ 2 else 0) := fun w => by
          by_cases h1 : w ∈ e.1 ∧ w ∈ f.1
          · simp [h1]
          · by_cases h2 : w ∈ e.1 ∨ w ∈ f.1 <;> simp [h1, h2]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
      have hsym_diff : (Finset.univ.filter fun w : W => (w ∈ e.1 ∨ w ∈ f.1) ∧ ¬ (w ∈ e.1 ∧ w ∈ f.1)).card +
          2 * (Finset.univ.filter fun w : W => w ∈ e.1 ∧ w ∈ f.1).card = 4 := by
        let Ae := Finset.univ.filter fun w : W => w ∈ e.1
        let Af := Finset.univ.filter fun w : W => w ∈ f.1
        have hu := Finset.card_union_add_card_inter Ae Af
        have h1 : (Finset.univ.filter fun w : W => w ∈ e.1 ∧ w ∈ f.1) = Ae ∩ Af := by ext w; simp [Ae, Af]
        have h2 : (Finset.univ.filter fun w : W => (w ∈ e.1 ∨ w ∈ f.1) ∧ ¬ (w ∈ e.1 ∧ w ∈ f.1)) =
            (Ae ∪ Af) \ (Ae ∩ Af) := by ext w; simp [Ae, Af]
        have hle_inter : (Ae ∩ Af).card ≤ (Ae ∪ Af).card := Finset.card_le_card Finset.inter_subset_union
        rw [h1, h2, Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_union]
        rw [hcard_e, hcard_f] at hu; omega
      by_cases hadj : X.lineGraph.Adj e f
      · simp only [hadj, ↓reduceIte]
        obtain ⟨_, v0, hv0e, hv0f⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
        have hinter1 : (Finset.univ.filter fun w : W => w ∈ e.1 ∧ w ∈ f.1).card = 1 := by
          have : (Finset.univ.filter fun w : W => w ∈ e.1 ∧ w ∈ f.1) = {v0} := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            refine ⟨fun ⟨hwe, hwf⟩ => ?_, fun h => h ▸ ⟨hv0e, hv0f⟩⟩
            by_contra hne; apply hef; apply Subtype.ext
            exact (sym2_eq_of_mem_ne hne hwe hv0e).trans (sym2_eq_of_mem_ne hne hwf hv0f).symm
          rw [this, Finset.card_singleton]
        have hdiff2 : (Finset.univ.filter fun w : W => (w ∈ e.1 ∨ w ∈ f.1) ∧ ¬ (w ∈ e.1 ∧ w ∈ f.1)).card = 2 := by
          omega
        rw [hsum_split, hinter1, hdiff2] at hsq
        have hsq6 : dist (p e) (p f) ^ 2 = (r * Real.sqrt 6) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num at hsq ⊢; linarith
        nlinarith [dist_nonneg (x := p e) (y := p f), mul_nonneg (le_of_lt hr_pos) (Real.sqrt_nonneg 6)]
      · simp only [hadj, ↓reduceIte]
        have hinter0 : (Finset.univ.filter fun w : W => w ∈ e.1 ∧ w ∈ f.1).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro w _ ⟨hwe, hwf⟩
          exact hadj (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hef, w, hwe, hwf⟩)
        have hdiff4 : (Finset.univ.filter fun w : W => (w ∈ e.1 ∨ w ∈ f.1) ∧ ¬ (w ∈ e.1 ∧ w ∈ f.1)).card = 4 := by
          omega
        rw [hsum_split, hinter0, hdiff4] at hsq
        have hsq4 : dist (p e) (p f) ^ 2 = (2 * r) ^ 2 := by norm_num at hsq ⊢; linarith
        nlinarith [dist_nonneg (x := p e) (y := p f)]
  have hsqrt6_gt2 : 2 < Real.sqrt 6 := by
    have : (2 : ℝ) ^ 2 < Real.sqrt 6 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 6]
  have hsqrt6_lt3 : Real.sqrt 6 < 3 := by
    have : Real.sqrt 6 ^ 2 < (3 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 6]
  have hd12 : 2 * r < r * Real.sqrt 6 := by nlinarith
  have hd2_eq : r * Real.sqrt 6 = (s : ℝ) / (2 * ((s : ℝ) - 1)) := by
    dsimp only [r]
    have h6 : Real.sqrt 6 ≠ 0 := ne_of_gt (by linarith)
    field_simp [h6, show (s : ℝ) - 1 ≠ 0 by linarith]
  have hβs : 2 + (2 * r) / (r * Real.sqrt 6 - 2 * r) ≤ (s : ℝ) := by
    have hdenom : 0 < r * Real.sqrt 6 - 2 * r := by linarith
    have hsimp : (2 * r) / (r * Real.sqrt 6 - 2 * r) = 2 + Real.sqrt 6 := by
      have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      field_simp [ne_of_gt hdenom]; nlinarith
    rw [hsimp]; linarith
  exact ⟨p, two_dist_Cq_eq_one X (by omega) htf hreg (by positivity) hd12 hd2_eq hβs _ hp_dist⟩

/-! ## Construction 3.3: Explicit connected triangle-free `s`-regular graphs `X_s` with no odd `k`-factor -/

/-- Parameter `a` of Construction 3.3: smallest odd integer with `2 a ≥ s + 1`. -/
def c33A (s : ℕ) : ℕ := if s % 4 = 1 then (s + 1) / 2 else (s + 3) / 2

/-- Cyclic `+1` on `{0, …, a - 1}` without variable modulus `% a` (omega-friendly). -/
def c33Succ (a n : ℕ) : ℕ := if n + 1 < a then n + 1 else 0

/-- Deleted-edge predicate on the balanced `C_5`-blowup `Fin 5 × Fin a` (`d = 2 a - s ∈ {1, 3}`). -/
def c33DropDir (a d : ℕ) (c : Fin 5) (i j : Fin a) : Prop :=
  let h := (a - 1) / 2
  ((c.1 = 0 ∨ c.1 = 2) ∧ i.1 ≤ h ∧ j.1 = i.1) ∨
  ((c.1 = 1 ∨ c.1 = 3) ∧ h < i.1 ∧ j.1 = i.1) ∨
  (c.1 = 4 ∧ i.1 ≤ h ∧ j.1 = i.1 + h) ∨
  (d = 3 ∧ j.1 = c33Succ a i.1)

instance (a d : ℕ) (c : Fin 5) (i j : Fin a) : Decidable (c33DropDir a d c i j) := by
  unfold c33DropDir; infer_instance

/-- Directed adjacency on `Fin 5 × Fin a` from class `c` to `(c + 1) mod 5`. -/
def c33BlockAdj (a d : ℕ) (u v : Fin 5 × Fin a) : Prop :=
  (v.1.1 = (u.1.1 + 1) % 5 ∧ ¬ c33DropDir a d u.1 u.2 v.2) ∨
  (u.1.1 = (v.1.1 + 1) % 5 ∧ ¬ c33DropDir a d v.1 v.2 u.2)

instance (a d : ℕ) : DecidableRel (c33BlockAdj a d) := by
  intro u v; unfold c33BlockAdj; infer_instance

/-- The odd component `C_s` on `Fin 5 × Fin a` (`5 a` vertices, triangle-free, connected,
`(0, h)` has degree `s - 1`, all other vertices have degree `s`). -/
def c33Block (s : ℕ) : SimpleGraph (Fin 5 × Fin (c33A s)) where
  Adj := c33BlockAdj (c33A s) (2 * c33A s - s)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega⟩

instance (s : ℕ) : DecidableRel (c33Block s).Adj := by
  intro u v; unfold c33Block; dsimp only; infer_instance

theorem c33A_props {s : ℕ} (hs : 5 ≤ s) (hodd : Odd s) :
    let a := c33A s
    let d := 2 * a - s
    let h := (a - 1) / 2
    Odd a ∧ 3 ≤ a ∧ (d = 1 ∨ d = 3) ∧ 2 * h + 1 = a ∧ (d = 3 → 5 ≤ a ∧ 2 ≤ h) ∧
    2 * a = s + d := by
  obtain ⟨m, rfl⟩ := hodd
  dsimp only [c33A]
  by_cases h1 : (2 * m + 1) % 4 = 1
  · simp only [h1, ↓reduceIte]
    refine ⟨⟨(m + 1) / 2, by omega⟩, by omega, Or.inl (by omega), by omega, fun h => by omega, by omega⟩
  · simp only [h1, ↓reduceIte]
    refine ⟨⟨(m + 2) / 2, by omega⟩, by omega, Or.inr (by omega), by omega, fun _ => ⟨by omega, by omega⟩, by omega⟩

theorem c33Block_cliqueFree (s : ℕ) : (c33Block s).CliqueFree 3 := by
  intro T hT
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hT.2
  have h1 : (c33Block s).Adj u v := hT.1 (by simp) (by simp) huv
  have h2 : (c33Block s).Adj u w := hT.1 (by simp) (by simp) huw
  have h3 : (c33Block s).Adj v w := hT.1 (by simp) (by simp) hvw
  have hu5 : u.1.1 < 5 := u.1.2
  have hv5 : v.1.1 < 5 := v.1.2
  have hw5 : w.1.1 < 5 := w.1.2
  rcases h1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases h2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases h3 with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega

theorem c33Block_degrees {s : ℕ} (hs : 5 ≤ s) (hodd : Odd s) :
    ∀ u : Fin 5 × Fin (c33A s),
    (c33Block s).degree u =
      if u.1.1 = 0 ∧ u.2.1 = (c33A s - 1) / 2 then s - 1 else s := by
  classical
  set a := c33A s
  set d := 2 * a - s
  set h := (a - 1) / 2
  intro u
  obtain ⟨_, ha3, hd13, h2h, hd3, h2a⟩ := c33A_props hs hodd
  have hu5 : u.1.1 < 5 := u.1.2
  have hui : u.2.1 < a := u.2.2
  let cnext : Fin 5 := ⟨(u.1.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩
  let cprev : Fin 5 := ⟨(u.1.1 + 4) % 5, Nat.mod_lt _ (by omega)⟩
  have hcn_ne : cnext ≠ cprev := fun hc => by
    have := congrArg Fin.val hc; dsimp [cnext, cprev] at this; omega
  have hN_split : (c33Block s).neighborFinset u =
      ((Finset.univ : Finset (Fin a)).filter (fun j => ¬ c33DropDir a d u.1 u.2 j)).image (fun j => (cnext, j)) ∪
      ((Finset.univ : Finset (Fin a)).filter (fun j => ¬ c33DropDir a d cprev j u.2)).image (fun j => (cprev, j)) := by
    ext ⟨c, j⟩
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    simp only [c33Block, c33BlockAdj, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro (⟨hc, hnd⟩ | ⟨hc, hnd⟩)
      · left; exact ⟨j, hnd, Fin.ext hc.symm, rfl⟩
      · right
        have hcp : cprev = c := Fin.ext (by dsimp [cprev]; have := c.2; omega)
        subst hcp; exact ⟨j, hnd, rfl, rfl⟩
    · rintro (⟨j', hnd, rfl, rfl⟩ | ⟨j', hnd, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, hnd⟩
      · exact Or.inr ⟨by dsimp [cprev]; omega, hnd⟩
  have hdisj : Disjoint
      (((Finset.univ : Finset (Fin a)).filter (fun j => ¬ c33DropDir a d u.1 u.2 j)).image (fun j => (cnext, j)))
      (((Finset.univ : Finset (Fin a)).filter (fun j => ¬ c33DropDir a d cprev j u.2)).image (fun j => (cprev, j))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hx2
    exact hcn_ne (Prod.mk.inj h2).1.symm
  have hdeg_eq : (c33Block s).degree u =
      (a - ((Finset.univ : Finset (Fin a)).filter (fun j => c33DropDir a d u.1 u.2 j)).card) +
      (a - ((Finset.univ : Finset (Fin a)).filter (fun j => c33DropDir a d cprev j u.2)).card) := by
    change ((c33Block s).neighborFinset u).card = _
    rw [hN_split, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h' => (Prod.mk.inj h').2),
      Finset.card_image_of_injective _ (fun _ _ h' => (Prod.mk.inj h').2)]
    have hcomp : ∀ (p : Fin a → Prop) [DecidablePred p],
        ((Finset.univ : Finset (Fin a)).filter (fun j => ¬ p j)).card =
        a - ((Finset.univ : Finset (Fin a)).filter p).card := fun p _ => by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a))) p
      rw [Finset.card_univ, Fintype.card_fin] at h1; omega
    rw [hcomp, hcomp]
  -- Count forward dropped edges at `u` and backward dropped edges at `u`
  have hfwd : ((Finset.univ : Finset (Fin a)).filter (fun j => c33DropDir a d u.1 u.2 j)).card =
      (if ((u.1.1 = 0 ∨ u.1.1 = 2) ∧ u.2.1 ≤ h) ∨ ((u.1.1 = 1 ∨ u.1.1 = 3) ∧ h < u.2.1) ∨
          (u.1.1 = 4 ∧ u.2.1 ≤ h) then 1 else 0) + (if d = 3 then 1 else 0) := by
    let g1 : Finset (Fin a) := Finset.univ.filter fun j =>
      ((u.1.1 = 0 ∨ u.1.1 = 2) ∧ u.2.1 ≤ h ∧ j.1 = u.2.1) ∨
      ((u.1.1 = 1 ∨ u.1.1 = 3) ∧ h < u.2.1 ∧ j.1 = u.2.1) ∨
      (u.1.1 = 4 ∧ u.2.1 ≤ h ∧ j.1 = u.2.1 + h)
    let g2 : Finset (Fin a) := Finset.univ.filter fun j => d = 3 ∧ j.1 = c33Succ a u.2.1
    have hun : (Finset.univ.filter fun j => c33DropDir a d u.1 u.2 j) = g1 ∪ g2 := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, g1, g2]
      unfold c33DropDir
      constructor
      · rintro (h' | h' | h' | h')
        · exact Or.inl (Or.inl h')
        · exact Or.inl (Or.inr (Or.inl h'))
        · exact Or.inl (Or.inr (Or.inr h'))
        · exact Or.inr h'
      · rintro ((h' | h' | h') | h')
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr h'))
    have hdj : Disjoint g1 g2 := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 := (Finset.mem_filter.mp hj1).2
      have ⟨hd3eq, h2⟩ := (Finset.mem_filter.mp hj2).2
      have ⟨ha5, hh2⟩ := hd3 hd3eq
      dsimp only [c33Succ] at h2
      split_ifs at h2 <;> (rcases h1 with ⟨_, _, hj⟩ | ⟨_, _, hj⟩ | ⟨_, hih, hj⟩ <;> omega)
    have hg1 : g1.card = if ((u.1.1 = 0 ∨ u.1.1 = 2) ∧ u.2.1 ≤ h) ∨ ((u.1.1 = 1 ∨ u.1.1 = 3) ∧ h < u.2.1) ∨
        (u.1.1 = 4 ∧ u.2.1 ≤ h) then 1 else 0 := by
      split_ifs with hc
      · rcases hc with ⟨hc02, hle⟩ | ⟨hc13, hgt⟩ | ⟨hc4, hle⟩
        · have heq : g1 = {u.2} := by
            ext j; simp only [g1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            exact ⟨fun h' => by rcases h' with ⟨_, _, h''⟩ | ⟨_, _, h''⟩ | ⟨_, _, h''⟩ <;> omega,
                   fun h' => Or.inl ⟨hc02, hle, h'⟩⟩
          rw [heq, Finset.card_singleton]
        · have heq : g1 = {u.2} := by
            ext j; simp only [g1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            exact ⟨fun h' => by rcases h' with ⟨_, _, h''⟩ | ⟨_, _, h''⟩ | ⟨_, _, h''⟩ <;> omega,
                   fun h' => Or.inr (Or.inl ⟨hc13, hgt, h'⟩)⟩
          rw [heq, Finset.card_singleton]
        · have heq : g1 = {⟨u.2.1 + h, by omega⟩} := by
            ext j; simp only [g1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            exact ⟨fun h' => by rcases h' with ⟨_, _, h''⟩ | ⟨_, _, h''⟩ | ⟨_, _, h''⟩ <;> omega,
                   fun h' => Or.inr (Or.inr ⟨hc4, hle, h'⟩)⟩
          rw [heq, Finset.card_singleton]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ h1; apply hc
        rcases h1 with ⟨hc02, hle, _⟩ | ⟨hc13, hgt, _⟩ | ⟨hc4, hle, _⟩
        · exact Or.inl ⟨hc02, hle⟩
        · exact Or.inr (Or.inl ⟨hc13, hgt⟩)
        · exact Or.inr (Or.inr ⟨hc4, hle⟩)
    have hg2 : g2.card = if d = 3 then 1 else 0 := by
      split_ifs with hd3eq
      · have hsucc_lt : c33Succ a u.2.1 < a := by dsimp only [c33Succ]; split_ifs <;> omega
        have heq : g2 = {⟨c33Succ a u.2.1, hsucc_lt⟩} := by
          ext j; simp [g2, hd3eq, Fin.ext_iff]
        rw [heq, Finset.card_singleton]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _ ⟨h', _⟩; exact hd3eq h'
    rw [hun, Finset.card_union_of_disjoint hdj, hg1, hg2]
  have hbwd : ((Finset.univ : Finset (Fin a)).filter (fun j => c33DropDir a d cprev j u.2)).card =
      (if ((cprev.1 = 0 ∨ cprev.1 = 2) ∧ u.2.1 ≤ h) ∨ ((cprev.1 = 1 ∨ cprev.1 = 3) ∧ h < u.2.1) ∨
          (cprev.1 = 4 ∧ h ≤ u.2.1) then 1 else 0) + (if d = 3 then 1 else 0) := by
    let g1 : Finset (Fin a) := Finset.univ.filter fun j =>
      ((cprev.1 = 0 ∨ cprev.1 = 2) ∧ j.1 ≤ h ∧ u.2.1 = j.1) ∨
      ((cprev.1 = 1 ∨ cprev.1 = 3) ∧ h < j.1 ∧ u.2.1 = j.1) ∨
      (cprev.1 = 4 ∧ j.1 ≤ h ∧ u.2.1 = j.1 + h)
    let g2 : Finset (Fin a) := Finset.univ.filter fun j => d = 3 ∧ u.2.1 = c33Succ a j.1
    have hun : (Finset.univ.filter fun j => c33DropDir a d cprev j u.2) = g1 ∪ g2 := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, g1, g2]
      unfold c33DropDir
      constructor
      · rintro (h' | h' | h' | h')
        · exact Or.inl (Or.inl h')
        · exact Or.inl (Or.inr (Or.inl h'))
        · exact Or.inl (Or.inr (Or.inr h'))
        · exact Or.inr h'
      · rintro ((h' | h' | h') | h')
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr h'))
    have hdj : Disjoint g1 g2 := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 := (Finset.mem_filter.mp hj1).2
      have ⟨hd3eq, h2⟩ := (Finset.mem_filter.mp hj2).2
      have ⟨ha5, hh2⟩ := hd3 hd3eq
      have hjlt : j.1 < a := j.2
      dsimp only [c33Succ] at h2
      split_ifs at h2 <;> (rcases h1 with ⟨_, _, hj⟩ | ⟨_, _, hj⟩ | ⟨_, hih, hj⟩ <;> omega)
    have hg1 : g1.card = if ((cprev.1 = 0 ∨ cprev.1 = 2) ∧ u.2.1 ≤ h) ∨ ((cprev.1 = 1 ∨ cprev.1 = 3) ∧ h < u.2.1) ∨
        (cprev.1 = 4 ∧ h ≤ u.2.1) then 1 else 0 := by
      split_ifs with hc
      · rcases hc with ⟨hc02, hle⟩ | ⟨hc13, hgt⟩ | ⟨hc4, hge⟩
        · have heq : g1 = {u.2} := by
            ext j; simp only [g1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            exact ⟨fun h' => by rcases h' with ⟨_, _, h''⟩ | ⟨_, _, h''⟩ | ⟨_, _, h''⟩ <;> omega,
                   fun h' => Or.inl ⟨hc02, by omega, h'.symm⟩⟩
          rw [heq, Finset.card_singleton]
        · have heq : g1 = {u.2} := by
            ext j; simp only [g1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            exact ⟨fun h' => by rcases h' with ⟨_, _, h''⟩ | ⟨_, _, h''⟩ | ⟨_, _, h''⟩ <;> omega,
                   fun h' => Or.inr (Or.inl ⟨hc13, by omega, h'.symm⟩)⟩
          rw [heq, Finset.card_singleton]
        · have heq : g1 = {⟨u.2.1 - h, by omega⟩} := by
            ext j; simp only [g1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            exact ⟨fun h' => by rcases h' with ⟨_, _, h''⟩ | ⟨_, _, h''⟩ | ⟨_, _, h''⟩ <;> omega,
                   fun h' => Or.inr (Or.inr ⟨hc4, by omega, by omega⟩)⟩
          rw [heq, Finset.card_singleton]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ h1; apply hc
        rcases h1 with ⟨hc02, hle, hj⟩ | ⟨hc13, hgt, hj⟩ | ⟨hc4, _, hj⟩
        · exact Or.inl ⟨hc02, by omega⟩
        · exact Or.inr (Or.inl ⟨hc13, by omega⟩)
        · exact Or.inr (Or.inr ⟨hc4, by omega⟩)
    have hg2 : g2.card = if d = 3 then 1 else 0 := by
      split_ifs with hd3eq
      · let prev : Fin a := ⟨if u.2.1 = 0 then a - 1 else u.2.1 - 1, by split_ifs <;> omega⟩
        have heq : g2 = {prev} := by
          ext j; simp only [g2, prev, hd3eq, true_and, Finset.mem_filter, Finset.mem_univ,
            Finset.mem_singleton, Fin.ext_iff, c33Succ]
          have hjlt : j.1 < a := j.2
          split_ifs <;> constructor <;> intro h' <;> omega
        rw [heq, Finset.card_singleton]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _ ⟨h', _⟩; exact hd3eq h'
    rw [hun, Finset.card_union_of_disjoint hdj, hg1, hg2]
  rw [hdeg_eq, hfwd, hbwd]
  have hcp_val : cprev.1 = (u.1.1 + 4) % 5 := rfl
  have hge_fwd : ((if ((u.1.1 = 0 ∨ u.1.1 = 2) ∧ u.2.1 ≤ h) ∨ ((u.1.1 = 1 ∨ u.1.1 = 3) ∧ h < u.2.1) ∨
      (u.1.1 = 4 ∧ u.2.1 ≤ h) then 1 else 0) + if d = 3 then 1 else 0) ≤ a := by split_ifs <;> omega
  have hge_bwd : ((if ((cprev.1 = 0 ∨ cprev.1 = 2) ∧ u.2.1 ≤ h) ∨ ((cprev.1 = 1 ∨ cprev.1 = 3) ∧ h < u.2.1) ∨
      (cprev.1 = 4 ∧ h ≤ u.2.1) then 1 else 0) + if d = 3 then 1 else 0) ≤ a := by split_ifs <;> omega
  have hu5_cases : u.1.1 = 0 ∨ u.1.1 = 1 ∨ u.1.1 = 2 ∨ u.1.1 = 3 ∨ u.1.1 = 4 := by omega
  have hd13' : d = 1 ∨ d = 3 := hd13
  have h2a_d : 2 * a = s + d := by dsimp only [a, d]; omega
  rcases hu5_cases with hc0 | hc1 | hc2 | hc3 | hc4
  · have hcp : cprev.1 = 4 := by rw [hcp_val, hc0]
    rw [hc0, hcp]; norm_num
    rcases hd13' with hd1 | hd3eq
    · rw [hd1] at h2a_d ⊢; norm_num; split_ifs <;> omega
    · rw [hd3eq] at h2a_d ⊢; norm_num; split_ifs <;> omega
  · have hcp : cprev.1 = 0 := by rw [hcp_val, hc1]
    rw [hc1, hcp]; norm_num
    rcases hd13' with hd1 | hd3eq
    · rw [hd1] at h2a_d ⊢; norm_num; split_ifs <;> omega
    · rw [hd3eq] at h2a_d ⊢; norm_num; split_ifs <;> omega
  · have hcp : cprev.1 = 1 := by rw [hcp_val, hc2]
    rw [hc2, hcp]; norm_num
    rcases hd13' with hd1 | hd3eq
    · rw [hd1] at h2a_d ⊢; norm_num; split_ifs <;> omega
    · rw [hd3eq] at h2a_d ⊢; norm_num; split_ifs <;> omega
  · have hcp : cprev.1 = 2 := by rw [hcp_val, hc3]
    rw [hc3, hcp]; norm_num
    rcases hd13' with hd1 | hd3eq
    · rw [hd1] at h2a_d ⊢; norm_num; split_ifs <;> omega
    · rw [hd3eq] at h2a_d ⊢; norm_num; split_ifs <;> omega
  · have hcp : cprev.1 = 3 := by rw [hcp_val, hc4]
    rw [hc4, hcp]; norm_num
    rcases hd13' with hd1 | hd3eq
    · rw [hd1] at h2a_d ⊢; norm_num; split_ifs <;> omega
    · rw [hd3eq] at h2a_d ⊢; norm_num; split_ifs <;> omega

theorem c33Block_connected {s : ℕ} (hs : 5 ≤ s) (hodd : Odd s) : (c33Block s).Connected := by
  classical
  set a := c33A s
  set d := 2 * a - s
  set h := (a - 1) / 2
  obtain ⟨_, ha3, hd13, h2h, hd3, h2a⟩ := c33A_props hs hodd
  have _ : Nonempty (Fin 5 × Fin a) := ⟨(0, ⟨0, by omega⟩)⟩
  have hdrop_le : ∀ (c : Fin 5) (i : Fin a),
      ((Finset.univ : Finset (Fin a)).filter (fun j => c33DropDir a d c i j)).card ≤ if d = 3 then 2 else 1 := by
    intro c i
    have hi_lt : i.1 < a := i.2
    have hsucc_lt : c33Succ a i.1 < a := by dsimp only [c33Succ]; split_ifs <;> omega
    have hsub : (Finset.univ.filter fun j : Fin a => c33DropDir a d c i j) ⊆
        (if c.1 = 4 then {⟨min (i.1 + h) (a - 1), by omega⟩} else {i}) ∪
        (if d = 3 then {⟨c33Succ a i.1, hsucc_lt⟩} else ∅) := by
      intro j hj
      have hj_lt : j.1 < a := j.2
      have h1 := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_union]
      rcases h1 with ⟨hc, _, hjeq⟩ | ⟨hc, _, hjeq⟩ | ⟨hc, hle, hjeq⟩ | ⟨hd3eq, hjeq⟩
      · left; split_ifs with h4; omega; exact Finset.mem_singleton.mpr (Fin.ext hjeq)
      · left; split_ifs with h4; omega; exact Finset.mem_singleton.mpr (Fin.ext hjeq)
      · left; simp only [hc, ↓reduceIte, Finset.mem_singleton, Fin.ext_iff]; omega
      · right; simp only [hd3eq, ↓reduceIte, Finset.mem_singleton, Fin.ext_iff]; exact hjeq
    have hcard := Finset.card_le_card hsub
    have hcard_un := Finset.card_union_le
      (if c.1 = 4 then ({⟨min (i.1 + h) (a - 1), by omega⟩} : Finset (Fin a)) else {i})
      (if d = 3 then ({⟨c33Succ a i.1, hsucc_lt⟩} : Finset (Fin a)) else ∅)
    have h1 : (if c.1 = 4 then ({⟨min (i.1 + h) (a - 1), by omega⟩} : Finset (Fin a)) else {i}).card = 1 := by
      split_ifs <;> simp
    have h2 : (if d = 3 then ({⟨c33Succ a i.1, hsucc_lt⟩} : Finset (Fin a)) else ∅).card =
        if d = 3 then 1 else 0 := by split_ifs <;> simp
    have hle := hcard.trans hcard_un
    rw [h1, h2] at hle
    split_ifs at hle ⊢ <;> omega
  have hsame : ∀ (c : Fin 5) (i₁ i₂ : Fin a), (c33Block s).Reachable (c, i₁) (c, i₂) := by
    intro c i₁ i₂
    let cnext : Fin 5 := ⟨(c.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩
    let bad := (Finset.univ.filter fun j : Fin a => c33DropDir a d c i₁ j) ∪
               (Finset.univ.filter fun j : Fin a => c33DropDir a d c i₂ j)
    have hbad_lt : bad.card < a := by
      have h1 : bad.card ≤ (Finset.univ.filter fun j : Fin a => c33DropDir a d c i₁ j).card +
          (Finset.univ.filter fun j : Fin a => c33DropDir a d c i₂ j).card :=
        Finset.card_union_le _ _
      have h2 := hdrop_le c i₁
      have h3 := hdrop_le c i₂
      by_cases hd3eq : d = 3
      · obtain ⟨ha5, _⟩ := hd3 hd3eq
        rw [ite_eq_left hd3eq] at h2 h3; omega
      · rw [ite_eq_right hd3eq] at h2 h3; omega
    have hne : (Finset.univ \ bad).Nonempty := by
      have hle : bad.card ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_le_card (Finset.subset_univ _)
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨j, hj⟩ := hne
    have hjb : j ∉ bad := (Finset.mem_sdiff.mp hj).2
    have h1 : ¬ c33DropDir a d c i₁ j := fun h' => hjb (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩))
    have h2 : ¬ c33DropDir a d c i₂ j := fun h' => hjb (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩))
    have hadj1 : (c33Block s).Adj (c, i₁) (cnext, j) := Or.inl ⟨rfl, h1⟩
    have hadj2 : (c33Block s).Adj (cnext, j) (c, i₂) := Or.inr ⟨rfl, h2⟩
    exact hadj1.reachable.trans hadj2.reachable
  have hstep : ∀ (c : Fin 5) (i : Fin a),
      ∃ j : Fin a, (c33Block s).Reachable (c, i) (⟨(c.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩, j) := by
    intro c i
    let bad := Finset.univ.filter fun j : Fin a => c33DropDir a d c i j
    have hbad_lt : bad.card < a := by
      have hdl : bad.card ≤ if d = 3 then 2 else 1 := hdrop_le c i
      by_cases hd3eq : d = 3
      · obtain ⟨ha5, _⟩ := hd3 hd3eq
        rw [ite_eq_left hd3eq] at hdl; omega
      · rw [ite_eq_right hd3eq] at hdl; omega
    have hne : (Finset.univ \ bad).Nonempty := by
      have hle : bad.card ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_le_card (Finset.subset_univ _)
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨j, hj⟩ := hne
    have hnd : ¬ c33DropDir a d c i j := fun h' =>
      (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
    have hadj : (c33Block s).Adj (c, i) (⟨(c.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩, j) := Or.inl ⟨rfl, hnd⟩
    exact ⟨j, hadj.reachable⟩
  let base : Fin 5 × Fin a := (0, ⟨0, by omega⟩)
  have hto_base : ∀ u : Fin 5 × Fin a, (c33Block s).Reachable u base := by
    intro ⟨c, i⟩
    have hc_lt : c.1 < 5 := c.2
    have hstep_c : ∀ k : ℕ, ∀ (c0 : Fin 5) (i0 : Fin a),
        ∃ j : Fin a, (c33Block s).Reachable (c0, i0) (⟨(c0.1 + k) % 5, Nat.mod_lt _ (by omega)⟩, j) := by
      intro k
      induction k with
      | zero => intro c0 i0; exact ⟨i0, by
          have hc0 : c0.1 < 5 := c0.2
          have : (⟨(c0.1 + 0) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = c0 :=
            Fin.ext (by dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt hc0])
          rw [this]⟩
      | succ k ih =>
        intro c0 i0
        obtain ⟨j1, hr1⟩ := ih c0 i0
        obtain ⟨j2, hr2⟩ := hstep ⟨(c0.1 + k) % 5, Nat.mod_lt _ (by omega)⟩ j1
        refine ⟨j2, hr1.trans ?_⟩
        have heq : (⟨((c0.1 + k) % 5 + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
            ⟨(c0.1 + (k + 1)) % 5, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp only; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])
        rwa [heq] at hr2
    obtain ⟨j, hrj⟩ := hstep_c (5 - c.1) c i
    have h0 : (⟨(c.1 + (5 - c.1)) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = 0 :=
      Fin.ext (by dsimp only; rw [Nat.add_sub_cancel' (by omega : c.1 ≤ 5)]; rfl)
    rw [h0] at hrj
    exact hrj.trans (hsame 0 j ⟨0, by omega⟩)
  exact ⟨fun u v => (hto_base u).trans (hto_base v).symm⟩

/-- Raw Construction 3.3 graph `X_s` on `Option (Fin s × (Fin 5 × Fin (c33A s)))`:
`none` is `v₀`, `some (j, u)` is copy `j` of `C_s`, joined by the `s` bridges `v₀ ∼ (j, (0, h))`. -/
def c33Raw (s : ℕ) :
    SimpleGraph (Option (Fin s × (Fin 5 × Fin (c33A s)))) where
  Adj p q :=
    match p, q with
    | none, none => False
    | none, some (_, u) => u.1.1 = 0 ∧ u.2.1 = (c33A s - 1) / 2
    | some (_, u), none => u.1.1 = 0 ∧ u.2.1 = (c33A s - 1) / 2
    | some (j₁, u₁), some (j₂, u₂) => j₁ = j₂ ∧ (c33Block s).Adj u₁ u₂
  symm := ⟨fun p q h => by
    cases p <;> cases q
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun p h => by
    cases p
    · exact h
    · exact (c33Block s).loopless.irrefl _ h.2⟩

instance (s : ℕ) : DecidableRel (c33Raw s).Adj := by
  intro p q; cases p <;> cases q <;> unfold c33Raw <;> dsimp only <;> infer_instance

/-- **Construction 3.3**: for every odd `s ≥ 5`, explicit connected triangle-free `s`-regular
graph `X` on `Fin (noOddKFactorOrder s)` with no odd `k`-factor (`1 ≤ k < s`). -/
theorem exists_noOddKFactorGraph (s : ℕ) (hs : 5 ≤ s) (hodd : Odd s) :
    let t := noOddKFactorOrder s
    ∃ (X : SimpleGraph (Fin t)) (_ : DecidableRel X.Adj) (_ : DecidableRel X.lineGraph.Adj),
      X.Connected ∧ X.CliqueFree 3 ∧ X.IsRegularOfDegree s ∧
      (∀ k : ℕ, Odd k → 1 ≤ k → k < s →
        ¬ ∃ (F : SimpleGraph (Fin t)) (_ : DecidableRel F.Adj), IsDFactor X F k) := by
  classical
  intro t
  set a := c33A s
  set h := (a - 1) / 2
  obtain ⟨ha_odd, ha3, _, h2h, _, _⟩ := c33A_props hs hodd
  let G0 := c33Raw s
  let hub : Fin 5 × Fin a := (0, ⟨h, by omega⟩)
  -- 1. `G0` is `s`-regular
  have hG0_reg : G0.IsRegularOfDegree s := by
    intro p
    cases p with
    | none =>
      have hN : G0.neighborFinset none = Finset.univ.image (fun j : Fin s => some (j, hub)) := by
        ext q
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
        cases q with
        | none => simp [G0, c33Raw]
        | some jq =>
          rcases jq with ⟨j, u⟩
          simp only [G0, c33Raw, Finset.mem_univ, true_and, Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨j, rfl, Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)⟩
          · rintro ⟨_, _, rfl⟩; exact ⟨rfl, rfl⟩
      change (G0.neighborFinset none).card = s
      rw [hN, Finset.card_image_of_injective _ (fun _ _ h' => (Prod.mk.inj (Option.some.inj h')).1),
        Finset.card_univ, Fintype.card_fin]
    | some ju =>
      rcases ju with ⟨j, u⟩
      by_cases hhub : u.1.1 = 0 ∧ u.2.1 = (c33A s - 1) / 2
      · have hN : G0.neighborFinset (some (j, u)) =
            insert none (((c33Block s).neighborFinset u).image (fun v => some (j, v))) := by
          ext q
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
          cases q with
          | none =>
            simp only [G0, c33Raw, true_or, reduceCtorEq]
            exact iff_true_intro hhub
          | some jv =>
            rcases jv with ⟨j', v⟩
            simp only [G0, c33Raw, SimpleGraph.mem_neighborFinset, reduceCtorEq, false_or,
              Option.some.injEq, Prod.mk.injEq]
            exact ⟨fun ⟨hj, ha⟩ => ⟨v, ha, hj, rfl⟩, fun ⟨v', ha, hj, hv⟩ => ⟨hj, hv ▸ ha⟩⟩
        have hnot : (none : Option _) ∉ ((c33Block s).neighborFinset u).image (fun v => some (j, v)) := by
          simp
        change (G0.neighborFinset (some (j, u))).card = s
        rw [hN, Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (fun _ _ h' => (Prod.mk.inj (Option.some.inj h')).2)]
        have hd := c33Block_degrees hs hodd u
        rw [ite_eq_left hhub] at hd
        change (c33Block s).degree u + 1 = s; omega
      · have hN : G0.neighborFinset (some (j, u)) =
            ((c33Block s).neighborFinset u).image (fun v => some (j, v)) := by
          ext q
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
          cases q with
          | none =>
            simp only [G0, c33Raw, reduceCtorEq, and_false, exists_false]
            exact iff_false_intro hhub
          | some jv =>
            rcases jv with ⟨j', v⟩
            simp only [G0, c33Raw, SimpleGraph.mem_neighborFinset, Option.some.injEq, Prod.mk.injEq]
            exact ⟨fun ⟨hj, ha⟩ => ⟨v, ha, hj, rfl⟩, fun ⟨v', ha, hj, hv⟩ => ⟨hj, hv ▸ ha⟩⟩
        change (G0.neighborFinset (some (j, u))).card = s
        rw [hN, Finset.card_image_of_injective _ (fun _ _ h' => (Prod.mk.inj (Option.some.inj h')).2)]
        have hd := c33Block_degrees hs hodd u
        rw [ite_eq_right hhub] at hd
        exact hd
  -- 2. `G0` is triangle-free
  have hG0_tf : G0.CliqueFree 3 := by
    intro T hT
    obtain ⟨p, q, r', hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp hT.2
    have h1 : G0.Adj p q := hT.1 (by simp) (by simp) hpq
    have h2 : G0.Adj p r' := hT.1 (by simp) (by simp) hpr
    have h3 : G0.Adj q r' := hT.1 (by simp) (by simp) hqr
    cases p with
    | none =>
      cases q with
      | none => exact h1
      | some jq =>
        cases r' with
        | none => exact h2
        | some jr =>
          rcases jq with ⟨j1, u1⟩; rcases jr with ⟨j2, u2⟩
          have hu1 : u1 = hub := Prod.ext (Fin.ext h1.1) (Fin.ext h1.2)
          have hu2 : u2 = hub := Prod.ext (Fin.ext h2.1) (Fin.ext h2.2)
          rw [hu1, hu2] at h3
          exact (c33Block s).loopless.irrefl hub h3.2
    | some jp =>
      cases q with
      | none =>
        cases r' with
        | none => exact h3
        | some jr =>
          rcases jp with ⟨j1, u1⟩; rcases jr with ⟨j2, u2⟩
          have hu1 : u1 = hub := Prod.ext (Fin.ext h1.1) (Fin.ext h1.2)
          have hu2 : u2 = hub := Prod.ext (Fin.ext h3.1) (Fin.ext h3.2)
          rw [hu1, hu2] at h2
          exact (c33Block s).loopless.irrefl hub h2.2
      | some jq =>
        cases r' with
        | none =>
          rcases jp with ⟨j1, u1⟩; rcases jq with ⟨j2, u2⟩
          have hu1 : u1 = hub := Prod.ext (Fin.ext h2.1) (Fin.ext h2.2)
          have hu2 : u2 = hub := Prod.ext (Fin.ext h3.1) (Fin.ext h3.2)
          rw [hu1, hu2] at h1
          exact (c33Block s).loopless.irrefl hub h1.2
        | some jr =>
          rcases jp with ⟨j1, u1⟩; rcases jq with ⟨j2, u2⟩; rcases jr with ⟨j3, u3⟩
          have hj12 : j1 = j2 := h1.1
          have hj13 : j1 = j3 := h2.1
          subst hj12; subst hj13
          have hu12 : u1 ≠ u2 := fun h' => hpq (by rw [h'])
          have hu13 : u1 ≠ u3 := fun h' => hpr (by rw [h'])
          have hu23 : u2 ≠ u3 := fun h' => hqr (by rw [h'])
          refine c33Block_cliqueFree s {u1, u2, u3} ⟨?_, ?_⟩
          · intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact h1.2
            · exact h2.2
            · exact h1.2.symm
            · exact absurd rfl hxy
            · exact h3.2
            · exact h2.2.symm
            · exact h3.2.symm
            · exact absurd rfl hxy
          · rw [Finset.card_insert_of_notMem (by simp [hu12, hu13]), Finset.card_pair hu23]
  -- 3. `G0` is connected
  have hG0_conn : G0.Connected := by
    have _ : Nonempty (Option (Fin s × (Fin 5 × Fin a))) := ⟨none⟩
    have hblock_conn := c33Block_connected hs hodd
    have hreach_none : ∀ p : Option (Fin s × (Fin 5 × Fin a)), G0.Reachable p none := by
      intro p
      cases p with
      | none => exact SimpleGraph.Reachable.refl none
      | some ju =>
        rcases ju with ⟨j, u⟩
        have hr_block : (c33Block s).Reachable u hub := hblock_conn.preconnected u hub
        have hr_copy : G0.Reachable (some (j, u)) (some (j, hub)) := by
          obtain ⟨w⟩ := hr_block
          let f : (c33Block s) →g G0 := { toFun := fun v => some (j, v), map_rel' := fun h' => ⟨rfl, h'⟩ }
          exact ⟨w.map f⟩
        have hbr : G0.Adj (some (j, hub)) none := ⟨rfl, rfl⟩
        exact hr_copy.trans hbr.reachable
    exact ⟨fun p q => (hreach_none p).trans (hreach_none q).symm⟩
  -- 4. `G0` has NO odd `k`-factor (`1 ≤ k < s`)
  have hG0_no_odd : ∀ k : ℕ, Odd k → 1 ≤ k → k < s →
      ¬ ∃ (F : SimpleGraph _) (_ : DecidableRel F.Adj), IsDFactor G0 F k := by
    rintro k hk_odd hk1 hks ⟨F, _, hFle, hFreg⟩
    -- For every `j : Fin s`, the bridge `none ∼ some (j, hub)` MUST lie in `F`!
    have hbridge : ∀ j : Fin s, F.Adj none (some (j, hub)) := by
      intro j
      let Cj : Finset (Option (Fin s × (Fin 5 × Fin a))) :=
        Finset.univ.image (fun u : Fin 5 × Fin a => some (j, u))
      have hCj_card : Cj.card = 5 * a := by
        rw [Finset.card_image_of_injective _ (fun _ _ h' => (Prod.mk.inj (Option.some.inj h')).2),
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      -- Sum of `F`-degrees over `Cj` is `5 * a * k` (odd!)
      have hsum_odd : Odd (∑ p ∈ Cj, F.degree p) := by
        simp_rw [hFreg.degree_eq]
        rw [Finset.sum_const, smul_eq_mul, hCj_card]
        exact ((show Odd 5 from ⟨2, by norm_num⟩).mul ha_odd).mul hk_odd
      -- Split `∑ p ∈ Cj, F.degree p` into internal pairs (even) + edges to `none`
      by_contra hnb
      have hno_cross : ∀ p ∈ Cj, ∀ q, F.Adj p q → q ∈ Cj := by
        intro p hp q hpq
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
        have hGadj : G0.Adj (some (j, u)) q := hFle hpq
        cases q with
        | none =>
          have hu : u = hub := Prod.ext (Fin.ext hGadj.1) (Fin.ext hGadj.2)
          rw [hu] at hpq
          exact absurd hpq.symm hnb
        | some jq =>
          rcases jq with ⟨j', v⟩
          have hj : j = j' := hGadj.1
          subst hj
          exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
      -- Therefore `F` restricted to `Cj` has sum of degrees = `2 * |internal edges|` (even!), contradiction!
      let Find : SimpleGraph Cj := F.comap Subtype.val
      have hhand := Find.sum_degrees_eq_twice_card_edges
      have hdeg_eq : ∑ p : Cj, Find.degree p = ∑ p ∈ Cj, F.degree p := by
        rw [← Finset.sum_attach Cj]
        refine Finset.sum_congr rfl fun p _ => ?_
        change (Find.neighborFinset p).card = (F.neighborFinset p.1).card
        refine Finset.card_bij (fun q _ => q.1)
          (fun q hq => (F.mem_neighborFinset p.1 q.1).mpr ((Find.mem_neighborFinset p q).mp hq))
          (fun _ _ _ _ h' => Subtype.ext h')
          (fun q hq => ?_)
        have hadj := (F.mem_neighborFinset p.1 q).mp hq
        exact ⟨⟨q, hno_cross p.1 p.2 q hadj⟩, (Find.mem_neighborFinset p _).mpr hadj, rfl⟩
      rw [hdeg_eq] at hhand
      obtain ⟨m, hm⟩ := hsum_odd
      omega
    -- All `s` bridges lie in `F.neighborFinset none`, so `s ≤ F.degree none = k < s`, contradiction!
    have hsub : (Finset.univ : Finset (Fin s)).image (fun j => some (j, hub)) ⊆ F.neighborFinset none := by
      intro q hq
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
      exact (F.mem_neighborFinset none _).mpr (hbridge j)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h' => (Prod.mk.inj (Option.some.inj h')).1),
      Finset.card_univ, Fintype.card_fin] at hle
    have hdeg_none : (F.neighborFinset none).card = k := hFreg.degree_eq none
    omega
  -- 5. Transport `G0` to `Fin t` (`t = 5 * a * s + 1 = Fintype.card (Option (Fin s × (Fin 5 × Fin a)))`)
  have hcard_eq : Fintype.card (Option (Fin s × (Fin 5 × Fin a))) = t := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
    dsimp only [t, noOddKFactorOrder, a, c33A]; ring
  let e : Option (Fin s × (Fin 5 × Fin a)) ≃ Fin t := Fintype.equivFinOfCardEq hcard_eq
  let X : SimpleGraph (Fin t) := G0.map e.toEmbedding
  have hiso : G0 ≃g X := SimpleGraph.Iso.map e G0
  refine ⟨X, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · have _ : Nonempty (Fin t) := ⟨e none⟩
    exact ⟨fun u v => by
      obtain ⟨w⟩ := hG0_conn.preconnected (hiso.symm u) (hiso.symm v)
      have hw := w.map hiso.toHom
      have hu : hiso (hiso.symm u) = u := hiso.apply_symm_apply u
      have hv : hiso (hiso.symm v) = v := hiso.apply_symm_apply v
      exact ⟨hw.copy hu hv⟩⟩
  · intro T hT
    refine hG0_tf (T.image hiso.symm) ⟨?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have huv : u ≠ v := fun h' => hxy (congrArg hiso.symm h')
      exact hiso.symm.map_rel_iff.mpr (hT.1 hu hv huv)
    · rw [Finset.card_image_of_injective _ hiso.symm.injective, hT.2]
  · intro v
    have h1 := hiso.degree_eq (hiso.symm v)
    rw [hiso.apply_symm_apply, hG0_reg.degree_eq] at h1
    exact h1
  · intro k hk_odd hk1 hks ⟨F, _, hF⟩
    exact hG0_no_odd k hk_odd hk1 hks
      (CapsetPaper.PartII.transport_dfactor hiso.symm ⟨F, inferInstance, hF⟩)

end CapsetPaper.PartII.KsDecomp
