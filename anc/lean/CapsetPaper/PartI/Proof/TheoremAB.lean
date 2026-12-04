module

public import CapsetPaper.PartI.Proof.ConeIneq
public import CapsetPaper.PartI.Proof.Flattening
public import CapsetPaper.PartI.Proof.TableB
public import CapsetPaper.PartI.Proof.Thm4_6
public import CapsetPaper.PartI.Proof.Cor3_3
public import CapsetPaper.PartI.Euclid.FlatAdm
public import CapsetPaper.PartI.Euclid.PriceGroup
public import CapsetPaper.PartI.Euclid.Relabel

/-!
# Theorems A and B (assembly)

* `delta3_comp_bij`: `δ(x₁, x₂, x₃)` does not depend on the order of the three sites;
  `coneInequality_swap`: the cone inequality for `(1, a, b)` gives it for `(1, b, a)`.
* `rect_subset_exactRegion`: a rectangle `[0, a] × [0, b]` with `a ≤ â`, `b ≤ b̂` lies in `ℰ` when
  the cone inequality holds for `(1, â, b̂)` (Lemma 4.1, Theorem 4.6, and the flattening lower
  bound `R̃(T) ≥ r₁(T)`, `localRank_le_asymptoticRank`).
* `theoremB_of`, `theoremA_of`: Theorems A and B from Theorem 4.6 and Lemma 5.2, with `ConeCert`
  (`coneInequality_of_coneCert`), Lemma 6.1 and the numerics of `TableB`.
-/

@[expose] public section

namespace CapsetPaper.PartI

open Set CapsetPaper.Geom CapsetPaper.CompHyp.ConeCert

universe u

/-! ### Symmetry of `δ` in the three sites -/

section Symmetry

variable {k : Type u} [Field k]

open Classical in
/-- `⟨2⟩` on three legs, relabelled by a bijection of the legs, is restriction-equivalent to
itself. -/
theorem unit_group_bij_le {σ : Fin 3 → Fin 3} (hσ : Function.Bijective σ) :
    (Tensor.unit 2 : Tensor k (Fin 3)).group σ ≤ Tensor.unit 2 ∧
      (Tensor.unit 2 : Tensor k (Fin 3)) ≤ (Tensor.unit 2 : Tensor k (Fin 3)).group σ := by
  constructor
  · exact Tensor.le_trans' (Tensor.group_le_diag_range (K := k) hσ.1 2)
      (Tensor.le_trans' (Tensor.diag_le_diag (K := k) (fun s _ => ⟨s, rfl⟩) 2)
        (Tensor.le_trans' (Tensor.diag_range_le_group (K := k) (id : Fin 3 → Fin 3) 2)
          (Tensor.group_id_le _)))
  · exact Tensor.le_trans' (Tensor.le_group_id _)
      (Tensor.le_trans' (Tensor.group_le_diag_range (K := k) Function.injective_id 2)
        (Tensor.le_trans' (Tensor.diag_le_diag (K := k) (P := (· ∈ Set.range (id : Fin 3 → Fin 3)))
          (Q := (· ∈ Set.range σ)) (fun s _ => hσ.2 s) 2)
          (Tensor.diag_range_le_group (K := k) σ 2)))

open Classical in
/-- `δ(x₁, x₂, x₃)` is symmetric in the three sites. -/
theorem delta3_comp_bij {Y : Type} [MetricSpace Y] (P : SpectralSpace k Y) (x : Fin 3 → Y)
    {σ : Fin 3 → Fin 3} (hσ : Function.Bijective σ) : δ3 P (x ∘ σ) = δ3 P x := by
  by_cases hconst : ∀ i j, x i = x j
  · have h1 := P.price_site (Fin 3) (Tensor.unit 2) x (Euclid.unit_two_nonzero (Fin 3)) hconst
    have h2 := P.price_site (Fin 3) (Tensor.unit 2) (x ∘ σ) (Euclid.unit_two_nonzero (Fin 3))
      (fun i j => hconst _ _)
    unfold δ3
    rw [h1, h2]
  push Not at hconst
  obtain ⟨i₀, j₀, hij⟩ := hconst
  set S : Finset Y := Finset.univ.image x with hS
  have hxS : ∀ l, x l ∈ S := fun l => Finset.mem_image_of_mem x (Finset.mem_univ l)
  set x' : Fin 3 → S := fun l => ⟨x l, hxS l⟩ with hx'def
  have hbdd : Bornology.IsBounded (S : Set Y) := S.finite_toSet.isBounded
  have hpos : 0 < Metric.diam (S : Set Y) :=
    lt_of_lt_of_le (dist_pos.2 hij) (Metric.dist_le_diam_of_mem hbdd (hxS i₀) (hxS j₀))
  obtain ⟨F, hF⟩ := P.local_form S hpos
  have h1 := hF (Fin 3) (Tensor.unit 2) x' (Euclid.unit_two_nonzero (Fin 3))
  have h2 := hF (Fin 3) (Tensor.unit 2) (x' ∘ σ) (Euclid.unit_two_nonzero (Fin 3))
  obtain ⟨hA1, hA2⟩ := unit_group_bij_le (k := k) hσ
  have hle1 : (Tensor.unit 2 : Tensor k (Fin 3)).group (x' ∘ σ) ≤
      (Tensor.unit 2 : Tensor k (Fin 3)).group x' :=
    Tensor.le_trans' (Tensor.le_group_group _ σ x') (Tensor.group_mono hA1 x')
  have hle2 : (Tensor.unit 2 : Tensor k (Fin 3)).group x' ≤
      (Tensor.unit 2 : Tensor k (Fin 3)).group (x' ∘ σ) :=
    Tensor.le_trans' (Tensor.group_mono hA2 x') (Tensor.group_group_le _ σ x')
  have hFeq := le_antisymm (F.mono' _ _ hle1) (F.mono' _ _ hle2)
  show P.price (Tensor.unit 2 : Tensor k (Fin 3)) (fun i => (((x' ∘ σ) i : S) : Y)) =
    P.price (Tensor.unit 2 : Tensor k (Fin 3)) (fun i => ((x' i : S) : Y))
  rw [h1, h2, hFeq]

/-- The cone inequality for `(1, a, b)` gives it for `(1, b, a)` (exchange `u₂, r₂` with `u₃, r₃`). -/
theorem coneInequality_swap {a b : ℝ} (h : ConeInequality k ![1, a, b]) :
    ConeInequality k ![1, b, a] := by
  intro T _ P Sig _ ι u r hconf
  have hσ : Function.Bijective (![0, 2, 1] : Fin 3 → Fin 3) := by decide
  obtain ⟨⟨hHad, hcomp, hcat1, hdiam, hconv, hr⟩, hw, hFV⟩ := hconf
  have hconf' : IsConeConfig ![1, a, b] P ι (u ∘ ![0, 2, 1]) (r ∘ ![0, 2, 1]) := by
    refine ⟨⟨hHad, hcomp, hcat1, hdiam, hconv, fun i => hr _⟩, ?_, fun v => ?_⟩
    · intro i
      fin_cases i
      · exact zero_le_one
      · exact hw 2
      · exact hw 1
    · have := hFV v
      simp only [Fin.sum_univ_three, Function.comp_apply] at this ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at this ⊢
      linarith
  have h1 := h T P Sig ι _ _ hconf'
  have e1 : ∑ i, (![1, a, b] : Fin 3 → ℝ) i * (r ∘ ![0, 2, 1]) i =
      ∑ i, (![1, b, a] : Fin 3 → ℝ) i * r i := by
    simp only [Fin.sum_univ_three, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have e2 : conePt ι (u ∘ ![0, 2, 1]) (r ∘ ![0, 2, 1]) = conePt ι u r ∘ ![0, 2, 1] := rfl
  rw [e1, e2, delta3_comp_bij P _ hσ] at h1
  exact h1

end Symmetry

/-! ### Rectangles in `ℰ` -/

theorem rect_subset_exactRegion (h46 : Thm4_6.{u})
    {k : Type u} [Field k] (hcalc : H_calc k) (hlim : H_limits k) (hstar : H_star k)
    (hgeod : H_geod k) (hcat : H_cat k) (hpatch : H_patch k) {a b a' b' : ℝ}
    (haa : a ≤ a') (hbb : b ≤ b') (ha0 : 0 ≤ a') (ha1 : a' ≤ 1) (hb0 : 0 ≤ b') (hb1 : b' ≤ 1)
    (hsq : a' ^ 2 + b' ^ 2 ≤ 1) (hCI : ConeInequality k ![1, a', b']) :
    Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b ⊆ ExactRegion k := by
  rintro ⟨q₁, q₂⟩ ⟨⟨hq₁, hq₁'⟩, ⟨hq₂, hq₂'⟩⟩
  refine ⟨⟨hq₁, by linarith⟩, ⟨hq₂, by linarith⟩, fun T hD h2 h3 => ?_⟩
  have hD1 : (1 : ℝ) ≤ T.localRank 0 := by exact_mod_cast (by omega : 1 ≤ T.localRank 0)
  have hw : ∀ i, (![1, a', b'] : Fin 3 → ℝ) i ∈ Icc (0 : ℝ) 1 := by
    intro i
    fin_cases i
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨ha0, ha1⟩
    · exact ⟨hb0, hb1⟩
  have hflat : IsFlatAdmissible ![1, a', b'] := Euclid.lemma_4_1 a' b' ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ hsq
  have hup := (h46 k hcalc hlim hstar hgeod hcat hpatch _ hw hflat hCI).2 _ hD1 T (fun i => by
    fin_cases i
    · show (T.localRank 0 : ℝ) ≤ (T.localRank 0 : ℝ) ^ (1 : ℝ)
      rw [Real.rpow_one]
    · exact h2.trans (Real.rpow_le_rpow_of_exponent_le hD1 (le_trans hq₁' haa))
    · exact h3.trans (Real.rpow_le_rpow_of_exponent_le hD1 (le_trans hq₂' hbb)))
  exact le_antisymm hup (localRank_le_asymptoticRank T)

/-- The decimals `(a, b)` of Table 2 lie below the verified weights `(â, b̂)`. -/
theorem certTable_dec : ∀ p ∈ certTable, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.1 ≤ p.2.2.1 ∧
    p.2.1 ≤ p.2.2.2 := by
  decide +kernel

/-! ### Theorems A and B -/

/-- **Theorem B** from Theorem 4.6 and Lemma 5.2. -/
theorem theoremB_of (h46 : Thm4_6.{u}) (h52 : Lemma5_2.{u}) : TheoremB.{u} := by
  intro hcc k _ hcalc hcalcK hlim hfield hstar hgeod hcat hpatch htripod
  have hCI : ∀ p ∈ certTable, ConeInequality k ![1, (p.2.2.1 : ℝ), (p.2.2.2 : ℝ)] :=
    fun p hp => coneInequality_of_coneCert hcc prop5_5 hcalc hlim hgeod hcat hpatch
      (fun T _ P Sig _ ι u r hd => h52.1 k hcalc hcalcK hfield htripod T P Sig ι u r hd) hp
  refine ⟨hCI, fun p hp => ?_, quarterDisk_subset_table1Union, table1Union_points⟩
  obtain ⟨ha0, ha1, hb0, hb1, -, hsq⟩ := certTable_facts p hp
  obtain ⟨-, -, haa, hbb⟩ := certTable_dec p hp
  have ha0' : (0 : ℝ) ≤ p.2.2.1 := by exact_mod_cast ha0.le
  have hb0' : (0 : ℝ) ≤ p.2.2.2 := by exact_mod_cast hb0.le
  have ha1' : (p.2.2.1 : ℝ) ≤ 1 := by exact_mod_cast ha1
  have hb1' : (p.2.2.2 : ℝ) ≤ 1 := by exact_mod_cast hb1
  have hsq' : (p.2.2.1 : ℝ) ^ 2 + (p.2.2.2 : ℝ) ^ 2 ≤ 1 := by exact_mod_cast hsq
  have haa' : (p.1 : ℝ) ≤ p.2.2.1 := by exact_mod_cast haa
  have hbb' : (p.2.1 : ℝ) ≤ p.2.2.2 := by exact_mod_cast hbb
  exact ⟨rect_subset_exactRegion h46 hcalc hlim hstar hgeod hcat hpatch haa' hbb' ha0' ha1'
      hb0' hb1' hsq' (hCI p hp),
    rect_subset_exactRegion h46 hcalc hlim hstar hgeod hcat hpatch hbb' haa' hb0' hb1'
      ha0' ha1' (by linarith) (coneInequality_swap (hCI p hp))⟩

/-- **Theorem A** from Theorem 4.6 and Lemma 5.2. -/
theorem theoremA_of (h46 : Thm4_6.{u}) (h52 : Lemma5_2.{u}) : TheoremA.{u} := by
  intro hcc k _ hcalc hcalcK hlim hfield hstar hgeod hcat hpatch htripod
  obtain ⟨-, hrect, hdisk, -⟩ :=
    theoremB_of h46 h52 hcc k hcalc hcalcK hlim hfield hstar hgeod hcat hpatch htripod
  have hsub : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 4 / 5} ⊆ ExactRegion k := by
    intro q hq
    obtain ⟨p, hp, h | h⟩ := hdisk hq
    · exact (hrect p hp).1 ⟨h.1, h.2⟩
    · exact (hrect p hp).2 ⟨h.1, h.2⟩
  refine ⟨fun T hD hlog => ?_, hsub⟩
  have hD1 : (1 : ℝ) < T.localRank 0 := by exact_mod_cast (by omega : 1 < T.localRank 0)
  have key : ∀ n : ℕ, 0 ≤ Real.logb (T.localRank 0) n ∧
      (n : ℝ) ≤ (T.localRank 0 : ℝ) ^ Real.logb (T.localRank 0) n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact ⟨Real.logb_nonneg hD1 hn',
        (Real.rpow_logb (by linarith) hD1.ne' (by linarith)).ge⟩
  obtain ⟨ha0, ha⟩ := key (T.localRank 1)
  obtain ⟨hb0, hb⟩ := key (T.localRank 2)
  have hq := hsub (show (Real.logb (T.localRank 0) (T.localRank 1),
    Real.logb (T.localRank 0) (T.localRank 2)) ∈
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 4 / 5} from ⟨ha0, hb0, hlog⟩)
  exact hq.2.2 T hD ha hb

/-- **Theorem B** from Lemma 5.2 (Theorem 4.6 is `thm4_6`). -/
theorem theoremB_of_lemma5_2 (h52 : Lemma5_2.{u}) : TheoremB.{u} := theoremB_of thm4_6 h52

/-- **Theorem A** from Lemma 5.2 (Theorem 4.6 is `thm4_6`). -/
theorem theoremA_of_lemma5_2 (h52 : Lemma5_2.{u}) : TheoremA.{u} := theoremA_of thm4_6 h52

end CapsetPaper.PartI

end

#print axioms CapsetPaper.PartI.theoremB_of_lemma5_2
#print axioms CapsetPaper.PartI.theoremA_of_lemma5_2
#print axioms CapsetPaper.PartI.theoremB_of
#print axioms CapsetPaper.PartI.theoremA_of
