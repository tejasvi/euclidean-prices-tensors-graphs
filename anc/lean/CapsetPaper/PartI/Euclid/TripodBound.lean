module

public import CapsetPaper.PartI.Euclid.Tripod
public import CapsetPaper.PartI.Euclid.Relabel
public import CapsetPaper.PartI.Euclid.DstarCalc
public import CapsetPaper.PartI.Euclid.Generic

/-!
# Lemma 5.2: `δ ≥ D*(α)` (the tripod half), and the full lemma

Paper: "Assume (H1), (H3) and (H10).  Then `δ ≥ D*(α)`, where `α` are the Gromov arms of
`p₁, p₂, p₃`."  The three points, with prices divided by `δ`, are a spectral point `F` on three
parties; by (H3) it has an extension `F'` over the algebraic closure with the same wire prices; by
(H1) over the closure `F'` is a spectral space on three points with distances `d_ij / δ`, a
tripod metric with arms `α / δ`; (H10) gives `D*(α / δ) ≤ 1`, and `D*` is homogeneous.  (That
Lemma 5.2 uses (H1) over the algebraic closure as well as over `k` is stated in §2.3 of
version 2 of the paper.)

Lean (`dstar_le_delta3_tripod`, for any three points of any spectral space over `k`):
* two points coincide: `D*(α) = max dᵢⱼ ≤ δ` (`dstar_le_delta3_of_eq`, Lemma 5.1);
* distinct points: local form on `S = {p₁, p₂, p₃}`, `F = relabelPoint F_S p'`; `δ(p) = δ_S`;
  `d(pᵢ, pⱼ) = δ_S · d_F(i, j)` (the wire `E_ij(2)` and `⟨2⟩` placed at `i, j` agree at every
  spectral point, `spectralPoint_wire_eq`; regrouping, `group_group_le`/`le_group_group`);
* (H3) `H_field k k̄` applied to the family of wires; (H1) `H_calc_quotient k̄`; (H10)
  `H_tripod k̄` at arms `α / δ_S`; the price of `⟨2⟩` in the quotient is `log₂ F'(⟨2⟩) = 1`.
-/

@[expose] public section

namespace CapsetPaper.PartI.Euclid

open CapsetPaper.Tensor

universe u

variable {k : Type u} [Field k]

/-- For parties `i ≠ j`, the wire `E_{ij}(2)` and `⟨2⟩` on two legs placed at `i, j` have the
same value at every spectral point. -/
theorem spectralPoint_wire_eq {S : Type} [Fintype S] [DecidableEq S] (F : SpectralPoint k S)
    {i j : S} (hij : i ≠ j) :
    F (wire s(i, j) 2) = F ((unit 2 : Tensor k (Fin 2)).group ![i, j]) := by
  classical
  have hinj : Function.Injective (![i, j] : Fin 2 → S) := by
    intro l l' h
    fin_cases l <;> fin_cases l' <;> simp_all
  have hmem : ∀ s, s ∈ Set.range (![i, j] : Fin 2 → S) ↔ s ∈ s(i, j) := by
    intro s
    constructor
    · rintro ⟨l, rfl⟩
      fin_cases l <;> simp
    · intro hs
      rcases Sym2.mem_iff.1 hs with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have h1 : (wire s(i, j) 2 : Tensor k S) ≤ (unit 2 : Tensor k (Fin 2)).group ![i, j] :=
    le_trans' (diag_le_diag (K := k) (fun s hs => (hmem s).2 hs) 2)
      (diag_range_le_group (K := k) ![i, j] 2)
  have h2 : (unit 2 : Tensor k (Fin 2)).group ![i, j] ≤ (wire s(i, j) 2 : Tensor k S) :=
    le_trans' (group_le_diag_range (K := k) hinj 2)
      (diag_le_diag (K := k) (fun s hs => (hmem s).1 hs) 2)
  exact le_antisymm (F.mono' _ _ h1) (F.mono' _ _ h2)

/-- **Lemma 5.2, first part**, for any three points of a spectral space: `D*(α) ≤ δ`. -/
theorem dstar_le_delta3_tripod (hcalcK : H_calc (AlgebraicClosure k))
    (hfield : H_field k (AlgebraicClosure k)) (htri : H_tripod (AlgebraicClosure k))
    {Y : Type} [MetricSpace Y] (P : SpectralSpace k Y) (p : Fin 3 → Y) :
    CapsetPaper.Dstar (gromovArms p) ≤ δ3 P p := by
  classical
  -- two points coincide
  by_cases hinj : Function.Injective p
  swap
  · obtain ⟨i, j, hpij, hij⟩ : ∃ i j, p i = p j ∧ i ≠ j := by
      by_contra h
      push Not at h
      exact hinj fun i j hp => h i j hp
    exact dstar_le_delta3_of_eq P p i j hij hpij
  -- the local form on `S = {p₁, p₂, p₃}`
  set S : Finset Y := Finset.univ.image p with hS
  have hpS : ∀ l, p l ∈ S := fun l => Finset.mem_image_of_mem p (Finset.mem_univ l)
  set p' : Fin 3 → S := fun l => ⟨p l, hpS l⟩ with hp'def
  have hp' : Function.Bijective p' := by
    refine ⟨fun i j h => hinj (congrArg Subtype.val h), fun s => ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 s.2
    exact ⟨i, Subtype.ext hi⟩
  have hbdd : Bornology.IsBounded (S : Set Y) := S.finite_toSet.isBounded
  have h01 : p 0 ≠ p 1 := fun h => absurd (hinj h) (by decide)
  have hpos : 0 < Metric.diam (S : Set Y) :=
    lt_of_lt_of_le (dist_pos.2 h01) (Metric.dist_le_diam_of_mem hbdd (hpS 0) (hpS 1))
  obtain ⟨FS, hFS⟩ := P.local_form S hpos
  set δS := P.price (unit 2 : Tensor k S) (fun s => (s : Y)) with hδS
  -- the spectral point of `p` on three parties
  set F := relabelPoint FS p' hp' with hFdef
  -- `δ(p) = δS`
  have hF2 : (F (unit 2) : ℝ) = 2 := by
    have := F.map_unit' 2
    exact_mod_cast this
  have h3 : δ3 P p = δS * Real.logb 2 (F (unit 2) : ℝ) :=
    hFS (Fin 3) (unit 2) p' (unit_two_nonzero (Fin 3))
  rw [hF2, Real.logb_self_eq_one one_lt_two, mul_one] at h3
  have hδpos : 0 < δS := by
    have := dist_le_delta3 P p 0 1
    rw [h3] at this
    exact lt_of_lt_of_le (dist_pos.2 h01) this
  -- wires: `d(pᵢ, pⱼ) = δS · d_F(i, j)`
  have hd : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = δS * F.d i j := by
    intro i j hij
    have hw := hFS (Fin 2) (unit 2) ![p' i, p' j] (unit_two_nonzero (Fin 2))
    have e : (fun l => ((![p' i, p' j] l : S) : Y)) = ![p i, p j] := by
      funext l; fin_cases l <;> rfl
    rw [e, P.price_wire] at hw
    rw [hw]
    congr 1
    show Real.logb 2 (FS ((unit 2 : Tensor k (Fin 2)).group ![p' i, p' j]) : ℝ) =
      Real.logb 2 (F (wire s(i, j) 2) : ℝ)
    rw [spectralPoint_wire_eq F hij, hFdef, relabelPoint_apply]
    have e2 : (p' ∘ ![i, j]) = ![p' i, p' j] := by
      funext l; fin_cases l <;> rfl
    congr 2
    refine le_antisymm (FS.mono' _ _ ?_) (FS.mono' _ _ ?_)
    · rw [← e2]; exact le_group_group _ _ _
    · rw [← e2]; exact group_group_le _ _ _
  -- (H3): the wire prices over the algebraic closure
  obtain ⟨F', hF'⟩ := (Set.ext_iff.1 (hfield (Fin 3) (Fin 3 × Fin 3)
    (fun e => (wire s(e.1, e.2) 2 : Tensor k (Fin 3)))) (fun e => F (wire s(e.1, e.2) 2))).1
      ⟨F, fun _ => rfl⟩
  have hd' : ∀ i j : Fin 3, F'.d i j = F.d i j := by
    intro i j
    have h := hF' (i, j)
    simp only at h
    show Real.logb 2 (F' (wire s(i, j) 2) : ℝ) = Real.logb 2 (F (wire s(i, j) 2) : ℝ)
    rw [← h]
    congr 3
    exact (map_diag (k := k) (K := AlgebraicClosure k) _ 2).symm
  -- (H1) over the closure: `F'` is a spectral space on three points
  obtain ⟨Q, _, PQ, π, -, hπd, hπp⟩ := hcalcK.2.2.2 (Fin 3) F'
  have hone : PQ.price (unit 2 : Tensor (AlgebraicClosure k) (Fin 3)) π = 1 := by
    have h := hπp (Fin 3) (unit 2) (unit_two_nonzero (Fin 3)) id
    rw [show π ∘ id = π from rfl] at h
    rw [h, SpectralPoint.priceAt, SpectralPoint.price, spectralPoint_group_id]
    have h2 : (F' (unit 2) : ℝ) = 2 := by
      have := F'.map_unit' 2
      exact_mod_cast this
    rw [h2, Real.logb_self_eq_one one_lt_two]
  -- (H10) at the tripod metric with arms `α / δS`
  have htri' := htri Q PQ π (fun i => gromovArms p i / δS)
    (fun i => div_nonneg (gromovArms_nonneg p i) hδpos.le) (by
      intro i j hij
      rw [hπd, hd', ← add_div, ← gromovArms_add p i j hij, hd i j hij]
      field_simp)
  rw [hone] at htri'
  have hsm := dstar_smul (inv_pos.2 hδpos) (gromovArms p)
  have e3 : (fun i => gromovArms p i / δS) = fun i => δS⁻¹ * gromovArms p i := by
    funext i; rw [div_eq_inv_mul]
  rw [e3, hsm, inv_mul_le_iff₀ hδpos, mul_one] at htri'
  rw [h3]
  exact htri'

/-- **Lemma 5.2.** -/
theorem lemma_5_2 : Lemma5_2 :=
  ⟨fun _k _ _ hcalcK hfield htri _T _ P _Sig _ emb u r _ =>
    dstar_le_delta3_tripod hcalcK hfield htri P (conePt emb u r), lemma_5_2_calc⟩

end CapsetPaper.PartI.Euclid

end
