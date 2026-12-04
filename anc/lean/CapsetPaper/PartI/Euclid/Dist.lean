module

public import CapsetPaper.PartI.Statements
public import CapsetPaper.PartI.Euclid.Group

/-!
# Lemma 5.1: `δ ≥ max d_ij`

The lower half of (4) inside a spectral space: for three points `p` of a spectral space,
`d(p_i, p_j) ≤ δ(p₁, p₂, p₃)`.

On `S = {p₁, p₂, p₃}` (if `diam S > 0`) the local form gives a spectral point `F` with
`H(T; x) = δ(S) log F(T_x)`.  Then `d(a, b) = H(⟨2⟩; a, b) = δ(S) log F(⟨2⟩ grouped at a, b)`, and
`⟨2⟩` grouped at `a ≠ b` restricts to `Δ_{a,b}(2) ≤ Δ_{x(ι)}(2) ≤ ⟨2⟩` grouped at `p`
(`Tensor.group_le_diag_range`, `diag_le_diag`, `diag_range_le_group`); so `d(a,b) ≤ δ(S) log F(⟨2⟩
at p) = δ(p)`.  No part of (H1) beyond the axioms of a spectral space is needed.  If `diam S = 0`,
both sides vanish (`price_site`).
-/

@[expose] public section

namespace CapsetPaper.PartI.Euclid

open CapsetPaper.Tensor CapsetPaper.Geom

universe u

variable {k : Type u} [Field k]

theorem unit_two_nonzero (ι : Type) [Fintype ι] [Nonempty ι] :
    (unit 2 : Tensor k ι).Nonzero := by
  refine ⟨fun _ => (0 : Fin 2), ?_⟩
  obtain ⟨l₀⟩ := (inferInstance : Nonempty ι)
  show ∑ t : Fin 2, ∏ l : ι, (if (0 : Fin 2) = t then (1 : k) else 0) ≠ 0
  rw [Fin.sum_univ_two]
  simp only [ite_true, Finset.prod_const_one, show ((0 : Fin 2) = 1) = False by decide, ite_false]
  rw [Finset.prod_eq_zero (Finset.mem_univ l₀) rfl, add_zero]
  exact one_ne_zero

theorem group_unit_two_nonzero {ι S : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype S]
    [DecidableEq S] (x : ι → S) : ((unit 2 : Tensor k ι).group x).Nonzero := by
  obtain ⟨g, hg⟩ := unit_two_nonzero (k := k) ι
  exact ⟨fun s l => g l.1, hg⟩

theorem one_le_spectralPoint {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (F : SpectralPoint k S) {X : Tensor k S} (hX : X.Nonzero) : (1 : ℝ) ≤ (F X : ℝ) := by
  have h := F.mono' _ _ (unit_one_le hX)
  rw [F.map_unit' 1, Nat.cast_one] at h
  exact_mod_cast h

/-- **The lower half of (4) in a spectral space**: `d(p_i, p_j) ≤ δ(p₁, p₂, p₃)`. -/
theorem dist_le_delta3 {Y : Type} [MetricSpace Y] (P : SpectralSpace k Y) (p : Fin 3 → Y)
    (i j : Fin 3) : dist (p i) (p j) ≤ δ3 P p := by
  classical
  set S : Finset Y := Finset.univ.image p with hS
  have hpS : ∀ l, p l ∈ S := fun l => Finset.mem_image_of_mem p (Finset.mem_univ l)
  set p' : Fin 3 → S := fun l => ⟨p l, hpS l⟩ with hp'def
  have hbdd : Bornology.IsBounded (S : Set Y) := S.finite_toSet.isBounded
  by_cases hdiam : Metric.diam (S : Set Y) = 0
  · have heq : ∀ l l', p l = p l' := fun l l' => dist_le_zero.1 (by
      have := Metric.dist_le_diam_of_mem hbdd (hpS l) (hpS l'); rwa [hdiam] at this)
    have h0 : δ3 P p = 0 :=
      P.price_site (Fin 3) (unit 2) p (unit_two_nonzero (Fin 3)) (fun l l' => heq l l')
    rw [h0, heq i j, dist_self]
  have hpos : 0 < Metric.diam (S : Set Y) := lt_of_le_of_ne Metric.diam_nonneg (Ne.symm hdiam)
  have : Nonempty S := ⟨p' 0⟩
  obtain ⟨F, hF⟩ := P.local_form S hpos
  set δS := P.price (unit 2 : Tensor k S) (fun s => (s : Y)) with hδS
  -- `δ(p) = δS · log F(⟨2⟩ grouped at p)`
  have h3 : δ3 P p = δS * Real.logb 2 (F ((unit 2 : Tensor k (Fin 3)).group p')) :=
    hF (Fin 3) (unit 2) p' (unit_two_nonzero (Fin 3))
  -- wires: `d(a, b) = δS · log F(⟨2⟩ grouped at a, b)`
  have hwire : ∀ a b : S, dist (a : Y) (b : Y) =
      δS * Real.logb 2 (F ((unit 2 : Tensor k (Fin 2)).group ![a, b])) := by
    intro a b
    rw [← P.price_wire]
    have h := hF (Fin 2) (unit 2) ![a, b] (unit_two_nonzero (Fin 2))
    have e : (fun i => ((![a, b] i : S) : Y)) = ![(a : Y), (b : Y)] := by
      funext l; fin_cases l <;> rfl
    rw [e] at h
    exact h
  -- the restriction chain
  have hchain : ∀ a b : S, a ≠ b → a ∈ Set.range p' → b ∈ Set.range p' →
      (F ((unit 2 : Tensor k (Fin 2)).group ![a, b]) : ℝ) ≤
        F ((unit 2 : Tensor k (Fin 3)).group p') := by
    intro a b hab ha hb
    have hinj : Function.Injective (![a, b] : Fin 2 → S) := by
      intro l l' h
      fin_cases l <;> fin_cases l' <;> simp_all
    have hsub : ∀ s, s ∈ Set.range (![a, b] : Fin 2 → S) → s ∈ Set.range p' := by
      rintro s ⟨l, rfl⟩
      fin_cases l
      · exact ha
      · exact hb
    have hle := le_trans' (group_le_diag_range (K := k) hinj 2)
      (le_trans' (diag_le_diag (K := k) hsub 2) (diag_range_le_group (K := k) p' 2))
    exact_mod_cast F.mono' _ _ hle
  have hone2 : ∀ a b : S, (1 : ℝ) ≤ F ((unit 2 : Tensor k (Fin 2)).group ![a, b]) :=
    fun a b => one_le_spectralPoint F (group_unit_two_nonzero _)
  have hone3 : (1 : ℝ) ≤ F ((unit 2 : Tensor k (Fin 3)).group p') :=
    one_le_spectralPoint F (group_unit_two_nonzero _)
  have hL3 : 0 ≤ Real.logb 2 (F ((unit 2 : Tensor k (Fin 3)).group p')) :=
    Real.logb_nonneg (by norm_num) hone3
  -- `δS > 0`
  have hδpos : 0 < δS := by
    obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ (S : Set Y), ∃ b ∈ (S : Set Y), 0 < dist a b := by
      by_contra hno
      push Not at hno
      exact hdiam (le_antisymm (Metric.diam_le_of_forall_dist_le le_rfl fun a ha b hb =>
        hno a ha b hb) Metric.diam_nonneg)
    have h := hwire ⟨a, ha⟩ ⟨b, hb⟩
    have hL : 0 ≤ Real.logb 2 (F ((unit 2 : Tensor k (Fin 2)).group ![⟨a, ha⟩, ⟨b, hb⟩])) :=
      Real.logb_nonneg (by norm_num) (hone2 _ _)
    by_contra hneg
    push Not at hneg
    have : dist a b ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hneg hL
      simp only at h; rw [h]; exact this
    linarith
  by_cases hij : p i = p j
  · rw [hij, dist_self, h3]
    exact mul_nonneg hδpos.le hL3
  · have hne : p' i ≠ p' j := fun h => hij (congrArg Subtype.val h)
    have h1 := hwire (p' i) (p' j)
    simp only [hp'def] at h1
    rw [h1, h3]
    refine mul_le_mul_of_nonneg_left ?_ hδpos.le
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith [hone2 (p' i) (p' j)])
      (hchain (p' i) (p' j) hne ⟨i, rfl⟩ ⟨j, rfl⟩)

/-- **Lemma 5.1.** -/
theorem lemma_5_1 : Lemma5_1 := by
  intro k _ _ T _ P Sig _ emb u r _ i j _
  exact dist_le_delta3 P _ i j

end CapsetPaper.PartI.Euclid

end
