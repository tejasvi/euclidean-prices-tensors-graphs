module

public import CapsetPaper.PartII.Clique.CoverRainbow
public import CapsetPaper.PartII.Clique.Families
public import CapsetPaper.PartII.Colour.ResistanceMain

/-!
# Proposition 8.22: the line graph of the Petersen graph

For the Petersen graph `P = KG(5, 2)` (`petersenGraph` on `Fin 10`):
* `petersen_cubic`: `P` is `3`-regular (`decide`).
* `petersen_not_3edge_colorable`: `Λ(P)` is not `3`-colourable, proved by a 129-node kernel-checked
  backtracking search with the three edges at vertex `0` fixed to colours `0, 1, 2` (symmetry of
  `Fin 3`, no native code).
* `κ_P(Λ(P)) < 45/2` (inside `proposition_8_22`), directly from `proposition_8_25` (`≤ 45/2 - 10⁻⁶`).
* `petersen_kappaM_eq`: `κ_m(Λ(P)) = 45/2`. Upper bound from `kappaM_le_cliquePartition` on the
  `10` stars; lower bound from the explicit metric `d'` (`3/4` at distances `1, 3` and `3/8` at
  distance `2`) certified by an exact `5`-row integer `LDLᵀ` factorization of `16 (J - 2 D')`
  (checked on all `15 × 15` pairs over `ℤ` by `decide`, giving `Cq d' ≤ 1` in five lines).
* `petersen_L_ge`: `64/3 ≤ L(Λ(P))`, via an explicit `3`-colouring with cross-weights `(12, 8, 8)`.
* `proposition_8_22` and `proposition_8_22_tau_of`.
-/

@[expose] public section

namespace CapsetPaper.PartII.Clique

open Finset CapsetPaper CapsetPaper.PartII CapsetPaper.PartII.Colour

/-- The `15` edges of `petersenGraph` (the first three are incident to vertex `0`). -/
def pEdges : Fin 15 → Fin 10 × Fin 10 :=
  ![(0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 9), (2, 4), (2, 6),
    (2, 8), (3, 4), (3, 5), (3, 7), (4, 9), (5, 8), (6, 7)]

/-- Boolean adjacency of `Λ(P)` on `Fin 15`. -/
def pLAdj (a b : Fin 15) : Bool :=
  a != b &&
    ((pEdges a).1 == (pEdges b).1 || (pEdges a).1 == (pEdges b).2 ||
     (pEdges a).2 == (pEdges b).1 || (pEdges a).2 == (pEdges b).2)

/-- `8 · d'(a, b)` for the negative-type metric `d'` on `Λ(P)` (`0` on diagonal, `3` at distance `2`,
`6` at distances `1` and `3`). -/
def pD8 (a b : Fin 15) : ℤ :=
  if a = b then 0
  else if pLAdj a b then 6
  else if (List.finRange 15).any (fun c => pLAdj a c && pLAdj c b) then 3
  else 6

/-- Exact integer `LDLᵀ` weights for `16 (J - 2 D') = 16 - 4 · pD8`. -/
def pWt : Fin 5 → ℤ := ![1, 3, 3, 1, 8]

/-- Exact integer `5 × 15` factor rows for `16 (J - 2 D')`. -/
def pRows : Fin 5 → Fin 15 → ℤ :=
  ![![4, -2, -2, -2, 1, 1, -2, 1, 1, 1, 1, -2, 1, 1, -2],
    ![0, 2, -2, 0, -1, 1, 0, 1, -1, -1, 1, 0, 1, -1, 0],
    ![0, 0, 0, 2, -1, -1, -2, 1, 1, 1, -1, 0, 1, -1, 0],
    ![0, 0, 0, 0, 3, -3, 0, -1, 1, -3, 1, 2, 3, -1, -2],
    ![0, 0, 0, 0, 0, 0, 0, 1, -1, 0, -1, 1, 0, 1, -1]]

/-- Explicit `3`-colouring of `Λ(P)` with cross-weights `(12, 8, 8)`. -/
def pCol15 : Fin 15 → Fin 3 :=
  ![0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 1, 2, 1, 2]

/-! ## Kernel-checked finite facts about `P` and `Λ(P)` -/

theorem petersen_cubic : petersenGraph.IsRegularOfDegree 3 := by
  intro v
  fin_cases v <;> decide

theorem pEdges_adj : ∀ i : Fin 15, petersenGraph.Adj (pEdges i).1 (pEdges i).2 := by
  decide

theorem pEdges_inj : ∀ i j : Fin 15, s((pEdges i).1, (pEdges i).2) = s((pEdges j).1, (pEdges j).2) →
    i = j := by
  decide

theorem pEdges_surj : ∀ u v : Fin 10, petersenGraph.Adj u v →
    ∃ i : Fin 15, s((pEdges i).1, (pEdges i).2) = s(u, v) := by
  decide

/-- Bijection between `Fin 15` and `petersenGraph.edgeSet`. -/
noncomputable def pEdgeEquiv : Fin 15 ≃ petersenGraph.edgeSet :=
  Equiv.ofBijective (fun i => ⟨s((pEdges i).1, (pEdges i).2), pEdges_adj i⟩)
    ⟨fun i j h => pEdges_inj i j (congrArg Subtype.val h),
     fun ⟨e, he⟩ => by
       induction e using Sym2.ind with
       | h u v =>
         obtain ⟨i, hi⟩ := pEdges_surj u v he
         exact ⟨i, Subtype.ext hi⟩⟩

theorem pLAdj_iff (a b : Fin 15) :
    pLAdj a b = true ↔ petersenGraph.lineGraph.Adj (pEdgeEquiv a) (pEdgeEquiv b) := by
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  have hcheck : ∀ a b : Fin 15, pLAdj a b = true ↔
      a ≠ b ∧ ∃ v : Fin 10, v ∈ s((pEdges a).1, (pEdges a).2) ∧ v ∈ s((pEdges b).1, (pEdges b).2) := by
    decide
  rw [hcheck a b]
  constructor
  · rintro ⟨hne, v, hv1, hv2⟩
    exact ⟨fun h => hne (pEdgeEquiv.injective h), v, hv1, hv2⟩
  · rintro ⟨hne, v, hv1, hv2⟩
    exact ⟨fun h => hne (by rw [h]), v, hv1, hv2⟩

/-! ## Non-`3`-edge-colourability of `P` via a 129-node DFS -/

/-- Check whether `c` does not conflict with any earlier edge `u < idx` adjacent to `idx`. -/
def pCanCol (idx : Fin 15) (cols : List (Fin 3)) (c : Fin 3) : Bool :=
  (List.finRange 15).all fun u =>
    decide (idx.1 ≤ u.1) || !pLAdj idx u || (cols.getD u.1 0 != c)

/-- Returns `true` iff no valid `3`-colouring of `Λ(P)` extends `cols` (length `n`). -/
def pNoExt : ℕ → List (Fin 3) → Bool
  | 0, _ => false
  | k + 1, cols =>
    if h : cols.length < 15 then
      let idx : Fin 15 := ⟨cols.length, h⟩
      (List.finRange 3).all fun c =>
        !pCanCol idx cols c || pNoExt k (cols ++ [c])
    else false

theorem pNoExt_start : pNoExt 13 [0, 1, 2] = true := by decide

theorem pNoExt_sound : ∀ (k : ℕ) (cols : List (Fin 3)),
    cols.length + k = 16 → pNoExt k cols = true →
    ∀ f : Fin 15 → Fin 3, (∀ a b : Fin 15, pLAdj a b = true → f a ≠ f b) →
    (∀ i : Fin 15, (hi : i.1 < cols.length) → cols.getD i.1 0 = f i) → False := by
  intro k
  induction k with
  | zero =>
    intro cols _ hno; simp [pNoExt] at hno
  | succ k ih =>
    intro cols hlen hno f hf hagree
    by_cases hlt : cols.length < 15
    swap
    · simp [pNoExt, hlt] at hno
    simp only [pNoExt, hlt, ↓reduceDIte] at hno
    let idx : Fin 15 := ⟨cols.length, hlt⟩
    have hstep := (List.all_eq_true.mp hno) (f idx) (List.mem_finRange _)
    have hcan : pCanCol idx cols (f idx) = true := by
      unfold pCanCol
      rw [List.all_eq_true]
      intro u _
      by_cases hle : idx.1 ≤ u.1
      · simp [hle]
      · have hult : u.1 < cols.length := by dsimp only [idx] at hle; omega
        by_cases hadj : pLAdj idx u = true
        · have hu_eq : cols.getD u.1 0 = f u := hagree u hult
          have hne : f u ≠ f idx := (hf idx u hadj).symm
          simp only [hle, hadj, decide_false, Bool.not_true, Bool.false_or, bne_iff_ne]
          rw [hu_eq]
          exact hne
        · have hf_adj : pLAdj idx u = false := Bool.eq_false_iff.mpr hadj
          simp [hle, hf_adj]
    rw [hcan] at hstep
    simp only [Bool.not_true, Bool.false_or] at hstep
    refine ih (cols ++ [f idx]) (by simp; omega) hstep f hf fun i hi => ?_
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt' : i.1 < cols.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt']
      simpa [List.getD_eq_getElem?_getD] using hagree i hlt'
    · have hieq : i.1 = cols.length := by omega
      have hi_idx : i = idx := Fin.ext hieq
      subst hi_idx
      simp [idx, List.getD_eq_getElem?_getD]

theorem petersen_not_3edge_colorable : ¬ petersenGraph.lineGraph.Colorable 3 := by
  rintro ⟨C⟩
  let g : Fin 15 → Fin 3 := fun i => C (pEdgeEquiv i)
  have hg : ∀ a b : Fin 15, pLAdj a b = true → g a ≠ g b := fun a b hab =>
    C.valid ((pLAdj_iff a b).mp hab)
  -- The first three edges `0, 1, 2` are pairwise adjacent, so `g 0, g 1, g 2` are pairwise distinct
  have h01 : g 0 ≠ g 1 := hg 0 1 (by decide)
  have h02 : g 0 ≠ g 2 := hg 0 2 (by decide)
  have h12 : g 1 ≠ g 2 := hg 1 2 (by decide)
  -- Permute `Fin 3` so `g 0 ↦ 0, g 1 ↦ 1, g 2 ↦ 2`
  let perm : Fin 3 → Fin 3 := fun c => if c = g 0 then 0 else if c = g 1 then 1 else 2
  have hperm_inj : Function.Injective perm := by
    intro a b hab
    have hcov : ∀ c : Fin 3, c = g 0 ∨ c = g 1 ∨ c = g 2 := by
      intro c; have := h01; have := h02; have := h12; omega
    rcases hcov a with rfl | rfl | rfl <;> rcases hcov b with rfl | rfl | rfl
    all_goals simp only [perm, ↓reduceIte, h01.symm, h02.symm, h12.symm] at hab
    all_goals first | rfl | exact absurd hab (by decide)
  let f : Fin 15 → Fin 3 := fun i => perm (g i)
  have hf : ∀ a b : Fin 15, pLAdj a b = true → f a ≠ f b := fun a b hab hEq =>
    hg a b hab (hperm_inj hEq)
  have hf0 : f 0 = 0 := by simp [f, perm]
  have hf1 : f 1 = 1 := by simp [f, perm, h01.symm]
  have hf2 : f 2 = 2 := by simp [f, perm, h02.symm, h12.symm]
  exact pNoExt_sound 13 [0, 1, 2] rfl pNoExt_start f hf fun i hi => by
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases this with rfl | rfl | rfl
    · simp [hf0]
    · simp [hf1]
    · simp [hf2]

/-! ## `κ_m(Λ(P)) = 45/2` via the integer `LDLᵀ` certificate -/

theorem pD8_self : ∀ i : Fin 15, pD8 i i = 0 := by decide
theorem pD8_symm : ∀ i j : Fin 15, pD8 i j = pD8 j i := by decide
theorem pD8_tri : ∀ i j k : Fin 15, pD8 i k ≤ pD8 i j + pD8 j k := by decide
theorem pD8_adj : ∀ i j : Fin 15, pLAdj i j = true → pD8 i j = 6 := by decide
theorem pLAdj_count : ((Finset.univ : Finset (Fin 15 × Fin 15)).filter (fun p => pLAdj p.1 p.2)).card = 60 := by
  decide

theorem pLDLT_eq : ∀ i j : Fin 15,
    16 - 4 * pD8 i j = ∑ r : Fin 5, pWt r * pRows r i * pRows r j := by
  decide

theorem pWt_nonneg : ∀ r : Fin 5, (0 : ℝ) ≤ (pWt r : ℝ) := fun r => by
  fin_cases r <;> norm_num [pWt]

theorem petersen_kappaM_eq [DecidableRel petersenGraph.lineGraph.Adj] :
    kappaM petersenGraph.lineGraph = 45 / 2 := by
  apply le_antisymm
  · -- Upper bound from the 10 stars
    have hpart : IsCliquePartition petersenGraph.lineGraph (regStarDecomp petersenGraph) 3 :=
      { card_eq := fun Q hQ => by
          obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hQ
          rw [card_regStar, petersen_cubic.degree_eq]
        isClique := fun Q hQ e he f hf hef => by
          obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hQ
          rw [SimpleGraph.lineGraph_adj_iff_exists]
          exact ⟨hef, v, mem_regStar.mp he, mem_regStar.mp hf⟩
        existsUnique := fun e f hef => by
          rw [SimpleGraph.lineGraph_adj_iff_exists] at hef
          obtain ⟨hne, v, hve, hvf⟩ := hef
          refine ⟨regStar petersenGraph v,
            ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v), mem_regStar.mpr hve,
             mem_regStar.mpr hvf⟩, ?_⟩
          rintro Q ⟨hQ, heQ, hfQ⟩
          obtain ⟨v', -, rfl⟩ := Finset.mem_image.mp hQ
          by_contra hvv
          have hvv' : v ≠ v' := fun h => hvv (by rw [h])
          exact hne (Subtype.ext
            (Sym2.eq_of_ne_mem hvv' hve (mem_regStar.mp heQ) hvf (mem_regStar.mp hfQ))) }
    have hcard : (regStarDecomp petersenGraph).card = 10 := by
      rw [regStarDecomp, Finset.card_image_of_injective _ (regStar_inj (by norm_num) petersen_cubic),
        Finset.card_univ, Fintype.card_fin]
    have hle := kappaM_le_cliquePartition hpart
    rw [hcard] at hle
    norm_num at hle ⊢
    exact hle
  · -- Lower bound from `d' = pD8 / 8`
    let d : petersenGraph.edgeSet → petersenGraph.edgeSet → ℝ :=
      fun u v => (pD8 (pEdgeEquiv.symm u) (pEdgeEquiv.symm v) : ℝ) / 8
    have hd : IsPseudometric d :=
      { self_eq_zero := fun u => by simp [d, pD8_self]
        symm := fun u v => by simp only [d]; rw [pD8_symm]
        triangle := fun u v w => by
          dsimp only [d]
          have h : (pD8 (pEdgeEquiv.symm u) (pEdgeEquiv.symm w) : ℝ) ≤
              (pD8 (pEdgeEquiv.symm u) (pEdgeEquiv.symm v) : ℝ) +
              (pD8 (pEdgeEquiv.symm v) (pEdgeEquiv.symm w) : ℝ) := by
            exact_mod_cast pD8_tri (pEdgeEquiv.symm u) (pEdgeEquiv.symm v) (pEdgeEquiv.symm w)
          linarith }
    have hCq : Cq d ≤ 1 := by
      refine Cq_le_of_quad_le (by norm_num) fun w hw => ?_
      have hW1 : ∑ u, ∑ v, w u * w v = 1 := by
        rw [← Finset.sum_mul_sum, hw.2, one_mul]
      have hdiff : 16 * (1 - 2 * ∑ u, ∑ v, w u * w v * d u v) =
          ∑ r : Fin 5, (pWt r : ℝ) * (∑ u, w u * (pRows r (pEdgeEquiv.symm u) : ℝ)) ^ 2 := by
        have h1 : 16 * (1 - 2 * ∑ u, ∑ v, w u * w v * d u v) =
            ∑ u, ∑ v, w u * w v * (16 - 4 * (pD8 (pEdgeEquiv.symm u) (pEdgeEquiv.symm v) : ℝ)) := by
          trans ∑ u, ∑ v, (16 * (w u * w v) - 32 * (w u * w v * d u v))
          · simp_rw [Finset.sum_sub_distrib]
            have h2 : ∑ u, ∑ v, 16 * (w u * w v) = 16 := by
              trans 16 * ∑ u, ∑ v, w u * w v
              · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
              · rw [hW1, mul_one]
            have h3 : ∑ u, ∑ v, 32 * (w u * w v * d u v) = 32 * ∑ u, ∑ v, w u * w v * d u v := by
              simp_rw [← Finset.mul_sum]
            rw [h2, h3]; ring
          · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            dsimp only [d]; ring
        rw [h1]
        have h2 : ∀ u v, 16 - 4 * (pD8 (pEdgeEquiv.symm u) (pEdgeEquiv.symm v) : ℝ) =
            ∑ r : Fin 5, (pWt r : ℝ) * (pRows r (pEdgeEquiv.symm u) : ℝ) *
              (pRows r (pEdgeEquiv.symm v) : ℝ) := fun u v => by
          exact_mod_cast pLDLT_eq (pEdgeEquiv.symm u) (pEdgeEquiv.symm v)
        simp_rw [h2, Finset.mul_sum]
        trans ∑ u, ∑ r : Fin 5, ∑ v, (pWt r : ℝ) *
            ((w u * (pRows r (pEdgeEquiv.symm u) : ℝ)) * (w v * (pRows r (pEdgeEquiv.symm v) : ℝ)))
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun v _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      have hnn : 0 ≤ ∑ r : Fin 5, (pWt r : ℝ) * (∑ u, w u * (pRows r (pEdgeEquiv.symm u) : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun r _ => mul_nonneg (pWt_nonneg r) (sq_nonneg _)
      linarith
    -- Compute `edgeSum petersenGraph.lineGraph d = 45 / 2`
    have hedg_card : petersenGraph.lineGraph.edgeFinset.card = 30 := by
      have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges petersenGraph.lineGraph
      -- Each of the 15 vertices of `Λ(P)` has degree `4`, so `2 * |E| = 60`
      have hdeg : ∀ a : Fin 15, petersenGraph.lineGraph.degree (pEdgeEquiv a) = 4 := by
        intro a
        have heq : petersenGraph.lineGraph.neighborFinset (pEdgeEquiv a) =
            ((Finset.univ : Finset (Fin 15)).filter (fun b => pLAdj a b)).image pEdgeEquiv := by
          ext v
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · intro hv
            refine ⟨pEdgeEquiv.symm v, ?_, Equiv.apply_symm_apply _ _⟩
            rw [pLAdj_iff, Equiv.apply_symm_apply]; exact hv
          · rintro ⟨b, hb, rfl⟩
            exact (pLAdj_iff a b).mp hb
        change (petersenGraph.lineGraph.neighborFinset (pEdgeEquiv a)).card = 4
        rw [heq, Finset.card_image_of_injective _ pEdgeEquiv.injective]
        have h4 : ∀ x : Fin 15, ((Finset.univ : Finset (Fin 15)).filter (fun b => pLAdj x b)).card = 4 := by decide
        exact h4 a
      have hsum : ∑ v : petersenGraph.edgeSet, petersenGraph.lineGraph.degree v = 60 := by
        rw [← Fintype.sum_equiv pEdgeEquiv _ _ (fun a => rfl)]
        simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    have hes : edgeSum petersenGraph.lineGraph d = 45 / 2 := by
      rw [edgeSum]
      trans ∑ _e ∈ petersenGraph.lineGraph.edgeFinset, (3 / 4 : ℝ)
      · refine Finset.sum_congr rfl fun e he => ?_
        induction e using Sym2.ind with
        | h u v =>
          have huv : petersenGraph.lineGraph.Adj u v := SimpleGraph.mem_edgeFinset.mp he
          have hadj : pLAdj (pEdgeEquiv.symm u) (pEdgeEquiv.symm v) = true := by
            rw [pLAdj_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact huv
          have h6 : pD8 (pEdgeEquiv.symm u) (pEdgeEquiv.symm v) = 6 := pD8_adj _ _ hadj
          have h6' : pD8 (pEdgeEquiv.symm v) (pEdgeEquiv.symm u) = 6 := by rw [pD8_symm]; exact h6
          simp only [Sym2.lift_mk, d, h6, h6']
          norm_num
      · rw [Finset.sum_const, hedg_card, nsmul_eq_mul]; norm_num
    have hle := edgeSum_le_kappaOver_of petersenGraph.lineGraph IsPseudometric (fun _ h => h) hd
    have hkM0 : 0 ≤ kappaM petersenGraph.lineGraph :=
      kappaOver_nonneg_of petersenGraph.lineGraph IsPseudometric fun _ h => h
    rw [hes] at hle
    exact le_trans hle (mul_le_of_le_one_right hkM0 hCq)

/-! ## `64/3 ≤ L(Λ(P))` via the explicit `(12, 8, 8)` colouring -/

theorem pCol15_weights :
    ((Finset.univ : Finset (Fin 15 × Fin 15)).filter
      (fun p => p.1 < p.2 ∧ pLAdj p.1 p.2 ∧ s(pCol15 p.1, pCol15 p.2) = s((0 : Fin 3), 1))).card = 12 ∧
    ((Finset.univ : Finset (Fin 15 × Fin 15)).filter
      (fun p => p.1 < p.2 ∧ pLAdj p.1 p.2 ∧ s(pCol15 p.1, pCol15 p.2) = s((0 : Fin 3), 2))).card = 8 ∧
    ((Finset.univ : Finset (Fin 15 × Fin 15)).filter
      (fun p => p.1 < p.2 ∧ pLAdj p.1 p.2 ∧ s(pCol15 p.1, pCol15 p.2) = s((1 : Fin 3), 2))).card = 8 := by
  decide

theorem petersen_L_ge [DecidableRel petersenGraph.lineGraph.Adj] :
    64 / 3 ≤ L petersenGraph.lineGraph := by
  let π : petersenGraph.edgeSet → Fin 3 := fun e => pCol15 (pEdgeEquiv.symm e)
  have hcw : ∀ i j : Fin 3, crossWeight petersenGraph.lineGraph π i j =
      ((Finset.univ : Finset (Fin 15 × Fin 15)).filter
        (fun p => p.1 < p.2 ∧ pLAdj p.1 p.2 ∧ s(pCol15 p.1, pCol15 p.2) = s(i, j))).card := by
    intro i j
    unfold crossWeight
    have heq : petersenGraph.lineGraph.edgeFinset.filter (fun e => e.map π = s(i, j)) =
        ((Finset.univ : Finset (Fin 15 × Fin 15)).filter
          (fun p => p.1 < p.2 ∧ pLAdj p.1 p.2 ∧ s(pCol15 p.1, pCol15 p.2) = s(i, j))).image
          (fun p => s(pEdgeEquiv p.1, pEdgeEquiv p.2)) := by
      ext e
      induction e using Sym2.ind with
      | h u v =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          Sym2.map_mk, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Sym2.eq_iff]
        constructor
        · rintro ⟨huv, hcol⟩
          let a := pEdgeEquiv.symm u; let b := pEdgeEquiv.symm v
          have hab_adj : pLAdj a b = true := by
            rw [pLAdj_iff]; simp only [a, b, Equiv.apply_symm_apply]; exact huv
          have hne : a ≠ b := fun h => huv.ne (by simpa [a, b] using congrArg pEdgeEquiv h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · refine ⟨a, b, ⟨hlt, hab_adj, ?_⟩, Or.inl ⟨Equiv.apply_symm_apply _ _, Equiv.apply_symm_apply _ _⟩⟩
            simpa only [π, a, b, Sym2.eq_iff] using hcol
          · refine ⟨b, a, ⟨hgt, ?_, ?_⟩, Or.inr ⟨Equiv.apply_symm_apply _ _, Equiv.apply_symm_apply _ _⟩⟩
            · rw [pLAdj_iff]; simp only [a, b, Equiv.apply_symm_apply]; exact huv.symm
            · rcases hcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inr ⟨h2, h1⟩
              · exact Or.inl ⟨h2, h1⟩
        · rintro ⟨a, b, ⟨_, hab_adj, hcol⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · refine ⟨(pLAdj_iff a b).mp hab_adj, ?_⟩
            simpa only [π, Equiv.symm_apply_apply, Sym2.eq_iff] using hcol
          · refine ⟨((pLAdj_iff a b).mp hab_adj).symm, ?_⟩
            simp only [π, Equiv.symm_apply_apply]
            rcases hcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr ⟨h2, h1⟩
            · exact Or.inl ⟨h2, h1⟩
    rw [heq, Finset.card_image_of_injOn]
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' hEq
    rw [Finset.mem_coe, Finset.mem_filter] at hab hab'
    simp only [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (pEdgeEquiv.injective h1) (pEdgeEquiv.injective h2)
    · have ha : a = b' := pEdgeEquiv.injective h1
      have hb : b = a' := pEdgeEquiv.injective h2
      have hlt1 : a < b := hab.2.1; have hlt2 : a' < b' := hab'.2.1
      subst ha; subst hb; omega
  have hL := le_L petersenGraph.lineGraph π
  rw [hcw 0 1, hcw 0 2, hcw 1 2, pCol15_weights.1, pCol15_weights.2.1, pCol15_weights.2.2] at hL
  have hω : ω ((12 : ℕ) : ℝ) ((8 : ℕ) : ℝ) ((8 : ℕ) : ℝ) = 64 / 3 := by
    norm_num [ω]
  rw [hω] at hL
  exact hL

end CapsetPaper.PartII.Clique

namespace CapsetPaper.PartII

open Clique Colour

universe u

/-- **Proposition 8.22** (unconditional assertions). -/
theorem proposition_8_22 : Proposition_8_22 := by
  intro _
  have hkP : kappaP petersenGraph.lineGraph < 45 / 2 := by
    have h := proposition_8_25.2 (Fin 10) petersenGraph petersen_cubic petersen_not_3edge_colorable
    rw [Fintype.card_fin] at h
    norm_num at h
    linarith
  exact ⟨hkP, petersen_kappaM_eq, petersen_L_ge⟩

/-- **Proposition 8.22** (`τ` assertions, given `Proposition_8_2` and `Proposition_8_4`). -/
theorem proposition_8_22_tau_of (h82 : Proposition_8_2.{u}) (h84 : Proposition_8_4.{u}) :
    Proposition_8_22_tau.{u} := by
  intro K _ _
  refine ⟨fun hcalc hgeod hcat hzhou => ?_, fun hrect => ?_⟩
  · have h1 := h84.1 K hcalc hgeod hcat hzhou petersenGraph.edgeSet petersenGraph.lineGraph
    have h2 := kappa_le_kappaP_direct petersenGraph.lineGraph
    have h3 := (proposition_8_22).1
    linarith
  · have h1 := h82.1 K hrect petersenGraph.edgeSet petersenGraph.lineGraph
    have h2 := (proposition_8_22).2.2
    linarith

end CapsetPaper.PartII
