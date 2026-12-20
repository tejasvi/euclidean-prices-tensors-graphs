module

public import CapsetPaper.PartII.LineHard.Defs
public import CapsetPaper.PartII.Colour.ResistanceMain
public import CapsetPaper.PartII.Clique.Families

/-!
# Corollaries 8.29 and 8.30: gap-preserving reductions for `κ_P` and `τ`

* Finite octahedron `K_{2,2,2}` lemmas (`octaFourTris_card`, `octaFourTris_clique`,
  `octaFourTris_unique`, `octa_rainbow_forces_opp`, `octaExtCol_rainbow`).
* `octa_isTriangleDecomposition`, `card_octaTriangles`, `betaTri_octaTriangles`: `octaTriangles H`
  partitions `E(octaGadget H)` into `9 |E|` triangles with `β(octaGadget H) = minMonoEdges H`.
* `corollary_8_29_reduction`, `corollary_8_29_tau_of`: gap transfer from `3`-colouring to
  `κ_P` and `τ` via `proposition_8_27`.
* `corollary_8_30_reduction`, `corollary_8_30_tau_of`: gap transfer for cubic graphs via
  `corollary_8_28` and `example_line_classOne`.
-/

@[expose] public section

namespace CapsetPaper.PartII.LineHard

open Finset CapsetPaper CapsetPaper.PartII CapsetPaper.PartII.Colour CapsetPaper.PartII.Clique

universe u

/-! ## Finite octahedron `K_{2,2,2}` lemmas -/

theorem octaFourTris_card : ∀ k : Fin 4, (octaFourTris k).card = 3 := by decide

theorem octaFourTris_clique : ∀ k : Fin 4, ∀ p ∈ octaFourTris k, ∀ q ∈ octaFourTris k,
    p ≠ q → octaLocalAdj p q := by decide

theorem octaFourTris_unique (p q : Option (Fin 5)) (h : octaLocalAdj p q) :
    ∃! k : Fin 4, p ∈ octaFourTris k ∧ q ∈ octaFourTris k := by
  have hdec : ∀ (p q : Option (Fin 5)), octaLocalAdj p q →
      ∃ k : Fin 4, (p ∈ octaFourTris k ∧ q ∈ octaFourTris k) ∧
        ∀ k' : Fin 4, (p ∈ octaFourTris k' ∧ q ∈ octaFourTris k') → k' = k := by decide
  obtain ⟨k, hk, huniq⟩ := hdec p q h
  exact ⟨k, hk, huniq⟩

/-- If all four triangles of `K_{2,2,2}` are rainbow under `f`, then opposite vertices `none` and
`some 0` have the same colour. -/
theorem octa_rainbow_forces_opp (f : Option (Fin 5) → Fin 3)
    (h : ∀ k : Fin 4, IsRainbow f (octaFourTris k)) : f none = f (some 0) := by
  have h01 : f none ≠ f (some 1) := h 0 none (by decide) (some 1) (by decide) (by decide)
  have h02 : f none ≠ f (some 2) := h 0 none (by decide) (some 2) (by decide) (by decide)
  have h12 : f (some 1) ≠ f (some 2) := h 0 (some 1) (by decide) (some 2) (by decide) (by decide)
  have h03 : f none ≠ f (some 3) := h 1 none (by decide) (some 3) (by decide) (by decide)
  have h04 : f none ≠ f (some 4) := h 1 none (by decide) (some 4) (by decide) (by decide)
  have h34 : f (some 3) ≠ f (some 4) := h 1 (some 3) (by decide) (some 4) (by decide) (by decide)
  have hz1 : f (some 0) ≠ f (some 1) := h 2 (some 0) (by decide) (some 1) (by decide) (by decide)
  have hz4 : f (some 0) ≠ f (some 4) := h 2 (some 0) (by decide) (some 4) (by decide) (by decide)
  have h14 : f (some 1) ≠ f (some 4) := h 2 (some 1) (by decide) (some 4) (by decide) (by decide)
  have hz2 : f (some 0) ≠ f (some 2) := h 3 (some 0) (by decide) (some 2) (by decide) (by decide)
  have hz3 : f (some 0) ≠ f (some 3) := h 3 (some 0) (by decide) (some 3) (by decide) (by decide)
  have h23 : f (some 2) ≠ f (some 3) := h 3 (some 2) (by decide) (some 3) (by decide) (by decide)
  -- `f none`, `f (some 1)`, `f (some 2)` are all three colours of `Fin 3`, and `f (some 0)` differs
  -- from both `f (some 1)` and `f (some 2)`, hence equals `f none`!
  have hfin3 : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → d ≠ b → d ≠ c → a = d := by omega
  exact hfin3 (f none) (f (some 1)) (f (some 2)) (f (some 0)) h01 h02 h12 hz1 hz2

/-- Explicit rainbow colouring of `K_{2,2,2}` with anchor and opposite vertex both coloured `c`. -/
def octaExtCol (c : Fin 3) : Option (Fin 5) → Fin 3
  | none => c
  | some ⟨0, _⟩ => c
  | some ⟨1, _⟩ => c + 1
  | some ⟨2, _⟩ => c + 2
  | some ⟨3, _⟩ => c + 1
  | some ⟨4, _⟩ => c + 2

theorem octaExtCol_rainbow : ∀ (c : Fin 3) (k : Fin 4), IsRainbow (octaExtCol c) (octaFourTris k) := by
  decide

/-! ## Triangle decomposition of `octaGadget H` -/

section OctaGadget

variable {U E : Type} [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E]
variable (H : LooplessMultigraph U E)

omit [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E] in
theorem octaPos_injective (e : E) (side : Bool) : Function.Injective (octaPos H e side) := by
  rintro (a | a) (b | b) h <;> simp only [octaPos] at h
  · rfl
  · cases h
  · cases h
  · simp at h; exact congrArg some h

/-- The `GadgetLocal` subset of `edgeNineTris H e k` (independent of `H` and `e`). -/
def nineTriLocals : Fin 9 → Finset GadgetLocal
  | ⟨0, _⟩ => {some (false, 1), some (false, 2)}
  | ⟨1, _⟩ => {some (false, 3), some (false, 4)}
  | ⟨2, _⟩ => {some (false, 0), some (false, 1), some (false, 4)}
  | ⟨3, _⟩ => {some (false, 0), some (false, 2), some (false, 3)}
  | ⟨4, _⟩ => {some (true, 1), some (true, 2)}
  | ⟨5, _⟩ => {some (true, 3), some (true, 4)}
  | ⟨6, _⟩ => {some (true, 0), some (true, 1), some (true, 4)}
  | ⟨7, _⟩ => {some (true, 0), some (true, 2), some (true, 3)}
  | ⟨8, _⟩ => {some (false, 0), some (true, 0), none}

theorem nineTriLocals_inj : Function.Injective nineTriLocals := by decide

omit [Fintype U] [Fintype E] in
theorem mem_edgeNineTris_inr (e e' : E) (loc : GadgetLocal) (k : Fin 9) :
    Sum.inr (e', loc) ∈ edgeNineTris H e k ↔ e' = e ∧ loc ∈ nineTriLocals k := by
  have h1 : ∀ (side : Bool) (k₀ : Fin 4),
      Sum.inr (e', loc) ∈ (octaFourTris k₀).image (octaPos H e side) ↔
        e' = e ∧ ∃ j : Fin 5, some j ∈ octaFourTris k₀ ∧ loc = some (side, j) := by
    intro side k₀
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, hpeq⟩
      cases p with
      | none => simp [octaPos] at hpeq
      | some j =>
        simp only [octaPos, Sum.inr.injEq, Prod.mk.injEq] at hpeq
        exact ⟨hpeq.1.symm, j, hp, hpeq.2.symm⟩
    · rintro ⟨rfl, j, hj, rfl⟩
      exact ⟨some j, hj, rfl⟩
  have hloc_check : ∀ (side : Bool) (k₀ : Fin 4) (loc : GadgetLocal),
      (∃ j : Fin 5, some j ∈ octaFourTris k₀ ∧ loc = some (side, j)) ↔
        loc ∈ nineTriLocals (if side then ⟨k₀.1 + 4, by omega⟩ else ⟨k₀.1, by omega⟩) := by decide
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h1 false 0).trans (and_congr_right fun _ => hloc_check false 0 loc)
  · exact (h1 false 1).trans (and_congr_right fun _ => hloc_check false 1 loc)
  · exact (h1 false 2).trans (and_congr_right fun _ => hloc_check false 2 loc)
  · exact (h1 false 3).trans (and_congr_right fun _ => hloc_check false 3 loc)
  · exact (h1 true 0).trans (and_congr_right fun _ => hloc_check true 0 loc)
  · exact (h1 true 1).trans (and_congr_right fun _ => hloc_check true 1 loc)
  · exact (h1 true 2).trans (and_congr_right fun _ => hloc_check true 2 loc)
  · exact (h1 true 3).trans (and_congr_right fun _ => hloc_check true 3 loc)
  · simp only [edgeNineTris, nineTriLocals, Finset.mem_insert, Finset.mem_singleton,
      Sum.inr.injEq, Prod.mk.injEq]
    tauto

theorem nineTriLocals_nonempty : ∀ k : Fin 9, (nineTriLocals k).Nonempty := by decide

omit [Fintype U] [Fintype E] in
theorem edgeNineTris_injective :
    Function.Injective (fun p : E × Fin 9 => edgeNineTris H p.1 p.2) := by
  rintro ⟨e₁, k₁⟩ ⟨e₂, k₂⟩ heq
  dsimp only at heq
  obtain ⟨loc₀, hloc₀⟩ := nineTriLocals_nonempty k₁
  have hm1 : Sum.inr (e₁, loc₀) ∈ edgeNineTris H e₁ k₁ :=
    (mem_edgeNineTris_inr H e₁ e₁ loc₀ k₁).mpr ⟨rfl, hloc₀⟩
  have hm2 : Sum.inr (e₁, loc₀) ∈ edgeNineTris H e₂ k₂ := heq ▸ hm1
  have he12 : e₁ = e₂ := ((mem_edgeNineTris_inr H e₂ e₁ loc₀ k₂).mp hm2).1
  subst he12
  have hlocs : nineTriLocals k₁ = nineTriLocals k₂ := by
    ext loc
    have h1 := mem_edgeNineTris_inr H e₁ e₁ loc k₁
    have h2 := mem_edgeNineTris_inr H e₁ e₁ loc k₂
    rw [heq] at h1
    exact ⟨fun hl => (h2.mp (h1.mpr ⟨rfl, hl⟩)).2, fun hl => (h1.mp (h2.mpr ⟨rfl, hl⟩)).2⟩
  exact Prod.ext rfl (nineTriLocals_inj hlocs)

omit [Fintype U] in
theorem card_octaTriangles : (octaTriangles H).card = 9 * Fintype.card E := by
  unfold octaTriangles
  rw [Finset.card_image_of_injective _ (edgeNineTris_injective H), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, mul_comm]

omit [Fintype U] in
theorem octa_isTriangleDecomposition [DecidableRel (octaGadget H).Adj] :
    IsTriangleDecomposition (octaGadget H) (octaTriangles H) where
  card_eq_three Q hQ := by
    obtain ⟨⟨e, k⟩, -, rfl⟩ := Finset.mem_image.mp hQ
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Finset.card_image_of_injective _ (octaPos_injective H e false)).trans (octaFourTris_card 0)
    · exact (Finset.card_image_of_injective _ (octaPos_injective H e false)).trans (octaFourTris_card 1)
    · exact (Finset.card_image_of_injective _ (octaPos_injective H e false)).trans (octaFourTris_card 2)
    · exact (Finset.card_image_of_injective _ (octaPos_injective H e false)).trans (octaFourTris_card 3)
    · exact (Finset.card_image_of_injective _ (octaPos_injective H e true)).trans (octaFourTris_card 0)
    · exact (Finset.card_image_of_injective _ (octaPos_injective H e true)).trans (octaFourTris_card 1)
    · exact (Finset.card_image_of_injective _ (octaPos_injective H e true)).trans (octaFourTris_card 2)
    · exact (Finset.card_image_of_injective _ (octaPos_injective H e true)).trans (octaFourTris_card 3)
    · dsimp only [edgeNineTris]
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton]
  isClique Q hQ := by
    obtain ⟨⟨e, k⟩, -, rfl⟩ := Finset.mem_image.mp hQ
    intro a ha b hb hab
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      exact Or.inl ⟨e, false, p, q, octaFourTris_clique 0 p hp q hq (fun h => hab (h ▸ rfl)), rfl, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      exact Or.inl ⟨e, false, p, q, octaFourTris_clique 1 p hp q hq (fun h => hab (h ▸ rfl)), rfl, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      exact Or.inl ⟨e, false, p, q, octaFourTris_clique 2 p hp q hq (fun h => hab (h ▸ rfl)), rfl, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      exact Or.inl ⟨e, false, p, q, octaFourTris_clique 3 p hp q hq (fun h => hab (h ▸ rfl)), rfl, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      exact Or.inl ⟨e, true, p, q, octaFourTris_clique 0 p hp q hq (fun h => hab (h ▸ rfl)), rfl, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      exact Or.inl ⟨e, true, p, q, octaFourTris_clique 1 p hp q hq (fun h => hab (h ▸ rfl)), rfl, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      exact Or.inl ⟨e, true, p, q, octaFourTris_clique 2 p hp q hq (fun h => hab (h ▸ rfl)), rfl, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      exact Or.inl ⟨e, true, p, q, octaFourTris_clique 3 p hp q hq (fun h => hab (h ▸ rfl)), rfl, rfl⟩
    · simp only [edgeNineTris, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      refine Or.inr ⟨e, ?_⟩
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact absurd rfl hab | tauto
  existsUnique a b hab := by
    have hmem_nine : ∀ (e : E) (k : Fin 9), edgeNineTris H e k ∈ octaTriangles H := fun e k =>
      Finset.mem_image.mpr ⟨(e, k), Finset.mem_univ _, rfl⟩
    rcases hab with ⟨e, side, p, q, hpq, rfl, rfl⟩ | ⟨e, hbr⟩
    · obtain ⟨k₀, ⟨hp0, hq0⟩, hk0_uniq⟩ := octaFourTris_unique p q hpq
      let idx : Fin 9 := if side then ⟨k₀.1 + 4, by omega⟩ else ⟨k₀.1, by omega⟩
      have hidx_eq : edgeNineTris H e idx = (octaFourTris k₀).image (octaPos H e side) := by
        cases side <;> fin_cases k₀ <;> rfl
      refine ⟨edgeNineTris H e idx, ⟨hmem_nine e idx,
        hidx_eq ▸ Finset.mem_image_of_mem _ hp0, hidx_eq ▸ Finset.mem_image_of_mem _ hq0⟩, ?_⟩
      rintro Q ⟨hQ, haQ, hbQ⟩
      obtain ⟨⟨e', k'⟩, -, rfl⟩ := Finset.mem_image.mp hQ
      have he_eq : e = e' := by
        cases p with
        | none =>
          cases q with
          | none => exact absurd hpq (by decide)
          | some j => exact ((mem_edgeNineTris_inr H e' e (some (side, j)) k').mp hbQ).1
        | some i => exact ((mem_edgeNineTris_inr H e' e (some (side, i)) k').mp haQ).1
      rcases he_eq with rfl
      have hk'_ne8 : k' ≠ 8 := by
        intro h8; subst h8
        cases p with
        | none =>
          simp only [octaPos, edgeNineTris, Finset.mem_insert, Finset.mem_singleton] at haQ
          rcases haQ with h | h | h <;> cases h
        | some i =>
          cases q with
          | none =>
            simp only [octaPos, edgeNineTris, Finset.mem_insert, Finset.mem_singleton] at hbQ
            rcases hbQ with h | h | h <;> cases h
          | some j =>
            have hi := ((mem_edgeNineTris_inr H e e (some (side, i)) 8).mp haQ).2
            have hj := ((mem_edgeNineTris_inr H e e (some (side, j)) 8).mp hbQ).2
            have hcontra : ∀ (sd : Bool) (i j : Fin 5), octaLocalAdj (some i) (some j) →
                some (sd, i) ∈ nineTriLocals 8 → some (sd, j) ∈ nineTriLocals 8 → False := by decide
            exact hcontra side i j hpq hi hj
      have hsame_side : ∀ (side' : Bool) (k₁ : Fin 4),
          octaPos H e side p ∈ (octaFourTris k₁).image (octaPos H e side') →
          octaPos H e side q ∈ (octaFourTris k₁).image (octaPos H e side') →
          side' = side ∧ k₁ = k₀ := by
        intro side' k₁ hap haq
        have hsd : side' = side := by
          cases p with
          | none =>
            cases q with
            | none => exact absurd hpq (by decide)
            | some j =>
              obtain ⟨q', -, hq'⟩ := Finset.mem_image.mp haq
              cases q' <;> simp [octaPos] at hq'; exact hq'.1
          | some i =>
            obtain ⟨p', -, hp'⟩ := Finset.mem_image.mp hap
            cases p' <;> simp [octaPos] at hp'; exact hp'.1
        subst hsd
        obtain ⟨p', hp', hp'eq⟩ := Finset.mem_image.mp hap
        obtain ⟨q', hq', hq'eq⟩ := Finset.mem_image.mp haq
        have hp_eq : p' = p := octaPos_injective H e side' hp'eq
        have hq_eq : q' = q := octaPos_injective H e side' hq'eq
        exact ⟨rfl, hk0_uniq k₁ ⟨hp_eq ▸ hp', hq_eq ▸ hq'⟩⟩
      have hk' : k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 ∨ k' = 4 ∨ k' = 5 ∨ k' = 6 ∨ k' = 7 ∨ k' = 8 := by omega
      rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨hs, hk1⟩ := hsame_side false 0 haQ hbQ; subst hs; subst hk1; rfl
      · obtain ⟨hs, hk1⟩ := hsame_side false 1 haQ hbQ; subst hs; subst hk1; rfl
      · obtain ⟨hs, hk1⟩ := hsame_side false 2 haQ hbQ; subst hs; subst hk1; rfl
      · obtain ⟨hs, hk1⟩ := hsame_side false 3 haQ hbQ; subst hs; subst hk1; rfl
      · obtain ⟨hs, hk1⟩ := hsame_side true 0 haQ hbQ; subst hs; subst hk1; rfl
      · obtain ⟨hs, hk1⟩ := hsame_side true 1 haQ hbQ; subst hs; subst hk1; rfl
      · obtain ⟨hs, hk1⟩ := hsame_side true 2 haQ hbQ; subst hs; subst hk1; rfl
      · obtain ⟨hs, hk1⟩ := hsame_side true 3 haQ hbQ; subst hs; subst hk1; rfl
      · exact absurd rfl hk'_ne8
    · refine ⟨edgeNineTris H e 8, ⟨hmem_nine e 8, ?_, ?_⟩, ?_⟩
      · rcases hbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [edgeNineTris]
      · rcases hbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [edgeNineTris]
      · rintro Q ⟨hQ, haQ, hbQ⟩
        obtain ⟨⟨e', k'⟩, -, rfl⟩ := Finset.mem_image.mp hQ
        have hbr_only8 : ∀ (l₁ l₂ : GadgetLocal), l₁ ≠ l₂ →
            l₁ ∈ nineTriLocals 8 → l₂ ∈ nineTriLocals 8 →
            ∀ k' : Fin 9, l₁ ∈ nineTriLocals k' → l₂ ∈ nineTriLocals k' → k' = 8 := by decide
        rcases hbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨he', h1⟩ := (mem_edgeNineTris_inr H e' e _ k').mp haQ
          obtain ⟨_, h2⟩ := (mem_edgeNineTris_inr H e' e _ k').mp hbQ
          subst he'; rw [hbr_only8 _ _ (by decide) (by decide) (by decide) k' h1 h2]
        · obtain ⟨he', h1⟩ := (mem_edgeNineTris_inr H e' e _ k').mp haQ
          obtain ⟨_, h2⟩ := (mem_edgeNineTris_inr H e' e _ k').mp hbQ
          subst he'; rw [hbr_only8 _ _ (by decide) (by decide) (by decide) k' h1 h2]
        · obtain ⟨he', h1⟩ := (mem_edgeNineTris_inr H e' e _ k').mp haQ
          obtain ⟨_, h2⟩ := (mem_edgeNineTris_inr H e' e _ k').mp hbQ
          subst he'; rw [hbr_only8 _ _ (by decide) (by decide) (by decide) k' h1 h2]
        · obtain ⟨he', h1⟩ := (mem_edgeNineTris_inr H e' e _ k').mp haQ
          obtain ⟨_, h2⟩ := (mem_edgeNineTris_inr H e' e _ k').mp hbQ
          subst he'; rw [hbr_only8 _ _ (by decide) (by decide) (by decide) k' h1 h2]
        · obtain ⟨he', h1⟩ := (mem_edgeNineTris_inr H e' e _ k').mp haQ
          obtain ⟨_, h2⟩ := (mem_edgeNineTris_inr H e' e _ k').mp hbQ
          subst he'; rw [hbr_only8 _ _ (by decide) (by decide) (by decide) k' h1 h2]
        · obtain ⟨he', h1⟩ := (mem_edgeNineTris_inr H e' e _ k').mp haQ
          obtain ⟨_, h2⟩ := (mem_edgeNineTris_inr H e' e _ k').mp hbQ
          subst he'; rw [hbr_only8 _ _ (by decide) (by decide) (by decide) k' h1 h2]

/-! ## Exact gadget identity `β(octaGadget H) = minMonoEdges H` -/

theorem betaTri_octaTriangles :
    betaTri (octaTriangles H) = minMonoEdges H := by
  apply le_antisymm
  · obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun c : U → Fin 3 => monoEdgeCount H c)
    let π : OctaVert U E → Fin 3
      | Sum.inl u => c u
      | Sum.inr (e, some (false, j)) => octaExtCol (c (H.src e)) (some j)
      | Sum.inr (e, some (true, j)) => octaExtCol (c (H.dst e)) (some j)
      | Sum.inr (e, none) =>
          if c (H.src e) = c (H.dst e) then c (H.src e) + 1
          else 3 - c (H.src e) - c (H.dst e)
    have hπ_pos : ∀ (e : E) (side : Bool) (p : Option (Fin 5)),
        π (octaPos H e side p) = octaExtCol (c (cond side (H.dst e) (H.src e))) p := by
      intro e side p
      cases side <;> cases p <;> rfl
    have hrb_octa : ∀ (e : E) (k : Fin 9), k ≠ 8 → IsRainbow π (edgeNineTris H e k) := by
      intro e k hk
      have helper : ∀ (side : Bool) (k₀ : Fin 4),
          IsRainbow π ((octaFourTris k₀).image (octaPos H e side)) := by
        intro side k₀ a ha b hb hab
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
        rw [hπ_pos, hπ_pos]
        exact octaExtCol_rainbow (c (cond side (H.dst e) (H.src e))) k₀ p hp q hq (fun h => hab (h ▸ rfl))
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
      rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact helper false 0
      · exact helper false 1
      · exact helper false 2
      · exact helper false 3
      · exact helper true 0
      · exact helper true 1
      · exact helper true 2
      · exact helper true 3
      · exact absurd rfl hk
    have hrb_bridge : ∀ e : E, IsRainbow π (edgeNineTris H e 8) ↔ c (H.src e) ≠ c (H.dst e) := by
      intro e
      have h0 : π (Sum.inr (e, some (false, 0))) = c (H.src e) := rfl
      have h1 : π (Sum.inr (e, some (true, 0))) = c (H.dst e) := rfl
      have h2 : π (Sum.inr (e, none)) =
          if c (H.src e) = c (H.dst e) then c (H.src e) + 1 else 3 - c (H.src e) - c (H.dst e) := rfl
      constructor
      · intro hrb
        have := hrb (Sum.inr (e, some (false, 0))) (by simp [edgeNineTris])
          (Sum.inr (e, some (true, 0))) (by simp [edgeNineTris]) (by simp)
        rwa [h0, h1] at this
      · intro hne a ha b hb hab
        simp only [edgeNineTris, Finset.mem_insert, Finset.mem_singleton] at ha hb
        have hthird : ∀ x y : Fin 3, x ≠ y →
            x ≠ 3 - x - y ∧ y ≠ 3 - x - y := by decide
        have ⟨ht1, ht2⟩ := hthird (c (H.src e)) (c (H.dst e)) hne
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · rw [h0, h1]; exact hne
        · rw [h0, h2, ite_eq_right hne]; exact ht1
        · rw [h1, h0]; exact hne.symm
        · exact absurd rfl hab
        · rw [h1, h2, ite_eq_right hne]; exact ht2
        · rw [h2, h0, ite_eq_right hne]; exact ht1.symm
        · rw [h2, h1, ite_eq_right hne]; exact ht2.symm
        · exact absurd rfl hab
    have hcount : monoEdgeCount H c = nonRainbowCount (octaTriangles H) π := by
      unfold nonRainbowCount monoEdgeCount
      refine Finset.card_bij (fun e _ => edgeNineTris H e 8)
        (fun e he => by
          have hm : c (H.src e) = c (H.dst e) := (Finset.mem_filter.mp he).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨(e, 8), Finset.mem_univ _, rfl⟩,
             fun hrb => (hrb_bridge e).mp hrb hm⟩)
        (fun e₁ _ e₂ _ heq => (Prod.mk.inj (edgeNineTris_injective H heq)).1)
        (fun Q hQ => by
          obtain ⟨hQT, hnr⟩ := Finset.mem_filter.mp hQ
          obtain ⟨⟨e, k⟩, -, rfl⟩ := Finset.mem_image.mp hQT
          have hk8 : k = 8 := by
            by_contra hne; exact hnr (hrb_octa e k hne)
          subst hk8
          refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩, rfl⟩
          by_contra hne; exact hnr ((hrb_bridge e).mpr hne))
    have hle := Finset.inf'_le (fun π' : OctaVert U E → Fin 3 => nonRainbowCount (octaTriangles H) π')
      (Finset.mem_univ π)
    rw [← hcount, ← hc] at hle
    exact hle
  · unfold betaTri
    rw [Finset.le_inf'_iff]
    intro π _
    let c : U → Fin 3 := fun u => π (Sum.inl u)
    have hmin_le : minMonoEdges H ≤ monoEdgeCount H c :=
      Finset.inf'_le (fun c' : U → Fin 3 => monoEdgeCount H c') (Finset.mem_univ c)
    refine le_trans hmin_le ?_
    have hex_nr : ∀ e : E, c (H.src e) = c (H.dst e) →
        ∃ k : Fin 9, ¬ IsRainbow π (edgeNineTris H e k) := by
      intro e hmono
      by_contra hall; push Not at hall
      have hL : π (Sum.inl (H.src e)) = π (Sum.inr (e, some (false, 0))) :=
        octa_rainbow_forces_opp (fun p => π (octaPos H e false p)) (fun k₀ => by
          intro p hp q hq hpq
          have hk : IsRainbow π ((octaFourTris k₀).image (octaPos H e false)) := by
            have hk₀ : k₀ = 0 ∨ k₀ = 1 ∨ k₀ = 2 ∨ k₀ = 3 := by omega
            rcases hk₀ with rfl | rfl | rfl | rfl
            · exact hall 0
            · exact hall 1
            · exact hall 2
            · exact hall 3
          exact hk _ (Finset.mem_image_of_mem _ hp) _ (Finset.mem_image_of_mem _ hq)
            (fun h => hpq (octaPos_injective H e false h)))
      have hR : π (Sum.inl (H.dst e)) = π (Sum.inr (e, some (true, 0))) :=
        octa_rainbow_forces_opp (fun p => π (octaPos H e true p)) (fun k₀ => by
          intro p hp q hq hpq
          have hk : IsRainbow π ((octaFourTris k₀).image (octaPos H e true)) := by
            have hk₀ : k₀ = 0 ∨ k₀ = 1 ∨ k₀ = 2 ∨ k₀ = 3 := by omega
            rcases hk₀ with rfl | rfl | rfl | rfl
            · exact hall 4
            · exact hall 5
            · exact hall 6
            · exact hall 7
          exact hk _ (Finset.mem_image_of_mem _ hp) _ (Finset.mem_image_of_mem _ hq)
            (fun h => hpq (octaPos_injective H e true h)))
      have hbr := hall 8 (Sum.inr (e, some (false, 0))) (by simp [edgeNineTris])
        (Sum.inr (e, some (true, 0))) (by simp [edgeNineTris]) (by simp)
      exact hbr (hL.symm.trans (hmono.trans hR))
    unfold monoEdgeCount nonRainbowCount
    refine Finset.card_le_card_of_injOn
      (fun e => if h : c (H.src e) = c (H.dst e) then edgeNineTris H e (hex_nr e h).choose
        else edgeNineTris H e 0)
      (fun e he => by
        have hm : c (H.src e) = c (H.dst e) := (Finset.mem_filter.mp he).2
        dsimp only
        rw [dite_eq_left hm]
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(e, _), Finset.mem_univ _, rfl⟩,
          (hex_nr e hm).choose_spec⟩)
      (fun e₁ he₁ e₂ he₂ heq => by
        have hm₁ : c (H.src e₁) = c (H.dst e₁) := (Finset.mem_filter.mp he₁).2
        have hm₂ : c (H.src e₂) = c (H.dst e₂) := (Finset.mem_filter.mp he₂).2
        dsimp only at heq
        rw [dite_eq_left hm₁, dite_eq_left hm₂] at heq
        exact (Prod.mk.inj (edgeNineTris_injective H heq)).1)

end OctaGadget

end CapsetPaper.PartII.LineHard

namespace CapsetPaper.PartII

open LineHard Colour Clique

universe u

/-- **Corollary 8.29** (octahedron-gadget gap-preserving reduction for `κ_P`). -/
theorem corollary_8_29_reduction : Corollary_8_29_reduction := by
  intro U E _ _ _ _ H _
  have hT := octa_isTriangleDecomposition H
  have hcard := card_octaTriangles H
  have hbeta := betaTri_octaTriangles H
  refine ⟨hT, hcard, hbeta, fun hm1 => ?_⟩
  have hT1 : 1 ≤ (octaTriangles H).card := by omega
  have hP27 := proposition_8_27 (OctaVert U E) (octaGadget H) (octaTriangles H) hT hT1
  refine ⟨fun h0 => ?_, fun ε hε0 hε1 hgap => ?_⟩
  · rw [hbeta, h0, Nat.cast_zero, mul_zero, mul_zero] at hP27
    linarith [hP27.1, hP27.2.1, hP27.2.2]
  · have htR : ((octaTriangles H).card : ℝ) = 9 * (Fintype.card E : ℝ) := by exact_mod_cast hcard
    have hbeta_gt : (1 / 153 - ε) * ((octaTriangles H).card : ℝ) < (betaTri (octaTriangles H) : ℝ) := by
      rw [hbeta, htR]
      linarith
    have h1 := hP27.1
    have h2 : 1 / 10 ^ 6 * ((1 / 153 - ε) * ((octaTriangles H).card : ℝ)) <
        1 / 10 ^ 6 * (betaTri (octaTriangles H) : ℝ) :=
      mul_lt_mul_of_pos_left hbeta_gt (by positivity)
    linarith

/-- **Corollary 8.29 (`τ` gap transfer)** from package 2.4's `Proposition_8_2` and `Proposition_8_4`. -/
theorem corollary_8_29_tau_of (h82 : Proposition_8_2.{u}) (h84 : Proposition_8_4.{u}) :
    Corollary_8_29_tau.{u} := by
  intro K _ h1 h5 h6 hZ h13 U E _ _ _ _ H _ hm1
  obtain ⟨hT, hcard, hbeta, hred⟩ := corollary_8_29_reduction U E H
  have hT1 : 1 ≤ (octaTriangles H).card := by omega
  have hP27 := proposition_8_27 (OctaVert U E) (octaGadget H) (octaTriangles H) hT hT1
  have htau_ge : L (octaGadget H) ≤ tau K (octaGadget H) := h82.1 K h13 _ (octaGadget H)
  have htau_le : tau K (octaGadget H) ≤ kappaP (octaGadget H) :=
    le_trans (h84.1 K h1 h5 h6 hZ _ (octaGadget H)) (kappa_le_kappaP_direct (octaGadget H))
  refine ⟨fun h0 => ?_, fun ε hε0 hε1 hgap => ?_⟩
  · rw [hbeta, h0, Nat.cast_zero, mul_zero, mul_zero] at hP27
    linarith [hP27.1, hP27.2.1, hP27.2.2, htau_ge, htau_le]
  · exact lt_of_le_of_lt htau_le ((hred hm1).2 ε hε0 hε1 hgap)

/-- **Corollary 8.30** (cubic gap transfer for `κ_P(Λ(X))`). -/
theorem corollary_8_30_reduction : Corollary_8_30_reduction := by
  intro δ hδ
  dsimp only
  refine ⟨by positivity, fun W _ _ X _ _ hreg => ⟨fun hcol => ?_, fun hnr => ?_⟩⟩
  · have hC28 := corollary_8_28 W X hreg
    have hres0 : edgeResistance X = 0 := by
      refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, rfl, ?_⟩)
      have hEq : X.deleteEdges ((∅ : Finset (Sym2 W)) : Set (Sym2 W)) = X := by ext u v; simp
      rwa [hEq]
    rw [hres0, Nat.cast_zero, mul_zero, mul_zero] at hC28
    linarith [hC28.1, hC28.2.1, hC28.2.2]
  · have hC28 := corollary_8_28 W X hreg
    have hsub : ∀ v : W, X.degree v ≤ 3 := fun v => (hreg.degree_eq v).le
    have hres_eq : edgeResistance X = betaTri (vstarDecomp X) := by
      rw [← fact_subcubic_resistance W X hsub, betaTri_vstarDecomp_eq_vertexResistance X hreg]
    have hbeta_ge : δ * (Fintype.card W : ℝ) ≤ (edgeResistance X : ℝ) := by
      rw [hres_eq]
      obtain ⟨π, -, hπ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun π' : X.edgeSet → Fin 3 => nonRainbowCount (vstarDecomp X) π')
      have hEq : betaTri (vstarDecomp X) = nonRainbowCount (vstarDecomp X) π := hπ
      rw [hEq]
      have hbad_eq : badStarCount X π = nonRainbowCount (vstarDecomp X) π := by
        unfold badStarCount nonRainbowCount
        have himg : (Finset.univ.filter fun v : W => ¬ IsRainbow π (vstar X v)).image (vstar X) =
            (vstarDecomp X).filter (fun Q => ¬ IsRainbow π Q) := by
          ext Q; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, vstarDecomp]
          constructor
          · rintro ⟨w, hnr, rfl⟩; exact ⟨⟨w, rfl⟩, hnr⟩
          · rintro ⟨⟨w, rfl⟩, hnr⟩; exact ⟨w, hnr, rfl⟩
        rw [← himg]
        exact (Finset.card_image_of_injective _ (vstar_injective hreg)).symm
      rw [← hbad_eq]
      exact hnr π
    have h1 := hC28.1
    have h2 : 1 / 10 ^ 6 * (δ * (Fintype.card W : ℝ)) ≤ 1 / 10 ^ 6 * (edgeResistance X : ℝ) :=
      mul_le_mul_of_nonneg_left hbeta_ge (by positivity)
    linarith

/-- **Corollary 8.30 (`τ` gap transfer)** from package 2.4's `Proposition_8_2` and `Proposition_8_4`. -/
theorem corollary_8_30_tau_of (h82 : Proposition_8_2.{u}) (h84 : Proposition_8_4.{u}) :
    Corollary_8_30_tau.{u} := by
  intro K _ h1 h5 h6 hZ h13 δ hδ
  dsimp only
  have hred := corollary_8_30_reduction δ hδ
  dsimp only at hred
  refine ⟨hred.1, fun W _ _ X _ _ hreg => ⟨fun hcol => ?_, fun hnr => ?_⟩⟩
  · have hC28 := corollary_8_28_tau_of h82 h84 K h1 h5 h6 h13 hZ W X hreg
    have hres0 : edgeResistance X = 0 := by
      refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, rfl, ?_⟩)
      have hEq : X.deleteEdges ((∅ : Finset (Sym2 W)) : Set (Sym2 W)) = X := by ext u v; simp
      rwa [hEq]
    rw [hres0, Nat.cast_zero, mul_zero, mul_zero] at hC28
    linarith [hC28.1, hC28.2]
  · have htau_le : tau K X.lineGraph ≤ kappaP X.lineGraph :=
      le_trans (h84.1 K h1 h5 h6 hZ _ X.lineGraph) (kappa_le_kappaP_direct X.lineGraph)
    exact le_trans htau_le ((hred.2 W X hreg).2 hnr)

end CapsetPaper.PartII
