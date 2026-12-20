module

public import CapsetPaper.PartII.KsDecomp.Defs
public import CapsetPaper.PartII.KsDecomp.StrictEquiv
public import CapsetPaper.PartII.Clique.Families

/-!
# Corollary 1.3: Strict-negative-type separation on the Johnson graph `J(7, 3)`

Proves `corollary_ks_J73 : Corollary_Ks_J73`:
`L(J(7, 3)), κ_tree(J(7, 3)), κ_Hilb(J(7, 3)), κ_ℍ(J(7, 3)) < 525 / 4 = SDP(J(7, 3)) = κ_m(J(7, 3))`.

* **Upper attainment (`SDP = κ_m = 525 / 4`)**: explicit rational idempotent `Π` (`Π² = Π`,
  `J - 2 D₀ = (5/2) Π`) verified via `S₇`-transitivity on 4 canonical pairs (pure kernel `decide`),
  giving unit vectors `y_A = √(5/2) Π_{A,·}` and metric `d₀` with `Cq d₀ ≤ 1`
  and `edgeSum = sdpVal = 525 / 4`.
* **Strict upper bound (`< 525 / 4` for `L, κ_tree, κ_Hilb, κ_ℍ`)**: Theorem 1.2(2) reduces
  equality to a constant `(2, 2, 1)`-colouring of the 21 `K₅` pair-cliques; the singleton fibre is
  a Fano plane `STS(7)`, unique up to `Equiv.Perm (Fin 7)`, and a 126-node unit-propagation
  refutation certificate `j73Cert` (pure kernel `decide`) rules out any
  `(2, 2)`-split of the remaining 28 triples.
-/

@[expose] public section

namespace CapsetPaper.PartII.KsDecomp

open Finset BigOperators CapsetPaper CapsetPaper.PartII CapsetPaper.PartII.Colour CapsetPaper.PartII.Clique

/-- Vertex type of `J(7, 3)`: `3`-element subsets of `Fin 7`. -/
abbrev J73V := {A : Finset (Fin 7) // A.card = 3}

/-! ## `K₅` clique partition of `J(7, 3)` (`t = 21`, `s = 5`) -/

theorem j73_cliquePartition :
    IsCliquePartition (johnson3 7) (johnsonCliques 7) 5 ∧ (johnsonCliques 7).card = 21 := by
  have hcard : (johnsonCliques 7).card = 21 := by
    rw [johnsonCliques, Finset.card_image_of_injOn (pairClique_injOn (by omega : 4 ≤ 7)),
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  refine ⟨?_, hcard⟩
  exact
    { card_eq := fun Q hQ => by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
        exact card_pairClique (Finset.mem_powersetCard.mp hP).2
      isClique := fun Q hQ A hA B hB hAB => by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
        have hPc : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
        have hPA : P ⊆ A.1 := (Finset.mem_filter.mp hA).2
        have hPB : P ⊆ B.1 := (Finset.mem_filter.mp hB).2
        have hsub : P ⊆ A.1 ∩ B.1 := Finset.subset_inter hPA hPB
        have hge : 2 ≤ (A.1 ∩ B.1).card := hPc ▸ Finset.card_le_card hsub
        have hle : (A.1 ∩ B.1).card ≤ 2 := by
          by_contra hgt
          have h3 : (A.1 ∩ B.1).card = 3 := by
            have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A.1) (s₂ := B.1))
            rw [A.2] at this; omega
          have hAeq : A.1 ∩ B.1 = A.1 :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [A.2, h3])
          have hBeq : A.1 ∩ B.1 = B.1 :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [B.2, h3])
          exact hAB (Subtype.ext (hAeq.symm.trans hBeq))
        change (A.1 ∩ B.1).card = 2; omega
      existsUnique := fun A B hAB => by
        have hPcard : (A.1 ∩ B.1).card = 2 := hAB
        refine ⟨pairClique 7 (A.1 ∩ B.1), ?_, ?_⟩
        · refine ⟨Finset.mem_image.mpr ⟨A.1 ∩ B.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hPcard⟩, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.inter_subset_left⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.inter_subset_right⟩⟩
        · rintro Q ⟨hQT, hAQ, hBQ⟩
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQT
          have hPc : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
          have hPA : P ⊆ A.1 := (Finset.mem_filter.mp hAQ).2
          have hPB : P ⊆ B.1 := (Finset.mem_filter.mp hBQ).2
          have hPeq : P = A.1 ∩ B.1 :=
            Finset.eq_of_subset_of_card_le (Finset.subset_inter hPA hPB) (by rw [hPc, hPcard])
          rw [hPeq] }

theorem j73_hasNoIsolated : HasNoIsolated (johnson3 7) := by
  intro A
  obtain ⟨hpart, _⟩ := j73_cliquePartition
  -- Pick any 2-element subset `P ⊂ A.1` (exists since `|A.1| = 3`)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [A.2]; omega : 0 < A.1.card)
  let P := A.1.erase a
  have hPc : P.card = 2 := by rw [Finset.card_erase_of_mem ha, A.2]
  have hQmem : pairClique 7 P ∈ johnsonCliques 7 :=
    Finset.mem_image.mpr ⟨P, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hPc⟩, rfl⟩
  have hAQ : A ∈ pairClique 7 P :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.erase_subset a A.1⟩
  have hQcard : (pairClique 7 P).card = 5 := hpart.card_eq _ hQmem
  obtain ⟨B, hBQ⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hAQ, hQcard]; omega : 0 < ((pairClique 7 P).erase A).card)
  have hBA : B ≠ A := (Finset.mem_erase.mp hBQ).1
  exact ⟨B, hpart.isClique _ hQmem hAQ (Finset.mem_of_mem_erase hBQ) hBA.symm⟩

theorem j73_edgeCard : (johnson3 7).edgeFinset.card = 210 := by
  obtain ⟨hpart, hcard⟩ := j73_cliquePartition
  have h1 : ((johnson3 7).edgeFinset.card : ℝ) = ∑ e ∈ (johnson3 7).edgeFinset, (1 : ℝ) := by simp
  have h2 : ∑ e ∈ (johnson3 7).edgeFinset, (1 : ℝ) = ∑ Q ∈ johnsonCliques 7, ∑ _e ∈ triEdges Q, (1 : ℝ) :=
    sum_edgeFinset_clique hpart (fun _ => (1 : ℝ))
  have htri : ∀ Q ∈ johnsonCliques 7, (triEdges Q).card = 10 := fun Q hQ => by
    have hQc : Q.card = 5 := hpart.card_eq Q hQ
    have hbi : 2 * (triEdges Q).card = Q.offDiag.card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := Q.offDiag) (t := triEdges Q)
        (f := fun p : J73V × J73V => s(p.1, p.2))
        (fun p hp => mem_triEdges.mpr ⟨(Finset.mem_offDiag.mp hp).1,
          (Finset.mem_offDiag.mp hp).2.1, (Finset.mem_offDiag.mp hp).2.2⟩)
      rw [hfib]
      have heach : ∀ e ∈ triEdges Q, (Q.offDiag.filter fun p => s(p.1, p.2) = e).card = 2 := by
        intro e he
        induction e using Sym2.ind with
        | h u v =>
          obtain ⟨hu, hv, huv⟩ := mem_triEdges.mp he
          have hfeq : Q.offDiag.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
            ext ⟨x, y⟩
            simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
              Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
            exact ⟨fun ⟨_, h⟩ => h, fun h => by
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨⟨hu, hv, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨⟨hv, hu, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
          rw [hfeq, Finset.card_pair (fun h => huv (Prod.mk.inj h).1)]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]; ring
    rw [Finset.offDiag_card, hQc] at hbi; omega
  have hsum : ∑ Q ∈ johnsonCliques 7, ∑ _e ∈ triEdges Q, (1 : ℝ) = 210 := by
    have he : ∀ Q ∈ johnsonCliques 7, ∑ _e ∈ triEdges Q, (1 : ℝ) = 10 := fun Q hQ => by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, htri Q hQ]; norm_num
    rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, hcard]; norm_num
  have hcast : ((johnson3 7).edgeFinset.card : ℝ) = 210 := by linarith
  exact_mod_cast hcast

/-! ## Part A: Rational idempotent `Π` and `SDP(J(7, 3)) = κ_m(J(7, 3)) = 525 / 4` -/

/-- Integer-scaled Johnson idempotent `30 * Π(A, B) ∈ {12, -3, 2}`. -/
def piInt (A B : J73V) : ℤ :=
  match (A.1 ∩ B.1).card with
  | 3 => 12
  | 1 => 2
  | _ => -3

/-- Concrete list of all `35` `3`-element subsets of `Fin 7` (as sorted triples). -/
def allTriples35 : List (Fin 7 × Fin 7 × Fin 7) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),
   (0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),
   (1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),
   (2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]

def tripleOverlap (t₁ t₂ : Fin 7 × Fin 7 × Fin 7) : ℕ :=
  (if t₁.1 == t₂.1 || t₁.1 == t₂.2.1 || t₁.1 == t₂.2.2 then 1 else 0) +
  (if t₁.2.1 == t₂.1 || t₁.2.1 == t₂.2.1 || t₁.2.1 == t₂.2.2 then 1 else 0) +
  (if t₁.2.2 == t₂.1 || t₁.2.2 == t₂.2.1 || t₁.2.2 == t₂.2.2 then 1 else 0)

def piIntT (t₁ t₂ : Fin 7 × Fin 7 × Fin 7) : ℤ :=
  match tripleOverlap t₁ t₂ with
  | 3 => 12
  | 1 => 2
  | _ => -3

/-- Pure kernel verification of `∑_S (30 Π)(A, S) (30 Π)(S, B) = 30 * (30 Π)(A, B)` on the 4 canonical
overlap representatives (`|A ∩ B| = 3, 2, 1, 0`): 140 integer operations. -/
theorem piIntT_sq_canonical :
    ((allTriples35.map fun s => piIntT (0,1,2) s * piIntT s (0,1,2)).sum == 30 * piIntT (0,1,2) (0,1,2)) &&
    ((allTriples35.map fun s => piIntT (0,1,2) s * piIntT s (0,1,3)).sum == 30 * piIntT (0,1,2) (0,1,3)) &&
    ((allTriples35.map fun s => piIntT (0,1,2) s * piIntT s (0,3,4)).sum == 30 * piIntT (0,1,2) (0,3,4)) &&
    ((allTriples35.map fun s => piIntT (0,1,2) s * piIntT s (3,4,5)).sum == 30 * piIntT (0,1,2) (3,4,5)) = true := by
  decide

def tripleLexLtBool (t₁ t₂ : Fin 7 × Fin 7 × Fin 7) : Bool :=
  t₁.1 < t₂.1 || (t₁.1 == t₂.1 && (t₁.2.1 < t₂.2.1 || (t₁.2.1 == t₂.2.1 && t₁.2.2 < t₂.2.2)))

def isLexSorted : List (Fin 7 × Fin 7 × Fin 7) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => tripleLexLtBool a b && isLexSorted (b :: rest)

theorem tripleLexLtBool_trans {a b c : Fin 7 × Fin 7 × Fin 7}
    (h1 : tripleLexLtBool a b = true) (h2 : tripleLexLtBool b c = true) :
    tripleLexLtBool a c = true := by
  dsimp only [tripleLexLtBool] at h1 h2 ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h2 ⊢
  rcases h1 with h1 | ⟨h1e, h1 | ⟨h1e2, h1⟩⟩ <;> rcases h2 with h2 | ⟨h2e, h2 | ⟨h2e2, h2⟩⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2e ▸ h1)
  · exact Or.inl (h2e ▸ h1)
  · exact Or.inl (h1e.symm ▸ h2)
  · exact Or.inr ⟨h1e.trans h2e, Or.inl (lt_trans h1 h2)⟩
  · exact Or.inr ⟨h1e.trans h2e, Or.inl (h2e2 ▸ h1)⟩
  · exact Or.inl (h1e.symm ▸ h2)
  · exact Or.inr ⟨h1e.trans h2e, Or.inl (h1e2.symm ▸ h2)⟩
  · exact Or.inr ⟨h1e.trans h2e, Or.inr ⟨h1e2.trans h2e2, lt_trans h1 h2⟩⟩

theorem tripleLexLtBool_ne {a b : Fin 7 × Fin 7 × Fin 7} (h : tripleLexLtBool a b = true) : a ≠ b := by
  intro heq; subst heq
  dsimp only [tripleLexLtBool] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h | ⟨_, h | ⟨_, h⟩⟩ <;> exact lt_irrefl _ h

theorem isLexSorted_pairwise : ∀ l : List (Fin 7 × Fin 7 × Fin 7),
    isLexSorted l = true → l.Pairwise (fun a b => tripleLexLtBool a b = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isLexSorted, Bool.and_eq_true] at h
    have hpw := isLexSorted_pairwise (b :: rest) h.2
    rw [List.pairwise_cons] at hpw ⊢
    refine ⟨fun x hx => ?_, List.pairwise_cons.mpr hpw⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact tripleLexLtBool_trans h.1 (hpw.1 x hx')

theorem allTriples35_props :
    allTriples35.Nodup ∧
    allTriples35.length = 35 ∧
    (∀ t ∈ allTriples35, t.1 < t.2.1 ∧ t.2.1 < t.2.2) := by
  have hsort : isLexSorted allTriples35 = true := by decide
  have hlen : allTriples35.length = 35 := by decide
  have hall : allTriples35.all (fun t => decide (t.1 < t.2.1) && decide (t.2.1 < t.2.2)) = true := by decide
  have hord : ∀ t ∈ allTriples35, t.1 < t.2.1 ∧ t.2.1 < t.2.2 := fun t ht => by
    have h := List.all_eq_true.mp hall t ht
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
  exact ⟨(isLexSorted_pairwise allTriples35 hsort).imp fun h => tripleLexLtBool_ne h, hlen, hord⟩

theorem sorted_triple_eq {a1 b1 c1 a2 b2 c2 : Fin 7}
    (h1 : a1 < b1 ∧ b1 < c1) (h2 : a2 < b2 ∧ b2 < c2)
    (hset : ({a1, b1, c1} : Finset (Fin 7)) = {a2, b2, c2}) :
    (a1, b1, c1) = (a2, b2, c2) := by
  have h1a : a1 ∈ ({a2, b2, c2} : Finset (Fin 7)) := hset ▸ by simp
  have h1b : b1 ∈ ({a2, b2, c2} : Finset (Fin 7)) := hset ▸ by simp
  have h1c : c1 ∈ ({a2, b2, c2} : Finset (Fin 7)) := hset ▸ by simp
  have h2a : a2 ∈ ({a1, b1, c1} : Finset (Fin 7)) := hset.symm ▸ by simp
  have h2c : c2 ∈ ({a1, b1, c1} : Finset (Fin 7)) := hset.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1a h1b h1c h2a h2c
  have hab1 : a1.1 < b1.1 := Fin.lt_def.mp h1.1
  have hbc1 : b1.1 < c1.1 := Fin.lt_def.mp h1.2
  have hab2 : a2.1 < b2.1 := Fin.lt_def.mp h2.1
  have hbc2 : b2.1 < c2.1 := Fin.lt_def.mp h2.2
  have ha : a1 = a2 := Fin.ext (by
    rcases h1a with h | h | h <;> rcases h2a with h' | h' | h' <;>
      (have := congrArg Fin.val h; have := congrArg Fin.val h'; omega))
  have hc : c1 = c2 := Fin.ext (by
    rcases h1c with h | h | h <;> rcases h2c with h' | h' | h' <;>
      (have := congrArg Fin.val h; have := congrArg Fin.val h'; omega))
  have hb : b1 = b2 := Fin.ext (by
    have ha' := congrArg Fin.val ha; have hc' := congrArg Fin.val hc
    rcases h1b with h | h | h <;> (have := congrArg Fin.val h; omega))
  exact Prod.ext ha (Prod.ext hb hc)

def tripleToJ73 (t : Fin 7 × Fin 7 × Fin 7) (ht : t.1 < t.2.1 ∧ t.2.1 < t.2.2) : J73V :=
  ⟨{t.1, t.2.1, t.2.2}, by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact ne_of_lt ht.2
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ne_of_lt ht.1, ne_of_lt (lt_trans ht.1 ht.2)⟩⟩

theorem tripleOverlap_eq_card_inter (t₁ t₂ : Fin 7 × Fin 7 × Fin 7)
    (h1 : t₁.1 < t₁.2.1 ∧ t₁.2.1 < t₁.2.2) (h2 : t₂.1 < t₂.2.1 ∧ t₂.2.1 < t₂.2.2) :
    tripleOverlap t₁ t₂ = ((tripleToJ73 t₁ h1).1 ∩ (tripleToJ73 t₂ h2).1).card := by
  have hmem : ∀ x : Fin 7, x ∈ (tripleToJ73 t₂ h2).1 ↔ (x == t₂.1 || x == t₂.2.1 || x == t₂.2.2) = true := by
    intro x; simp [tripleToJ73, or_assoc]
  have hinter : (tripleToJ73 t₁ h1).1 ∩ (tripleToJ73 t₂ h2).1 =
      (tripleToJ73 t₁ h1).1.filter (fun x => (x == t₂.1 || x == t₂.2.1 || x == t₂.2.2) = true) := by
    ext x; simp [hmem]
  rw [hinter, Finset.card_filter]
  dsimp only [tripleToJ73, tripleOverlap]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp [Nat.add_assoc]
  · simp only [Finset.mem_singleton]; exact ne_of_lt h1.2
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_lt h1.1, ne_of_lt (lt_trans h1.1 h1.2)⟩

/-- `S₇`-transitivity on pairs of `3`-subsets of `Fin 7` with given overlap `k ∈ {0, 1, 2, 3}`. -/
theorem exists_perm_canonical_pair (A B : J73V) :
    ∃ (σ : Equiv.Perm (Fin 7)) (tB : Fin 7 × Fin 7 × Fin 7),
      (tB = (0,1,2) ∨ tB = (0,1,3) ∨ tB = (0,3,4) ∨ tB = (3,4,5)) ∧
      A.1.map σ.toEmbedding = {0, 1, 2} ∧
      B.1.map σ.toEmbedding = {tB.1, tB.2.1, tB.2.2} := by
  classical
  -- Decompose `Fin 7` into the 4 pairwise-disjoint blocks `I = A ∩ B`, `X = A \ B`, `Y = B \ A`, `Z = (A ∪ B)ᶜ`
  let I := A.1 ∩ B.1
  let X := A.1 \ B.1
  let Y := B.1 \ A.1
  let Z := (Finset.univ : Finset (Fin 7)) \ (A.1 ∪ B.1)
  have hIX : I.card + X.card = 3 := by
    have := Finset.card_inter_add_card_sdiff A.1 B.1; dsimp [I, X]; rw [A.2] at this; exact this
  have hIY : I.card + Y.card = 3 := by
    have := Finset.card_inter_add_card_sdiff B.1 A.1; dsimp [I, Y]
    rw [Finset.inter_comm, B.2] at this; exact this
  have hUcard : (A.1 ∪ B.1).card = 6 - I.card := by
    have := Finset.card_union_add_card_inter A.1 B.1; rw [A.2, B.2] at this; dsimp [I]; omega
  have hZcard : Z.card = 1 + I.card := by
    have hsub : A.1 ∪ B.1 ⊆ Finset.univ := Finset.subset_univ _
    have h1 := Finset.card_sdiff_of_subset hsub
    rw [Finset.card_univ, Fintype.card_fin, hUcard] at h1
    dsimp only [Z]; omega
  -- Helper: build a permutation sending 4 pairwise disjoint subsets of sizes `(a, b, c, d)` with `a+b+c+d=7`
  -- onto `I_0, X_0, Y_0, Z_0`!
  have hbuild : ∀ (tB : Fin 7 × Fin 7 × Fin 7) (I0 X0 Y0 Z0 : Finset (Fin 7)),
      I.card = I0.card → X.card = X0.card → Y.card = Y0.card → Z.card = Z0.card →
      Disjoint I0 X0 → Disjoint I0 Y0 → Disjoint I0 Z0 → Disjoint X0 Y0 → Disjoint X0 Z0 → Disjoint Y0 Z0 →
      I0 ∪ X0 = {0, 1, 2} → I0 ∪ Y0 = {tB.1, tB.2.1, tB.2.2} →
      ∃ σ : Equiv.Perm (Fin 7), A.1.map σ.toEmbedding = {0, 1, 2} ∧ B.1.map σ.toEmbedding = {tB.1, tB.2.1, tB.2.2} := by
    intro tB I0 X0 Y0 Z0 hIc hXc hYc hZc dIX dIY dIZ dXY dXZ dYZ hA0 hB0
    let eI : I ≃ I0 := Fintype.equivOfCardEq (by simp [hIc])
    let eX : X ≃ X0 := Fintype.equivOfCardEq (by simp [hXc])
    let eY : Y ≃ Y0 := Fintype.equivOfCardEq (by simp [hYc])
    let eZ : Z ≃ Z0 := Fintype.equivOfCardEq (by simp [hZc])
    have hdisj : Disjoint I X ∧ Disjoint I Y ∧ Disjoint I Z ∧ Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro x hx1 hx2 <;>
        simp [I, X, Y, Z] at hx1 hx2 <;> tauto
    have hcov : ∀ x : Fin 7, x ∈ I ∨ x ∈ X ∨ x ∈ Y ∨ x ∈ Z := fun x => by
      by_cases hA : x ∈ A.1 <;> by_cases hB : x ∈ B.1 <;> simp [I, X, Y, Z, hA, hB]
    let f : Fin 7 → Fin 7 := fun x =>
      if h1 : x ∈ I then (eI ⟨x, h1⟩).1
      else if h2 : x ∈ X then (eX ⟨x, h2⟩).1
      else if h3 : x ∈ Y then (eY ⟨x, h3⟩).1
      else (eZ ⟨x, by rcases hcov x with h | h | h | h; exact absurd h h1; exact absurd h h2; exact absurd h h3; exact h⟩).1
    have hfinj : Function.Injective f := by
      have hfI : ∀ x (h : x ∈ I), f x = (eI ⟨x, h⟩).1 := fun x h => by simp [f, h]
      have hfX : ∀ x (h : x ∈ X), f x = (eX ⟨x, h⟩).1 := fun x h => by
        have h1 : x ∉ I := Finset.disjoint_right.mp hdisj.1 h
        simp [f, h1, h]
      have hfY : ∀ x (h : x ∈ Y), f x = (eY ⟨x, h⟩).1 := fun x h => by
        have h1 : x ∉ I := Finset.disjoint_right.mp hdisj.2.1 h
        have h2 : x ∉ X := Finset.disjoint_right.mp hdisj.2.2.2.1 h
        simp [f, h1, h2, h]
      have hfZ : ∀ x (h : x ∈ Z), f x = (eZ ⟨x, h⟩).1 := fun x h => by
        have h1 : x ∉ I := Finset.disjoint_right.mp hdisj.2.2.1 h
        have h2 : x ∉ X := Finset.disjoint_right.mp hdisj.2.2.2.2.1 h
        have h3 : x ∉ Y := Finset.disjoint_right.mp hdisj.2.2.2.2.2 h
        simp [f, h1, h2, h3]
      intro u v huv
      rcases hcov u with hu | hu | hu | hu <;> rcases hcov v with hv | hv | hv | hv
      · rw [hfI u hu, hfI v hv] at huv; exact congrArg Subtype.val (eI.injective (Subtype.ext huv))
      · rw [hfI u hu, hfX v hv] at huv; exact absurd (eX ⟨v, hv⟩).2 (Finset.disjoint_left.mp dIX (huv ▸ (eI ⟨u, hu⟩).2))
      · rw [hfI u hu, hfY v hv] at huv; exact absurd (eY ⟨v, hv⟩).2 (Finset.disjoint_left.mp dIY (huv ▸ (eI ⟨u, hu⟩).2))
      · rw [hfI u hu, hfZ v hv] at huv; exact absurd (eZ ⟨v, hv⟩).2 (Finset.disjoint_left.mp dIZ (huv ▸ (eI ⟨u, hu⟩).2))
      · rw [hfX u hu, hfI v hv] at huv; exact absurd (eX ⟨u, hu⟩).2 (Finset.disjoint_left.mp dIX (huv.symm ▸ (eI ⟨v, hv⟩).2))
      · rw [hfX u hu, hfX v hv] at huv; exact congrArg Subtype.val (eX.injective (Subtype.ext huv))
      · rw [hfX u hu, hfY v hv] at huv; exact absurd (eY ⟨v, hv⟩).2 (Finset.disjoint_left.mp dXY (huv ▸ (eX ⟨u, hu⟩).2))
      · rw [hfX u hu, hfZ v hv] at huv; exact absurd (eZ ⟨v, hv⟩).2 (Finset.disjoint_left.mp dXZ (huv ▸ (eX ⟨u, hu⟩).2))
      · rw [hfY u hu, hfI v hv] at huv; exact absurd (eY ⟨u, hu⟩).2 (Finset.disjoint_left.mp dIY (huv.symm ▸ (eI ⟨v, hv⟩).2))
      · rw [hfY u hu, hfX v hv] at huv; exact absurd (eY ⟨u, hu⟩).2 (Finset.disjoint_left.mp dXY (huv.symm ▸ (eX ⟨v, hv⟩).2))
      · rw [hfY u hu, hfY v hv] at huv; exact congrArg Subtype.val (eY.injective (Subtype.ext huv))
      · rw [hfY u hu, hfZ v hv] at huv; exact absurd (eZ ⟨v, hv⟩).2 (Finset.disjoint_left.mp dYZ (huv ▸ (eY ⟨u, hu⟩).2))
      · rw [hfZ u hu, hfI v hv] at huv; exact absurd (eZ ⟨u, hu⟩).2 (Finset.disjoint_left.mp dIZ (huv.symm ▸ (eI ⟨v, hv⟩).2))
      · rw [hfZ u hu, hfX v hv] at huv; exact absurd (eZ ⟨u, hu⟩).2 (Finset.disjoint_left.mp dXZ (huv.symm ▸ (eX ⟨v, hv⟩).2))
      · rw [hfZ u hu, hfY v hv] at huv; exact absurd (eZ ⟨u, hu⟩).2 (Finset.disjoint_left.mp dYZ (huv.symm ▸ (eY ⟨v, hv⟩).2))
      · rw [hfZ u hu, hfZ v hv] at huv; exact congrArg Subtype.val (eZ.injective (Subtype.ext huv))
    let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨σ, ?_, ?_⟩
    · ext y; rw [Finset.mem_map, ← hA0, Finset.mem_union]
      constructor
      · rintro ⟨x, hxA, rfl⟩
        change f x ∈ I0 ∨ f x ∈ X0
        by_cases hxB : x ∈ B.1
        · left; have h1 : x ∈ I := Finset.mem_inter.mpr ⟨hxA, hxB⟩
          simp only [f, h1, ↓reduceDIte]; exact (eI ⟨x, h1⟩).2
        · right; have h1 : x ∉ I := fun h => hxB (Finset.mem_inter.mp h).2
          have h2 : x ∈ X := Finset.mem_sdiff.mpr ⟨hxA, hxB⟩
          simp only [f, h1, h2, ↓reduceDIte]; exact (eX ⟨x, h2⟩).2
      · rintro (hy | hy)
        · refine ⟨(eI.symm ⟨y, hy⟩).1, (Finset.mem_inter.mp (eI.symm ⟨y, hy⟩).2).1, ?_⟩
          change f (eI.symm ⟨y, hy⟩).1 = y
          simp only [f, (eI.symm ⟨y, hy⟩).2, ↓reduceDIte]; exact congrArg Subtype.val (eI.apply_symm_apply ⟨y, hy⟩)
        · have hx := (eX.symm ⟨y, hy⟩).2
          have h1 : (eX.symm ⟨y, hy⟩).1 ∉ I := Finset.disjoint_right.mp hdisj.1 hx
          refine ⟨(eX.symm ⟨y, hy⟩).1, (Finset.mem_sdiff.mp hx).1, ?_⟩
          change f (eX.symm ⟨y, hy⟩).1 = y
          simp only [f, h1, hx, ↓reduceDIte]; exact congrArg Subtype.val (eX.apply_symm_apply ⟨y, hy⟩)
    · ext y; rw [Finset.mem_map, ← hB0, Finset.mem_union]
      constructor
      · rintro ⟨x, hxB, rfl⟩
        change f x ∈ I0 ∨ f x ∈ Y0
        by_cases hxA : x ∈ A.1
        · left; have h1 : x ∈ I := Finset.mem_inter.mpr ⟨hxA, hxB⟩
          simp only [f, h1, ↓reduceDIte]; exact (eI ⟨x, h1⟩).2
        · right; have h1 : x ∉ I := fun h => hxA (Finset.mem_inter.mp h).1
          have h2 : x ∉ X := fun h => hxA (Finset.mem_sdiff.mp h).1
          have h3 : x ∈ Y := Finset.mem_sdiff.mpr ⟨hxB, hxA⟩
          simp only [f, h1, h2, h3, ↓reduceDIte]; exact (eY ⟨x, h3⟩).2
      · rintro (hy | hy)
        · refine ⟨(eI.symm ⟨y, hy⟩).1, (Finset.mem_inter.mp (eI.symm ⟨y, hy⟩).2).2, ?_⟩
          change f (eI.symm ⟨y, hy⟩).1 = y
          simp only [f, (eI.symm ⟨y, hy⟩).2, ↓reduceDIte]; exact congrArg Subtype.val (eI.apply_symm_apply ⟨y, hy⟩)
        · have hx := (eY.symm ⟨y, hy⟩).2
          have h1 : (eY.symm ⟨y, hy⟩).1 ∉ I := Finset.disjoint_right.mp hdisj.2.1 hx
          have h2 : (eY.symm ⟨y, hy⟩).1 ∉ X := Finset.disjoint_right.mp hdisj.2.2.2.1 hx
          refine ⟨(eY.symm ⟨y, hy⟩).1, (Finset.mem_sdiff.mp hx).1, ?_⟩
          change f (eY.symm ⟨y, hy⟩).1 = y
          simp only [f, h1, h2, hx, ↓reduceDIte]; exact congrArg Subtype.val (eY.apply_symm_apply ⟨y, hy⟩)
  have hI_cases : I.card = 3 ∨ I.card = 2 ∨ I.card = 1 ∨ I.card = 0 := by omega
  rcases hI_cases with h3 | h2 | h1 | h0
  · obtain ⟨σ, hA, hB⟩ := hbuild (0,1,2) {0,1,2} ∅ ∅ {3,4,5,6}
      (by rw [h3]; decide) (by rw [show (∅ : Finset (Fin 7)).card = 0 by decide]; omega)
      (by rw [show (∅ : Finset (Fin 7)).card = 0 by decide]; omega)
      (by rw [show ({3,4,5,6} : Finset (Fin 7)).card = 4 by decide]; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨σ, (0,1,2), Or.inl rfl, hA, hB⟩
  · obtain ⟨σ, hA, hB⟩ := hbuild (0,1,3) {0,1} {2} {3} {4,5,6}
      (by rw [h2]; decide) (by rw [show ({2} : Finset (Fin 7)).card = 1 by decide]; omega)
      (by rw [show ({3} : Finset (Fin 7)).card = 1 by decide]; omega)
      (by rw [show ({4,5,6} : Finset (Fin 7)).card = 3 by decide]; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨σ, (0,1,3), Or.inr (Or.inl rfl), hA, hB⟩
  · obtain ⟨σ, hA, hB⟩ := hbuild (0,3,4) {0} {1,2} {3,4} {5,6}
      (by rw [h1]; decide) (by rw [show ({1,2} : Finset (Fin 7)).card = 2 by decide]; omega)
      (by rw [show ({3,4} : Finset (Fin 7)).card = 2 by decide]; omega)
      (by rw [show ({5,6} : Finset (Fin 7)).card = 2 by decide]; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨σ, (0,3,4), Or.inr (Or.inr (Or.inl rfl)), hA, hB⟩
  · obtain ⟨σ, hA, hB⟩ := hbuild (3,4,5) ∅ {0,1,2} {3,4,5} {6}
      (by rw [h0]; decide) (by rw [show ({0,1,2} : Finset (Fin 7)).card = 3 by decide]; omega)
      (by rw [show ({3,4,5} : Finset (Fin 7)).card = 3 by decide]; omega)
      (by rw [show ({6} : Finset (Fin 7)).card = 1 by decide]; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨σ, (3,4,5), Or.inr (Or.inr (Or.inr rfl)), hA, hB⟩

/-- Exact idempotent identity `∑ S : J73V, piInt A S * piInt S B = 30 * piInt A B` for ALL `A, B`. -/
theorem piInt_sq (A B : J73V) :
    ∑ S : J73V, piInt A S * piInt S B = 30 * piInt A B := by
  classical
  obtain ⟨σ, tB, htB_cases, hA_img, hB_img⟩ := exists_perm_canonical_pair A B
  -- Reindex `S ↦ map σ S` (`Equiv.Perm J73V`)
  let eσ : J73V ≃ J73V :=
    { toFun := fun S => ⟨S.1.map σ.toEmbedding, by rw [Finset.card_map, S.2]⟩
      invFun := fun S => ⟨S.1.map σ.symm.toEmbedding, by rw [Finset.card_map, S.2]⟩
      left_inv := fun S => Subtype.ext (by ext x; simp)
      right_inv := fun S => Subtype.ext (by ext x; simp) }
  have hpi_inv : ∀ X Y : J73V, piInt (eσ X) (eσ Y) = piInt X Y := fun X Y => by
    unfold piInt
    have hinter : ((eσ X).1 ∩ (eσ Y).1).card = (X.1 ∩ Y.1).card := by
      have : (eσ X).1 ∩ (eσ Y).1 = (X.1 ∩ Y.1).map σ.toEmbedding := by ext x; simp [eσ]
      rw [this, Finset.card_map]
    rw [hinter]
  have hLHS : ∑ S : J73V, piInt (eσ A) S * piInt S (eσ B) = ∑ S : J73V, piInt A S * piInt S B := by
    rw [← Equiv.sum_comp eσ]
    exact Finset.sum_congr rfl fun S _ => by rw [hpi_inv A S, hpi_inv S B]
  rw [← hLHS, ← hpi_inv A B]
  have h012 : (0 : Fin 7) < 1 ∧ (1 : Fin 7) < 2 := by decide
  have htB_ord : tB.1 < tB.2.1 ∧ tB.2.1 < tB.2.2 := by
    rcases htB_cases with rfl | rfl | rfl | rfl <;> decide
  have hAeq : eσ A = tripleToJ73 (0, 1, 2) h012 := Subtype.ext hA_img
  have hBeq : eσ B = tripleToJ73 tB htB_ord := Subtype.ext hB_img
  rw [hAeq, hBeq]
  obtain ⟨hnd, hlen, hord⟩ := allTriples35_props
  let L : List J73V := allTriples35.pmap tripleToJ73 hord
  have hL_inj : ∀ t₁ h₁ t₂ h₂, tripleToJ73 t₁ h₁ = tripleToJ73 t₂ h₂ → t₁ = t₂ := by
    rintro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 h
    exact sorted_triple_eq h1 h2 (congrArg Subtype.val h)
  have hL_nodup : L.Nodup :=
    List.Nodup.pmap (fun a ha b hb h => hL_inj a ha b hb h) hnd
  have hcard_J73 : Fintype.card J73V = 35 := by
    rw [Fintype.card_subtype]
    have h1 : (Finset.univ.filter fun A : Finset (Fin 7) => A.card = 3) =
        (Finset.univ : Finset (Fin 7)).powersetCard 3 := by ext A; simp [Finset.mem_powersetCard]
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  have hL_univ : L.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hL_nodup, hcard_J73, List.length_pmap, hlen]
  have hsum_pmap : ∀ (l : List (Fin 7 × Fin 7 × Fin 7)) (hl : ∀ s ∈ l, s.1 < s.2.1 ∧ s.2.1 < s.2.2),
      ((l.pmap tripleToJ73 hl).map fun S => piInt (tripleToJ73 (0, 1, 2) h012) S * piInt S (tripleToJ73 tB htB_ord)).sum =
      (l.map fun s => piIntT (0, 1, 2) s * piIntT s tB).sum := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons s tl ih =>
      intro hl
      simp only [List.pmap, List.map_cons, List.sum_cons]
      have h1 : piInt (tripleToJ73 (0, 1, 2) h012) (tripleToJ73 s (hl s (List.mem_cons_self ..))) = piIntT (0, 1, 2) s := by
        unfold piInt piIntT; rw [← tripleOverlap_eq_card_inter]
      have h2 : piInt (tripleToJ73 s (hl s (List.mem_cons_self ..))) (tripleToJ73 tB htB_ord) = piIntT s tB := by
        unfold piInt piIntT; rw [← tripleOverlap_eq_card_inter]
      rw [h1, h2, ih (fun x hx => hl x (List.mem_cons_of_mem s hx))]
  have hsum_L : ∑ S : J73V, piInt (tripleToJ73 (0, 1, 2) h012) S * piInt S (tripleToJ73 tB htB_ord) =
      (allTriples35.map fun s => piIntT (0, 1, 2) s * piIntT s tB).sum := by
    rw [← hL_univ, List.sum_toFinset _ hL_nodup]
    exact hsum_pmap allTriples35 hord
  have hRHS : piInt (tripleToJ73 (0, 1, 2) h012) (tripleToJ73 tB htB_ord) = piIntT (0, 1, 2) tB := by
    unfold piInt piIntT; rw [← tripleOverlap_eq_card_inter]
  rw [hsum_L, hRHS]
  have hcan := piIntT_sq_canonical
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcan
  rcases htB_cases with rfl | rfl | rfl | rfl
  · exact hcan.1.1.1
  · exact hcan.1.1.2
  · exact hcan.1.2
  · exact hcan.2

theorem j73_SDP_and_kappaM_eq :
    SDP (johnson3 7) = 525 / 4 ∧ kappaM (johnson3 7) = 525 / 4 := by
  classical
  obtain ⟨hpart, hcard⟩ := j73_cliquePartition
  have hSDP_le : SDP (johnson3 7) ≤ 525 / 4 := by
    have := SDP_le_cliquePartition hpart; rw [hcard] at this; norm_num at this; exact this
  have hKM_le : kappaM (johnson3 7) ≤ 525 / 4 := by
    have := kappaM_le_cliquePartition hpart; rw [hcard] at this; norm_num at this; exact this
  -- Real projection `PiR A B := (piInt A B : ℝ) / 30` and unit vectors `y A i := √(5/2) * PiR A i`
  let PiR : J73V → J73V → ℝ := fun A B => (piInt A B : ℝ) / 30
  have hPi_symm : ∀ A B, PiR A B = PiR B A := fun A B => by
    dsimp [PiR, piInt]; rw [Finset.inter_comm]
  have hPi_sq : ∀ A B, ∑ S : J73V, PiR A S * PiR S B = PiR A B := fun A B => by
    have hZ := piInt_sq A B
    have hR : ∑ S : J73V, (piInt A S : ℝ) * (piInt S B : ℝ) = 30 * (piInt A B : ℝ) := by
      exact_mod_cast hZ
    dsimp only [PiR]
    have h1 : ∑ S : J73V, ((piInt A S : ℝ) / 30) * ((piInt S B : ℝ) / 30) =
        (∑ S : J73V, (piInt A S : ℝ) * (piInt S B : ℝ)) / 900 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun S _ => by ring
    rw [h1, hR]; ring
  let y : J73V → J73V → ℝ := fun A i => Real.sqrt (5 / 2) * PiR A i
  have hy_dot : ∀ A B : J73V, ∑ i : J73V, y A i * y B i = (5 / 2) * PiR A B := fun A B => by
    dsimp only [y]
    have hsq : Real.sqrt (5 / 2) * Real.sqrt (5 / 2) = 5 / 2 := Real.mul_self_sqrt (by norm_num)
    have h1 : ∑ i : J73V, (Real.sqrt (5 / 2) * PiR A i) * (Real.sqrt (5 / 2) * PiR B i) =
        (5 / 2) * ∑ i : J73V, PiR A i * PiR i B := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
        rw [hPi_symm B i]
        calc (Real.sqrt (5 / 2) * PiR A i) * (Real.sqrt (5 / 2) * PiR i B)
            = (Real.sqrt (5 / 2) * Real.sqrt (5 / 2)) * (PiR A i * PiR i B) := by ring
          _ = (5 / 2) * (PiR A i * PiR i B) := by rw [hsq]
    rw [h1, hPi_sq]
  have hy_unit : ∀ A : J73V, ∑ i : J73V, (y A i) ^ 2 = 1 := fun A => by
    have h1 : ∑ i : J73V, (y A i) ^ 2 = ∑ i : J73V, y A i * y A i :=
      Finset.sum_congr rfl fun i _ => sq _
    rw [h1, hy_dot A A]
    have hAA : piInt A A = 12 := by unfold piInt; rw [Finset.inter_self, A.2]; rfl
    dsimp only [PiR]; rw [hAA]; norm_num
  -- Value on every edge `A ∼ B`: `(1 - ⟨y A, y B⟩) / 2 = 5 / 8`
  have hval_edge : ∀ A B : J73V, (johnson3 7).Adj A B →
      (1 - ∑ i : J73V, y A i * y B i) / 2 = 5 / 8 := fun A B hAB => by
    rw [hy_dot A B]
    have h2 : (A.1 ∩ B.1).card = 2 := hAB
    have hpi : piInt A B = -3 := by unfold piInt; rw [h2]; rfl
    dsimp only [PiR]; rw [hpi]; norm_num
  have hsdp_val : sdpVal (johnson3 7) y = 525 / 4 := by
    unfold sdpVal
    have hconst : ∀ e ∈ (johnson3 7).edgeFinset,
        Sym2.lift ⟨fun u v => (1 - ∑ i : J73V, y u i * y v i) / 2, fun u v => by
          dsimp only
          have : ∑ i : J73V, y u i * y v i = ∑ i : J73V, y v i * y u i :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
          rw [this]⟩ e = 5 / 8 := by
      intro e he
      induction e using Sym2.ind with
      | h u v =>
        simp only [Sym2.lift_mk]
        exact hval_edge u v ((johnson3 7).mem_edgeFinset.mp he)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, j73_edgeCard]; norm_num
  have hSDP_ge : 525 / 4 ≤ SDP (johnson3 7) := by
    unfold SDP
    have hbdd : BddAbove {r : ℝ | ∃ y' : J73V → J73V → ℝ, (∀ u, ∑ i : J73V, (y' u i) ^ 2 = 1) ∧ r = sdpVal (johnson3 7) y'} := by
      refine ⟨(johnson3 7).edgeFinset.card, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      unfold sdpVal
      calc ∑ e ∈ (johnson3 7).edgeFinset, _ ≤ ∑ _e ∈ (johnson3 7).edgeFinset, (1 : ℝ) := by
            refine Finset.sum_le_sum fun e _ => ?_
            induction e using Sym2.ind with
            | h u v =>
              simp only [Sym2.lift_mk]
              have hcs : -1 ≤ ∑ i : J73V, y' u i * y' v i := by
                have hnn : 0 ≤ ∑ i : J73V, (y' u i + y' v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
                have hexp : ∑ i : J73V, (y' u i + y' v i) ^ 2 =
                    (∑ i, (y' u i) ^ 2) + (∑ i, (y' v i) ^ 2) + 2 * ∑ i, y' u i * y' v i := by
                  have hterm : ∀ i, (y' u i + y' v i) ^ 2 = (y' u i) ^ 2 + (y' v i) ^ 2 + 2 * (y' u i * y' v i) :=
                    fun i => by ring
                  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
                rw [hexp, hy' u, hy' v] at hnn; linarith
              linarith
        _ = ((johnson3 7).edgeFinset.card : ℝ) := by simp
    exact le_csSup hbdd ⟨y, hy_unit, hsdp_val.symm⟩
  -- Now `d₀ A B := (1 - ⟨y A, y B⟩) / 2` gives `IsPseudometric d₀`, `Cq d₀ ≤ 1`, `edgeSum (johnson3 7) d₀ = 525 / 4`!
  let d0 : J73V → J73V → ℝ := fun A B => (1 - ∑ i : J73V, y A i * y B i) / 2
  have hd0_vals : ∀ A B : J73V,
      d0 A B = if A = B then 0 else if (A.1 ∩ B.1).card = 1 then 5 / 12 else 5 / 8 := fun A B => by
    dsimp only [d0]; rw [hy_dot A B]
    have hle : (A.1 ∩ B.1).card ≤ 3 := by
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A.1) (s₂ := B.1)); rw [A.2] at this; exact this
    by_cases hAB : A = B
    · subst hAB; simp only [↓reduceIte, PiR, piInt, Finset.inter_self, A.2]; norm_num
    · have hne3 : (A.1 ∩ B.1).card ≠ 3 := fun h3 => by
        have hAeq : A.1 ∩ B.1 = A.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [A.2, h3])
        have hBeq : A.1 ∩ B.1 = B.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [B.2, h3])
        exact hAB (Subtype.ext (hAeq.symm.trans hBeq))
      have hcases : (A.1 ∩ B.1).card = 0 ∨ (A.1 ∩ B.1).card = 1 ∨ (A.1 ∩ B.1).card = 2 := by omega
      simp only [hAB, ↓reduceIte]
      rcases hcases with h0 | h1 | h2
      · simp [PiR, piInt, h0]; norm_num
      · simp [PiR, piInt, h1]; norm_num
      · simp [PiR, piInt, h2]; norm_num
  have hd0_pseudo : IsPseudometric d0 :=
    { self_eq_zero := fun A => by rw [hd0_vals]; simp
      symm := fun A B => by
        dsimp only [d0]; congr 2; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      triangle := fun A B C => by
        rw [hd0_vals A C, hd0_vals A B, hd0_vals B C]
        by_cases hAC : A = C
        · subst hAC
          by_cases hAB : A = B
          · subst hAB; simp
          · simp only [↓reduceIte, hAB, Ne.symm hAB]; split_ifs <;> norm_num
        · by_cases hAB : A = B
          · subst hAB; simp [hAC]
          · by_cases hBC : B = C
            · subst hBC; simp [hAC]
            · simp only [hAC, hAB, hBC, ↓reduceIte]; split_ifs <;> norm_num }
  have hd0_Cq : Cq d0 ≤ 1 := by
    refine Cq_le_of_quad_le (by norm_num) fun w hw => ?_
    have hquad : 2 * ∑ A : J73V, ∑ B : J73V, w A * w B * d0 A B =
        1 - ∑ i : J73V, (∑ A : J73V, w A * y A i) ^ 2 := by
      have h1 : 2 * ∑ A : J73V, ∑ B : J73V, w A * w B * d0 A B =
          (∑ A : J73V, ∑ B : J73V, w A * w B) -
          ∑ A : J73V, ∑ B : J73V, ∑ i : J73V, (w A * y A i) * (w B * y B i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun B _ => ?_
        dsimp only [d0]
        have hmul : 2 * (w A * w B * ((1 - ∑ i : J73V, y A i * y B i) / 2)) =
            w A * w B - (w A * w B) * ∑ i : J73V, y A i * y B i := by ring
        rw [hmul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      have hsum1 : ∑ A : J73V, ∑ B : J73V, w A * w B = 1 := by
        have : ∑ A : J73V, ∑ B : J73V, w A * w B = (∑ A, w A) * (∑ B, w B) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun A _ => (Finset.mul_sum _ _ _).symm
        rw [this, hw.2, mul_one]
      have hsum2 : ∑ A : J73V, ∑ B : J73V, ∑ i : J73V, (w A * y A i) * (w B * y B i) =
          ∑ i : J73V, (∑ A : J73V, w A * y A i) ^ 2 := by
        have hsw : ∑ A : J73V, ∑ B : J73V, ∑ i : J73V, (w A * y A i) * (w B * y B i) =
            ∑ i : J73V, ∑ A : J73V, ∑ B : J73V, (w A * y A i) * (w B * y B i) := by
          calc ∑ A, ∑ B, ∑ i, (w A * y A i) * (w B * y B i)
              = ∑ A, ∑ i, ∑ B, (w A * y A i) * (w B * y B i) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ i, ∑ A, ∑ B, (w A * y A i) * (w B * y B i) := Finset.sum_comm
        rw [hsw]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun A _ => (Finset.mul_sum _ _ _).symm
      rw [h1, hsum1, hsum2]
    rw [hquad]
    have hnn : 0 ≤ ∑ i : J73V, (∑ A : J73V, w A * y A i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hd0_ES : edgeSum (johnson3 7) d0 = 525 / 4 := by
    have heq : edgeSum (johnson3 7) d0 = sdpVal (johnson3 7) y := by
      unfold edgeSum sdpVal
      refine Finset.sum_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | h u v =>
        simp only [Sym2.lift_mk]
        rw [hd0_pseudo.symm v u]; ring
    rw [heq, hsdp_val]
  have hKM_ge : 525 / 4 ≤ kappaM (johnson3 7) := by
    have hle : edgeSum (johnson3 7) d0 ≤ kappaM (johnson3 7) * Cq d0 :=
      edgeSum_le_kappaOver_of (johnson3 7) IsPseudometric (fun _ h => h) hd0_pseudo
    have hnn : 0 ≤ kappaM (johnson3 7) :=
      kappaOver_nonneg_of (johnson3 7) IsPseudometric (fun _ h => h)
    rw [hd0_ES] at hle
    exact hle.trans (by nlinarith)
  exact ⟨le_antisymm hSDP_le hSDP_ge, le_antisymm hKM_le hKM_ge⟩

/-! ## Part B: Uniqueness of the Fano plane + 126-node kernel-verified refutation tree -/

/-- The 28 triples of `J(7, 3) \ F₀` (in lex order). -/
def remTriples28 : Array (Fin 7 × Fin 7 × Fin 7) :=
  #[(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),
    (0,3,5),(0,3,6),(0,4,5),(0,4,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),
    (1,3,4),(1,3,6),(1,4,5),(1,5,6),(2,3,4),(2,3,5),(2,4,6),(2,5,6),
    (3,4,5),(3,4,6),(3,5,6),(4,5,6)]

/-- The 21 pairs of `Fin 7` (in lex order). -/
def pairs21 : Array (Fin 7 × Fin 7) :=
  #[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),
    (2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

/-- For each of the 21 pairs `p`, the 4 indices in `Fin 28` forming `K_p \ F₀`. -/
def pairCliques21 : Array (List (Fin 28)) :=
  #[[0,1,2,3],[4,5,6,7],[0,4,8,9],[1,5,10,11],[2,6,8,10],[3,7,9,11],[12,13,14,15],
    [0,12,16,17],[1,13,16,18],[2,14,18,19],[3,15,17,19],[4,12,20,21],[5,13,20,22],
    [6,14,21,23],[7,15,22,23],[16,20,24,25],[8,21,24,26],[9,17,25,26],[10,18,24,27],
    [11,22,25,27],[19,23,26,27]]

/-- Unit-propagation refutation certificate for `(2, 2)`-splits of the 21 4-cliques. -/
inductive J73Cert
  | contradict (p : Fin 21) (b : Bool)
  | force (p : Fin 21) (v : Fin 28) (b : Bool) (next : J73Cert)
  | branch (v : Fin 28) (tT tF : J73Cert)

def checkCert (assign : List (Fin 28 × Bool)) : J73Cert → Bool
  | .contradict p b =>
      let c := pairCliques21[p.1]!
      3 ≤ (c.filter fun u => assign.contains (u, b)).length
  | .force p v b next =>
      let c := pairCliques21[p.1]!
      c.contains v &&
      2 ≤ (c.filter fun u => u != v && assign.contains (u, !b)).length &&
      checkCert ((v, b) :: assign) next
  | .branch v tT tF =>
      checkCert ((v, true) :: assign) tT && checkCert ((v, false) :: assign) tF

/-- 126-node refutation certificate assuming `col 0 = true` (by colour-swap symmetry). -/
def j73Cert : J73Cert :=
  .branch 1 (.force 0 2 false (.force 0 3 false (.branch 4 (.force 2 8 false (.force 2 9 false (.force 4 6 true (.force 1 5 false (.force 1 7 false (.contradict 5 false)))))) (.branch 5 (.force 3 10 false (.force 3 11 false (.force 4 6 true (.force 1 7 false (.contradict 5 false))))) (.force 1 6 true (.force 1 7 true (.branch 12 (.force 7 16 false (.force 7 17 false (.force 10 15 true (.force 6 13 false (.force 6 14 false (.force 8 18 true (.force 9 19 true (.force 12 20 true (.force 11 21 false (.force 12 22 true (.contradict 14 true))))))))))) (.force 11 20 true (.force 11 21 true (.force 13 14 false (.force 6 13 true (.force 6 15 true (.force 8 16 false (.force 7 17 true (.force 8 18 false (.contradict 9 false)))))))))))))))) (.branch 16 (.force 7 12 false (.force 7 17 false (.branch 4 (.force 2 8 false (.force 2 9 false (.force 17 25 true (.force 15 20 false (.force 11 21 true (.force 15 24 false (.force 16 26 true (.branch 5 (.force 1 6 false (.force 1 7 false (.force 4 2 true (.force 0 3 false (.contradict 5 false))))) (.force 3 10 true (.force 3 11 true (.force 12 13 true (.force 8 18 false (.force 12 22 true (.contradict 19 true)))))))))))))) (.force 11 20 true (.force 11 21 true (.force 15 24 false (.force 15 25 false (.force 17 9 true (.force 2 8 false (.force 16 26 true (.branch 5 (.force 12 13 false (.force 6 14 true (.force 6 15 true (.force 8 18 true (.force 9 2 false (.force 0 3 true (.force 4 6 true (.contradict 13 true)))))))) (.force 1 6 true (.force 1 7 true (.force 3 10 true (.force 3 11 true (.contradict 5 true)))))))))))))))) (.force 8 13 true (.force 8 18 true (.branch 5 (.force 12 20 false (.force 12 22 false (.force 15 24 true (.force 15 25 true (.force 18 10 false (.force 3 11 true (.force 18 27 false (.branch 4 (.force 1 6 false (.force 1 7 false (.force 2 8 false (.contradict 4 false)))) (.force 11 12 true (.force 6 14 false (.force 6 15 false (.force 7 17 false (.force 10 3 true (.force 0 2 false (.force 4 6 true (.force 1 7 false (.contradict 14 false))))))))))))))))) (.force 3 10 true (.force 3 11 true (.force 18 24 false (.force 15 20 true (.force 12 22 false (.force 15 25 true (.force 18 27 false (.branch 4 (.force 2 8 false (.force 2 9 false (.force 11 12 false (.force 7 17 true (.force 11 21 false (.contradict 16 false)))))) (.force 1 6 true (.force 1 7 true (.force 4 2 false (.force 0 3 true (.contradict 5 true)))))))))))))))))

/-- Pure kernel verification of `j73Cert` and all structural invariants of `pairCliques21`. -/
theorem j73Cert_valid : checkCert [(0, true)] j73Cert = true := by decide

theorem pairCliques21_ok :
    (∀ p : Fin 21, (pairCliques21[p.1]!).Nodup ∧ (pairCliques21[p.1]!).length = 4) ∧
    (∀ v : Fin 28, (remTriples28[v.1]!).1 < (remTriples28[v.1]!).2.1 ∧
                   (remTriples28[v.1]!).2.1 < (remTriples28[v.1]!).2.2) ∧
    (∀ p : Fin 21, (pairs21[p.1]!).1 < (pairs21[p.1]!).2) ∧
    (∀ p : Fin 21, ∀ v ∈ pairCliques21[p.1]!,
      let pr := pairs21[p.1]!
      let t := remTriples28[v.1]!
      (pr.1 == t.1 || pr.1 == t.2.1 || pr.1 == t.2.2) &&
      (pr.2 == t.1 || pr.2 == t.2.1 || pr.2 == t.2.2) = true) ∧
    (∀ v : Fin 28,
      let t := remTriples28[v.1]!
      t != (0,1,2) && t != (0,3,4) && t != (0,5,6) &&
      t != (1,3,5) && t != (1,4,6) && t != (2,3,6) && t != (2,4,5) = true) := by
  decide

/-- Soundness of `checkCert`: no Boolean colouring of `Fin 28` can have exact `(2, 2)` balance on all 21 cliques. -/
theorem checkCert_sound (col : Fin 28 → Bool)
    (hbal : ∀ p : Fin 21, ∀ b : Bool, (pairCliques21[p.1]!.filter fun u => col u == b).length = 2)
    (assign : List (Fin 28 × Bool)) (hsound : ∀ x ∈ assign, col x.1 = x.2)
    (c : J73Cert) (hc : checkCert assign c = true) : False := by
  induction c generalizing assign with
  | contradict p b =>
    dsimp only [checkCert] at hc
    have hnd := (pairCliques21_ok.1 p).1
    let L1 := pairCliques21[p.1]!.filter fun u => assign.contains (u, b)
    let L2 := pairCliques21[p.1]!.filter fun u => col u == b
    have hge3 : 3 ≤ L1.length := by simpa [L1] using hc
    have hsub : L1.toFinset ⊆ L2.toFinset := by
      intro u hu
      rw [List.mem_toFinset, List.mem_filter] at hu ⊢
      exact ⟨hu.1, by simp [hsound (u, b) (List.contains_iff_mem.mp hu.2)]⟩
    have hc1 : L1.toFinset.card = L1.length := List.toFinset_card_of_nodup (hnd.filter _)
    have hc2 : L2.toFinset.card = L2.length := List.toFinset_card_of_nodup (hnd.filter _)
    have hcard_le := Finset.card_le_card hsub
    have h2 : L2.length = 2 := hbal p b
    omega
  | force p v b next ih =>
    dsimp only [checkCert] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hv_mem, hge2⟩, hnext⟩ := hc
    have hv_in : v ∈ pairCliques21[p.1]! := List.contains_iff_mem.mp hv_mem
    have hcol_v : col v = b := by
      by_contra hne
      have hcol_not : col v = !b := by cases hcv : col v <;> cases b <;> simp_all
      have hnd := (pairCliques21_ok.1 p).1
      let L1 := pairCliques21[p.1]!.filter fun u => u != v && assign.contains (u, !b)
      let L2 := pairCliques21[p.1]!.filter fun u => col u == !b
      have hL1_ge : 2 ≤ L1.length := hge2
      have hL2_eq : L2.length = 2 := hbal p (!b)
      have hsub1 : L1.toFinset ⊆ L2.toFinset.erase v := by
        intro u hu
        rw [List.mem_toFinset, List.mem_filter] at hu
        simp only [Bool.and_eq_true, bne_iff_ne] at hu
        rw [Finset.mem_erase, List.mem_toFinset, List.mem_filter]
        exact ⟨hu.2.1, hu.1, by simp [hsound (u, !b) (List.contains_iff_mem.mp hu.2.2)]⟩
      have hv_L2 : v ∈ L2.toFinset := by
        rw [List.mem_toFinset, List.mem_filter]; exact ⟨hv_in, by simp [hcol_not]⟩
      have hc1 : L1.toFinset.card = L1.length := List.toFinset_card_of_nodup (hnd.filter _)
      have hc2 : L2.toFinset.card = L2.length := List.toFinset_card_of_nodup (hnd.filter _)
      have hcard_le := Finset.card_le_card hsub1
      rw [Finset.card_erase_of_mem hv_L2, hc1, hc2, hL2_eq] at hcard_le
      omega
    refine ih ((v, b) :: assign) ?_ hnext
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hcol_v
    · exact hsound x hx'
  | branch v tT tF ihT ihF =>
    dsimp only [checkCert] at hc
    simp only [Bool.and_eq_true] at hc
    cases hcv : col v
    · refine ihF ((v, false) :: assign) ?_ hc.2
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact hcv; exact hsound x hx'
    · refine ihT ((v, true) :: assign) ?_ hc.1
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact hcv; exact hsound x hx'

theorem no_22_split_rem28 (col : Fin 28 → Bool)
    (hbal : ∀ p : Fin 21, ∀ b : Bool, (pairCliques21[p.1]!.filter fun u => col u == b).length = 2) :
    False := by
  cases h0 : col 0
  · let col' : Fin 28 → Bool := fun v => !(col v)
    have hbal' : ∀ p : Fin 21, ∀ b : Bool, (pairCliques21[p.1]!.filter fun u => col' u == b).length = 2 := by
      intro p b
      have heq : (pairCliques21[p.1]!.filter fun u => col' u == b) =
          (pairCliques21[p.1]!.filter fun u => col u == !b) := by
        refine List.filter_congr fun u _ => by dsimp [col']; cases col u <;> cases b <;> rfl
      rw [heq]; exact hbal p (!b)
    refine checkCert_sound col' hbal' [(0, true)] ?_ j73Cert j73Cert_valid
    intro x hx; rw [List.mem_singleton.mp hx]; dsimp [col']; simp [h0]
  · refine checkCert_sound col hbal [(0, true)] ?_ j73Cert j73Cert_valid
    intro x hx; rw [List.mem_singleton.mp hx]; exact h0

/-- Any Steiner triple system `F` on `Fin 7` (`∀ a ≠ b, ∃! A ∈ F, {a, b} ⊆ A`) is isomorphic via
`σ : Equiv.Perm (Fin 7)` to the standard Fano plane `F₀`. -/
theorem exists_perm_fano (F : Finset J73V)
    (hF : ∀ a b : Fin 7, a ≠ b → ∃! A : J73V, A ∈ F ∧ a ∈ A.1 ∧ b ∈ A.1) :
    ∃ σ : Equiv.Perm (Fin 7),
      ∀ t : Fin 7 × Fin 7 × Fin 7,
        (t = (0,1,2) ∨ t = (0,3,4) ∨ t = (0,5,6) ∨ t = (1,3,5) ∨ t = (1,4,6) ∨ t = (2,3,6) ∨ t = (2,4,5)) →
        ∃ A ∈ F, A.1 = {σ t.1, σ t.2.1, σ t.2.2} := by
  classical
  -- Third point of the unique Fano line through distinct `x, y : Fin 7`
  have hthird : ∀ x y : Fin 7, x ≠ y →
      ∃ z : Fin 7, z ≠ x ∧ z ≠ y ∧ ∃ A ∈ F, A.1 = {x, y, z} := by
    intro x y hxy
    obtain ⟨A, ⟨hAF, hxA, hyA⟩, _⟩ := hF x y hxy
    have hrem_card : ((A.1.erase x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyA⟩),
        Finset.card_erase_of_mem hxA, A.2]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hrem_card
    have hz_mem : z ∈ (A.1.erase x).erase y := hz ▸ Finset.mem_singleton_self z
    have hzy : z ≠ y := (Finset.mem_erase.mp hz_mem).1
    have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz_mem)).1
    have hzA : z ∈ A.1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz_mem)
    refine ⟨z, hzx, hzy, A, hAF, ?_⟩
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hwA
      by_cases hwx : w = x; exact Or.inl hwx
      by_cases hwy : w = y; exact Or.inr (Or.inl hwy)
      have hw_rem : w ∈ (A.1.erase x).erase y := Finset.mem_erase.mpr ⟨hwy, Finset.mem_erase.mpr ⟨hwx, hwA⟩⟩
      rw [hz, Finset.mem_singleton] at hw_rem; exact Or.inr (Or.inr hw_rem)
    · rintro (rfl | rfl | rfl); exact hxA; exact hyA; exact hzA
  have hcol_eq : ∀ {A B : J73V}, A ∈ F → B ∈ F → ∀ {x y : Fin 7}, x ≠ y →
      x ∈ A.1 → y ∈ A.1 → x ∈ B.1 → y ∈ B.1 → A = B := by
    intro A B hAF hBF x y hxy hxA hyA hxB hyB
    obtain ⟨L, _, huniq⟩ := hF x y hxy
    exact (huniq A ⟨hAF, hxA, hyA⟩).trans (huniq B ⟨hBF, hxB, hyB⟩).symm
  -- Construct `p0, p1, p2, p3, p4, p5, p6 : Fin 7` all distinct!
  let p0 : Fin 7 := 0
  let p1 : Fin 7 := 1
  have h01 : p0 ≠ p1 := by decide
  obtain ⟨p2, h20, h21, L01, hL01F, hL01⟩ := hthird p0 p1 h01
  have hex3 : ((Finset.univ : Finset (Fin 7)) \ {p0, p1, p2}).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hle : ({p0, p1, p2} : Finset (Fin 7)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
    omega
  obtain ⟨p3, hp3⟩ := hex3
  have hp3_not : p3 ≠ p0 ∧ p3 ≠ p1 ∧ p3 ≠ p2 := by
    have := (Finset.mem_sdiff.mp hp3).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  have hp3_notL01 : p3 ∉ L01.1 := by rw [hL01]; simp [hp3_not]
  obtain ⟨p4, h40, h43, L03, hL03F, hL03⟩ := hthird p0 p3 hp3_not.1.symm
  have h41 : p4 ≠ p1 := fun h => hp3_notL01 <|
    hcol_eq hL03F hL01F h01 (hL03 ▸ by simp) (hL03 ▸ by simp [h]) (hL01 ▸ by simp) (hL01 ▸ by simp) ▸ (hL03 ▸ by simp)
  have h42 : p4 ≠ p2 := fun h => hp3_notL01 <|
    hcol_eq hL03F hL01F h20.symm (hL03 ▸ by simp) (hL03 ▸ by simp [h]) (hL01 ▸ by simp) (hL01 ▸ by simp) ▸ (hL03 ▸ by simp)
  obtain ⟨p5, h51, h53, L13, hL13F, hL13⟩ := hthird p1 p3 hp3_not.2.1.symm
  have h50 : p5 ≠ p0 := fun h => hp3_notL01 <|
    hcol_eq hL13F hL01F h01 (hL13 ▸ by simp [h]) (hL13 ▸ by simp) (hL01 ▸ by simp) (hL01 ▸ by simp) ▸ (hL13 ▸ by simp)
  have h52 : p5 ≠ p2 := fun h => hp3_notL01 <|
    hcol_eq hL13F hL01F h21.symm (hL13 ▸ by simp) (hL13 ▸ by simp [h]) (hL01 ▸ by simp) (hL01 ▸ by simp) ▸ (hL13 ▸ by simp)
  have h54 : p5 ≠ p4 := fun h => by
    have heq := hcol_eq hL13F hL03F h43 (hL13 ▸ by simp [h]) (hL13 ▸ by simp) (hL03 ▸ by simp) (hL03 ▸ by simp)
    have hp1in : p1 ∈ L03.1 := heq ▸ (hL13 ▸ by simp)
    rw [hL03] at hp1in; simp [h01.symm, hp3_not.2.1.symm, h41.symm] at hp1in
  obtain ⟨p6, h62, h63, L23, hL23F, hL23⟩ := hthird p2 p3 hp3_not.2.2.symm
  have h60 : p6 ≠ p0 := fun h => hp3_notL01 <|
    hcol_eq hL23F hL01F h20.symm (hL23 ▸ by simp [h]) (hL23 ▸ by simp) (hL01 ▸ by simp) (hL01 ▸ by simp) ▸ (hL23 ▸ by simp)
  have h61 : p6 ≠ p1 := fun h => hp3_notL01 <|
    hcol_eq hL23F hL01F h21.symm (hL23 ▸ by simp [h]) (hL23 ▸ by simp) (hL01 ▸ by simp) (hL01 ▸ by simp) ▸ (hL23 ▸ by simp)
  have h64 : p6 ≠ p4 := fun h => by
    have heq := hcol_eq hL23F hL03F h43 (hL23 ▸ by simp [h]) (hL23 ▸ by simp) (hL03 ▸ by simp) (hL03 ▸ by simp)
    have hp2in : p2 ∈ L03.1 := heq ▸ (hL23 ▸ by simp)
    rw [hL03] at hp2in; simp [h20, hp3_not.2.2.symm, h42.symm] at hp2in
  have h65 : p6 ≠ p5 := fun h => by
    have heq := hcol_eq hL23F hL13F h53 (hL23 ▸ by simp [h]) (hL23 ▸ by simp) (hL13 ▸ by simp) (hL13 ▸ by simp)
    have hp2in : p2 ∈ L13.1 := heq ▸ (hL23 ▸ by simp)
    rw [hL13] at hp2in; simp [h21, hp3_not.2.2.symm, h52.symm] at hp2in
  let plist : List (Fin 7) := [p0, p1, p2, p3, p4, p5, p6]
  have hplist_nd : plist.Nodup := by
    dsimp only [plist]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨h01, h20.symm, hp3_not.1.symm, h40.symm, h50.symm, h60.symm⟩,
           ⟨h21.symm, hp3_not.2.1.symm, h41.symm, h51.symm, h61.symm⟩,
           ⟨hp3_not.2.2.symm, h42.symm, h52.symm, h62.symm⟩,
           ⟨h43.symm, h53.symm, h63.symm⟩,
           ⟨h54.symm, h64.symm⟩, h65.symm⟩
  let f : Fin 7 → Fin 7 := fun i => plist[i.1]'(by dsimp [plist]; exact i.2)
  have hfinj : Function.Injective f := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hplist_nd).mp hij)
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hσ_surj : ∀ w : Fin 7, w = p0 ∨ w = p1 ∨ w = p2 ∨ w = p3 ∨ w = p4 ∨ w = p5 ∨ w = p6 := fun w => by
    obtain ⟨i, rfl⟩ := σ.surjective w; fin_cases i <;> simp [σ, f, plist]
  -- Deduce the remaining 3 lines `{p0, p5, p6}`, `{p1, p4, p6}`, `{p2, p4, p5}`!
  have hL05 : ∃ A ∈ F, A.1 = {p0, p5, p6} := by
    obtain ⟨z, hz0, hz5, A, hAF, hA⟩ := hthird p0 p5 h50.symm
    have hz_eq : z = p6 := by
      rcases hσ_surj z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hz0
      · have heq := hcol_eq hAF hL01F h01 (hA ▸ by simp) (hA ▸ by simp) (hL01 ▸ by simp) (hL01 ▸ by simp)
        have h5in : p5 ∈ L01.1 := heq ▸ (hA ▸ by simp); rw [hL01] at h5in; simp [h50, h51, h52] at h5in
      · have heq := hcol_eq hAF hL01F h20.symm (hA ▸ by simp) (hA ▸ by simp) (hL01 ▸ by simp) (hL01 ▸ by simp)
        have h5in : p5 ∈ L01.1 := heq ▸ (hA ▸ by simp); rw [hL01] at h5in; simp [h50, h51, h52] at h5in
      · have heq := hcol_eq hAF hL03F hp3_not.1.symm (hA ▸ by simp) (hA ▸ by simp) (hL03 ▸ by simp) (hL03 ▸ by simp)
        have h5in : p5 ∈ L03.1 := heq ▸ (hA ▸ by simp); rw [hL03] at h5in; simp [h50, h53, h54] at h5in
      · have heq := hcol_eq hAF hL03F h40.symm (hA ▸ by simp) (hA ▸ by simp) (hL03 ▸ by simp) (hL03 ▸ by simp)
        have h5in : p5 ∈ L03.1 := heq ▸ (hA ▸ by simp); rw [hL03] at h5in; simp [h50, h53, h54] at h5in
      · exact absurd rfl hz5
      · rfl
    exact ⟨A, hAF, hz_eq ▸ hA⟩
  have hL14 : ∃ A ∈ F, A.1 = {p1, p4, p6} := by
    obtain ⟨z, hz1, hz4, A, hAF, hA⟩ := hthird p1 p4 h41.symm
    have hz_eq : z = p6 := by
      rcases hσ_surj z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have heq := hcol_eq hAF hL01F h01 (hA ▸ by simp) (hA ▸ by simp) (hL01 ▸ by simp) (hL01 ▸ by simp)
        have h4in : p4 ∈ L01.1 := heq ▸ (hA ▸ by simp); rw [hL01] at h4in; simp [h40, h41, h42] at h4in
      · exact absurd rfl hz1
      · have heq := hcol_eq hAF hL01F h21.symm (hA ▸ by simp) (hA ▸ by simp) (hL01 ▸ by simp) (hL01 ▸ by simp)
        have h4in : p4 ∈ L01.1 := heq ▸ (hA ▸ by simp); rw [hL01] at h4in; simp [h40, h41, h42] at h4in
      · have heq := hcol_eq hAF hL13F hp3_not.2.1.symm (hA ▸ by simp) (hA ▸ by simp) (hL13 ▸ by simp) (hL13 ▸ by simp)
        have h4in : p4 ∈ L13.1 := heq ▸ (hA ▸ by simp); rw [hL13] at h4in; simp [h41, h43, h54.symm] at h4in
      · exact absurd rfl hz4
      · have heq := hcol_eq hAF hL13F h51.symm (hA ▸ by simp) (hA ▸ by simp) (hL13 ▸ by simp) (hL13 ▸ by simp)
        have h4in : p4 ∈ L13.1 := heq ▸ (hA ▸ by simp); rw [hL13] at h4in; simp [h41, h43, h54.symm] at h4in
      · rfl
    exact ⟨A, hAF, hz_eq ▸ hA⟩
  have hL24 : ∃ A ∈ F, A.1 = {p2, p4, p5} := by
    obtain ⟨z, hz2, hz4, A, hAF, hA⟩ := hthird p2 p4 h42.symm
    have hz_eq : z = p5 := by
      rcases hσ_surj z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have heq := hcol_eq hAF hL01F h20.symm (hA ▸ by simp) (hA ▸ by simp) (hL01 ▸ by simp) (hL01 ▸ by simp)
        have h4in : p4 ∈ L01.1 := heq ▸ (hA ▸ by simp); rw [hL01] at h4in; simp [h40, h41, h42] at h4in
      · have heq := hcol_eq hAF hL01F h21.symm (hA ▸ by simp) (hA ▸ by simp) (hL01 ▸ by simp) (hL01 ▸ by simp)
        have h4in : p4 ∈ L01.1 := heq ▸ (hA ▸ by simp); rw [hL01] at h4in; simp [h40, h41, h42] at h4in
      · exact absurd rfl hz2
      · have heq := hcol_eq hAF hL23F hp3_not.2.2.symm (hA ▸ by simp) (hA ▸ by simp) (hL23 ▸ by simp) (hL23 ▸ by simp)
        have h4in : p4 ∈ L23.1 := heq ▸ (hA ▸ by simp); rw [hL23] at h4in; simp [h42, h43, h64.symm] at h4in
      · exact absurd rfl hz4
      · rfl
      · have heq := hcol_eq hAF hL23F h62.symm (hA ▸ by simp) (hA ▸ by simp) (hL23 ▸ by simp) (hL23 ▸ by simp)
        have h4in : p4 ∈ L23.1 := heq ▸ (hA ▸ by simp); rw [hL23] at h4in; simp [h42, h43, h64.symm] at h4in
    exact ⟨A, hAF, hz_eq ▸ hA⟩
  refine ⟨σ, fun t ht => ?_⟩
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨L01, hL01F, hL01⟩
  · exact ⟨L03, hL03F, hL03⟩
  · exact hL05
  · exact ⟨L13, hL13F, hL13⟩
  · exact hL14
  · exact ⟨L23, hL23F, hL23⟩
  · exact hL24

/-- `J(7, 3)` admits NO constant balanced `3`-profile on its 21 `K₅` pair-cliques. -/
theorem j73_not_balanced3Profile : ¬ HasConstBalanced3Profile (johnsonCliques 7) 5 := by
  classical
  rintro ⟨π, m, hmbds, hprof⟩
  obtain ⟨hpart, hcard⟩ := j73_cliquePartition
  obtain ⟨Q₀, hQ₀⟩ := Finset.card_pos.mp (by rw [hcard]; omega : 0 < (johnsonCliques 7).card)
  have hsum_m : m 0 + m 1 + m 2 = 5 := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := Q₀) (t := (Finset.univ : Finset (Fin 3)))
      (f := π) (fun _ _ => Finset.mem_univ _)
    rw [hpart.card_eq Q₀ hQ₀, Fin.sum_univ_three] at h1
    have hp0 : (Q₀.filter fun v => π v = 0).card = m 0 := hprof Q₀ hQ₀ 0
    have hp1 : (Q₀.filter fun v => π v = 1).card = m 1 := hprof Q₀ hQ₀ 1
    have hp2 : (Q₀.filter fun v => π v = 2).card = m 2 := hprof Q₀ hQ₀ 2
    omega
  have hm0 := hmbds 0; have hm1 := hmbds 1; have hm2 := hmbds 2
  -- Exactly one colour `c0 : Fin 3` has `m c0 = 1`, and two distinct colours `c1, c2` have `m = 2`!
  have hex_cols : ∃ c0 c1 c2 : Fin 3, c0 ≠ c1 ∧ c0 ≠ c2 ∧ c1 ≠ c2 ∧ m c0 = 1 ∧ m c1 = 2 ∧ m c2 = 2 := by
    have hcases : (m 0 = 1 ∧ m 1 = 2 ∧ m 2 = 2) ∨ (m 1 = 1 ∧ m 0 = 2 ∧ m 2 = 2) ∨ (m 2 = 1 ∧ m 0 = 2 ∧ m 1 = 2) := by omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h1, h0, h2⟩ | ⟨h2, h0, h1⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h0, h1, h2⟩
    · exact ⟨1, 0, 2, by decide, by decide, by decide, h1, h0, h2⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h2, h0, h1⟩
  obtain ⟨c0, c1, c2, h01, h02, h12, hm_c0, hm_c1, hm_c2⟩ := hex_cols
  let F : Finset J73V := Finset.univ.filter fun A => π A = c0
  have hF_sts : ∀ a b : Fin 7, a ≠ b → ∃! A : J73V, A ∈ F ∧ a ∈ A.1 ∧ b ∈ A.1 := by
    intro a b hab
    let P : Finset (Fin 7) := {a, b}
    have hPc : P.card = 2 := Finset.card_pair hab
    have hQmem : pairClique 7 P ∈ johnsonCliques 7 :=
      Finset.mem_image.mpr ⟨P, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hPc⟩, rfl⟩
    have h1 : ((pairClique 7 P).filter fun A => π A = c0).card = 1 := by
      have := hprof (pairClique 7 P) hQmem c0; unfold profileOf at this; rw [hm_c0] at this; exact this
    obtain ⟨A, hAeq⟩ := Finset.card_eq_one.mp h1
    have hA_in : A ∈ (pairClique 7 P).filter (fun A => π A = c0) := hAeq ▸ Finset.mem_singleton_self A
    obtain ⟨hAQ, hπA⟩ := Finset.mem_filter.mp hA_in
    have hPA : P ⊆ A.1 := (Finset.mem_filter.mp hAQ).2
    refine ⟨A, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπA⟩, hPA (by simp [P]), hPA (by simp [P])⟩, ?_⟩
    rintro B ⟨hBF, haB, hbB⟩
    have hB_in : B ∈ (pairClique 7 P).filter (fun A => π A = c0) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hBF).2⟩
      intro x hx; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact haB; exact hbB
    rw [hAeq, Finset.mem_singleton] at hB_in; exact hB_in
  obtain ⟨σ, hσ⟩ := exists_perm_fano F hF_sts
  -- Map each `v : Fin 28` to the `J73V` vertex `σ(remTriples28[v])`!
  let toJ : Fin 28 → J73V := fun v =>
    let t := remTriples28[v.1]!
    let ht := pairCliques21_ok.2.1 v
    ⟨(tripleToJ73 t ht).1.map σ.toEmbedding, by rw [Finset.card_map, (tripleToJ73 t ht).2]⟩
  have htoJ_inj : Function.Injective toJ := by
    intro v₁ v₂ h
    have hset : (tripleToJ73 remTriples28[v₁.1]! (pairCliques21_ok.2.1 v₁)).1 =
        (tripleToJ73 remTriples28[v₂.1]! (pairCliques21_ok.2.1 v₂)).1 := by
      have hmap : (tripleToJ73 remTriples28[v₁.1]! (pairCliques21_ok.2.1 v₁)).1.map σ.toEmbedding =
          (tripleToJ73 remTriples28[v₂.1]! (pairCliques21_ok.2.1 v₂)).1.map σ.toEmbedding := congrArg Subtype.val h
      ext x
      have hx := Finset.ext_iff.mp hmap (σ x)
      simpa using hx
    -- Check injectivity of `v ↦ remTriples28[v]` (as sorted triples, finite check by `decide`!)
    have ht_eq : remTriples28[v₁.1]! = remTriples28[v₂.1]! := by
      rcases h1 : remTriples28[v₁.1]! with ⟨a1, b1, c1⟩
      rcases h2 : remTriples28[v₂.1]! with ⟨a2, b2, c2⟩
      have ho1 := pairCliques21_ok.2.1 v₁; rw [h1] at ho1
      have ho2 := pairCliques21_ok.2.1 v₂; rw [h2] at ho2
      exact sorted_triple_eq ho1 ho2 (by simpa [tripleToJ73, h1, h2] using hset)
    have hrem_inj : ∀ u v : Fin 28, remTriples28[u.1]! = remTriples28[v.1]! → u = v := by decide
    exact hrem_inj v₁ v₂ ht_eq
  have htoJ_notF : ∀ v : Fin 28, π (toJ v) ≠ c0 := by
    intro v hπ0
    let t := remTriples28[v.1]!
    have hnotF0 := pairCliques21_ok.2.2.2.2 v
    let fanoLineOf : Fin 7 → Fin 7 → Fin 7 × Fin 7 × Fin 7 := fun x y =>
      let f0 : List (Fin 7 × Fin 7 × Fin 7) := [(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]
      (f0.find? fun f => (x == f.1 || x == f.2.1 || x == f.2.2) && (y == f.1 || y == f.2.1 || y == f.2.2)).getD (0,1,2)
    have hf0_ok : ∀ x y : Fin 7, x < y →
        let f := fanoLineOf x y
        (f == (0,1,2) || f == (0,3,4) || f == (0,5,6) || f == (1,3,5) || f == (1,4,6) || f == (2,3,6) || f == (2,4,5)) &&
        (x == f.1 || x == f.2.1 || x == f.2.2) && (y == f.1 || y == f.2.1 || y == f.2.2) = true := by
      decide
    let f := fanoLineOf t.1 t.2.1
    have hok := hf0_ok t.1 t.2.1 (pairCliques21_ok.2.1 v).1
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    have hf_mem : f = (0,1,2) ∨ f = (0,3,4) ∨ f = (0,5,6) ∨ f = (1,3,5) ∨ f = (1,4,6) ∨ f = (2,3,6) ∨ f = (2,4,5) := by
      simpa only [or_assoc] using hok.1.1
    have hxf : t.1 = f.1 ∨ t.1 = f.2.1 ∨ t.1 = f.2.2 := by simpa only [or_assoc] using hok.1.2
    have hyf : t.2.1 = f.1 ∨ t.2.1 = f.2.1 ∨ t.2.1 = f.2.2 := by simpa only [or_assoc] using hok.2
    obtain ⟨Af, hAfF, hAf_eq⟩ := hσ f hf_mem
    have hne_σ : σ t.1 ≠ σ t.2.1 := fun h => ne_of_lt (pairCliques21_ok.2.1 v).1 (σ.injective h)
    obtain ⟨L, _, huniq⟩ := hF_sts (σ t.1) (σ t.2.1) hne_σ
    have htoJ_mem : toJ v ∈ F ∧ σ t.1 ∈ (toJ v).1 ∧ σ t.2.1 ∈ (toJ v).1 := by
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ0⟩, ?_, ?_⟩
      · simp [toJ, tripleToJ73, t]
      · simp [toJ, tripleToJ73, t]
    have hAf_mem : Af ∈ F ∧ σ t.1 ∈ Af.1 ∧ σ t.2.1 ∈ Af.1 := by
      refine ⟨hAfF, ?_, ?_⟩
      · rw [hAf_eq]; rcases hxf with h | h | h <;> simp [h]
      · rw [hAf_eq]; rcases hyf with h | h | h <;> simp [h]
    have heqA : toJ v = Af := (huniq (toJ v) htoJ_mem).trans (huniq Af hAf_mem).symm
    have hset : ({t.1, t.2.1, t.2.2} : Finset (Fin 7)) = {f.1, f.2.1, f.2.2} := by
      have hm : ({t.1, t.2.1, t.2.2} : Finset (Fin 7)).map σ.toEmbedding =
          ({f.1, f.2.1, f.2.2} : Finset (Fin 7)).map σ.toEmbedding := by
        have h1 : (toJ v).1 = Af.1 := congrArg Subtype.val heqA
        rw [hAf_eq] at h1
        simpa [toJ, tripleToJ73, t] using h1
      ext x; have hx := Finset.ext_iff.mp hm (σ x); simpa using hx
    have hf_ord : f.1 < f.2.1 ∧ f.2.1 < f.2.2 := by
      rcases hf_mem with h | h | h | h | h | h | h <;> rw [h] <;> decide
    have ht_ord := pairCliques21_ok.2.1 v
    have htf_eq : t = f := sorted_triple_eq ht_ord hf_ord hset
    simp only [Bool.and_eq_true, bne_iff_ne] at hnotF0
    change (((((((t ≠ (0,1,2) ∧ t ≠ (0,3,4)) ∧ t ≠ (0,5,6)) ∧ t ≠ (1,3,5)) ∧ t ≠ (1,4,6)) ∧ t ≠ (2,3,6)) ∧ t ≠ (2,4,5))) at hnotF0
    rw [htf_eq] at hnotF0
    rcases hf_mem with h | h | h | h | h | h | h <;> rw [h] at hnotF0 <;> simp at hnotF0
  let col : Fin 28 → Bool := fun v => decide (π (toJ v) = c1)
  refine no_22_split_rem28 col fun p b => ?_
  let pr := pairs21[p.1]!
  have hpr_ne : σ pr.1 ≠ σ pr.2 := fun h => ne_of_lt (pairCliques21_ok.2.2.1 p) (σ.injective h)
  let P : Finset (Fin 7) := {σ pr.1, σ pr.2}
  have hPc : P.card = 2 := Finset.card_pair hpr_ne
  let Qp := pairClique 7 P
  have hQp_mem : Qp ∈ johnsonCliques 7 :=
    Finset.mem_image.mpr ⟨P, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hPc⟩, rfl⟩
  let S4 : Finset J73V := (pairCliques21[p.1]!.toFinset).image toJ
  have hS4_card : S4.card = 4 := by
    rw [Finset.card_image_of_injective _ htoJ_inj,
      List.toFinset_card_of_nodup (pairCliques21_ok.1 p).1, (pairCliques21_ok.1 p).2]
  have hS4_sub : S4 ⊆ Qp.filter (fun A => π A ≠ c0) := by
    intro A hA
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hA
    rw [List.mem_toFinset] at hv
    have hinc := pairCliques21_ok.2.2.2.1 p v hv
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hinc
    have hinc1 : pr.1 = remTriples28[v.1]!.1 ∨ pr.1 = remTriples28[v.1]!.2.1 ∨ pr.1 = remTriples28[v.1]!.2.2 := by
      simpa only [pr, or_assoc] using hinc.1
    have hinc2 : pr.2 = remTriples28[v.1]!.1 ∨ pr.2 = remTriples28[v.1]!.2.1 ∨ pr.2 = remTriples28[v.1]!.2.2 := by
      simpa only [pr, or_assoc] using hinc.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, htoJ_notF v⟩
    intro x hx
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rcases hinc1 with h | h | h <;> simp [toJ, tripleToJ73, h]
    · rcases hinc2 with h | h | h <;> simp [toJ, tripleToJ73, h]
  have hQp_non0_card : (Qp.filter (fun A => π A ≠ c0)).card = 4 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Qp) (fun A => π A = c0)
    have h2 : (Qp.filter fun A => π A = c0).card = 1 := by
      have := hprof Qp hQp_mem c0; unfold profileOf at this; rw [hm_c0] at this; exact this
    rw [hpart.card_eq Qp hQp_mem, h2] at h1
    exact Nat.eq_sub_of_add_eq' h1
  have hS4_eq : S4 = Qp.filter (fun A => π A ≠ c0) :=
    Finset.eq_of_subset_of_card_le hS4_sub (by rw [hS4_card, hQp_non0_card])
  have hlen_card : (pairCliques21[p.1]!.filter fun u => col u == b).length =
      (S4.filter fun A => decide (π A = c1) == b).card := by
    rw [← List.toFinset_card_of_nodup ((pairCliques21_ok.1 p).1.filter _)]
    have himg : (pairCliques21[p.1]!.filter fun u => col u == b).toFinset.image toJ =
        S4.filter (fun A => decide (π A = c1) == b) := by
      ext A; simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, Finset.mem_filter, S4, col]
      constructor
      · rintro ⟨v, ⟨hv, hcol⟩, rfl⟩; exact ⟨⟨v, hv, rfl⟩, hcol⟩
      · rintro ⟨⟨v, hv, rfl⟩, hcol⟩; exact ⟨v, ⟨hv, hcol⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ htoJ_inj]
  rw [hlen_card, hS4_eq]
  cases b
  · have hfilt : (Qp.filter (fun A => π A ≠ c0)).filter (fun A => decide (π A = c1) == false) =
        Qp.filter (fun A => π A = c2) := by
      ext A; simp only [Finset.mem_filter, beq_iff_eq, decide_eq_false_iff_not]
      constructor
      · rintro ⟨⟨hAQ, hne0⟩, hne1⟩
        refine ⟨hAQ, Fin.ext ?_⟩
        have h01' : c0.1 ≠ c1.1 := fun h => h01 (Fin.ext h)
        have h02' : c0.1 ≠ c2.1 := fun h => h02 (Fin.ext h)
        have h12' : c1.1 ≠ c2.1 := fun h => h12 (Fin.ext h)
        have hA0' : (π A).1 ≠ c0.1 := fun h => hne0 (Fin.ext h)
        have hA1' : (π A).1 ≠ c1.1 := fun h => hne1 (Fin.ext h)
        have := c0.2; have := c1.2; have := c2.2; have := (π A).2
        omega
      · rintro ⟨hAQ, h2⟩; exact ⟨⟨hAQ, h2 ▸ h02.symm⟩, h2 ▸ h12.symm⟩
    rw [hfilt]; have := hprof Qp hQp_mem c2; unfold profileOf at this; rw [hm_c2] at this; exact this
  · have hfilt : (Qp.filter (fun A => π A ≠ c0)).filter (fun A => decide (π A = c1) == true) =
        Qp.filter (fun A => π A = c1) := by
      ext A; simp only [Finset.mem_filter, beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun ⟨⟨hAQ, _⟩, h1⟩ => ⟨hAQ, h1⟩, fun ⟨hAQ, h1⟩ => ⟨⟨hAQ, h1 ▸ h01.symm⟩, h1⟩⟩
    rw [hfilt]; have := hprof Qp hQp_mem c1; unfold profileOf at this; rw [hm_c1] at this; exact this

/-! ## Corollary 1.3 combined -/

/-- **Corollary 1.3 (`Corollary_Ks_J73`)**. -/
theorem _root_.CapsetPaper.PartII.corollary_ks_J73 : Corollary_Ks_J73 := by
  classical
  obtain ⟨hSDP, hKM⟩ := j73_SDP_and_kappaM_eq
  obtain ⟨hpart, hcard⟩ := j73_cliquePartition
  have hTne : (johnsonCliques 7).Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  obtain ⟨-, h12, h23, h34, h45, h56⟩ :=
    theorem_ks_strictNegType_equiv J73V (johnson3 7) (johnsonCliques 7) 5
      j73_hasNoIsolated hpart hTne (by omega) ⟨2, rfl⟩
  have hval : ((5 : ℕ) : ℝ) ^ 2 / 4 * ((johnsonCliques 7).card : ℝ) = 525 / 4 := by
    rw [hcard]; norm_num
  rw [hval] at h12 h23 h34 h45
  have hne_hyp : kappaHyp (johnson3 7) ≠ 525 / 4 := fun h => j73_not_balanced3Profile ((h45.trans h56).mp h)
  have hne_hilb : kappaHilb (johnson3 7) ≠ 525 / 4 := fun h => hne_hyp (h34.mp h)
  have hne_tree : kappaTree (johnson3 7) ≠ 525 / 4 := fun h => hne_hilb (h23.mp h)
  have hne_L : L (johnson3 7) ≠ 525 / 4 := fun h => hne_tree (h12.mp h)
  obtain ⟨hL_tree, _, _⟩ := L_le_kappa_classes (johnson3 7)
  have htree_le : kappaTree (johnson3 7) ≤ 525 / 4 := by
    rw [← hKM]
    exact kappaOver_le_of (johnson3 7) IsTreeConfig
      (fun _ ⟨_, _, _, x, hx⟩ => ⟨fun u => by rw [hx, dist_self], fun u v => by rw [hx, hx, dist_comm],
        fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _⟩)
      (kappaOver_nonneg_of (johnson3 7) IsPseudometric fun _ h => h)
      fun _ hd => edgeSum_le_kappaOver_of (johnson3 7) IsPseudometric (fun _ h => h)
        (let ⟨_, _, _, x, hx⟩ := hd
         ⟨fun u => by rw [hx, dist_self], fun u v => by rw [hx, hx, dist_comm],
          fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _⟩)
  have hhilb_le : kappaHilb (johnson3 7) ≤ 525 / 4 := by
    rw [← hKM]
    exact kappaOver_le_of (johnson3 7) IsHilbConfig
      (fun _ ⟨_, _, _, _, x, hx⟩ => ⟨fun u => by rw [hx, dist_self], fun u v => by rw [hx, hx, dist_comm],
        fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _⟩)
      (kappaOver_nonneg_of (johnson3 7) IsPseudometric fun _ h => h)
      fun _ hd => edgeSum_le_kappaOver_of (johnson3 7) IsPseudometric (fun _ h => h)
        (let ⟨_, _, _, _, x, hx⟩ := hd
         ⟨fun u => by rw [hx, dist_self], fun u v => by rw [hx, hx, dist_comm],
          fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _⟩)
  have hhyp_le : kappaHyp (johnson3 7) ≤ 525 / 4 := by
    rw [← hKM]
    exact kappaOver_le_of (johnson3 7) IsHypConfig
      (fun _ ⟨_, _, x, hx⟩ => ⟨fun u => by rw [hx, dist_self], fun u v => by rw [hx, hx, dist_comm],
        fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _⟩)
      (kappaOver_nonneg_of (johnson3 7) IsPseudometric fun _ h => h)
      fun _ hd => edgeSum_le_kappaOver_of (johnson3 7) IsPseudometric (fun _ h => h)
        (let ⟨_, _, x, hx⟩ := hd
         ⟨fun u => by rw [hx, dist_self], fun u v => by rw [hx, hx, dist_comm],
          fun u v w => by rw [hx, hx, hx]; exact dist_triangle _ _ _⟩)
  exact ⟨lt_of_le_of_ne (hL_tree.trans htree_le) hne_L,
         lt_of_le_of_ne htree_le hne_tree,
         lt_of_le_of_ne hhilb_le hne_hilb,
         lt_of_le_of_ne hhyp_le hne_hyp,
         hSDP, hKM⟩

end CapsetPaper.PartII.KsDecomp
