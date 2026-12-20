module

public import CapsetPaper.PartII.Clique.CoverRainbow
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Corollary 8.21: the four infinite families

* **(b) Latin square graphs** (`example_latin`, `example_latin_tau_of`): a net of order `ℓ ≥ 2` with
  `h + 1` parallel classes gives a `K_ℓ`-rainbow decomposition with `t = h ℓ` cliques, yielding
  `L = κ = κ_P = κ_m = SDP = τ = h ℓ³ / 4`.
* **(c) Line graphs of `r`-regular graphs of class one** (`example_line_classOne`,
  `example_line_classOne_tau_of`): the `n` stars form a `K_r`-rainbow decomposition of `Λ(X)`, giving
  `L = κ = κ_P = κ_m = SDP = τ = n r² / 4`.
* **(d) Johnson graphs `J(v, 3)`** (`example_johnson3`, `example_johnson3_tau_of`): for `v ≥ 4` with
  a large set of Steiner triple systems, the `C(v, 2)` pair-cliques of size `v - 2` form a
  `K_{v-2}`-rainbow decomposition, giving `L = κ = κ_P = κ_m = SDP = τ = C(v, 2) (v - 2)² / 4`.
* **(a) Paley graphs of square order `P_{r²}`** (`example_paley_sq`, `example_paley_sq_tau_of`): for
  any finite field `F` of cardinality `r²` (`r ≥ 3` odd), the fixed subfield `K = {x : x^r = x}`
  of size `r` yields a net of order `r` with `(r + 1) / 2 + 1` parallel classes whose net graph is
  `paleyGraph F`, giving `L = κ = κ_P = κ_m = SDP = τ = r³ (r + 1) / 8` and
  `maxcut(P_{r²}) = r (r + 1) (r² - 1) / 8`.
-/

@[expose] public section

namespace CapsetPaper.PartII.Clique

open Finset CapsetPaper CapsetPaper.PartII CapsetPaper.PartII.Colour

/-! ## (b) Latin square graphs from nets -/

/-- The `h ℓ` cliques of the first `h` parallel classes of a net. -/
def netCliques {V : Type} [DecidableEq V] {h ℓ : ℕ}
    (lines : Fin (h + 1) → Fin ℓ → Finset V) : Finset (Finset V) :=
  (Finset.univ : Finset (Fin h × Fin ℓ)).image (fun p => lines p.1.castSucc p.2)

theorem netLines_inj {V : Type} [Fintype V] [DecidableEq V] {h ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {lines : Fin (h + 1) → Fin ℓ → Finset V} (hnet : IsNet V h ℓ lines) :
    Function.Injective (fun p : Fin h × Fin ℓ => lines p.1.castSucc p.2) := by
  rintro ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ heq
  dsimp only at heq
  by_cases hc : c₁ = c₂
  · subst hc
    by_contra hne
    have hi : i₁ ≠ i₂ := fun h => hne (by rw [h])
    have hd := hnet.disjoint_parallel c₁.castSucc i₁ i₂ hi
    rw [heq, disjoint_self] at hd
    have hc0 := hnet.card_line c₁.castSucc i₂
    rw [hd, Finset.bot_eq_empty, Finset.card_empty] at hc0
    omega
  · have hcs : c₁.castSucc ≠ c₂.castSucc := fun h => hc (Fin.castSucc_inj.mp h)
    have hm := hnet.meet_unique c₁.castSucc c₂.castSucc hcs i₁ i₂
    rw [heq, Finset.inter_self, hnet.card_line] at hm
    omega

theorem net_isKsRainbow {V : Type} [Fintype V] [DecidableEq V] {h ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {lines : Fin (h + 1) → Fin ℓ → Finset V} (hnet : IsNet V h ℓ lines) :
    IsKsRainbow (netGraph lines) (netCliques lines) ℓ ∧ (netCliques lines).card = h * ℓ := by
  classical
  have hinj := netLines_inj hℓ hnet
  have hcard : (netCliques lines).card = h * ℓ := by
    rw [netCliques, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hpart : IsCliquePartition (netGraph lines) (netCliques lines) ℓ :=
    { card_eq := fun Q hQ => by
        obtain ⟨⟨c, i⟩, -, rfl⟩ := Finset.mem_image.mp hQ
        exact hnet.card_line c.castSucc i
      isClique := fun Q hQ u hu v hv huv => by
        obtain ⟨⟨c, i⟩, -, rfl⟩ := Finset.mem_image.mp hQ
        exact ⟨huv, c, i, hu, hv⟩
      existsUnique := fun u v huv => by
        obtain ⟨hne, c, i, hu, hv⟩ := huv
        refine ⟨lines c.castSucc i, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ (c, i)), hu, hv⟩, ?_⟩
        rintro Q ⟨hQ, huQ, hvQ⟩
        obtain ⟨⟨c', i'⟩, -, rfl⟩ := Finset.mem_image.mp hQ
        by_cases hc : c' = c
        · subst hc
          by_cases hi : i' = i
          · rw [hi]
          · exfalso
            exact Finset.disjoint_left.mp (hnet.disjoint_parallel c'.castSucc i' i hi) huQ hu
        · exfalso
          have hcs : c'.castSucc ≠ c.castSucc := fun h => hc (Fin.castSucc_inj.mp h)
          have hm := hnet.meet_unique c'.castSucc c.castSucc hcs i' i
          have hsub : ({u, v} : Finset V) ⊆ lines c'.castSucc i' ∩ lines c.castSucc i := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨huQ, hu⟩
            · exact Finset.mem_inter.mpr ⟨hvQ, hv⟩
          have h2 : ({u, v} : Finset V).card = 2 := by
            rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton]
          have := Finset.card_le_card hsub
          omega }
  -- Colouring by the last parallel class `Fin.last h`
  choose χ hχ using hnet.cover_class (Fin.last h)
  refine ⟨⟨hpart, χ, fun Q hQ u hu v hv heq => ?_⟩, hcard⟩
  obtain ⟨⟨c, i⟩, -, rfl⟩ := Finset.mem_image.mp hQ
  have hcs : c.castSucc ≠ Fin.last h := Fin.castSucc_ne_last c
  have hm := hnet.meet_unique c.castSucc (Fin.last h) hcs i (χ u)
  have hu' : u ∈ lines c.castSucc i ∩ lines (Fin.last h) (χ u) :=
    Finset.mem_inter.mpr ⟨hu, hχ u⟩
  have hv' : v ∈ lines c.castSucc i ∩ lines (Fin.last h) (χ u) :=
    Finset.mem_inter.mpr ⟨hv, heq ▸ hχ v⟩
  exact Finset.card_le_one.mp hm.le u hu' v hv'

/-! ## (c) Line graphs of `r`-regular graphs of class one -/

/-- The star at `v` in `X` as a set of vertices of `Λ(X)`. -/
def regStar {W : Type} [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]
    (v : W) : Finset X.edgeSet :=
  (X.incidenceFinset v).subtype (· ∈ X.edgeSet)

def regStarDecomp {W : Type} [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj] :
    Finset (Finset X.edgeSet) :=
  Finset.univ.image (regStar X)

theorem mem_regStar {W : Type} [Fintype W] [DecidableEq W] {X : SimpleGraph W}
    [DecidableRel X.Adj] {v : W} {e : X.edgeSet} : e ∈ regStar X v ↔ v ∈ (e : Sym2 W) := by
  simp only [regStar, Finset.mem_subtype, SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet,
    Set.mem_ofPred_eq, e.2, true_and]

theorem card_regStar {W : Type} [Fintype W] [DecidableEq W] {X : SimpleGraph W}
    [DecidableRel X.Adj] {v : W} : (regStar X v).card = X.degree v := by
  rw [regStar, Finset.card_subtype, Finset.filter_true_of_mem
    (fun e he => X.incidenceSet_subset v (SimpleGraph.mem_incidenceFinset.1 he)),
    SimpleGraph.card_incidenceFinset_eq_degree]

theorem regStar_inj {W : Type} [Fintype W] [DecidableEq W] {X : SimpleGraph W}
    [DecidableRel X.Adj] {r : ℕ} (hr : 2 ≤ r) (hX : X.IsRegularOfDegree r) :
    Function.Injective (regStar X) := by
  intro v v' h
  by_contra hne
  have h1 : (regStar X v).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun e he f hf => Subtype.ext ?_
    exact Sym2.eq_of_ne_mem hne (mem_regStar.mp he) (mem_regStar.mp (h ▸ he))
      (mem_regStar.mp hf) (mem_regStar.mp (h ▸ hf))
  rw [card_regStar, hX.degree_eq] at h1
  omega

theorem lineGraph_isKsRainbow {W : Type} [Fintype W] [DecidableEq W] (X : SimpleGraph W)
    [DecidableRel X.Adj] [DecidableRel X.lineGraph.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hX : X.IsRegularOfDegree r) (hcol : X.lineGraph.Colorable r) :
    IsKsRainbow X.lineGraph (regStarDecomp X) r ∧ (regStarDecomp X).card = Fintype.card W := by
  have hcard : (regStarDecomp X).card = Fintype.card W := by
    rw [regStarDecomp, Finset.card_image_of_injective _ (regStar_inj hr hX), Finset.card_univ]
  have hpart : IsCliquePartition X.lineGraph (regStarDecomp X) r :=
    { card_eq := fun Q hQ => by
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hQ
        rw [card_regStar, hX.degree_eq]
      isClique := fun Q hQ e he f hf hef => by
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hQ
        rw [SimpleGraph.lineGraph_adj_iff_exists]
        exact ⟨hef, v, mem_regStar.mp he, mem_regStar.mp hf⟩
      existsUnique := fun e f hef => by
        rw [SimpleGraph.lineGraph_adj_iff_exists] at hef
        obtain ⟨hne, v, hve, hvf⟩ := hef
        refine ⟨regStar X v, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v), mem_regStar.mpr hve,
          mem_regStar.mpr hvf⟩, ?_⟩
        rintro Q ⟨hQ, heQ, hfQ⟩
        obtain ⟨v', -, rfl⟩ := Finset.mem_image.mp hQ
        by_contra hvv
        have hvv' : v ≠ v' := fun h => hvv (by rw [h])
        exact hne (Subtype.ext
          (Sym2.eq_of_ne_mem hvv' hve (mem_regStar.mp heQ) hvf (mem_regStar.mp hfQ))) }
  obtain ⟨C⟩ := hcol
  refine ⟨⟨hpart, C, fun Q hQ e he f hf hEq => ?_⟩, hcard⟩
  by_contra hne
  exact C.valid (hpart.isClique Q hQ he hf hne) hEq

/-! ## (d) Johnson graphs `J(v, 3)` -/

/-- The pair-clique of a `2`-subset `P` of `Fin v`: all `3`-subsets containing `P`. -/
def pairClique (v : ℕ) (P : Finset (Fin v)) : Finset {A : Finset (Fin v) // A.card = 3} :=
  Finset.univ.filter (fun A => P ⊆ A.1)

def johnsonCliques (v : ℕ) : Finset (Finset {A : Finset (Fin v) // A.card = 3}) :=
  (Finset.univ.powersetCard 2).image (pairClique v)

theorem card_pairClique {v : ℕ} {P : Finset (Fin v)} (hP : P.card = 2) :
    (pairClique v P).card = v - 2 := by
  have hcompl : ((Finset.univ : Finset (Fin v)) \ P).card = v - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hP]
  have e : ↥(pairClique v P) ≃ ↥((Finset.univ : Finset (Fin v)) \ P) :=
    { toFun := fun ⟨A, hA⟩ =>
        let hsub : P ⊆ A.1 := (Finset.mem_filter.mp hA).2
        let h1 : (A.1 \ P).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, A.2, hP]
        let x := (Finset.card_eq_one.mp h1).choose
        have hx : A.1 \ P = {x} := (Finset.card_eq_one.mp h1).choose_spec
        have hxm : x ∈ A.1 \ P := hx ▸ Finset.mem_singleton_self x
        ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hxm).2⟩⟩
      invFun := fun ⟨x, hx⟩ =>
        let hxP : x ∉ P := (Finset.mem_sdiff.mp hx).2
        ⟨⟨insert x P, by rw [Finset.card_insert_of_notMem hxP, hP]⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_insert x P⟩⟩
      left_inv := fun ⟨A, hA⟩ => by
        dsimp only
        apply Subtype.ext; apply Subtype.ext
        have hsub : P ⊆ A.1 := (Finset.mem_filter.mp hA).2
        have h1 : (A.1 \ P).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, A.2, hP]
        have hx : A.1 \ P = {(Finset.card_eq_one.mp h1).choose} :=
          (Finset.card_eq_one.mp h1).choose_spec
        have hu := Finset.sdiff_union_of_subset hsub
        rw [hx, Finset.singleton_union] at hu
        exact hu
      right_inv := fun ⟨x, hx⟩ => by
        dsimp only
        apply Subtype.ext
        have hxP : x ∉ P := (Finset.mem_sdiff.mp hx).2
        have hsdiff : insert x P \ P = {x} := by
          ext y
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hyP, hnyP⟩
            · rfl
            · exact absurd hyP hnyP
          · rintro rfl; exact ⟨Or.inl rfl, hxP⟩
        have h1 : (insert x P \ P).card = 1 := by rw [hsdiff, Finset.card_singleton]
        have hspec : insert x P \ P = {(Finset.card_eq_one.mp h1).choose} :=
          (Finset.card_eq_one.mp h1).choose_spec
        let y := (Finset.card_eq_one.mp h1).choose
        have hmem : y ∈ ({y} : Finset (Fin v)) := Finset.mem_singleton_self y
        have hmem2 : y ∈ insert x P \ P := hspec.symm ▸ hmem
        rw [hsdiff, Finset.mem_singleton] at hmem2
        exact hmem2 }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_coe, hcompl]

theorem pairClique_injOn {v : ℕ} (hv : 4 ≤ v) :
    Set.InjOn (pairClique v) ((Finset.univ : Finset (Fin v)).powersetCard 2 : Set (Finset (Fin v))) := by
  intro P hP P' hP' heq
  have hPc : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
  have hP'c : P'.card = 2 := (Finset.mem_powersetCard.mp hP').2
  have hcard : 2 ≤ (pairClique v P).card := by rw [card_pairClique hPc]; omega
  obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp (by omega : 1 < (pairClique v P).card)
  have hPA : P ⊆ A.1 := (Finset.mem_filter.mp hA).2
  have hPB : P ⊆ B.1 := (Finset.mem_filter.mp hB).2
  have hA' : A ∈ pairClique v P' := heq ▸ hA
  have hB' : B ∈ pairClique v P' := heq ▸ hB
  have hP'A : P' ⊆ A.1 := (Finset.mem_filter.mp hA').2
  have hP'B : P' ⊆ B.1 := (Finset.mem_filter.mp hB').2
  have hle : (A.1 ∩ B.1).card ≤ 2 := by
    by_contra hgt
    have h3 : (A.1 ∩ B.1).card = 3 := by
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A.1) (s₂ := B.1))
      rw [A.2] at this; omega
    have hAeq : A.1 ∩ B.1 = A.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [A.2, h3])
    have hBeq : A.1 ∩ B.1 = B.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [B.2, h3])
    exact hAB (Subtype.ext (hAeq.symm.trans hBeq))
  have hPeq : P = A.1 ∩ B.1 :=
    Finset.eq_of_subset_of_card_le (Finset.subset_inter hPA hPB) (by rw [hPc]; exact hle)
  have hP'eq : P' = A.1 ∩ B.1 :=
    Finset.eq_of_subset_of_card_le (Finset.subset_inter hP'A hP'B) (by rw [hP'c]; exact hle)
  exact hPeq.trans hP'eq.symm

theorem johnson3_isKsRainbow {v : ℕ} (hv : 4 ≤ v) (hsts : HasLargeSetSTS v) :
    IsKsRainbow (johnson3 v) (johnsonCliques v) (v - 2) ∧
      (johnsonCliques v).card = v.choose 2 := by
  have hcard : (johnsonCliques v).card = v.choose 2 := by
    rw [johnsonCliques, Finset.card_image_of_injOn (pairClique_injOn hv),
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hpart : IsCliquePartition (johnson3 v) (johnsonCliques v) (v - 2) :=
    { card_eq := fun Q hQ => by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
        exact card_pairClique (Finset.mem_powersetCard.mp hP).2
      isClique := fun Q hQ A hA B hB hAB => by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
        have hPc : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
        have hsub : P ⊆ A.1 ∩ B.1 :=
          Finset.subset_inter (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hB).2
        have hge : 2 ≤ (A.1 ∩ B.1).card := hPc ▸ Finset.card_le_card hsub
        have hle : (A.1 ∩ B.1).card ≤ 2 := by
          by_contra hgt
          have h3 : (A.1 ∩ B.1).card = 3 := by
            have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A.1) (s₂ := B.1))
            rw [A.2] at this; omega
          have hAeq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [A.2, h3])
          have hBeq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [B.2, h3])
          exact hAB (Subtype.ext (hAeq.symm.trans hBeq))
        show (A.1 ∩ B.1).card = 2
        omega
      existsUnique := fun A B hAB => by
        have hI : (A.1 ∩ B.1).card = 2 := hAB
        have hImem : A.1 ∩ B.1 ∈ (Finset.univ : Finset (Fin v)).powersetCard 2 :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI⟩
        refine ⟨pairClique v (A.1 ∩ B.1),
          ⟨Finset.mem_image_of_mem _ hImem,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.inter_subset_left⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.inter_subset_right⟩⟩, ?_⟩
        rintro Q ⟨hQ, hAQ, hBQ⟩
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
        have hPc : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
        have hPeq : P = A.1 ∩ B.1 := Finset.eq_of_subset_of_card_le
          (Finset.subset_inter (Finset.mem_filter.mp hAQ).2 (Finset.mem_filter.mp hBQ).2)
          (by rw [hPc, hI])
        rw [hPeq] }
  obtain ⟨χ, hχ⟩ := hsts
  refine ⟨⟨hpart, χ, fun Q hQ A hA B hB hEq => ?_⟩, hcard⟩
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
  by_contra hne
  exact hχ P (Finset.mem_powersetCard.mp hP).2 A B
    (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hB).2 hne hEq

/-! ## (a) Paley graphs of square order `q = r²` (`r ≥ 3` odd) -/

/-- For a finite field `F` of cardinality `r²` (`r ≥ 3` odd), `paleyGraph F` is the net graph of a
net of order `r` with `(r + 1) / 2 + 1` parallel classes. -/
theorem paley_exists_net {F : Type} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}
    (hr : Odd r) (hr3 : 3 ≤ r) (hcard : Fintype.card F = r ^ 2) :
    ∃ lines : Fin ((r + 1) / 2 + 1) → Fin r → Finset F,
      IsNet F ((r + 1) / 2) r lines ∧ paleyGraph F = netGraph lines := by
  classical
  -- Step 1: `r = p^k` where `p = char F` is prime, so `x ↦ x^r` is a ring hom
  obtain ⟨p, hchar, n, hp, hcard_p⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  have hpr : p ^ (n : ℕ) = r ^ 2 := hcard_p.symm.trans hcard
  have hk_eq : (n : ℕ) = 2 * r.factorization p := by
    have hfac := congrArg (fun m => m.factorization p) hpr
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      hp.factorization_self, mul_one] at hfac
    exact hfac
  let k : ℕ := r.factorization p
  have hr_eq : r = p ^ k := by
    have hsq : r ^ 2 = (p ^ k) ^ 2 := by rw [← hpr, hk_eq, mul_comm, pow_mul]
    nlinarith [show 0 ≤ r from Nat.zero_le _, show 0 ≤ p ^ k from Nat.zero_le _]
  let φ : F →+* F := iterateFrobenius F p k
  have hφ : ∀ x : F, φ x = x ^ r := fun x => by
    rw [hr_eq]; exact iterateFrobenius_def p k x
  -- Step 2: the fixed subfield `K = {x : F | x ^ r = x}`
  let K : Finset F := Finset.univ.filter (fun x : F => x ^ r = x)
  have hmemK : ∀ x : F, x ∈ K ↔ φ x = x := fun x => by
    simp [K, hφ]
  have h0K : (0 : F) ∈ K := (hmemK 0).mpr (map_zero φ)
  have h1K : (1 : F) ∈ K := (hmemK 1).mpr (map_one φ)
  have haddK : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K := fun x hx y hy =>
    (hmemK _).mpr (by rw [map_add, (hmemK x).mp hx, (hmemK y).mp hy])
  have hsubK : ∀ x ∈ K, ∀ y ∈ K, x - y ∈ K := fun x hx y hy =>
    (hmemK _).mpr (by rw [map_sub, (hmemK x).mp hx, (hmemK y).mp hy])
  have hmulK : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K := fun x hx y hy =>
    (hmemK _).mpr (by rw [map_mul, (hmemK x).mp hx, (hmemK y).mp hy])
  have hdivK : ∀ x ∈ K, ∀ y ∈ K, x / y ∈ K := fun x hx y hy =>
    (hmemK _).mpr (by rw [map_div₀, (hmemK x).mp hx, (hmemK y).mp hy])
  have hneg1K : (-1 : F) ∈ K := (hmemK _).mpr (by rw [map_neg, map_one])
  -- Step 3: cyclic generator `g : Fˣ` of order `r² - 1`
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hcardU : Nat.card Fˣ = r ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcard]
  have hord : orderOf g = r ^ 2 - 1 := hg.trans hcardU
  have hgen : ∀ u : Fˣ, ∃ m < r ^ 2 - 1, g ^ m = u := by
    intro u
    have hmem : u ∈ Subgroup.zpowers g := by
      have htop : Subgroup.zpowers g = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hg])
      rw [htop]; trivial
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have h9 : 9 ≤ r ^ 2 := by nlinarith
    have hpos : 0 < r ^ 2 - 1 := by omega
    let m : ℕ := (z % ((r ^ 2 - 1 : ℕ) : ℤ)).toNat
    have hm_lt : m < r ^ 2 - 1 := by
      have h1 : 0 ≤ z % ((r ^ 2 - 1 : ℕ) : ℤ) := Int.emod_nonneg z (by omega)
      have h2 : z % ((r ^ 2 - 1 : ℕ) : ℤ) < ((r ^ 2 - 1 : ℕ) : ℤ) := Int.emod_lt_of_pos z (by omega)
      omega
    refine ⟨m, hm_lt, ?_⟩
    have hm_eq : (m : ℤ) = z % ((r ^ 2 - 1 : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))
    rw [← zpow_natCast, hm_eq]
    have hdiv : ((r ^ 2 - 1 : ℕ) : ℤ) ∣ z - z % ((r ^ 2 - 1 : ℕ) : ℤ) := by
      refine ⟨z / ((r ^ 2 - 1 : ℕ) : ℤ), ?_⟩
      have := Int.mul_ediv_add_emod z ((r ^ 2 - 1 : ℕ) : ℤ)
      linarith
    obtain ⟨q, hq⟩ := hdiv
    have hz : z = z % ((r ^ 2 - 1 : ℕ) : ℤ) + ((r ^ 2 - 1 : ℕ) : ℤ) * q := by linarith
    conv_rhs => rw [hz]
    rw [zpow_add, zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow, mul_one]
  -- `g ^ m ∈ K ↔ (r + 1) ∣ m`
  have hpowK : ∀ m : ℕ, ((g ^ m : Fˣ) : F) ∈ K ↔ (r + 1) ∣ m := by
    intro m
    have hiff : ((g ^ m : Fˣ) : F) ∈ K ↔ (g ^ m) ^ (r - 1) = 1 := by
      rw [hmemK, hφ]
      constructor
      · intro h
        apply Units.ext
        have hne : ((g ^ m : Fˣ) : F) ≠ 0 := Units.ne_zero _
        have hr1 : r = (r - 1) + 1 := by omega
        rw [hr1, pow_succ] at h
        have h1 : ((g ^ m : Fˣ) : F) ^ (r - 1) = 1 :=
          mul_right_cancel₀ hne (by rw [h, one_mul])
        simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h1
      · intro h
        have h1 : ((g ^ m : Fˣ) : F) ^ (r - 1) = 1 := by
          simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val h
        have hr1 : r = (r - 1) + 1 := by omega
        rw [hr1, pow_succ, h1, one_mul]
    rw [hiff, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord]
    have hfact : r ^ 2 - 1 = (r + 1) * (r - 1) := by
      zify [show 1 ≤ r ^ 2 by nlinarith, show 1 ≤ r by omega]; ring
    rw [hfact, Nat.mul_dvd_mul_iff_right (by omega : 0 < r - 1)]
  -- `K.card = r`
  have hKcard : K.card = r := by
    have hsub : K.erase 0 = (Finset.range (r - 1)).image (fun j => ((g ^ ((r + 1) * j) : Fˣ) : F)) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hx0, hxK⟩
        obtain ⟨m, hm, hgm⟩ := hgen (Units.mk0 x hx0)
        have hgx : ((g ^ m : Fˣ) : F) = x := congrArg Units.val hgm
        rw [← hgx] at hxK
        obtain ⟨j, hj⟩ := (hpowK m).mp hxK
        have hjlt : j < r - 1 := by
          have : (r + 1) * j < (r + 1) * (r - 1) := by
            have : r ^ 2 - 1 = (r + 1) * (r - 1) := by
              zify [show 1 ≤ r ^ 2 by nlinarith, show 1 ≤ r by omega]; ring
            omega
          exact Nat.lt_of_mul_lt_mul_left this
        exact ⟨j, hjlt, by rw [← hj, hgx]⟩
      · rintro ⟨j, -, rfl⟩
        exact ⟨Units.ne_zero _, (hpowK _).mpr ⟨j, rfl⟩⟩
    have hinj : Set.InjOn (fun j : ℕ => ((g ^ ((r + 1) * j) : Fˣ) : F))
        ((Finset.range (r - 1) : Finset ℕ) : Set ℕ) := by
      intro a ha b hb heq
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      wlog hab : a ≤ b generalizing a b
      · exact (this hb ha heq.symm (by omega)).symm
      have hU : g ^ ((r + 1) * a) = g ^ ((r + 1) * b) := Units.ext heq
      have h1 : g ^ ((r + 1) * (b - a)) = 1 := by
        have hpow : g ^ ((r + 1) * a) * g ^ ((r + 1) * (b - a)) = g ^ ((r + 1) * a) * 1 := by
          rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hab, hU, mul_one]
        exact mul_left_cancel hpow
      have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
      rw [hord] at hdvd
      have hlt : (r + 1) * (b - a) < r ^ 2 - 1 := by
        have : r ^ 2 - 1 = (r + 1) * (r - 1) := by
          zify [show 1 ≤ r ^ 2 by nlinarith, show 1 ≤ r by omega]; ring
        rw [this]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have h0 : (r + 1) * (b - a) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      have : b - a = 0 := (mul_eq_zero.mp h0).resolve_left (by omega)
      omega
    have hcard_erase : (K.erase 0).card = r - 1 := by
      rw [hsub, Finset.card_image_of_injOn hinj, Finset.card_range]
    have := Finset.card_erase_of_mem h0K
    omega
  -- Every element of `K` is a square in `F`, and `-1` is a square in `F`
  have hK_sq : ∀ x ∈ K, IsSquare x := by
    intro x hx
    by_cases hx0 : x = 0
    · exact ⟨0, by simp [hx0]⟩
    · obtain ⟨m, -, hgm⟩ := hgen (Units.mk0 x hx0)
      have hgx : ((g ^ m : Fˣ) : F) = x := congrArg Units.val hgm
      obtain ⟨j, hj⟩ := (hpowK m).mp (hgx.symm ▸ hx)
      have heven : 2 ∣ r + 1 := by obtain ⟨t, rfl⟩ := hr; exact ⟨t + 1, by omega⟩
      obtain ⟨h', hh'⟩ := heven
      refine ⟨((g ^ (h' * j) : Fˣ) : F), ?_⟩
      rw [← hgx, hj, hh']
      have : (2 * h') * j = h' * j + h' * j := by ring
      rw [this, pow_add]; push_cast; rfl
  have hneg1_sq : IsSquare (-1 : F) := hK_sq (-1) hneg1K
  -- Step 4: the `h + 1` directions (`h = (r + 1) / 2`)
  let h : ℕ := (r + 1) / 2
  have hh2 : 2 * h = r + 1 := by obtain ⟨t, rfl⟩ := hr; dsimp only [h]; omega
  let dir : Fin (h + 1) → F := fun c =>
    if hlt : c.1 < h then ((g ^ (2 * c.1) : Fˣ) : F) else (g : F)
  have hdir_ne : ∀ c, dir c ≠ 0 := fun c => by
    dsimp only [dir]; split_ifs <;> exact Units.ne_zero _
  have hdir_ratio : ∀ c₁ c₂ : Fin (h + 1), c₁ ≠ c₂ → dir c₁ / dir c₂ ∉ K := by
    intro c₁ c₂ hc hmem
    -- Rewrite `dir c₁ / dir c₂` as a power of `g`
    have hnotdvd : ∀ a b : ℕ, a < r + 1 → b < r + 1 → a ≠ b →
        ((g ^ a : Fˣ) : F) / ((g ^ b : Fˣ) : F) ∉ K := by
      intro a b ha hb hab hK
      wlog hle : b ≤ a generalizing a b
      · have hinv : ((g ^ b : Fˣ) : F) / ((g ^ a : Fˣ) : F) ∈ K := by
          have : ((g ^ b : Fˣ) : F) / ((g ^ a : Fˣ) : F) = 1 / (((g ^ a : Fˣ) : F) / ((g ^ b : Fˣ) : F)) := by
            field_simp [Units.ne_zero (g ^ a), Units.ne_zero (g ^ b)]
          rw [this]; exact hdivK 1 h1K _ hK
        exact this b a hb ha hab.symm hinv (by omega)
      have heq : ((g ^ a : Fˣ) : F) / ((g ^ b : Fˣ) : F) = ((g ^ (a - b) : Fˣ) : F) := by
        rw [div_eq_iff (Units.ne_zero _)]
        rw [← Units.val_mul, ← pow_add, Nat.sub_add_cancel hle]
      rw [heq, hpowK] at hK
      have := Nat.le_of_dvd (by omega) hK
      omega
    dsimp only [dir] at hmem
    split_ifs at hmem with h1 h2
    · exact hnotdvd (2 * c₁.1) (2 * c₂.1) (by omega) (by omega)
        (fun e => hc (Fin.ext (by omega))) hmem
    · have h1' : (g : F) = ((g ^ 1 : Fˣ) : F) := by simp
      rw [h1'] at hmem
      exact hnotdvd (2 * c₁.1) 1 (by omega) (by omega) (by omega) hmem
    · have h1' : (g : F) = ((g ^ 1 : Fˣ) : F) := by simp
      rw [h1'] at hmem
      exact hnotdvd 1 (2 * c₂.1) (by omega) (by omega) (by omega) hmem
    · exact hc (Fin.ext (by omega))
  -- Key 2D `K`-basis bijection for any two distinct directions
  have hbasis : ∀ c₁ c₂ : Fin (h + 1), c₁ ≠ c₂ →
      Function.Bijective (fun p : ↥K × ↥K => p.1.1 * dir c₁ + p.2.1 * dir c₂) := by
    intro c₁ c₂ hc
    have hinj : Function.Injective (fun p : ↥K × ↥K => p.1.1 * dir c₁ + p.2.1 * dir c₂) := by
      rintro ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩ heq
      dsimp only at heq
      have h1 : (u₁ - u₂) * dir c₁ = (v₂ - v₁) * dir c₂ := by linear_combination heq
      by_cases hu : u₁ = u₂
      · subst hu
        rw [sub_self, zero_mul] at h1
        have hv : v₂ - v₁ = 0 := (mul_eq_zero.mp h1.symm).resolve_right (hdir_ne c₂)
        have : v₁ = v₂ := (sub_eq_zero.mp hv).symm
        subst this; rfl
      · exfalso
        have hrat : dir c₁ / dir c₂ = (v₂ - v₁) / (u₁ - u₂) := by
          rw [div_eq_div_iff (hdir_ne c₂) (sub_ne_zero.mpr hu)]; linear_combination h1
        exact hdir_ratio c₁ c₂ hc (hrat ▸ hdivK _ (hsubK _ hv₂ _ hv₁) _ (hsubK _ hu₁ _ hu₂))
    exact (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by rw [Fintype.card_prod, Fintype.card_coe, hKcard, hcard, sq]⟩
  -- Enumerate `K` by `eK : Fin r ≃ ↥K`
  let eK : Fin r ≃ ↥K := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hKcard])).symm
  -- Reference transversal direction `ref c` distinct from `c`
  let ref : Fin (h + 1) → Fin (h + 1) := fun c => if c = Fin.last h then ⟨0, by omega⟩ else Fin.last h
  have href_ne : ∀ c, c ≠ ref c := fun c => by
    dsimp only [ref]; split_ifs with hc
    · rw [hc]; intro heq; have := congrArg Fin.val heq; simp at this; omega
    · exact hc
  -- Define the lines: class `c`, index `i : Fin r` is `{ eK i * dir (ref c) + u * dir c | u ∈ K }`
  let lines : Fin (h + 1) → Fin r → Finset F := fun c i =>
    K.image (fun u => (eK i).1 * dir (ref c) + u * dir c)
  -- Membership characterization of `lines c i`
  have hline_card : ∀ c i, (lines c i).card = r := fun c i => by
    dsimp only [lines]
    rw [Finset.card_image_of_injective]
    · exact hKcard
    · intro u v heq
      have h1 : u * dir c = v * dir c := add_left_cancel heq
      exact mul_right_cancel₀ (hdir_ne c) h1
  have hline_disj : ∀ c i j, i ≠ j → Disjoint (lines c i) (lines c j) := by
    intro c i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxi
    obtain ⟨v, hv, hEq⟩ := Finset.mem_image.mp hxj
    have hinj := (hbasis c (ref c) (href_ne c)).1
    have hpair : ((⟨v, hv⟩, eK j) : ↥K × ↥K) = (⟨u, hu⟩, eK i) :=
      hinj (by dsimp only; linear_combination hEq)
    exact hij (eK.injective (Prod.mk.inj hpair).2.symm)
  have hline_cover : ∀ c x, ∃ i, x ∈ lines c i := by
    intro c x
    obtain ⟨⟨⟨u, hu⟩, ⟨b, hb⟩⟩, hEq⟩ := (hbasis c (ref c) (href_ne c)).2 x
    refine ⟨eK.symm ⟨b, hb⟩, Finset.mem_image.mpr ⟨u, hu, ?_⟩⟩
    simp only [Equiv.apply_symm_apply]
    linear_combination hEq
  -- Difference characterization: `x, y ∈ lines c i` for some `i` ↔ `x - y ∈ K.image (· * dir c)`
  have hline_diff : ∀ c x y, (∃ i, x ∈ lines c i ∧ y ∈ lines c i) ↔
      ∃ t ∈ K, x - y = t * dir c := by
    intro c x y
    constructor
    · rintro ⟨i, hx, hy⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨u - v, hsubK u hu v hv, by linear_combination⟩
    · rintro ⟨t, ht, hxy⟩
      obtain ⟨i, hy⟩ := hline_cover c y
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      refine ⟨i, Finset.mem_image.mpr ⟨v + t, haddK v hv t ht, ?_⟩,
        Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
      linear_combination -hxy
  have hline_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ i₁ i₂, (lines c₁ i₁ ∩ lines c₂ i₂).card = 1 := by
    intro c₁ c₂ hc i₁ i₂
    -- Find unique `(u, v) ∈ K × K` with `(eK i₁)*dir(ref c₁) + u*dir c₁ = (eK i₂)*dir(ref c₂) + v*dir c₂`
    let rhs : F := (eK i₂).1 * dir (ref c₂) - (eK i₁).1 * dir (ref c₁)
    obtain ⟨⟨⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩⟩, hEq⟩ := (hbasis c₁ c₂ hc).2 rhs
    have hv0' : -v₀ ∈ K := by simpa using hsubK 0 h0K v₀ hv₀
    let x₀ : F := (eK i₁).1 * dir (ref c₁) + u₀ * dir c₁
    have hx0_1 : x₀ ∈ lines c₁ i₁ := Finset.mem_image.mpr ⟨u₀, hu₀, rfl⟩
    have hx0_2 : x₀ ∈ lines c₂ i₂ := Finset.mem_image.mpr ⟨-v₀, hv0', by
      dsimp only [x₀, rhs] at hEq ⊢; linear_combination -hEq⟩
    apply Finset.card_eq_one.mpr
    refine ⟨x₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_inter.mpr ⟨hx0_1, hx0_2⟩, fun x hx => ?_⟩⟩
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    obtain ⟨t₁, ht₁, h1⟩ := (hline_diff c₁ x x₀).mp ⟨i₁, hx1, hx0_1⟩
    obtain ⟨t₂, ht₂, h2⟩ := (hline_diff c₂ x x₀).mp ⟨i₂, hx2, hx0_2⟩
    have hpair : ((⟨t₁, ht₁⟩, ⟨-t₂, by simpa using hsubK 0 h0K t₂ ht₂⟩) : ↥K × ↥K) = (⟨0, h0K⟩, ⟨0, h0K⟩) :=
      (hbasis c₁ c₂ hc).1 (by dsimp only; linear_combination -h1 + h2)
    have ht10 : t₁ = 0 := congrArg Subtype.val (Prod.mk.inj hpair).1
    rw [ht10, zero_mul] at h1
    exact sub_eq_zero.mp h1
  have hnet : IsNet F h r lines :=
    ⟨hcard, hline_card, hline_disj, hline_meet, hline_cover⟩
  -- Step 5: `paleyGraph F = netGraph lines`
  have hgraph : paleyGraph F = netGraph lines := by
    ext x y
    simp only [paleyGraph, netGraph]
    constructor
    · rintro ⟨hne, hsq, -⟩
      refine ⟨hne, ?_⟩
      obtain ⟨z, hz⟩ := hsq
      have hz0 : z ≠ 0 := by intro h0; rw [h0, mul_zero] at hz; exact sub_ne_zero.mpr hne hz
      obtain ⟨m, -, hgm⟩ := hgen (Units.mk0 z hz0)
      have hxy : x - y = ((g ^ (2 * m) : Fˣ) : F) := by
        rw [hz, show 2 * m = m + m by ring, pow_add, Units.val_mul, congrArg Units.val hgm]; rfl
      -- Divide `m` by `h`: `m = h * q + c`, `c < h`
      let c : Fin h := ⟨m % h, Nat.mod_lt m (by omega)⟩
      let q : ℕ := m / h
      have hmq : 2 * m = 2 * c.1 + (r + 1) * q := by
        have hdm := Nat.div_add_mod m h
        dsimp only [c, q]
        have : 2 * m = 2 * (m % h) + (2 * h) * (m / h) := by linarith
        rw [hh2] at this; exact this
      have hfac : x - y = ((g ^ ((r + 1) * q) : Fˣ) : F) * dir c.castSucc := by
        have hlt : (c.castSucc : Fin (h + 1)).1 < h := c.2
        dsimp only [dir]
        rw [dite_eq_left hlt, hxy, hmq, add_comm, pow_add]
        push_cast; rfl
      exact ⟨c, (hline_diff c.castSucc x y).mpr ⟨_, (hpowK _).mpr ⟨q, rfl⟩, hfac⟩⟩
    · rintro ⟨hne, c, i, hx, hy⟩
      obtain ⟨t, ht, hxy⟩ := (hline_diff c.castSucc x y).mp ⟨i, hx, hy⟩
      have hlt : (c.castSucc : Fin (h + 1)).1 < h := c.2
      have hdir_sq : IsSquare (dir c.castSucc) := by
        dsimp only [dir]; rw [dite_eq_left hlt]
        refine ⟨((g ^ c.1 : Fˣ) : F), ?_⟩
        rw [show (c.castSucc : Fin (h + 1)).1 = c.1 from rfl, show 2 * c.1 = c.1 + c.1 by ring, pow_add]; push_cast; rfl
      have hsq1 : IsSquare (x - y) := hxy ▸ (hK_sq t ht).mul hdir_sq
      have hsq2 : IsSquare (y - x) := by
        rw [show y - x = (-1) * (x - y) by ring]
        exact hneg1_sq.mul hsq1
      exact ⟨hne, hsq1, hsq2⟩
  exact ⟨lines, hnet, hgraph⟩

/-- Exact `maxcut` of the net graph of a net of odd order `r ≥ 3` with `h + 1` classes:
`maxcut = h r (r² - 1) / 4`. -/
theorem net_maxcut_odd {V : Type} [Fintype V] [DecidableEq V] {h r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    {lines : Fin (h + 1) → Fin r → Finset V} [DecidableRel (netGraph lines).Adj]
    (hnet : IsNet V h r lines) :
    (maxcut (netGraph lines) : ℝ) = (h : ℝ) * (r : ℝ) * ((r : ℝ) ^ 2 - 1) / 4 := by
  classical
  obtain ⟨⟨hpart, -⟩, hcard⟩ := net_isKsRainbow (by omega : 2 ≤ r) hnet
  -- Upper bound: every clique `Q` of size `r` has at most `(r² - 1) / 4` cut edges
  have hcut_clique : ∀ (Q A : Finset V), Q.card = r →
      ((triEdges Q).filter (fun e => ∃ u ∈ A, ∃ v ∉ A, e = s(u, v))).card =
        (Q ∩ A).card * (r - (Q ∩ A).card) := by
    intro Q A hQ
    let X := Q ∩ A
    let Y := Q \ A
    have hYcard : Y.card = r - X.card := by
      have h1 : X.card + Y.card = Q.card := by
        have hd : Disjoint X Y := Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2
        have hu : X ∪ Y = Q := by ext z; simp only [X, Y, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; by_cases hz : z ∈ A <;> simp [hz]
        rw [← Finset.card_union_of_disjoint hd, hu]
      omega
    have heq : (triEdges Q).filter (fun e => ∃ u ∈ A, ∃ v ∉ A, e = s(u, v)) =
        (X ×ˢ Y).image (fun p => s(p.1, p.2)) := by
      ext e
      induction e using Sym2.ind with
      | h u v =>
        simp only [Finset.mem_filter, mem_triEdges, Finset.mem_image, Finset.mem_product,
          Prod.exists, X, Y, Finset.mem_inter, Finset.mem_sdiff, Sym2.eq_iff]
        constructor
        · rintro ⟨⟨hu, hv, _⟩, a, ha, b, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨u, v, ⟨⟨hu, ha⟩, ⟨hv, hb⟩⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨v, u, ⟨⟨hv, ha⟩, ⟨hu, hb⟩⟩, Or.inr ⟨rfl, rfl⟩⟩
        · rintro ⟨a, b, ⟨⟨ha, haA⟩, ⟨hb, hbA⟩⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨⟨ha, hb, fun h => hbA (h ▸ haA)⟩, a, haA, b, hbA, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hb, ha, fun h => hbA (h ▸ haA)⟩, a, haA, b, hbA, Or.inr ⟨rfl, rfl⟩⟩
    rw [heq, Finset.card_image_of_injOn, Finset.card_product, hYcard]
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' hEq
    rw [Finset.mem_coe, Finset.mem_product] at hab hab'
    simp only [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (Finset.mem_inter.mp hab.1).2 (Finset.mem_sdiff.mp hab'.2).2
  have hup_nat : maxcut (netGraph lines) ≤ h * r * ((r ^ 2 - 1) / 4) := by
    unfold maxcut
    refine Finset.sup_le fun A _ => ?_
    rw [Finset.card_filter, sum_edgeFinset_clique hpart]
    calc ∑ Q ∈ netCliques lines, ∑ e ∈ triEdges Q,
            (if ∃ u ∈ A, ∃ v ∉ A, e = s(u, v) then 1 else 0)
        = ∑ Q ∈ netCliques lines, ((triEdges Q).filter (fun e => ∃ u ∈ A, ∃ v ∉ A, e = s(u, v))).card :=
          Finset.sum_congr rfl fun Q _ => (Finset.card_filter _ _).symm
      _ ≤ ∑ _Q ∈ netCliques lines, (r ^ 2 - 1) / 4 := by
          refine Finset.sum_le_sum fun Q hQ => ?_
          rw [hcut_clique Q A (hpart.card_eq Q hQ)]
          set a := (Q ∩ A).card
          have ha : a ≤ r := by
            rw [← hpart.card_eq Q hQ]; exact Finset.card_le_card Finset.inter_subset_left
          obtain ⟨m, rfl⟩ := hr
          have h4 : 4 * (a * (2 * m + 1 - a)) ≤ (2 * m + 1) ^ 2 - 1 := by
            zify [ha, show 1 ≤ (2 * m + 1) ^ 2 by nlinarith]
            have hodd : (2 * (m : ℤ) + 1 - 2 * (a : ℤ)) ^ 2 ≥ 1 := by
              by_cases hpos : 2 * (m : ℤ) + 1 - 2 * (a : ℤ) ≥ 1
              · nlinarith
              · have : 2 * (m : ℤ) + 1 - 2 * (a : ℤ) ≤ -1 := by omega
                nlinarith
            nlinarith
          omega
      _ = (netCliques lines).card * ((r ^ 2 - 1) / 4) := by rw [Finset.sum_const, smul_eq_mul]
      _ = h * r * ((r ^ 2 - 1) / 4) := by rw [hcard]
  -- Lower bound: union of `(r - 1) / 2` lines of the last class
  let U : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => i.1 < (r - 1) / 2)
  have hUcard : U.card = (r - 1) / 2 := by
    have e : ↥U ≃ Fin ((r - 1) / 2) :=
      { toFun := fun ⟨i, hi⟩ => ⟨i.1, (Finset.mem_filter.mp hi).2⟩
        invFun := fun j => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
  let A : Finset V := U.biUnion (fun i => lines (Fin.last h) i)
  have hQA : ∀ Q ∈ netCliques lines, (Q ∩ A).card = (r - 1) / 2 := by
    intro Q hQ
    obtain ⟨⟨c, i⟩, -, rfl⟩ := Finset.mem_image.mp hQ
    have hbiU : lines c.castSucc i ∩ A = U.biUnion (fun j => lines c.castSucc i ∩ lines (Fin.last h) j) := by
      ext x; simp only [A, Finset.mem_inter, Finset.mem_biUnion]
      exact ⟨fun ⟨h1, j, hj, h2⟩ => ⟨j, hj, h1, h2⟩, fun ⟨j, hj, h1, h2⟩ => ⟨h1, j, hj, h2⟩⟩
    rw [hbiU, Finset.card_biUnion]
    · trans ∑ _j ∈ U, 1
      · refine Finset.sum_congr rfl fun j _ =>
          hnet.meet_unique c.castSucc (Fin.last h) (Fin.castSucc_ne_last c) i j
      · rw [Finset.sum_const, smul_eq_mul, mul_one, hUcard]
    · intro j₁ _ j₂ _ hj
      exact (hnet.disjoint_parallel (Fin.last h) j₁ j₂ hj).mono
        Finset.inter_subset_right Finset.inter_subset_right
  have hlo_nat : h * r * ((r ^ 2 - 1) / 4) ≤ maxcut (netGraph lines) := by
    have hle : ((netGraph lines).edgeFinset.filter (fun e => ∃ u ∈ A, ∃ v ∉ A, e = s(u, v))).card ≤
        maxcut (netGraph lines) := by
      unfold maxcut
      exact Finset.le_sup (f := fun A : Finset V =>
        ((netGraph lines).edgeFinset.filter (fun e => ∃ u ∈ A, ∃ v ∉ A, e = s(u, v))).card)
        (Finset.mem_univ A)
    have heq : ((netGraph lines).edgeFinset.filter (fun e => ∃ u ∈ A, ∃ v ∉ A, e = s(u, v))).card =
        h * r * ((r ^ 2 - 1) / 4) := by
      rw [Finset.card_filter, sum_edgeFinset_clique hpart]
      trans ∑ _Q ∈ netCliques lines, (r ^ 2 - 1) / 4
      · refine Finset.sum_congr rfl fun Q hQ => ?_
        rw [← Finset.card_filter, hcut_clique Q A (hpart.card_eq Q hQ), hQA Q hQ]
        obtain ⟨m, rfl⟩ := hr
        have h1 : (2 * m + 1 - 1) / 2 = m := by omega
        have h2 : ((2 * m + 1) ^ 2 - 1) / 4 = m * (m + 1) := by
          have : (2 * m + 1) ^ 2 - 1 = 4 * (m * (m + 1)) := by
            zify [show 1 ≤ (2 * m + 1) ^ 2 by nlinarith]; ring
          omega
        rw [h1, h2]
        have : 2 * m + 1 - m = m + 1 := by omega
        rw [this]
      · rw [Finset.sum_const, smul_eq_mul, hcard]
    omega
  have hmc_nat : maxcut (netGraph lines) = h * r * ((r ^ 2 - 1) / 4) := le_antisymm hup_nat hlo_nat
  rw [hmc_nat]
  obtain ⟨m, rfl⟩ := hr
  have h2 : ((2 * m + 1) ^ 2 - 1) / 4 = m * (m + 1) := by
    have : (2 * m + 1) ^ 2 - 1 = 4 * (m * (m + 1)) := by
      zify [show 1 ≤ (2 * m + 1) ^ 2 by nlinarith]; ring
    omega
  rw [h2]; push_cast; ring

end CapsetPaper.PartII.Clique

namespace CapsetPaper.PartII

open Clique

universe u

/-- **Corollary 8.21 (b): Latin square graphs**. -/
theorem example_latin : Example_Latin := by
  intro V _ _ h ℓ lines _ hh hℓ hnet
  obtain ⟨hrb, hcard⟩ := net_isKsRainbow hℓ hnet
  obtain ⟨π, k, hk, hprof⟩ := corollary_8_21.1 V (netGraph lines) (netCliques lines) ℓ hℓ hrb
  have hres := corollary_8_21.2 V (netGraph lines) (netCliques lines) ℓ hℓ hrb.1 π k hk hprof
  rw [hcard, Nat.cast_mul] at hres
  have heq : (h : ℝ) * (ℓ : ℝ) * (ℓ : ℝ) ^ 2 / 4 = (h : ℝ) * (ℓ : ℝ) ^ 3 / 4 := by ring
  simpa only [heq] using hres

theorem example_latin_tau_of (h82 : Proposition_8_2.{u}) (h84 : Proposition_8_4.{u}) :
    Example_Latin_tau.{u} := by
  intro K _ hzhou V _ _ h ℓ lines _ hh hℓ hnet hodd
  obtain ⟨hrb, hcard⟩ := net_isKsRainbow hℓ hnet
  obtain ⟨π, k, hk, hprof⟩ := corollary_8_21.1 V (netGraph lines) (netCliques lines) ℓ hℓ hrb
  have hres := corollary_8_21_tau_of h82 h84 K hzhou V (netGraph lines) (netCliques lines)
    ℓ hℓ hrb.1 π k hk hprof hodd
  rw [hcard, Nat.cast_mul] at hres
  linarith [show (h : ℝ) * (ℓ : ℝ) * (ℓ : ℝ) ^ 2 / 4 = (h : ℝ) * (ℓ : ℝ) ^ 3 / 4 by ring]

/-- **Corollary 8.21 (c): line graphs of `r`-regular graphs of class one**. -/
theorem example_line_classOne : Example_Line_ClassOne := by
  intro W _ _ X _ _ r hr hW hX hcol
  obtain ⟨hrb, hcard⟩ := lineGraph_isKsRainbow X hr hX hcol
  obtain ⟨π, k, hk, hprof⟩ := corollary_8_21.1 X.edgeSet X.lineGraph (regStarDecomp X) r hr hrb
  have hres := corollary_8_21.2 X.edgeSet X.lineGraph (regStarDecomp X) r hr hrb.1 π k hk hprof
  rwa [hcard] at hres

theorem example_line_classOne_tau_of (h82 : Proposition_8_2.{u}) (h84 : Proposition_8_4.{u}) :
    Example_Line_ClassOne_tau.{u} := by
  intro K _ hzhou W _ _ X _ _ r hr hW hX hcol hodd
  obtain ⟨hrb, hcard⟩ := lineGraph_isKsRainbow X hr hX hcol
  obtain ⟨π, k, hk, hprof⟩ := corollary_8_21.1 X.edgeSet X.lineGraph (regStarDecomp X) r hr hrb
  have hres := corollary_8_21_tau_of h82 h84 K hzhou X.edgeSet X.lineGraph (regStarDecomp X)
    r hr hrb.1 π k hk hprof hodd
  rwa [hcard] at hres

/-- **Corollary 8.21 (d): Johnson graphs `J(v, 3)`**. -/
theorem example_johnson3 : Example_Johnson3 := by
  intro v hv hsts
  obtain ⟨hrb, hcard⟩ := johnson3_isKsRainbow hv hsts
  obtain ⟨π, k, hk, hprof⟩ := corollary_8_21.1 _ (johnson3 v) (johnsonCliques v) (v - 2) (by omega) hrb
  have hres := corollary_8_21.2 _ (johnson3 v) (johnsonCliques v) (v - 2) (by omega) hrb.1
    π k hk hprof
  rwa [hcard] at hres

theorem example_johnson3_tau_of (h82 : Proposition_8_2.{u}) (h84 : Proposition_8_4.{u}) :
    Example_Johnson3_tau.{u} := by
  intro K _ hzhou v hv hsts hodd
  obtain ⟨hrb, hcard⟩ := johnson3_isKsRainbow hv hsts
  obtain ⟨π, k, hk, hprof⟩ := corollary_8_21.1 _ (johnson3 v) (johnsonCliques v) (v - 2) (by omega) hrb
  have hres := corollary_8_21_tau_of h82 h84 K hzhou _ (johnson3 v) (johnsonCliques v)
    (v - 2) (by omega) hrb.1 π k hk hprof hodd
  rwa [hcard] at hres

/-- **Corollary 8.21 (a): Paley graphs of square order `q = r²`** (`r ≥ 3` odd). -/
theorem example_paley_sq : Example_Paley_sq := by
  intro F _ _ _ _ r hr hr3 hcard
  obtain ⟨lines, hnet, hgraph⟩ := paley_exists_net hr hr3 hcard
  let hdec : DecidableRel (netGraph lines).Adj := hgraph ▸ inferInstance
  have hres := @example_latin F _ _ ((r + 1) / 2) r lines hdec (by omega) (by omega) hnet
  have hmc := @net_maxcut_odd F _ _ ((r + 1) / 2) r hr hr3 lines hdec hnet
  have hh : (((r + 1) / 2 : ℕ) : ℝ) = ((r : ℝ) + 1) / 2 := by
    obtain ⟨m, rfl⟩ := hr
    have : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [this]; push_cast; ring
  have heq1 : (((r + 1) / 2 : ℕ) : ℝ) * (r : ℝ) ^ 3 / 4 = (r : ℝ) ^ 3 * ((r : ℝ) + 1) / 8 := by
    rw [hh]; ring
  have heq2 : (((r + 1) / 2 : ℕ) : ℝ) * (r : ℝ) * ((r : ℝ) ^ 2 - 1) / 4 =
      (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) ^ 2 - 1) / 8 := by
    rw [hh]; ring
  rw [heq1] at hres
  rw [heq2] at hmc
  have htr : ∀ (G₁ G₂ : SimpleGraph F) (d₁ : DecidableRel G₁.Adj) (d₂ : DecidableRel G₂.Adj),
      G₁ = G₂ → @L F _ _ G₁ d₁ = @L F _ _ G₂ d₂ ∧ @kappa F _ G₁ d₁ = @kappa F _ G₂ d₂ ∧
      @kappaP F _ G₁ d₁ = @kappaP F _ G₂ d₂ ∧ @kappaM F _ G₁ d₁ = @kappaM F _ G₂ d₂ ∧
      @SDP F _ _ G₁ d₁ = @SDP F _ _ G₂ d₂ ∧ @maxcut F _ _ G₁ d₁ = @maxcut F _ _ G₂ d₂ := by
    rintro G₁ _ d₁ d₂ rfl
    rw [Subsingleton.elim d₁ d₂]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hL, hk, hkP, hkM, hS, hM⟩ := htr (paleyGraph F) (netGraph lines) inferInstance hdec hgraph
  exact ⟨hL.trans hres.1, hk.trans hres.2.1, hkP.trans hres.2.2.1, hkM.trans hres.2.2.2.1,
    hS.trans hres.2.2.2.2, by rw [hM]; exact hmc⟩

theorem example_paley_sq_tau_of (h82 : Proposition_8_2.{u}) (h84 : Proposition_8_4.{u}) :
    Example_Paley_sq_tau.{u} := by
  intro K _ hzhou hrect F _ _ _ _ r hr hr3 hcard
  obtain ⟨lines, hnet, hgraph⟩ := paley_exists_net hr hr3 hcard
  let hdec : DecidableRel (netGraph lines).Adj := hgraph ▸ inferInstance
  have hres := @example_latin_tau_of h82 h84 K _ hzhou F _ _ ((r + 1) / 2) r lines hdec
    (by omega) (by omega) hnet (fun _ => hrect)
  have hh : (((r + 1) / 2 : ℕ) : ℝ) = ((r : ℝ) + 1) / 2 := by
    obtain ⟨m, rfl⟩ := hr
    have : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [this]; push_cast; ring
  have heq : (((r + 1) / 2 : ℕ) : ℝ) * (r : ℝ) ^ 3 / 4 = (r : ℝ) ^ 3 * ((r : ℝ) + 1) / 8 := by
    rw [hh]; ring
  rw [heq] at hres
  have htr : ∀ (G₁ G₂ : SimpleGraph F) (d₁ : DecidableRel G₁.Adj) (d₂ : DecidableRel G₂.Adj),
      G₁ = G₂ → @tau K _ F _ _ G₁ d₁ = @tau K _ F _ _ G₂ d₂ := by
    rintro G₁ _ d₁ d₂ rfl
    rw [Subsingleton.elim d₁ d₂]
  exact (htr (paleyGraph F) (netGraph lines) inferInstance hdec hgraph).trans hres

end CapsetPaper.PartII
