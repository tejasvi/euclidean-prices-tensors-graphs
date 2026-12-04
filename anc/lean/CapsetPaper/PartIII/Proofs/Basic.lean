module

public import CapsetPaper.PartIII.Statements

/-!
# Part III proofs, basic layer

Adjacency in `C_q`, `C̄_q` and strong powers; independence in `C̄_q^{⊠d}` as pairwise separation
(`Fact_indep_iff_separated`); invariance of `α` and `Θ` under isomorphisms; `α(G^{⊠d})^{1/d} ≤ Θ(G)`;
the labeling fact `Fact_Cq_labeling`.
-/

@[expose] public section

namespace CapsetPaper.Shannon

open SimpleGraph Finset

lemma half_odd (n : ℕ) : half (2 * n + 1) = n := by
  unfold half; omega

/-- `n ≠ 0` in `Z_{2n+1}` for `n ≥ 1`. -/
lemma natCast_half_ne_zero {n : ℕ} (hn : 1 ≤ n) : ((n : ℕ) : ZMod (2 * n + 1)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

lemma separates_iff_sepR {q d : ℕ} (i : Fin d) (x y : Fin d → ZMod q) :
    Separates i x y ↔ SepR (x i) (y i) := Iff.rfl

lemma sepR_comm {q : ℕ} {a b : ZMod q} : SepR a b ↔ SepR b a := by
  unfold SepR
  rw [← neg_sub b a, neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg]
  tauto

lemma separates_comm {q d : ℕ} {i : Fin d} {x y : Fin d → ZMod q} :
    Separates i x y ↔ Separates i y x := sepR_comm

lemma ne_of_sepR {q : ℕ} (hq : ((half q : ℕ) : ZMod q) ≠ 0) {a b : ZMod q} (h : SepR a b) :
    a ≠ b := by
  rintro rfl
  rcases h with h | h
  · rw [sub_self] at h; exact hq h.symm
  · rw [sub_self, eq_comm, neg_eq_zero] at h; exact hq h

lemma Cq_adj {q : ℕ} {x y : ZMod q} : (Cq q).Adj x y ↔ x ≠ y ∧ SepR x y := by
  unfold Cq SepR
  simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [← neg_sub x y, neg_eq_iff_eq_neg, neg_eq_iff_eq_neg (a := x - y), neg_neg]
  tauto

lemma Cbar_adj {q : ℕ} {x y : ZMod q} : (Cbar q).Adj x y ↔ x ≠ y ∧ ¬ SepR x y := by
  unfold Cbar
  rw [compl_adj, Cq_adj]
  tauto

lemma eq_or_Cbar_adj_iff {q : ℕ} (hq : ((half q : ℕ) : ZMod q) ≠ 0) {a b : ZMod q} :
    (a = b ∨ (Cbar q).Adj a b) ↔ ¬ SepR a b := by
  rw [Cbar_adj]
  constructor
  · rintro (rfl | ⟨-, h⟩)
    · exact fun h => ne_of_sepR hq h rfl
    · exact h
  · intro h
    by_cases hab : a = b
    · exact Or.inl hab
    · exact Or.inr ⟨hab, h⟩

lemma strongPow_adj {V : Type*} {G : SimpleGraph V} {d : ℕ} {x y : Fin d → V} :
    (strongPow G d).Adj x y ↔ x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i) := Iff.rfl

/-- Independence in `C̄_q^{⊠d}` is pairwise separation (for `n ≢ 0 mod q`). -/
theorem isIndepSet_strongPow_Cbar_iff {q d : ℕ} (hq : ((half q : ℕ) : ZMod q) ≠ 0)
    (P : Set (Fin d → ZMod q)) :
    (strongPow (Cbar q) d).IsIndepSet P ↔ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∃ i, Separates i x y := by
  rw [isIndepSet_iff]
  constructor
  · intro h x hx y hy hxy
    have hn : ¬ (strongPow (Cbar q) d).Adj x y := h hx hy hxy
    rw [strongPow_adj] at hn
    push Not at hn
    obtain ⟨i, hi⟩ := hn hxy
    by_contra hcon
    push Not at hcon
    have := (eq_or_Cbar_adj_iff hq).2 (hcon i)
    rcases this with h1 | h1
    · exact hi.1 h1
    · exact hi.2 h1
  · intro h x hx y hy hxy hadj
    obtain ⟨i, hi⟩ := h x hx y hy hxy
    exact (eq_or_Cbar_adj_iff hq).1 (hadj.2 i) hi

theorem fact_indep_iff_separated : Fact_indep_iff_separated := by
  intro n hn d P
  apply isIndepSet_strongPow_Cbar_iff
  rw [half_odd]
  exact natCast_half_ne_zero (by omega)

/-! ## Isomorphism invariance of `α` and `Θ` -/

/-- An isomorphism of graphs induces an isomorphism of strong powers. -/
def strongPowIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : ℕ) :
    strongPow G d ≃g strongPow H d where
  toEquiv := Equiv.piCongrRight fun _ => e.toEquiv
  map_rel_iff' := by
    intro x y
    change ((fun i => e (x i)) ≠ (fun i => e (y i)) ∧
        ∀ i, e (x i) = e (y i) ∨ H.Adj (e (x i)) (e (y i))) ↔
      (x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i))
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨fun hxy => hne (by rw [hxy]), fun i => ?_⟩
      rcases h i with h | h
      · exact Or.inl (e.injective h)
      · exact Or.inr (e.map_adj_iff.1 h)
    · rintro ⟨hne, h⟩
      refine ⟨fun hxy => hne (funext fun i => e.injective (congrFun hxy i)), fun i => ?_⟩
      rcases h i with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (e.map_adj_iff.2 h)

lemma indepNum_le_of_iso {V W : Type*} [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.indepNum ≤ H.indepNum := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hind : H.IsIndepSet ((s.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
    intro x hx y hy hxy hadj
    simp only [coe_map, Set.mem_image, mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hab : a ≠ b := fun h => hxy (by rw [h])
    exact hs.isIndepSet ha hb hab (e.map_adj_iff.1 hadj)
  have := hind.card_le_indepNum
  rwa [card_map, hs.card_eq] at this

lemma indepNum_eq_of_iso {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.indepNum = H.indepNum :=
  le_antisymm (indepNum_le_of_iso e) (indepNum_le_of_iso e.symm)

lemma shannonCapacity_eq_of_iso {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : shannonCapacity G = shannonCapacity H := by
  unfold shannonCapacity
  congr 1
  funext d
  rw [indepNum_eq_of_iso (strongPowIso e d)]

/-! ## `α(G^{⊠d})^{1/d} ≤ Θ(G)` -/

lemma indepNum_le_natCard {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.indepNum ≤ Nat.card V := by
  rw [← cliqueNum_compl]
  exact cliqueNum_le_natCard _

lemma indepNum_strongPow_le {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    (strongPow G d).indepNum ≤ Fintype.card V ^ d := by
  have := indepNum_le_natCard (strongPow G d)
  rwa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at this

lemma shannon_bddAbove {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove (Set.range fun d : ℕ+ =>
      ((strongPow G (d : ℕ)).indepNum : ℝ) ^ ((1 : ℝ) / ((d : ℕ) : ℝ))) := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro _ ⟨d, rfl⟩
  have hd : (0 : ℝ) < ((d : ℕ) : ℝ) := by exact_mod_cast d.pos
  have h1 : ((strongPow G (d : ℕ)).indepNum : ℝ) ≤ (Fintype.card V : ℝ) ^ ((d : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast indepNum_strongPow_le G d
  calc ((strongPow G (d : ℕ)).indepNum : ℝ) ^ ((1 : ℝ) / ((d : ℕ) : ℝ))
      ≤ ((Fintype.card V : ℝ) ^ ((d : ℕ) : ℝ)) ^ ((1 : ℝ) / ((d : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = (Fintype.card V : ℝ) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hd.ne', Real.rpow_one]

/-- `α(G^{⊠d})^{1/d} ≤ Θ(G)` for `d ≥ 1`. -/
theorem rpow_indepNum_le_shannonCapacity {V : Type*} [Fintype V] (G : SimpleGraph V) {d : ℕ}
    (hd : 1 ≤ d) :
    ((strongPow G d).indepNum : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ shannonCapacity G := by
  unfold shannonCapacity
  exact le_ciSup (shannon_bddAbove G) (⟨d, hd⟩ : ℕ+)

/-- If `α(G^{⊠d}) ≥ m` then `Θ(G) ≥ m^{1/d}` (`d ≥ 1`). -/
theorem le_shannonCapacity_of_le_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) {d m : ℕ}
    (hd : 1 ≤ d) (hm : m ≤ (strongPow G d).indepNum) :
    (m : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ shannonCapacity G :=
  le_trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) (by positivity))
    (rpow_indepNum_le_shannonCapacity G hd)

/-! ## The labeling of Section 9.2 -/

lemma fin_val_sub_cast {q : ℕ} [NeZero q] (a b : Fin q) :
    (((a - b : Fin q) : ℕ) : ZMod q) = ((a : ℕ) : ZMod q) - ((b : ℕ) : ZMod q) := by
  rw [Fin.val_sub, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub b.isLt.le, ZMod.natCast_self]
  ring

/-- For `k < q`, `(k : Z_q) = 1 ↔ k = 1` (`q ≥ 2`). -/
lemma natCast_eq_one_iff_of_lt {q k : ℕ} (hq : 2 ≤ q) (hk : k < q) :
    ((k : ℕ) : ZMod q) = 1 ↔ k = 1 := by
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hq]

/-- Multiplication by `n` maps `{±1}` onto `{±n}`: the standard cycle `cycleGraph q` and `C_q`
(Cayley graph with connection set `{±n}`) are isomorphic, `q = 2n+1`, `n ≥ 1`. -/
theorem fact_Cq_labeling : Fact_Cq_labeling := by
  intro n hn
  have hq2 : 2 ≤ 2 * n + 1 := by omega
  have hinv : (n : ZMod (2 * n + 1)) * (-2) = 1 := by
    have h0 : ((2 * n + 1 : ℕ) : ZMod (2 * n + 1)) = 0 := ZMod.natCast_self _
    push_cast at h0
    linear_combination (-1 : ZMod (2 * n + 1)) * h0
  have hn0 : (n : ZMod (2 * n + 1)) ≠ 0 := natCast_half_ne_zero hn
  let f : Fin (2 * n + 1) → ZMod (2 * n + 1) := fun a => (n : ZMod (2 * n + 1)) * ((a : ℕ) : ZMod _)
  let g : ZMod (2 * n + 1) → Fin (2 * n + 1) := fun x => ⟨((-2) * x).val, ZMod.val_lt _⟩
  have hfg : ∀ x, f (g x) = x := by
    intro x
    simp only [f, g, ZMod.natCast_zmod_val]
    rw [← mul_assoc, hinv, one_mul]
  have hgf : ∀ a, g (f a) = a := by
    intro a
    apply Fin.ext
    simp only [f, g]
    rw [← mul_assoc, mul_comm (-2 : ZMod (2 * n + 1)), hinv, one_mul, ZMod.val_natCast,
      Nat.mod_eq_of_lt a.isLt]
  -- `n` is cancellable
  have hcancel : ∀ z w : ZMod (2 * n + 1), (n : ZMod _) * z = (n : ZMod _) * w → z = w := by
    intro z w h
    have := congrArg (fun t => (-2 : ZMod (2 * n + 1)) * t) h
    rwa [← mul_assoc, ← mul_assoc, mul_comm (-2 : ZMod (2 * n + 1)), hinv, one_mul, one_mul] at this
  refine ⟨{ toFun := f, invFun := g, left_inv := hgf, right_inv := hfg, map_rel_iff' := ?_ }⟩
  intro u v
  change (Cq (2 * n + 1)).Adj (f u) (f v) ↔ (cycleGraph (2 * n + 1)).Adj u v
  rw [Cq_adj, cycleGraph_adj']
  have hdiff : f u - f v = (n : ZMod _) * (((u : ℕ) : ZMod _) - ((v : ℕ) : ZMod _)) := by
    simp only [f]; ring
  have e1 : ((u - v : Fin (2 * n + 1)) : ℕ) = 1 ↔
      ((u : ℕ) : ZMod (2 * n + 1)) - ((v : ℕ) : ZMod _) = 1 := by
    rw [← natCast_eq_one_iff_of_lt hq2 (u - v).isLt, fin_val_sub_cast]
  have e2 : ((v - u : Fin (2 * n + 1)) : ℕ) = 1 ↔
      ((u : ℕ) : ZMod (2 * n + 1)) - ((v : ℕ) : ZMod _) = -1 := by
    rw [← natCast_eq_one_iff_of_lt hq2 (v - u).isLt, fin_val_sub_cast, ← neg_sub,
      neg_eq_iff_eq_neg]
  rw [e1, e2]
  unfold SepR
  rw [half_odd, hdiff]
  constructor
  · rintro ⟨-, h | h⟩
    · left; exact hcancel _ _ (by rw [h, mul_one])
    · right; exact hcancel _ _ (by rw [h, mul_neg, mul_one])
  · rintro (h | h)
    · refine ⟨?_, Or.inl (by rw [h, mul_one])⟩
      intro hfuv
      have : f u - f v = 0 := by rw [hfuv, sub_self]
      rw [hdiff, h, mul_one] at this
      exact hn0 this
    · refine ⟨?_, Or.inr (by rw [h, mul_neg, mul_one])⟩
      intro hfuv
      have : f u - f v = 0 := by rw [hfuv, sub_self]
      rw [hdiff, h, mul_neg, mul_one, neg_eq_zero] at this
      exact hn0 this

end CapsetPaper.Shannon
