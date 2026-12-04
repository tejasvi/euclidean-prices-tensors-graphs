module

public import CapsetPaper.PartII.Prop84
public import CapsetPaper.Tensor.Group

/-!
# Proposition 8.2 (lower bound `τ ≥ L`)

* `le_rank_of_block`: an identity block in a flattening bounds the rank from below (as in 
  `le_rank_unit`).
* `tau_ge_cut`, `maxcut_le_tau`: `τ(G) ≥ maxcut(G)` over every field (flattening along a cut of
  `T(G,2^m) ≤ T(G,2)^{⊗m}`); this is the unconditional part of Proposition 8.2.
-/

@[expose] public section

namespace CapsetPaper

open Tensor PartII

universe u

variable {K : Type u} [Field K]

/-- An identity block in the flattening along `A` gives `n ≤ R(T)`. -/
theorem le_rank_of_block {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] (T : Tensor K J)
    (A : Finset J) (n : ℕ) (f g : Fin n → (j : J) → T.idx j)
    (h : ∀ α β, T.coeff (fun j => if j ∈ A then f α j else g β j) = if α = β then 1 else 0) :
    n ≤ T.rank := by
  classical
  obtain ⟨v, hv⟩ := exists_decomp_rank T
  let U : Matrix (Fin n) (Fin T.rank) K := fun α s => ∏ j, if j ∈ A then v s j (f α j) else 1
  let W : Matrix (Fin T.rank) (Fin n) K := fun s β => ∏ j, if j ∈ A then 1 else v s j (g β j)
  have hUW : (1 : Matrix (Fin n) (Fin n) K) = U * W := by
    ext α β
    rw [Matrix.one_apply, ← h α β, hv, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [U, W]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have := Matrix.rank_one (R := K) (n := Fin n)
  rw [Fintype.card_fin, hUW] at this
  calc n = (U * W).rank := this.symm
    _ ≤ U.rank := Matrix.rank_mul_le_left U W
    _ ≤ T.rank := Matrix.rank_le_width U

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The edges crossing the cut `(A, V ∖ A)`. -/
def crossE (G : SimpleGraph V) (A : Finset V) (e : G.edgeSet) : Prop :=
  ∃ u ∈ A, ∃ w ∉ A, e.1 = s(u, w)

instance (G : SimpleGraph V) (A : Finset V) : DecidablePred (crossE G A) := by
  unfold crossE; infer_instance

/-- `q^c ≤ R(T(G,q))` for a cut with `c` crossing edges. -/
theorem pow_cut_le_rank (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (A : Finset V)
    (q : ℕ) (hq : 1 ≤ q) :
    q ^ Fintype.card {e : G.edgeSet // crossE G A e} ≤ (graphTensor K G q).rank := by
  classical
  set c := Fintype.card {e : G.edgeSet // crossE G A e}
  let φ : Fin (q ^ c) → {e : G.edgeSet // crossE G A e} → Fin q := fun α e =>
    (finFunctionFinEquiv.symm α) (Fintype.equivFin _ e)
  have hφ : Function.Injective φ := by
    intro α β h
    apply finFunctionFinEquiv.symm.injective
    funext t
    have := congrFun h ((Fintype.equivFin _).symm t)
    simpa [φ] using this
  let sel : Fin (q ^ c) → (v : V) → (e : G.edgeSet) → Fin (if v ∈ e.1 then q else 1) :=
    fun α v e => if h : crossE G A e ∧ v ∈ e.1 then
      ⟨(φ α ⟨e, h.1⟩ : ℕ), by rw [ite_eq_left h.2]; exact (φ α ⟨e, h.1⟩).2⟩
    else ⟨0, by split_ifs <;> omega⟩
  refine le_rank_of_block (graphTensor K G q) A (q ^ c) sel sel (fun α β => ?_)
  refine (graphTensor_coeff K G q (fun j => if j ∈ A then sel α j else sel β j)).trans ?_
  have hcomb : ∀ (v : V) (e : G.edgeSet),
      (((if v ∈ A then sel α v else sel β v) e : Fin (if v ∈ e.1 then q else 1)) : ℕ) =
        if h : crossE G A e ∧ v ∈ e.1 then
          (if v ∈ A then (φ α ⟨e, h.1⟩ : ℕ) else (φ β ⟨e, h.1⟩ : ℕ)) else 0 := by
    intro v e
    by_cases h : crossE G A e ∧ v ∈ e.1
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      by_cases hv : v ∈ A
      · simp only [hv, ite_true, sel]; rw [dite_eq_left_of_eq_true (eq_true h)]
      · simp only [hv, ite_false, sel]; rw [dite_eq_left_of_eq_true (eq_true h)]
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      by_cases hv : v ∈ A
      · simp only [hv, ite_true, sel]; rw [dite_eq_right_of_eq_false (eq_false h)]
      · simp only [hv, ite_false, sel]; rw [dite_eq_right_of_eq_false (eq_false h)]
  have key : ∀ e : G.edgeSet, (∀ v w, v ∈ e.1 → w ∈ e.1 →
      ((((if v ∈ A then sel α v else sel β v) e : Fin (if v ∈ e.1 then q else 1)) : ℕ) =
        (((if w ∈ A then sel α w else sel β w) e : Fin (if w ∈ e.1 then q else 1)) : ℕ))) ↔
      (∀ h : crossE G A e, φ α ⟨e, h⟩ = φ β ⟨e, h⟩) := by
    intro e
    simp_rw [hcomb]
    by_cases hc : crossE G A e
    · obtain ⟨u, hu, w, hw, he⟩ := hc
      have hcr : crossE G A e := ⟨u, hu, w, hw, he⟩
      have huw : u ≠ w := fun h => hw (h ▸ hu)
      constructor
      · intro H _
        have := H u w (by rw [he]; simp) (by rw [he]; simp)
        rw [dite_eq_left_of_eq_true (eq_true ⟨hcr, by rw [he]; simp⟩),
          dite_eq_left_of_eq_true (eq_true ⟨hcr, by rw [he]; simp⟩)] at this
        simp only [hu, hw, ite_true, ite_false] at this
        exact Fin.ext this
      · intro H v x hv hx
        have hv' : v = u ∨ v = w := by rw [he] at hv; simpa using hv
        have hx' : x = u ∨ x = w := by rw [he] at hx; simpa using hx
        rw [dite_eq_left_of_eq_true (eq_true ⟨hcr, hv⟩), dite_eq_left_of_eq_true (eq_true ⟨hcr, hx⟩)]
        have hH := congrArg Fin.val (H hcr)
        rcases hv' with rfl | rfl <;> rcases hx' with rfl | rfl <;>
          simp only [hu, hw, ite_true, ite_false] <;> first | exact hH | exact hH.symm
    · constructor
      · intro _ h; exact absurd h hc
      · intro _ v w _ _
        rw [dite_eq_right_of_eq_false (eq_false fun h => hc h.1), dite_eq_right_of_eq_false (eq_false fun h => hc h.1)]
  simp_rw [key]
  rw [Fintype.prod_boole]
  have hiff : (∀ e : G.edgeSet, ∀ h : crossE G A e, φ α ⟨e, h⟩ = φ β ⟨e, h⟩) ↔ α = β := by
    constructor
    · intro H
      apply hφ
      funext e
      exact H e.1 e.2
    · rintro rfl e h; rfl
  simp only [hiff]

/-- `τ(G) ≥ c` for a cut with `c` crossing edges (flattening). -/
theorem cut_le_tau (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    (Fintype.card {e : G.edgeSet // crossE G A e} : ℝ) ≤ tau K G := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hc : Fintype.card {e : G.edgeSet // crossE G A e} = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨⟨e, _⟩, _⟩ => by
        induction e using Sym2.ind with
        | h a _ => exact isEmptyElim a⟩
    have h1 : (graphTensor K G 2).asymptoticRank = 1 :=
      Tensor.asymptoticRank_eq_one_of_isEmpty K _ (fun i => by
        show ∏ e : G.edgeSet, _ = 1
        exact Finset.prod_of_isEmpty _)
    simp [tau, h1]
  set c := Fintype.card {e : G.edgeSet // crossE G A e}
  have hR : (2 : ℝ) ^ c ≤ (graphTensor K G 2).asymptoticRank := by
    refine le_csInf ⟨_, 1, Set.mem_Ici.2 le_rfl, rfl⟩ ?_
    rintro _ ⟨m, hm, rfl⟩
    have hm1 : 1 ≤ m := hm
    have h1 := pow_cut_le_rank (K := K) G A (2 ^ m) Nat.one_le_two_pow
    have h2 := rank_mono (le_graphTensor_tpow K G 2 m)
    have h3 : (((2 : ℝ) ^ c) ^ m : ℝ) ≤ (((graphTensor K G 2).tpow m).rank : ℝ) := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact_mod_cast h1.trans h2
    calc (2 : ℝ) ^ c = (((2 : ℝ) ^ c) ^ m) ^ ((m : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) (by omega)).symm
      _ ≤ (((graphTensor K G 2).tpow m).rank : ℝ) ^ ((m : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) h3 (by positivity)
  unfold tau
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hR
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this

/-- The crossing edges of `A` are the edges with weight `w₁₂` for the two-class map of `A`. -/
theorem card_crossE (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    Fintype.card {e : G.edgeSet // crossE G A e} =
      crossWeight G (fun u => if u ∈ A then 0 else 1) 0 1 := by
  classical
  unfold crossWeight
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun e => ⟨e.1.1, Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 e.1.2, ?_⟩⟩
      invFun := fun e => ⟨⟨e.1, SimpleGraph.mem_edgeFinset.1 (Finset.mem_filter.1 e.2).1⟩, ?_⟩
      left_inv := fun e => rfl
      right_inv := fun e => rfl }
  · obtain ⟨⟨e, he⟩, u, hu, w, hw, hew⟩ := e
    show Sym2.map (fun u => if u ∈ A then (0 : Fin 3) else 1) e = s(0, 1)
    have hew' : e = s(u, w) := hew
    rw [hew', Sym2.map_mk]
    simp [hu, hw]
  · obtain ⟨e, he⟩ := e
    have h2 := (Finset.mem_filter.1 he).2
    induction e using Sym2.ind with
    | h a b =>
      rw [Sym2.map_mk, Sym2.eq_iff] at h2
      by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha, hb] at h2
      · exact ⟨a, ha, b, hb, rfl⟩
      · exact ⟨b, hb, a, ha, Sym2.eq_swap⟩

/-- `maxcut(G) ≤ τ(G)` over every field. -/
theorem maxcut_le_tau (G : SimpleGraph V) [DecidableRel G.Adj] : (maxcut G : ℝ) ≤ tau K G := by
  rw [maxcut_eq]
  obtain ⟨A, -, hA⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun A : Finset V => crossWeight G (fun u => if u ∈ A then 0 else 1) 0 1)
  rw [hA, ← card_crossE]
  exact cut_le_tau G A

/-! ### Grouping by a three-class map: the matrix multiplication tensor -/

/-- The edges of type `t` (`e.map π = t`). -/
def typeE (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → Fin 3) (t : Sym2 (Fin 3)) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => e.map π = t)

/-- Position of an edge of type `t` among the edges of type `t`. -/
noncomputable def posE (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → Fin 3) (t : Sym2 (Fin 3))
    (e : Sym2 V) (h : e ∈ typeE G π t) : Fin (typeE G π t).card :=
  ((Fintype.equivFin {x // x ∈ typeE G π t}).trans (finCongr (Fintype.card_coe _))) ⟨e, h⟩

/-- Bit `k` of `n` as `0` or `1`. -/
def bitv (n k : ℕ) : ℕ := if n.testBit k then 1 else 0

theorem bitv_lt (n k : ℕ) : bitv n k < 2 := by unfold bitv; split_ifs <;> omega

theorem prod_bits_eq {w A B : ℕ} (hA : A < 2 ^ w) (hB : B < 2 ^ w) :
    ∏ k : Fin w, (if bitv A k = bitv B k then (1 : K) else 0) = if A = B then 1 else 0 := by
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < w
    · have := h ⟨i, hi⟩
      unfold bitv at this
      split_ifs at this with h1 h2 h2 <;> simp_all
    · push Not at hi
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) hi)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hB (Nat.pow_le_pow_right (by norm_num) hi))]
  · rintro rfl k; rfl

/-- Position of `e` among the edges of type `t` (`0` if `e` is not one of them). -/
noncomputable def posV (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → Fin 3) (t : Sym2 (Fin 3))
    (e : Sym2 V) : ℕ :=
  if h : e ∈ typeE G π t then (posE G π t e h : ℕ) else 0

omit [DecidableEq V] in
theorem prod_edgeSet_eq (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → K) :
    ∏ e : G.edgeSet, f e.1 = ∏ e ∈ G.edgeFinset, f e := by
  rw [Finset.prod_subtype G.edgeFinset (p := (· ∈ G.edgeSet))
    (fun e => SimpleGraph.mem_edgeFinset) f]

theorem prod_type_bits (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → Fin 3) (t : Sym2 (Fin 3))
    {A B : ℕ} (hA : A < 2 ^ (typeE G π t).card) (hB : B < 2 ^ (typeE G π t).card) :
    ∏ e : G.edgeSet, (if e.1.map π = t then
      (if bitv A (posV G π t e.1) = bitv B (posV G π t e.1) then (1 : K) else 0) else 1) =
      if A = B then 1 else 0 := by
  rw [← prod_bits_eq hA hB, prod_edgeSet_eq G (fun e => if e.map π = t then
      (if bitv A (posV G π t e) = bitv B (posV G π t e) then (1 : K) else 0) else 1),
    ← Finset.prod_filter, ← Finset.prod_coe_sort]
  refine Fintype.prod_equiv ((Fintype.equivFin {x // x ∈ typeE G π t}).trans
    (finCongr (Fintype.card_coe _))) _ _ (fun y => ?_)
  have hy : posV G π t y.1 = (((Fintype.equivFin {x // x ∈ typeE G π t}).trans
      (finCongr (Fintype.card_coe _))) y : ℕ) := by
    unfold posV posE
    rw [dite_eq_left_of_eq_true (eq_true y.2)]
  rw [hy]

/-- The number carried by an index of the matrix multiplication tensor for the type `t`. -/
def numT (t : Sym2 (Fin 3)) (a b d : ℕ) : ℕ := if t = s(0, 1) then a else if t = s(0, 2) then b else d

omit [Fintype V] [DecidableEq V] in
theorem forall_mem_pair_eq {u w : V} (P : V → ℕ) :
    (∀ v w', v ∈ s(u, w) → w' ∈ s(u, w) → P v = P w') ↔ P u = P w := by
  constructor
  · intro h; exact h u w (Sym2.mem_mk_left u w) (Sym2.mem_mk_right u w)
  · intro h v w' hv hw'
    rw [Sym2.mem_iff] at hv hw'
    rcases hv with rfl | rfl <;> rcases hw' with rfl | rfl <;> first | rfl | exact h | exact h.symm

theorem prod_type_bits' (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → Fin 3) (t : Sym2 (Fin 3))
    {A B : ℕ} (hA : A < 2 ^ (typeE G π t).card) (hB : B < 2 ^ (typeE G π t).card) :
    ∏ e : G.edgeSet, (if e.1.map π = t then
      (if bitv A (posV G π (e.1.map π) e.1) = bitv B (posV G π (e.1.map π) e.1) then (1 : K) else 0)
      else 1) = if A = B then 1 else 0 := by
  rw [← prod_type_bits G π t hA hB]
  refine Finset.prod_congr rfl fun e _ => ?_
  split_ifs with h1 h2 h3 h3 <;> simp_all

/-- `⟨2^{w₁₂}, 2^{w₁₃}, 2^{w₂₃}⟩ ≤ T(G,2)` grouped by `π` (selection: each index of a wire of
type `{c, c'}` is spread in binary over the edges of that type). -/
theorem mm_le_group (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → Fin 3) :
    (mmTensor (2 ^ crossWeight G π 0 1) (2 ^ crossWeight G π 0 2) (2 ^ crossWeight G π 1 2) :
      Tensor K (Fin 3)) ≤ (graphTensor K G 2).group π := by
  classical
  set N01 := 2 ^ crossWeight G π 0 1 with hN01
  set N02 := 2 ^ crossWeight G π 0 2 with hN02
  set N12 := 2 ^ crossWeight G π 1 2 with hN12
  let sel : (c : Fin 3) → ((Fin (if c ∈ s(0, 1) then N01 else 1) ×
      Fin (if c ∈ s(0, 2) then N02 else 1)) × Fin (if c ∈ s(1, 2) then N12 else 1)) →
      (v : {v : V // π v = c}) → (e : G.edgeSet) → Fin (if v.1 ∈ e.1 then 2 else 1) :=
    fun c x v e => if h : v.1 ∈ e.1 ∧ ¬ (e.1.map π).IsDiag then
      ⟨bitv (numT (e.1.map π) x.1.1.val x.1.2.val x.2.val) (posV G π (e.1.map π) e.1),
        by rw [ite_eq_left h.1]; exact bitv_lt _ _⟩
    else ⟨0, by split_ifs <;> omega⟩
  refine le_of_maps sel ?_
  intro (i : (c : Fin 3) → ((Fin (if c ∈ s(0, 1) then N01 else 1) ×
      Fin (if c ∈ s(0, 2) then N02 else 1)) × Fin (if c ∈ s(1, 2) then N12 else 1)))
  set a : Fin 3 → ℕ := fun c => (i c).1.1.val with ha
  set b : Fin 3 → ℕ := fun c => (i c).1.2.val with hb
  set d : Fin 3 → ℕ := fun c => (i c).2.val with hd
  -- the left side
  have hL : (mmTensor N01 N02 N12 : Tensor K (Fin 3)).coeff i =
      (if a 0 = a 1 then 1 else 0) * (if b 0 = b 2 then 1 else 0) * (if d 1 = d 2 then 1 else 0) := by
    show (Tensor.diag (· ∈ s((0 : Fin 3), 1)) N01 : Tensor K (Fin 3)).coeff (fun c => (i c).1.1) *
        (Tensor.diag (· ∈ s((0 : Fin 3), 2)) N02 : Tensor K (Fin 3)).coeff (fun c => (i c).1.2) *
        (Tensor.diag (· ∈ s((1 : Fin 3), 2)) N12 : Tensor K (Fin 3)).coeff (fun c => (i c).2) = _
    rw [Tensor.diag_coeff _ _ ⟨0, by simp⟩, Tensor.diag_coeff _ _ ⟨0, by simp⟩,
      Tensor.diag_coeff _ _ ⟨1, by simp⟩]
    congr 1
    congr 1
    · congr 1; apply propext; constructor
      · intro h; exact h 0 1 (by simp) (by simp)
      · intro h v w hv hw
        simp only [Sym2.mem_iff] at hv hw
        rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> first | rfl | exact h | exact h.symm
    · congr 1; apply propext; constructor
      · intro h; exact h 0 2 (by simp) (by simp)
      · intro h v w hv hw
        simp only [Sym2.mem_iff] at hv hw
        rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> first | rfl | exact h | exact h.symm
    · congr 1; apply propext; constructor
      · intro h; exact h 1 2 (by simp) (by simp)
      · intro h v w hv hw
        simp only [Sym2.mem_iff] at hv hw
        rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> first | rfl | exact h | exact h.symm
  have hval : ∀ (v : V) (e : G.edgeSet), ((sel (π v) (i (π v)) ⟨v, rfl⟩ e : Fin _) : ℕ) =
      if v ∈ e.1 ∧ ¬ (e.1.map π).IsDiag then
        bitv (numT (e.1.map π) (a (π v)) (b (π v)) (d (π v))) (posV G π (e.1.map π) e.1) else 0 := by
    intro v e
    by_cases h : v ∈ e.1 ∧ ¬ (e.1.map π).IsDiag
    · simp only [sel]; rw [dite_eq_left_of_eq_true (eq_true h), ite_eq_left h]
    · simp only [sel]; rw [dite_eq_right_of_eq_false (eq_false h), ite_eq_right h]
  have hpt : ∀ e : G.edgeSet, (if ∀ v w, v ∈ e.1 → w ∈ e.1 →
      ((sel (π v) (i (π v)) ⟨v, rfl⟩ e : Fin _) : ℕ) = ((sel (π w) (i (π w)) ⟨w, rfl⟩ e : Fin _) : ℕ)
      then (1 : K) else 0) =
      (if e.1.map π = s(0, 1) then (if bitv (a 0) (posV G π (e.1.map π) e.1) =
        bitv (a 1) (posV G π (e.1.map π) e.1) then 1 else 0) else 1) *
      (if e.1.map π = s(0, 2) then (if bitv (b 0) (posV G π (e.1.map π) e.1) =
        bitv (b 2) (posV G π (e.1.map π) e.1) then 1 else 0) else 1) *
      (if e.1.map π = s(1, 2) then (if bitv (d 1) (posV G π (e.1.map π) e.1) =
        bitv (d 2) (posV G π (e.1.map π) e.1) then 1 else 0) else 1) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h u w =>
      simp_rw [hval]
      simp only [forall_mem_pair_eq (u := u) (w := w), Sym2.mem_mk_left, Sym2.mem_mk_right, true_and]
      set p := posV G π (s(u, w).map π) s(u, w) with hp
      rw [Sym2.map_mk]
      generalize π u = α
      generalize π w = β
      fin_cases α <;> fin_cases β <;> simp [numT, Sym2.IsDiag] <;> (split_ifs <;> simp_all)
  have hbound : ∀ (c : Fin 3) (t : Sym2 (Fin 3)) (n : ℕ) (x : Fin (if c ∈ t then 2 ^ n else 1)),
      c ∈ t → (x : ℕ) < 2 ^ n := fun c t n x hc =>
    lt_of_lt_of_le x.isLt (le_of_eq (ite_eq_left hc))
  have h01a : a 0 < 2 ^ (typeE G π s(0, 1)).card := hbound 0 s(0, 1) _ (i 0).1.1 (by simp)
  have h01b : a 1 < 2 ^ (typeE G π s(0, 1)).card := hbound 1 s(0, 1) _ (i 1).1.1 (by simp)
  have h02a : b 0 < 2 ^ (typeE G π s(0, 2)).card := hbound 0 s(0, 2) _ (i 0).1.2 (by simp)
  have h02b : b 2 < 2 ^ (typeE G π s(0, 2)).card := hbound 2 s(0, 2) _ (i 2).1.2 (by simp)
  have h12a : d 1 < 2 ^ (typeE G π s(1, 2)).card := hbound 1 s(1, 2) _ (i 1).2 (by simp)
  have h12b : d 2 < 2 ^ (typeE G π s(1, 2)).card := hbound 2 s(1, 2) _ (i 2).2 (by simp)
  rw [hL]
  symm
  refine (graphTensor_coeff K G 2 (fun v => sel (π v) (i (π v)) ⟨v, rfl⟩)).trans ?_
  rw [Finset.prod_congr rfl (fun e _ => hpt e), Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    prod_type_bits' G π s(0, 1) h01a h01b, prod_type_bits' G π s(0, 2) h02a h02b,
    prod_type_bits' G π s(1, 2) h12a h12b]

/-- `ω(w(π)) ≤ τ(G)` for every three-class map, assuming (H13). -/
theorem omega_le_tau (hR : H_rect K) (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → Fin 3) :
    ω (crossWeight G π 0 1) (crossWeight G π 0 2) (crossWeight G π 1 2) ≤ tau K G := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hz : ∀ i j : Fin 3, crossWeight G π i j = 0 := by
      intro i j
      unfold crossWeight
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _
      induction e using Sym2.ind with
      | h a _ => exact isEmptyElim a
    have h1 : (graphTensor K G 2).asymptoticRank = 1 :=
      Tensor.asymptoticRank_eq_one_of_isEmpty K _ (fun i => by
        show ∏ e : G.edgeSet, _ = 1
        exact Finset.prod_of_isEmpty _)
    rw [hz, hz, hz]
    simp [tau, h1, ω]
  set w01 := crossWeight G π 0 1
  set w02 := crossWeight G π 0 2
  set w12 := crossWeight G π 1 2
  have hmm := hR (2 ^ w01) (2 ^ w02) (2 ^ w12) (by positivity) (by positivity) (by positivity)
  have hlog : ∀ w : ℕ, Real.log (((2 ^ w : ℕ) : ℝ)) = Real.log 2 * w := fun w => by
    push_cast; rw [Real.log_pow]; ring
  rw [hlog, hlog, hlog, ω_smul _ _ _ _ (Real.log_pos (by norm_num))] at hmm
  have hexp : Real.exp (Real.log 2 * ω w01 w02 w12) = (2 : ℝ) ^ (ω w01 w02 w12) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
  rw [hexp] at hmm
  have h1 := asymptoticRank_mono (mm_le_group (K := K) G π)
  have h2 := asymptoticRank_group_le (graphTensor K G 2) π
  have hT : (2 : ℝ) ^ (ω w01 w02 w12) ≤ (graphTensor K G 2).asymptoticRank :=
    hmm.trans (h1.trans h2)
  unfold tau
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hT
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this

/-- **Proposition 8.2** (lower bound). -/
theorem prop_8_2 : PartII.Proposition_8_2.{u} := by
  refine ⟨fun K _ hR V _ _ G _ => ?_, fun K _ V _ _ G _ hLM => ?_⟩
  · unfold L
    exact Finset.sup'_le _ _ fun π _ => omega_le_tau hR G π
  · rw [hLM]
    exact maxcut_le_tau G

end CapsetPaper

end
