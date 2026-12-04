module

public import CapsetPaper.CompHyp.B45
public import CapsetPaper.PartIII.Proofs.Basic

/-!
# Part III proofs: correctness of the encoding `goodboxCnf` (Section 9.5)

If `μ` satisfies Zhu's conditions (i), (ii) (classes as integers `c < 2^k`, class `0` equal to
`s`, the units `fix`, and the count vectors of all classes lexicographically below that of `s`),
then `goodboxCnf n k s fix` is satisfiable.  The assignment: `M[c][i][v] ↦ (μ_{c,i} = v)`; the
pair variables `e ↦` "the pair is separated in this coordinate"; the totalizer outputs `↦` exact
counts.  The proof follows the generator's folds (fresh variables per block).
-/

@[expose] public section

namespace CapsetPaper.Shannon.Goodbox

open CapsetPaper.Dimacs

/-! ## Clause lists -/

/-- `σ` satisfies every clause of `cls`. -/
def ClausesHold (σ : ℕ → Bool) (cls : List (List Int)) : Prop :=
  ∀ C ∈ cls, ∃ l ∈ C, LitHolds σ l

/-- Every variable of `cls` is at most `t`. -/
def VarsLe (t : ℕ) (cls : List (List Int)) : Prop :=
  ∀ C ∈ cls, ∀ l ∈ C, l.natAbs ≤ t

lemma litHolds_congr {σ σ' : ℕ → Bool} {l : Int} (h : σ' l.natAbs = σ l.natAbs) :
    LitHolds σ' l ↔ LitHolds σ l := by
  unfold LitHolds; rw [h]

lemma clausesHold_congr {σ σ' : ℕ → Bool} {t : ℕ} {cls : List (List Int)} (hv : VarsLe t cls)
    (h : ∀ v ≤ t, σ' v = σ v) (hc : ClausesHold σ cls) : ClausesHold σ' cls := by
  intro C hC
  obtain ⟨l, hl, hl'⟩ := hc C hC
  exact ⟨l, hl, (litHolds_congr (h _ (hv C hC l hl))).2 hl'⟩

lemma clausesHold_append {σ : ℕ → Bool} {a b : List (List Int)} :
    ClausesHold σ (a ++ b) ↔ ClausesHold σ a ∧ ClausesHold σ b := by
  unfold ClausesHold; simp only [List.mem_append]; constructor
  · intro h; exact ⟨fun C hC => h C (Or.inl hC), fun C hC => h C (Or.inr hC)⟩
  · rintro ⟨h1, h2⟩ C (hC | hC); exacts [h1 C hC, h2 C hC]

lemma varsLe_append {t : ℕ} {a b : List (List Int)} :
    VarsLe t (a ++ b) ↔ VarsLe t a ∧ VarsLe t b := by
  unfold VarsLe; simp only [List.mem_append]; constructor
  · intro h; exact ⟨fun C hC => h C (Or.inl hC), fun C hC => h C (Or.inr hC)⟩
  · rintro ⟨h1, h2⟩ C (hC | hC); exacts [h1 C hC, h2 C hC]

lemma varsLe_mono {t t' : ℕ} {a : List (List Int)} (h : VarsLe t a) (htt : t ≤ t') : VarsLe t' a :=
  fun C hC l hl => le_trans (h C hC l hl) htt

lemma litHolds_pos {σ : ℕ → Bool} {v : ℕ} (hv : 0 < v) : LitHolds σ (v : Int) ↔ σ v = true := by
  unfold LitHolds
  simp only [Int.natAbs_natCast]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h (by omega)
  · intro h; exact Or.inl ⟨by omega, h⟩

lemma litHolds_neg {σ : ℕ → Bool} {v : ℕ} (hv : 0 < v) : LitHolds σ (-(v : Int)) ↔ σ v = false := by
  unfold LitHolds
  simp only [Int.natAbs_neg, Int.natAbs_natCast]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (by omega)
    · exact h
  · intro h; exact Or.inr ⟨by omega, h⟩

/-! ## Generic fold over blocks with fresh variables -/

theorem foldl_blocks {β : Type*} (gen : β → ℕ → ℕ × List (List Int)) (Good : (ℕ → Bool) → Prop)
    (t0 : ℕ) (items : List β)
    (hblock : ∀ b ∈ items, ∀ (t : ℕ) (σ : ℕ → Bool), Good σ → t0 ≤ t →
      ∃ σ', Good σ' ∧ (∀ v ≤ t, σ' v = σ v) ∧ t ≤ (gen b t).1 ∧ ClausesHold σ' (gen b t).2 ∧
        VarsLe (gen b t).1 (gen b t).2) :
    ∀ (top : ℕ) (acc : List (List Int)) (σ : ℕ → Bool), Good σ → t0 ≤ top →
      ClausesHold σ acc → VarsLe top acc →
      ∃ σ', Good σ' ∧
        ClausesHold σ' (items.foldl (fun st b => ((gen b st.1).1, st.2 ++ (gen b st.1).2)) (top, acc)).2 ∧
        VarsLe (items.foldl (fun st b => ((gen b st.1).1, st.2 ++ (gen b st.1).2)) (top, acc)).1
          (items.foldl (fun st b => ((gen b st.1).1, st.2 ++ (gen b st.1).2)) (top, acc)).2 ∧
        top ≤ (items.foldl (fun st b => ((gen b st.1).1, st.2 ++ (gen b st.1).2)) (top, acc)).1 ∧
        (∀ v ≤ top, σ' v = σ v) := by
  induction items with
  | nil => intro top acc σ hσ _ hc hv; exact ⟨σ, hσ, hc, hv, le_rfl, fun _ _ => rfl⟩
  | cons b bs ih =>
    intro top acc σ hσ ht hc hv
    obtain ⟨σ1, hσ1, hagree, htop, hc1, hv1⟩ := hblock b (List.mem_cons_self) top σ hσ ht
    have ih' := ih (fun b' hb' => hblock b' (List.mem_cons_of_mem _ hb'))
      (gen b top).1 (acc ++ (gen b top).2) σ1 hσ1 (le_trans ht htop)
      (clausesHold_append.2 ⟨clausesHold_congr hv hagree hc, hc1⟩)
      (varsLe_append.2 ⟨varsLe_mono hv htop, hv1⟩)
    obtain ⟨σ', hσ', hc', hv', htop', hag'⟩ := ih'
    exact ⟨σ', hσ', hc', hv', le_trans htop htop',
      fun v hv => (hag' v (le_trans hv htop)).trans (hagree v hv)⟩

/-! ## The assignment of the `M` variables -/

variable (n k : ℕ) (μ : ℕ → ℕ → ℕ)

/-- `M[c][i][v] ↦ (μ c i = v)`, decoding `x - 1 = c k (n+1) + i (n+1) + v`. -/
def tau0 (x : ℕ) : Bool :=
  decide (μ ((x - 1) / (k * (n + 1))) (((x - 1) % (k * (n + 1))) / (n + 1)) =
    ((x - 1) % (k * (n + 1))) % (n + 1))

variable {n k μ}

lemma mVar_natAbs (c i v : ℕ) : (mVar n k c i v).natAbs = 1 + c * (k * (n + 1)) + i * (n + 1) + v := by
  unfold mVar; rw [Int.natAbs_natCast]

lemma mVar_pos (c i v : ℕ) : 0 < 1 + c * (k * (n + 1)) + i * (n + 1) + v := by omega

lemma tau0_mVar {c i v : ℕ} (hi : i < k) (hv : v ≤ n) :
    tau0 n k μ (1 + c * (k * (n + 1)) + i * (n + 1) + v) = decide (μ c i = v) := by
  unfold tau0
  have hr : i * (n + 1) + v < k * (n + 1) := by
    calc i * (n + 1) + v < i * (n + 1) + (n + 1) := by omega
      _ = (i + 1) * (n + 1) := by ring
      _ ≤ k * (n + 1) := Nat.mul_le_mul_right _ hi
  have hK : 0 < k * (n + 1) := by
    have : 0 < k := by omega
    positivity
  have e1 : 1 + c * (k * (n + 1)) + i * (n + 1) + v - 1 = (i * (n + 1) + v) + k * (n + 1) * c := by
    ring_nf; omega
  have d1 : (i * (n + 1) + v) / (n + 1) = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have d2 : (i * (n + 1) + v) % (n + 1) = v := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [e1, Nat.add_mul_div_left _ _ hK, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hr,
    Nat.mod_eq_of_lt hr, zero_add, d1, d2]

lemma mVar_le {c i v : ℕ} (hc : c < 2 ^ k) (hi : i < k) (hv : v ≤ n) :
    1 + c * (k * (n + 1)) + i * (n + 1) + v ≤ 2 ^ k * (k * (n + 1)) := by
  have h1 : i * (n + 1) + v + 1 ≤ k * (n + 1) := by
    calc i * (n + 1) + v + 1 ≤ i * (n + 1) + (n + 1) := by omega
      _ = (i + 1) * (n + 1) := by ring
      _ ≤ k * (n + 1) := Nat.mul_le_mul_right _ hi
  have h2 : c * (k * (n + 1)) + k * (n + 1) ≤ 2 ^ k * (k * (n + 1)) := by
    calc c * (k * (n + 1)) + k * (n + 1) = (c + 1) * (k * (n + 1)) := by ring
      _ ≤ 2 ^ k * (k * (n + 1)) := Nat.mul_le_mul_right _ hc
  omega

/-- Truth of the literal `M[c][i][v]` under an assignment agreeing with `tau0` on the `M`
variables. -/
lemma lit_mVar {σ : ℕ → Bool} (hσ : ∀ x ≤ 2 ^ k * (k * (n + 1)), σ x = tau0 n k μ x)
    {c i v : ℕ} (hc : c < 2 ^ k) (hi : i < k) (hv : v ≤ n) :
    LitHolds σ (mVar n k c i v) ↔ μ c i = v := by
  have hpos := mVar_pos (n := n) (k := k) c i v
  rw [show mVar n k c i v = ((1 + c * (k * (n + 1)) + i * (n + 1) + v : ℕ) : Int) from rfl,
    litHolds_pos hpos, hσ _ (mVar_le hc hi hv), tau0_mVar hi hv]
  simp

lemma lit_neg_mVar {σ : ℕ → Bool} (hσ : ∀ x ≤ 2 ^ k * (k * (n + 1)), σ x = tau0 n k μ x)
    {c i v : ℕ} (hc : c < 2 ^ k) (hi : i < k) (hv : v ≤ n) :
    LitHolds σ (-(mVar n k c i v)) ↔ μ c i ≠ v := by
  have hpos := mVar_pos (n := n) (k := k) c i v
  rw [show mVar n k c i v = ((1 + c * (k * (n + 1)) + i * (n + 1) + v : ℕ) : Int) from rfl,
    litHolds_neg hpos, hσ _ (mVar_le hc hi hv), tau0_mVar hi hv]
  simp

lemma natAbs_mVar_le {c i v : ℕ} (hc : c < 2 ^ k) (hi : i < k) (hv : v ≤ n) :
    (mVar n k c i v).natAbs ≤ 2 ^ k * (k * (n + 1)) := by
  rw [mVar_natAbs]; exact mVar_le hc hi hv

lemma getD_eq_getElem_of_lt {α : Type*} {l : List α} {j : ℕ} (d : α) (hj : j < l.length) :
    l.getD j d = l[j] := (List.getElem_eq_getD (h := hj) d).symm

/-! ## Part 1: values and condition (i) -/

section Main

variable {n k : ℕ} {μ : ℕ → ℕ → ℕ}

theorem partValues_hold {σ : ℕ → Bool} (hσ : ∀ x ≤ 2 ^ k * (k * (n + 1)), σ x = tau0 n k μ x)
    (hμ : ∀ c < 2 ^ k, ∀ i < k, 1 ≤ μ c i ∧ μ c i ≤ n) (hI : ∀ c < 2 ^ k, ∃ i < k, μ c i = n) :
    ClausesHold σ (partValues n k) := by
  intro C hC
  simp only [partValues, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_singleton,
    List.mem_map] at hC
  obtain ⟨c, hc, hC⟩ := hC
  rcases hC with ⟨i, hi, hC⟩ | rfl
  · rcases hC with (rfl | ⟨⟨a, b⟩, hab, rfl⟩) | rfl
    · -- at least one value
      obtain ⟨h1, h2⟩ := hμ c hc i hi
      refine ⟨mVar n k c i (μ c i - 1 + 1), List.mem_map.2 ⟨μ c i - 1, List.mem_range.2 (by omega), rfl⟩, ?_⟩
      rw [lit_mVar hσ hc hi (by omega)]; omega
    · -- at most one value
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq,
        Prod.mk.injEq] at hab
      obtain ⟨a', ha', b', ⟨hb', hab'⟩, rfl, rfl⟩ := hab
      by_cases h : μ c i = a' + 1
      · refine ⟨-(mVar n k c i (b' + 1)), by simp, ?_⟩
        rw [lit_neg_mVar hσ hc hi (by omega)]; omega
      · refine ⟨-(mVar n k c i (a' + 1)), by simp, ?_⟩
        rw [lit_neg_mVar hσ hc hi (by omega)]; exact h
    · refine ⟨-(mVar n k c i 0), by simp, ?_⟩
      rw [lit_neg_mVar hσ hc hi (by omega)]
      have := (hμ c hc i hi).1; omega
  · obtain ⟨i, hi, hin⟩ := hI c hc
    exact ⟨mVar n k c i n, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩,
      (lit_mVar hσ hc hi le_rfl).2 hin⟩

/-! ## Part 2: the pair blocks -/

theorem pairBlock (hμ : ∀ c < 2 ^ k, ∀ i < k, 1 ≤ μ c i ∧ μ c i ≤ n)
    {c d : ℕ} (hcd : c < d) (hd : d < 2 ^ k)
    (hII : ∃ i < k, Nat.testBit c i ≠ Nat.testBit d i ∧ (μ c i + μ d i = n ∨ μ c i + μ d i = n + 1))
    (t : ℕ) (σ : ℕ → Bool) (hσ : ∀ x ≤ 2 ^ k * (k * (n + 1)), σ x = tau0 n k μ x)
    (ht : 2 ^ k * (k * (n + 1)) ≤ t) :
    ∃ σ', (∀ x ≤ 2 ^ k * (k * (n + 1)), σ' x = tau0 n k μ x) ∧ (∀ v ≤ t, σ' v = σ v) ∧
      t ≤ (pairClauses n k c d t).1 ∧ ClausesHold σ' (pairClauses n k c d t).2 ∧
      VarsLe (pairClauses n k c d t).1 (pairClauses n k c d t).2 := by
  have hc : c < 2 ^ k := by omega
  set diff := (List.range k).filter fun i => (Nat.testBit c i != Nat.testBit d i) with hdiff
  have hdiffk : ∀ j < diff.length, diff.getD j 0 < k := by
    intro j hj
    have hm : diff.getD j 0 ∈ diff := by
      rw [getD_eq_getElem_of_lt 0 hj]; exact List.getElem_mem hj
    rw [hdiff, List.mem_filter, List.mem_range] at hm
    exact hm.1
  set sepAt : ℕ → Bool := fun i => decide (μ c i + μ d i = n ∨ μ c i + μ d i = n + 1) with hsepAt
  set σ' : ℕ → Bool := fun v =>
    if t < v ∧ v ≤ t + diff.length then sepAt (diff.getD (v - t - 1) 0) else σ v with hσ'
  have hagree : ∀ v ≤ t, σ' v = σ v := fun v hv => by
    simp only [hσ']; rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]
  have hσ'M : ∀ x ≤ 2 ^ k * (k * (n + 1)), σ' x = tau0 n k μ x := fun x hx =>
    (hagree x (le_trans hx ht)).trans (hσ x hx)
  have he : ∀ j < diff.length, σ' (t + 1 + j) = sepAt (diff.getD j 0) := fun j hj => by
    simp only [hσ']; rw [ite_cond_eq_true _ _ (eq_true (by omega))]; congr 2; omega
  refine ⟨σ', hσ'M, hagree, by simp [pairClauses], ?_, ?_⟩
  · intro C hC
    simp only [pairClauses, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range,
      List.mem_map] at hC
    rcases hC with ⟨j, hj, a, ha, rfl⟩ | rfl
    · -- `e_j ∧ μ_{c,i} = a+1 → μ_{d,i} ∈ {n-a-1, n-a}`
      have hik := hdiffk j hj
      set i := diff.getD j 0
      by_cases hs : sepAt i = true
      · by_cases hca : μ c i = a + 1
        · obtain ⟨hd1, hd2⟩ := hμ d hd i hik
          simp only [hsepAt, decide_eq_true_eq] at hs
          refine ⟨mVar n k d i (μ d i), ?_, (lit_mVar hσ'M hd hik hd2).2 rfl⟩
          simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range]
          right
          refine ⟨μ d i, ⟨⟨μ d i - 1, by omega, by omega⟩, ?_⟩, rfl⟩
          simp only [Bool.or_eq_true, beq_iff_eq]
          omega
        · refine ⟨-(mVar n k c i (a + 1)), by simp, ?_⟩
          rw [lit_neg_mVar hσ'M hc hik (by omega)]; exact hca
      · refine ⟨-(((t + 1 + j : ℕ) : Int)), by simp, ?_⟩
        rw [litHolds_neg (by omega), he j hj]
        exact Bool.eq_false_iff.mpr hs
    · -- some `e_j`
      obtain ⟨i, hi, hbit, hsum⟩ := hII
      have hmem : i ∈ diff := by
        rw [hdiff, List.mem_filter, List.mem_range]
        exact ⟨hi, by simpa using hbit⟩
      obtain ⟨j, hj, hji⟩ := List.getElem_of_mem hmem
      refine ⟨((t + 1 + j : ℕ) : Int), List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩, ?_⟩
      rw [litHolds_pos (by omega), he j hj, getD_eq_getElem_of_lt 0 hj, hji]
      simpa [hsepAt] using hsum
  · have hfst : (pairClauses n k c d t).1 = t + diff.length := rfl
    rw [hfst]
    intro C hC l hl
    simp only [pairClauses, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range,
      List.mem_map] at hC
    rw [← hdiff] at hC
    rcases hC with ⟨j, hj, a, ha, rfl⟩ | rfl
    · have hik := hdiffk j hj
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_filter, List.mem_range,
        List.not_mem_nil, or_false] at hl
      rcases hl with (rfl | rfl) | ⟨b, ⟨⟨b', hb', rfl⟩, -⟩, rfl⟩
      · simp only [Int.natAbs_neg, Int.natAbs_natCast]; omega
      · rw [Int.natAbs_neg]
        exact le_trans (natAbs_mVar_le hc hik (by omega)) (le_trans ht (by omega))
      · exact le_trans (natAbs_mVar_le hd hik (by omega)) (le_trans ht (by omega))
    · simp only [List.mem_map, List.mem_range] at hl
      obtain ⟨j, hj, rfl⟩ := hl
      simp only [Int.natAbs_natCast]; omega

/-! ## Part 3: the totalizer -/

/-- The literals of `e` are exact counters: `σ(e[j]) ↔ j < T`. -/
def Exact (σ : ℕ → Bool) (e : List Int) (T : ℕ) : Prop :=
  T ≤ e.length ∧ ∀ j < e.length, (σ (e.getD j 0).natAbs = true ↔ j < T)

/-- The number of true literals of `e`. -/
def cnt (σ : ℕ → Bool) (e : List Int) : ℕ := (e.map fun l => if σ l.natAbs then 1 else 0).sum

lemma cnt_of_exact {σ : ℕ → Bool} : ∀ {e : List Int} {T : ℕ}, Exact σ e T → cnt σ e = T
  | [], T, h => by have := h.1; simp at this; subst this; rfl
  | l :: e, T, ⟨hT, h⟩ => by
    have h0 := h 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    unfold cnt
    simp only [List.map_cons, List.sum_cons]
    rcases Nat.eq_zero_or_pos T with rfl | hTpos
    · have hl : σ l.natAbs = false := by
        rcases hσ : σ l.natAbs with _ | _
        · rfl
        · exact absurd (h0.1 hσ) (by omega)
      have hrest : Exact σ e 0 := ⟨by omega, fun j hj => by
        have := h (j + 1) (by simp; omega)
        simp only [List.getD_cons_succ] at this
        rw [this]; omega⟩
      have h2 := cnt_of_exact hrest
      unfold cnt at h2
      rw [hl, h2]; simp
    · have hl : σ l.natAbs = true := h0.2 hTpos
      have hrest : Exact σ e (T - 1) := ⟨by simp at hT; omega, fun j hj => by
        have := h (j + 1) (by simp; omega)
        simp only [List.getD_cons_succ] at this
        rw [this]; omega⟩
      have h2 := cnt_of_exact hrest
      unfold cnt at h2
      rw [hl, h2]; simp; omega

lemma exact_congr {σ σ' : ℕ → Bool} {e : List Int} {T t : ℕ} (hv : ∀ l ∈ e, l.natAbs ≤ t)
    (hag : ∀ v ≤ t, σ' v = σ v) (h : Exact σ e T) : Exact σ' e T := by
  refine ⟨h.1, fun j hj => ?_⟩
  rw [hag _ (hv _ (by rw [getD_eq_getElem_of_lt 0 hj]; exact List.getElem_mem hj))]
  exact h.2 j hj

/-- The queue invariant of `itotLoop`. -/
def QInv (σ : ℕ → Bool) (top : ℕ) (q : List (List Int)) : Prop :=
  ∀ e ∈ q, (∀ l ∈ e, 0 < l ∧ l.natAbs ≤ top) ∧ ∃ T, Exact σ e T

def cntQ (σ : ℕ → Bool) (q : List (List Int)) : ℕ := (q.map (cnt σ)).sum

lemma litHolds_of_pos {σ : ℕ → Bool} {l : Int} (hl : 0 < l) : LitHolds σ l ↔ σ l.natAbs = true := by
  unfold LitHolds; constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩); exact h; omega
  · intro h; exact Or.inl ⟨hl, h⟩

lemma litHolds_neg_of_pos {σ : ℕ → Bool} {l : Int} (hl : 0 < l) :
    LitHolds σ (-l) ↔ σ l.natAbs = false := by
  unfold LitHolds; rw [Int.natAbs_neg]; constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩); omega; exact h
  · intro h; exact Or.inr ⟨by omega, h⟩

/-- One merge: the clauses of the node hold for the exact assignment of its outputs. -/
lemma merge_spec (σ : ℕ → Bool) (top : ℕ) (a b : List Int) (Ta Tb : ℕ)
    (ha : ∀ l ∈ a, 0 < l ∧ l.natAbs ≤ top) (hb : ∀ l ∈ b, 0 < l ∧ l.natAbs ≤ top)
    (hea : Exact σ a Ta) (heb : Exact σ b Tb) :
    let m := a.length + b.length
    let ov := (List.range m).map fun j => ((top + 1 + j : ℕ) : Int)
    let σ1 : ℕ → Bool := fun v => if top < v ∧ v ≤ top + m then decide (v - top - 1 < Ta + Tb) else σ v
    (∀ v ≤ top, σ1 v = σ v) ∧ ClausesHold σ1 (nodeClauses ov a b) ∧ VarsLe (top + m) (nodeClauses ov a b) ∧
      Exact σ1 ov (Ta + Tb) ∧ (∀ l ∈ ov, 0 < l ∧ l.natAbs ≤ top + m) := by
  intro m ov σ1
  have hag : ∀ v ≤ top, σ1 v = σ v := fun v hv => by
    simp only [σ1]; rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]
  have hov : ∀ j < m, ov.getD j 0 = ((top + 1 + j : ℕ) : Int) := fun j hj => by
    rw [getD_eq_getElem_of_lt 0 (by simp [ov]; omega)]; simp [ov]
  have hσov : ∀ j < m, σ1 (top + 1 + j) = decide (j < Ta + Tb) := fun j hj => by
    simp only [σ1]; rw [ite_cond_eq_true _ _ (eq_true (by omega))]; congr 2; omega
  have hlenov : ov.length = m := by simp [ov]
  have hea1 : Exact σ1 a Ta := exact_congr (fun l hl => (ha l hl).2) hag hea
  have heb1 : Exact σ1 b Tb := exact_congr (fun l hl => (hb l hl).2) hag heb
  have hapos : ∀ j < a.length, 0 < a.getD j 0 := fun j hj =>
    (ha _ (by rw [getD_eq_getElem_of_lt 0 hj]; exact List.getElem_mem hj)).1
  have hbpos : ∀ j < b.length, 0 < b.getD j 0 := fun j hj =>
    (hb _ (by rw [getD_eq_getElem_of_lt 0 hj]; exact List.getElem_mem hj)).1
  have hTa := hea.1
  have hTb := heb.1
  refine ⟨hag, ?_, ?_, ⟨by omega, fun j hj => ?_⟩, ?_⟩
  · intro C hC
    simp only [nodeClauses, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hC
    rcases hC with (⟨⟨x, y⟩, hxy, rfl⟩ | ⟨⟨x, y⟩, hxy, rfl⟩) | ⟨i, hi, j, hj, rfl⟩
    · obtain ⟨j, hj, hj'⟩ := List.getElem_of_mem hxy
      simp only [List.getElem_zip, Prod.mk.injEq] at hj'
      have hjb : j < b.length := by simp [List.length_zip] at hj; omega
      have hjm : j < m := by omega
      obtain ⟨rfl, rfl⟩ := hj'
      have hovj : ov[j] = ((top + 1 + j : ℕ) : Int) := by simp [ov]
      have hbjpos : 0 < b[j] := by have := hbpos j hjb; rwa [getD_eq_getElem_of_lt 0 hjb] at this
      by_cases hbj : σ1 (b[j]).natAbs = true
      · refine ⟨ov[j], List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
        rw [hovj, litHolds_pos (by omega), hσov j hjm]
        have := (heb1.2 j hjb).1 (by rw [getD_eq_getElem_of_lt 0 hjb]; exact hbj)
        rw [decide_eq_true_eq]; omega
      · refine ⟨-(b[j]), List.mem_cons_self, ?_⟩
        rw [litHolds_neg_of_pos hbjpos]
        exact Bool.eq_false_iff.mpr hbj
    · obtain ⟨j, hj, hj'⟩ := List.getElem_of_mem hxy
      simp only [List.getElem_zip, Prod.mk.injEq] at hj'
      have hja : j < a.length := by simp [List.length_zip] at hj; omega
      have hjm : j < m := by omega
      obtain ⟨rfl, rfl⟩ := hj'
      have hovj : ov[j] = ((top + 1 + j : ℕ) : Int) := by simp [ov]
      have hajpos : 0 < a[j] := by have := hapos j hja; rwa [getD_eq_getElem_of_lt 0 hja] at this
      by_cases haj : σ1 (a[j]).natAbs = true
      · refine ⟨ov[j], List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
        rw [hovj, litHolds_pos (by omega), hσov j hjm]
        have := (hea1.2 j hja).1 (by rw [getD_eq_getElem_of_lt 0 hja]; exact haj)
        rw [decide_eq_true_eq]; omega
      · refine ⟨-(a[j]), List.mem_cons_self, ?_⟩
        rw [litHolds_neg_of_pos hajpos]
        exact Bool.eq_false_iff.mpr haj
    · by_cases hai : σ1 (a.getD i 0).natAbs = true
      · by_cases hbj : σ1 (b.getD j 0).natAbs = true
        · refine ⟨ov.getD (i + j + 1) 0, by simp, ?_⟩
          rw [hov _ (by omega), litHolds_pos (by omega), hσov _ (by omega)]
          have h1 := (hea1.2 i hi).1 hai
          have h2 := (heb1.2 j hj).1 hbj
          rw [decide_eq_true_eq]; omega
        · refine ⟨-(b.getD j 0), by simp, ?_⟩
          rw [litHolds_neg_of_pos (hbpos j hj)]; exact Bool.eq_false_iff.mpr hbj
      · refine ⟨-(a.getD i 0), by simp, ?_⟩
        rw [litHolds_neg_of_pos (hapos i hi)]; exact Bool.eq_false_iff.mpr hai
  · intro C hC l hl
    simp only [nodeClauses, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hC
    rcases hC with (⟨⟨x, y⟩, hxy, rfl⟩ | ⟨⟨x, y⟩, hxy, rfl⟩) | ⟨i, hi, j, hj, rfl⟩
    · have hx := (List.of_mem_zip hxy).1
      have hy := (List.of_mem_zip hxy).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · rw [Int.natAbs_neg]; have := (hb x hx).2; omega
      · simp only [ov, List.mem_map, List.mem_range] at hy
        obtain ⟨j, hj, rfl⟩ := hy
        simp only [Int.natAbs_natCast]; omega
    · have hx := (List.of_mem_zip hxy).1
      have hy := (List.of_mem_zip hxy).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · rw [Int.natAbs_neg]; have := (ha x hx).2; omega
      · simp only [ov, List.mem_map, List.mem_range] at hy
        obtain ⟨j, hj, rfl⟩ := hy
        simp only [Int.natAbs_natCast]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · rw [Int.natAbs_neg]
        have := (ha (a.getD i 0) (by rw [getD_eq_getElem_of_lt 0 hi]; exact List.getElem_mem hi)).2
        omega
      · rw [Int.natAbs_neg]
        have := (hb (b.getD j 0) (by rw [getD_eq_getElem_of_lt 0 hj]; exact List.getElem_mem hj)).2
        omega
      · rw [hov _ (by omega)]; simp only [Int.natAbs_natCast]; omega
  · rw [hlenov] at hj
    rw [hov j hj, Int.natAbs_natCast, hσov j hj]
    simp
  · intro l hl
    simp only [ov, List.mem_map, List.mem_range] at hl
    obtain ⟨j, hj, rfl⟩ := hl
    simp only [Int.natAbs_natCast]; omega

/-- The totalizer loop: exact outputs at the root. -/
theorem itotLoop_spec : ∀ (fuel : ℕ) (q : List (List Int)) (top : ℕ) (acc : List (List Int))
    (σ : ℕ → Bool), q ≠ [] → q.length ≤ fuel + 1 → QInv σ top q →
    ClausesHold σ acc → VarsLe top acc →
    ∃ σ', (∀ v ≤ top, σ' v = σ v) ∧ top ≤ (itotLoop fuel q top acc).2.1 ∧
      ClausesHold σ' (itotLoop fuel q top acc).2.2 ∧
      VarsLe (itotLoop fuel q top acc).2.1 (itotLoop fuel q top acc).2.2 ∧
      (∀ l ∈ (itotLoop fuel q top acc).1, 0 < l ∧ l.natAbs ≤ (itotLoop fuel q top acc).2.1) ∧
      (itotLoop fuel q top acc).1.length = (q.map List.length).sum ∧
      Exact σ' (itotLoop fuel q top acc).1 (cntQ σ q)
  | 0, q, top, acc, σ, hne, hlen, hinv, hc, hv => by
    obtain ⟨e, rfl⟩ : ∃ e, q = [e] := by
      match q, hne, hlen with
      | [e], _, _ => exact ⟨e, rfl⟩
      | _ :: _ :: _, _, h => simp at h
    obtain ⟨he, T, hT⟩ := hinv e (by simp)
    refine ⟨σ, fun _ _ => rfl, le_rfl, hc, hv, he, by simp [itotLoop], ?_⟩
    simp only [itotLoop, List.headD_cons, cntQ, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rwa [cnt_of_exact hT]
  | fuel + 1, [], _, _, _, hne, _, _, _, _ => absurd rfl hne
  | fuel + 1, [e], top, acc, σ, _, _, hinv, hc, hv => by
    obtain ⟨he, T, hT⟩ := hinv e (by simp)
    refine ⟨σ, fun _ _ => rfl, le_rfl, hc, hv, he, by simp [itotLoop], ?_⟩
    simp only [itotLoop, cntQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rwa [cnt_of_exact hT]
  | fuel + 1, a :: b :: rest, top, acc, σ, _, hlen, hinv, hc, hv => by
    obtain ⟨ha, Ta, hTa⟩ := hinv a (by simp)
    obtain ⟨hb, Tb, hTb⟩ := hinv b (by simp)
    have hms := merge_spec σ top a b Ta Tb ha hb hTa hTb
    simp only at hms
    obtain ⟨hag, hcl, hvl, hex, hovb⟩ := hms
    set m := a.length + b.length
    set ov := (List.range m).map fun j => ((top + 1 + j : ℕ) : Int)
    set σ1 : ℕ → Bool := fun v => if top < v ∧ v ≤ top + m then decide (v - top - 1 < Ta + Tb) else σ v
    have hinv' : QInv σ1 (top + m) (rest ++ [ov]) := by
      intro e he'
      rcases List.mem_append.1 he' with he' | he'
      · obtain ⟨hel, T, hT⟩ := hinv e (by simp [he'])
        exact ⟨fun l hl => ⟨(hel l hl).1, by have := (hel l hl).2; omega⟩, T,
          exact_congr (fun l hl => (hel l hl).2) hag hT⟩
      · rw [List.mem_singleton] at he'; subst he'
        exact ⟨hovb, Ta + Tb, hex⟩
    have ih := itotLoop_spec fuel (rest ++ [ov]) (top + m) (acc ++ nodeClauses ov a b) σ1
      (by simp) (by simp at hlen ⊢; omega) hinv'
      (clausesHold_append.2 ⟨clausesHold_congr hv hag hc, hcl⟩)
      (varsLe_append.2 ⟨varsLe_mono hv (by omega), hvl⟩)
    obtain ⟨σ', hag', htop', hc', hv', hb', hlen', hex'⟩ := ih
    have hcntQ : cntQ σ1 (rest ++ [ov]) = cntQ σ (a :: b :: rest) := by
      have hrest : ∀ e ∈ rest, cnt σ1 e = cnt σ e := by
        intro e he'
        obtain ⟨hel, T, hT⟩ := hinv e (by simp [he'])
        rw [cnt_of_exact hT, cnt_of_exact (exact_congr (fun l hl => (hel l hl).2) hag hT)]
      have : (rest.map (cnt σ1)) = rest.map (cnt σ) := List.map_congr_left hrest
      simp only [cntQ, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, add_zero, this]
      rw [cnt_of_exact hex, cnt_of_exact hTa, cnt_of_exact hTb]
      ring
    have heq : itotLoop (fuel + 1) (a :: b :: rest) top acc =
        itotLoop fuel (rest ++ [ov]) (top + m) (acc ++ nodeClauses ov a b) := rfl
    rw [heq]
    refine ⟨σ', fun v hv0 => (hag' v (by omega)).trans (hag v hv0), by omega, hc', hv', hb', ?_, ?_⟩
    · rw [hlen']
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, add_zero, ov, List.length_map, List.length_range, m]
      ring
    · rw [← hcntQ]; exact hex'

lemma cntQ_singletons (σ : ℕ → Bool) : ∀ lits : List Int,
    cntQ σ (lits.map fun l => [l]) = cnt σ lits
  | [] => rfl
  | l :: ls => by
    have ih := cntQ_singletons σ ls
    unfold cntQ cnt at *
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero] at ih ⊢
    rw [ih]

lemma sum_length_singletons : ∀ lits : List Int, ((lits.map fun l => [l]).map List.length).sum = lits.length
  | [] => rfl
  | l :: ls => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [sum_length_singletons ls]; simp; ring

/-- `ITotalizer` on positive literals: the root outputs count the true literals exactly. -/
theorem itot_spec (σ : ℕ → Bool) (lits : List Int) (top : ℕ) (hne : lits ≠ [])
    (hlits : ∀ l ∈ lits, 0 < l ∧ l.natAbs ≤ top) :
    ∃ σ', (∀ v ≤ top, σ' v = σ v) ∧ top ≤ (itotUntruncated lits top).2.1 ∧
      ClausesHold σ' (itotUntruncated lits top).2.2 ∧
      VarsLe (itotUntruncated lits top).2.1 (itotUntruncated lits top).2.2 ∧
      (∀ l ∈ (itotUntruncated lits top).1, 0 < l ∧ l.natAbs ≤ (itotUntruncated lits top).2.1) ∧
      (itotUntruncated lits top).1.length = lits.length ∧
      Exact σ' (itotUntruncated lits top).1 (cnt σ lits) := by
  have hq : QInv σ top (lits.map fun l => [l]) := by
    rintro e he
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
    refine ⟨fun l' hl' => by rw [List.mem_singleton] at hl'; subst hl'; exact hlits _ hl,
      if σ l.natAbs then 1 else 0, by split_ifs <;> simp, fun j hj => ?_⟩
    simp only [List.length_singleton, Nat.lt_one_iff] at hj
    subst hj
    simp only [List.getD_cons_zero]
    split_ifs with h <;> simp [h]
  obtain ⟨σ', hag, htop, hc, hv, hb, hlen, hex⟩ :=
    itotLoop_spec lits.length (lits.map fun l => [l]) top [] σ (by simpa using hne) (by simp)
      hq (by intro C hC; simp at hC) (by intro C hC; simp at hC)
  refine ⟨σ', hag, htop, hc, hv, hb, ?_, ?_⟩
  · unfold itotUntruncated; rw [hlen, sum_length_singletons]
  · unfold itotUntruncated; rw [← cntQ_singletons]; exact hex

/-! ## Part 4: the lexicographic blocks -/

lemma getD_append_left' {α : Type*} (l1 l2 : List α) (d : α) {v : ℕ} (hv : v < l1.length) :
    (l1 ++ l2).getD v d = l1.getD v d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hv]

lemma getD_append_singleton' {α : Type*} (l : List α) (x d : α) : (l ++ [x]).getD l.length d = x := by
  simp [List.getD_eq_getElem?_getD]

/-- `N_v(μ_c) = |{i < k : μ_{c,i} = v}|`. -/
def cntVal (k : ℕ) (μ : ℕ → ℕ → ℕ) (c v : ℕ) : ℕ :=
  ((List.range k).map fun i => if μ c i = v then 1 else 0).sum

lemma cnt_mVars {σ : ℕ → Bool} (hσ : ∀ x ≤ 2 ^ k * (k * (n + 1)), σ x = tau0 n k μ x)
    {c w : ℕ} (hc : c < 2 ^ k) (hw : w ≤ n) :
    cnt σ ((List.range k).map fun i => mVar n k c i w) = cntVal k μ c w := by
  unfold cnt cntVal
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  simp only [Function.comp, mVar_natAbs, hσ _ (mVar_le hc hi hw), tau0_mVar hi hw]
  by_cases h : μ c i = w <;> simp [h]

/-- The totalizer fold of `lexClauses` (values `1, …, m`). -/
def totsState (n k c m top : ℕ) : ℕ × List (List Int) × List (List Int) :=
  (List.range m).foldl (fun st v =>
      let r := itotUntruncated ((List.range k).map fun i => mVar n k c i (v + 1)) st.1
      (r.2.1, st.2.1 ++ r.2.2, st.2.2 ++ [r.1])) (top, [], [])

lemma totsState_spec (hk : 1 ≤ k) {c : ℕ} (hc : c < 2 ^ k) (top : ℕ)
    (htop : 2 ^ k * (k * (n + 1)) ≤ top) (σ : ℕ → Bool)
    (hσ : ∀ x ≤ 2 ^ k * (k * (n + 1)), σ x = tau0 n k μ x) :
    ∀ m, m ≤ n → ∃ σ', (∀ x ≤ 2 ^ k * (k * (n + 1)), σ' x = tau0 n k μ x) ∧ (∀ v ≤ top, σ' v = σ v) ∧
      top ≤ (totsState n k c m top).1 ∧ ClausesHold σ' (totsState n k c m top).2.1 ∧
      VarsLe (totsState n k c m top).1 (totsState n k c m top).2.1 ∧
      (totsState n k c m top).2.2.length = m ∧
      ∀ v < m, Exact σ' ((totsState n k c m top).2.2.getD v []) (cntVal k μ c (v + 1)) ∧
        ((totsState n k c m top).2.2.getD v []).length = k ∧
        ∀ l ∈ (totsState n k c m top).2.2.getD v [], 0 < l ∧ l.natAbs ≤ (totsState n k c m top).1 := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨σ, hσ, fun _ _ => rfl, le_rfl, by intro C hC; simp [totsState] at hC,
      by intro C hC; simp [totsState] at hC, by simp [totsState], fun v hv => absurd hv (by omega)⟩
  | succ m ih =>
    intro hm
    obtain ⟨σm, hσm, hagm, htopm, hcm, hvm, hlenm, hexm⟩ := ih (by omega)
    set st := totsState n k c m top with hst
    set lits := (List.range k).map fun i => mVar n k c i (m + 1) with hlits
    have hlitsp : ∀ l ∈ lits, 0 < l ∧ l.natAbs ≤ st.1 := by
      intro l hl
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
      rw [List.mem_range] at hi
      refine ⟨by unfold mVar; omega, ?_⟩
      exact le_trans (natAbs_mVar_le hc hi (by omega)) (le_trans htop htopm)
    have hne : lits ≠ [] := by
      intro h; rw [hlits, List.map_eq_nil_iff, List.range_eq_nil] at h; omega
    obtain ⟨σ1, hag1, htop1, hc1, hv1, hb1, hlen1, hex1⟩ := itot_spec σm lits st.1 hne hlitsp
    have hstep : totsState n k c (m + 1) top =
        ((itotUntruncated lits st.1).2.1, st.2.1 ++ (itotUntruncated lits st.1).2.2,
          st.2.2 ++ [(itotUntruncated lits st.1).1]) := by
      simp only [totsState, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    rw [hstep]
    refine ⟨σ1, fun x hx => (hag1 x (le_trans hx (le_trans htop htopm))).trans (hσm x hx),
      fun v hv => (hag1 v (le_trans hv htopm)).trans (hagm v hv), le_trans htopm htop1,
      clausesHold_append.2 ⟨clausesHold_congr hvm hag1 hcm, hc1⟩,
      varsLe_append.2 ⟨varsLe_mono hvm htop1, hv1⟩, by simp [hlenm], fun v hv => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | hveq
    · obtain ⟨hex, hl, hb⟩ := hexm v hv
      have hg : (st.2.2 ++ [(itotUntruncated lits st.1).1]).getD v [] = st.2.2.getD v [] :=
        getD_append_left' _ _ _ (by omega)
      rw [hg]
      exact ⟨exact_congr (fun l hl' => (hb l hl').2) hag1 hex, hl,
        fun l hl' => ⟨(hb l hl').1, le_trans (hb l hl').2 htop1⟩⟩
    · rw [hveq]
      have hg : (st.2.2 ++ [(itotUntruncated lits st.1).1]).getD m [] =
          (itotUntruncated lits st.1).1 := by
        rw [← hlenm]; exact getD_append_singleton' _ _ _
      rw [hg]
      refine ⟨?_, by rw [hlen1, hlits]; simp, hb1⟩
      rw [← cnt_mVars hσm hc (by omega)]
      exact hex1

/-- The prefix fold of `lexClauses`. -/
def lexState (k : ℕ) (s : List ℕ) (rhs : List (List Int)) (m : ℕ) : List Int × List (List Int) :=
  (List.range m).foldl (fun st v =>
      let cv := s.count (v + 1)
      let r := rhs.getD v []
      let cl := if cv + 1 ≤ k then [st.1.map (fun p => -p) ++ [-(r.getD cv 0)]] else []
      let pre := if cv = 0 then st.1 else st.1 ++ [r.getD (cv - 1) 0]
      (pre, st.2 ++ cl)) ([], [])

lemma lexState_spec {s : List ℕ} {c : ℕ} (σ : ℕ → Bool) (rhs : List (List Int)) (T : ℕ)
    (hcount : ∀ v, s.count v ≤ k)
    (hlex : ∀ v < n - 1, (∀ u < v, cntVal k μ c (u + 1) = s.count (u + 1)) →
      cntVal k μ c (v + 1) ≤ s.count (v + 1))
    (hrhs : ∀ v < n - 1, Exact σ (rhs.getD v []) (cntVal k μ c (v + 1)) ∧
      (rhs.getD v []).length = k ∧ ∀ l ∈ rhs.getD v [], 0 < l ∧ l.natAbs ≤ T) :
    ∀ m, m ≤ n - 1 → ClausesHold σ (lexState k s rhs m).2 ∧ VarsLe T (lexState k s rhs m).2 ∧
      (∀ l ∈ (lexState k s rhs m).1, 0 < l ∧ l.natAbs ≤ T) ∧
      ((∀ l ∈ (lexState k s rhs m).1, σ l.natAbs = true) →
        ∀ u < m, cntVal k μ c (u + 1) = s.count (u + 1)) := by
  intro m
  induction m with
  | zero => intro _; simp [lexState, ClausesHold, VarsLe]
  | succ m ih =>
    intro hm
    obtain ⟨hcl, hvl, hpre, hinv⟩ := ih (by omega)
    obtain ⟨hex, hlen, hb⟩ := hrhs m (by omega)
    set st := lexState k s rhs m with hst
    set cv := s.count (m + 1) with hcv
    set r := rhs.getD m [] with hr
    have hstep : lexState k s rhs (m + 1) =
        (if cv = 0 then st.1 else st.1 ++ [r.getD (cv - 1) 0],
          st.2 ++ (if cv + 1 ≤ k then [st.1.map (fun p => -p) ++ [-(r.getD cv 0)]] else [])) := by
      simp only [lexState, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    have hfst : (lexState k s rhs (m + 1)).1 = if cv = 0 then st.1 else st.1 ++ [r.getD (cv - 1) 0] := by
      rw [hstep]
    have hsnd : (lexState k s rhs (m + 1)).2 =
        st.2 ++ (if cv + 1 ≤ k then [st.1.map (fun p => -p) ++ [-(r.getD cv 0)]] else []) := by
      rw [hstep]
    have hrpos : ∀ j < r.length, 0 < r.getD j 0 ∧ (r.getD j 0).natAbs ≤ T := fun j hj =>
      hb _ (by rw [getD_eq_getElem_of_lt 0 hj]; exact List.getElem_mem hj)
    have hpre' : ∀ l ∈ (lexState k s rhs (m + 1)).1, l ∈ st.1 ∨ (cv ≠ 0 ∧ l = r.getD (cv - 1) 0) := by
      intro l hl
      rw [hfst] at hl
      by_cases h0 : cv = 0
      · rw [if_pos h0] at hl; exact Or.inl hl
      · rw [if_neg h0, List.mem_append, List.mem_singleton] at hl
        rcases hl with hl | hl
        · exact Or.inl hl
        · exact Or.inr ⟨h0, hl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsnd]
      apply clausesHold_append.2 ⟨hcl, ?_⟩
      by_cases hk' : cv + 1 ≤ k
      · rw [if_pos hk']
        intro C hC
        rw [List.mem_singleton] at hC
        subst hC
        by_cases hall : ∀ l ∈ st.1, σ l.natAbs = true
        · have heq := hinv hall
          have hle := hlex m (by omega) heq
          refine ⟨-(r.getD cv 0), by simp, ?_⟩
          rw [litHolds_neg_of_pos (hrpos cv (by omega)).1]
          have := hex.2 cv (by omega)
          rcases h : σ (r.getD cv 0).natAbs with _ | _
          · rfl
          · exact absurd (this.1 h) (by omega)
        · push Not at hall
          obtain ⟨l, hl, hlf⟩ := hall
          refine ⟨-l, by simp [hl], ?_⟩
          rw [litHolds_neg_of_pos (hpre l hl).1]
          simpa using hlf
      · rw [if_neg hk']; intro C hC; simp at hC
    · rw [hsnd]
      apply varsLe_append.2 ⟨hvl, ?_⟩
      by_cases hk' : cv + 1 ≤ k
      · rw [if_pos hk']
        intro C hC l hl
        rw [List.mem_singleton] at hC
        subst hC
        simp only [List.mem_append, List.mem_map, List.mem_singleton] at hl
        rcases hl with ⟨p, hp, rfl⟩ | rfl
        · rw [Int.natAbs_neg]; exact (hpre p hp).2
        · rw [Int.natAbs_neg]; exact (hrpos cv (by omega)).2
      · rw [if_neg hk']; intro C hC; simp at hC
    · intro l hl
      rcases hpre' l hl with hl | ⟨h0, rfl⟩
      · exact hpre l hl
      · exact hrpos (cv - 1) (by have := hcount (m + 1); omega)
    · intro hall u hu
      have hall' : ∀ l ∈ st.1, σ l.natAbs = true := by
        intro l hl; apply hall; rw [hfst]; split_ifs <;> simp [hl]
      have heq := hinv hall'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
      · exact heq u hu
      · have hle := hlex u (by omega) heq
        by_cases h0 : cv = 0
        · rw [← hcv]; omega
        · have hlit : σ (r.getD (cv - 1) 0).natAbs = true := by
            apply hall; rw [hfst, if_neg h0]; simp
          have := (hex.2 (cv - 1) (by have := hcount (u + 1); omega)).1 hlit
          rw [← hcv] at hle ⊢
          omega

theorem lexBlock (hk : 1 ≤ k) {s : List ℕ} (hcount : ∀ v, s.count v ≤ k) {c : ℕ} (hc : c < 2 ^ k)
    (hlex : ∀ v < n - 1, (∀ u < v, cntVal k μ c (u + 1) = s.count (u + 1)) →
      cntVal k μ c (v + 1) ≤ s.count (v + 1))
    (t : ℕ) (σ : ℕ → Bool) (hσ : ∀ x ≤ 2 ^ k * (k * (n + 1)), σ x = tau0 n k μ x)
    (ht : 2 ^ k * (k * (n + 1)) ≤ t) :
    ∃ σ', (∀ x ≤ 2 ^ k * (k * (n + 1)), σ' x = tau0 n k μ x) ∧ (∀ v ≤ t, σ' v = σ v) ∧
      t ≤ (lexClauses n k s c t).1 ∧ ClausesHold σ' (lexClauses n k s c t).2 ∧
      VarsLe (lexClauses n k s c t).1 (lexClauses n k s c t).2 := by
  have heq : lexClauses n k s c t = ((totsState n k c (n - 1) t).1,
      (totsState n k c (n - 1) t).2.1 ++ (lexState k s (totsState n k c (n - 1) t).2.2 (n - 1)).2) := rfl
  rw [heq]
  obtain ⟨σ', hσ', hag, htop, hcl, hvl, hlen, hex⟩ := totsState_spec hk hc t ht σ hσ (n - 1) (by omega)
  obtain ⟨hcl2, hvl2, -, -⟩ := lexState_spec (μ := μ) (c := c) (n := n) σ'
    (totsState n k c (n - 1) t).2.2 (totsState n k c (n - 1) t).1 hcount hlex
    (fun v hv => hex v hv) (n - 1) le_rfl
  exact ⟨σ', hσ', hag, htop, clausesHold_append.2 ⟨hcl, hcl2⟩, varsLe_append.2 ⟨hvl, hvl2⟩⟩

/-! ## The encoding is satisfiable for good `μ` -/

theorem goodboxCnf_sat (hk : 1 ≤ k) (s : List ℕ) (fix : List (ℕ × ℕ × ℕ))
    (hμ : ∀ c < 2 ^ k, ∀ i < k, 1 ≤ μ c i ∧ μ c i ≤ n)
    (hI : ∀ c < 2 ^ k, ∃ i < k, μ c i = n)
    (hII : ∀ c d, c < d → d < 2 ^ k → ∃ i < k, Nat.testBit c i ≠ Nat.testBit d i ∧
      (μ c i + μ d i = n ∨ μ c i + μ d i = n + 1))
    (hs : ∀ i < k, μ 0 i = s.getD i 0)
    (hcount : ∀ v, s.count v ≤ k)
    (hfix : ∀ u ∈ fix, u.1 < 2 ^ k ∧ u.2.1 < k ∧ u.2.2 ≤ n ∧ μ u.1 u.2.1 = u.2.2)
    (hlex : ∀ c, 1 ≤ c → c < 2 ^ k → ∀ v < n - 1,
      (∀ u < v, cntVal k μ c (u + 1) = s.count (u + 1)) → cntVal k μ c (v + 1) ≤ s.count (v + 1)) :
    (goodboxCnf n k s fix).Satisfiable := by
  set top0 := 2 ^ k * (k * (n + 1)) with htop0
  have hσ0 : ∀ x ≤ top0, tau0 n k μ x = tau0 n k μ x := fun _ _ => rfl
  have h2pos : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
  -- the pairs
  have hpp : partPairs n k top0 = (classPairs k).foldl
      (fun st b => ((pairClauses n k b.1 b.2 st.1).1, st.2 ++ (pairClauses n k b.1 b.2 st.1).2))
      (top0, []) := rfl
  obtain ⟨σ1, hσ1, hc1, hv1, htop1, hag1⟩ :=
    foldl_blocks (fun b t => pairClauses n k b.1 b.2 t)
      (fun σ => ∀ x ≤ top0, σ x = tau0 n k μ x) top0 (classPairs k)
      (by
        intro b hb t σ hσ ht
        simp only [classPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
          decide_eq_true_eq] at hb
        obtain ⟨c, hc, d, ⟨hd, hcd⟩, rfl⟩ := hb
        exact pairBlock hμ hcd hd (hII c d hcd hd) t σ hσ ht)
      top0 [] (tau0 n k μ) hσ0 le_rfl (by intro C hC; simp at hC) (by intro C hC; simp at hC)
  rw [← hpp] at hc1 hv1 htop1
  -- the lexicographic blocks
  set p2 := partPairs n k top0 with hp2
  have hp5 : ((List.range (2 ^ k - 1)).foldl (fun st c =>
      let r := lexClauses n k s (c + 1) st.1
      (r.1, st.2 ++ r.2)) (p2.1, [])) = (List.range (2 ^ k - 1)).foldl
      (fun st b => ((lexClauses n k s (b + 1) st.1).1, st.2 ++ (lexClauses n k s (b + 1) st.1).2))
      (p2.1, []) := rfl
  obtain ⟨σ2, hσ2, hc2, hv2, htop2, hag2⟩ :=
    foldl_blocks (fun b t => lexClauses n k s (b + 1) t)
      (fun σ => ∀ x ≤ top0, σ x = tau0 n k μ x) top0 (List.range (2 ^ k - 1))
      (by
        intro b hb t σ hσ ht
        rw [List.mem_range] at hb
        exact lexBlock hk hcount (by omega) (hlex (b + 1) (by omega) (by omega)) t σ hσ ht)
      p2.1 [] σ1 hσ1 htop1 (by intro C hC; simp at hC) (by intro C hC; simp at hC)
  refine ⟨σ2, ?_⟩
  intro C hC
  simp only [goodboxCnf] at hC
  rw [← hp2, hp5] at hC
  simp only [List.mem_append] at hC
  rcases hC with (((hC | hC) | hC) | hC) | hC
  · exact partValues_hold hσ2 hμ hI C hC
  · exact clausesHold_congr hv1 hag2 hc1 C hC
  · simp only [List.mem_map, List.mem_range] at hC
    obtain ⟨i, hi, rfl⟩ := hC
    have hsi : s.getD i 0 ≤ n := by rw [← hs i hi]; exact (hμ 0 h2pos i hi).2
    exact ⟨_, List.mem_singleton_self _, (lit_mVar hσ2 h2pos hi hsi).2 (hs i hi)⟩
  · simp only [List.mem_map] at hC
    obtain ⟨u, hu, rfl⟩ := hC
    obtain ⟨h1, h2, h3, h4⟩ := hfix u hu
    exact ⟨_, List.mem_singleton_self _, (lit_mVar hσ2 h1 h2 h3).2 h4⟩
  · exact hc2 C hC

end Main

end CapsetPaper.Shannon.Goodbox
