module

public import CapsetPaper.PartIII.Stars.ChainIter

/-!
# `f_n(1) = r_n`: Zhu's expansion count equals the binary partition count

Text before Theorem 9.17: "Zhu's proof shows `f_n(1) = r_n`", where `r_n` (`zhuR n`) is the number of
partitions of `2(n-1)` into powers of two.

Proof. Let `b(m)` (`binCount m`) be the number of partitions of `m` into powers of two, so
`r_n = b(2(n-1))`. Removing a `1` gives `b(2k+1) = b(2k)`; splitting into partitions with a `1` and
without a `1` (whose parts divide by `2`) gives `b(2(k+1)) = b(2k+1) + b(k+1) = b(2k) + b(k+1)`,
so `r_{n+1} = r_n + b(n)` (`zhuR_succ`). For `m, a ≥ 1`, let `d(m, a)` (`bigCount m a`) be the
number of partitions of `m` into powers of two whose largest part has multiplicity at least `a`.
Then `d(m, 1) = b(m)`, `d(m, m) = 1`, `d(m, a) = 0` for `a > m`, and for `1 ≤ a < m`, splitting `a`
copies of the largest part `2^e` into `2a` copies of `2^{e-1}` gives `d(m, a) = d(m, a+1) + d(m, 2a)`
(`bigCount_rec`). By induction on `n - a`, `f_{n+1}(a) = f_n(a) + d(n, a)` (`zhuF_succ`), and
setting `a = 1` gives `f_n(1) = r_n` (`fact_zhuF_one`).
-/

@[expose] public section

namespace CapsetPaper.Shannon

open Multiset

/-- Partitions of `m` into powers of two. -/
abbrev BinPart (m : ℕ) : Type := {p : Nat.Partition m // ∀ i ∈ p.parts, ∃ e : ℕ, i = 2 ^ e}

/-- The number of partitions of `m` into powers of two. -/
noncomputable def binCount (m : ℕ) : ℕ := Nat.card (BinPart m)

theorem zhuR_eq_binCount (n : ℕ) : zhuR n = binCount (2 * (n - 1)) := rfl

theorem binPart_ext {m : ℕ} {p q : BinPart m} (h : p.1.parts = q.1.parts) : p = q := by
  apply Subtype.ext
  apply Nat.Partition.ext
  exact h

theorem sum_even_of_no_one {m : ℕ} (p : BinPart m) (h1 : 1 ∉ p.1.parts) : 2 ∣ m := by
  rw [← p.1.parts_sum]
  have hdiv : ∀ i ∈ p.1.parts, 2 ∣ i := by
    intro i hi
    obtain ⟨e, rfl⟩ := p.2 i hi
    cases e with
    | zero => exact absurd hi h1
    | succ e => exact ⟨2 ^ e, by rw [pow_succ, mul_comm]⟩
  exact Multiset.dvd_sum hdiv

theorem one_mem_of_odd {k : ℕ} (p : BinPart (2 * k + 1)) : 1 ∈ p.1.parts := by
  by_contra h1
  have := sum_even_of_no_one p h1
  omega

theorem binCount_zero : binCount 0 = 1 := by
  have hne : Nonempty (BinPart 0) :=
    ⟨⟨⟨0, fun hi => absurd hi (Multiset.notMem_zero _), rfl⟩,
      fun _ hi => absurd hi (Multiset.notMem_zero _)⟩⟩
  have hsub : Subsingleton (BinPart 0) := by
    refine ⟨fun p q => binPart_ext ?_⟩
    have hz : ∀ r : BinPart 0, r.1.parts = 0 := by
      intro r
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro i hi
      have hpos : 0 < i := r.1.parts_pos hi
      have hle : i ≤ r.1.parts.sum := Multiset.le_sum_of_mem hi
      rw [r.1.parts_sum] at hle
      omega
    rw [hz p, hz q]
  exact Nat.card_unique

theorem mem_erase_of_mem {s : Multiset ℕ} {a b : ℕ} (h : b ∈ s.erase a) : b ∈ s :=
  Multiset.mem_of_le (Multiset.erase_le a s) h

/-- Removing a `1` from a binary partition of `m + 1` that contains `1`. -/
def dropOne {m : ℕ} (p : BinPart (m + 1)) (h1 : 1 ∈ p.1.parts) : BinPart m :=
  ⟨⟨p.1.parts.erase 1,
    fun hi => p.1.parts_pos (mem_erase_of_mem hi),
    by
      have h := congrArg Multiset.sum (Multiset.cons_erase h1)
      rw [Multiset.sum_cons, p.1.parts_sum] at h
      omega⟩,
    fun _ hi => p.2 _ (mem_erase_of_mem hi)⟩

/-- Adding a `1` to a binary partition of `m`. -/
def addOne {m : ℕ} (p : BinPart m) : BinPart (m + 1) :=
  ⟨⟨1 ::ₘ p.1.parts,
    fun hi => by
      rcases Multiset.mem_cons.mp hi with rfl | hi
      · norm_num
      · exact p.1.parts_pos hi,
    by rw [Multiset.sum_cons, p.1.parts_sum]; omega⟩,
    fun i hi => by
      rcases Multiset.mem_cons.mp hi with rfl | hi
      · exact ⟨0, rfl⟩
      · exact p.2 i hi⟩

theorem binCount_odd (k : ℕ) : binCount (2 * k + 1) = binCount (2 * k) := by
  apply Nat.card_congr
  refine
    { toFun := fun p => dropOne p (one_mem_of_odd p)
      invFun := fun q => addOne q
      left_inv := fun p => binPart_ext (Multiset.cons_erase (one_mem_of_odd p))
      right_inv := fun q => binPart_ext (Multiset.erase_cons_head 1 q.1.parts) }

/-- Halving every part of a binary partition of `2m` that contains no `1`. -/
def halfParts {m : ℕ} (p : BinPart (2 * m)) (h1 : 1 ∉ p.1.parts) : BinPart m :=
  ⟨⟨p.1.parts.map (· / 2),
    fun hi => by
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hi
      obtain ⟨e, rfl⟩ := p.2 j hj
      cases e with
      | zero => exact absurd hj h1
      | succ e =>
        rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
        exact Nat.two_pow_pos e,
    by
      have heq : (p.1.parts.map (· / 2)).map (2 * ·) = p.1.parts := by
        rw [Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id p.1.parts]
        refine Multiset.map_congr rfl fun i hi => ?_
        obtain ⟨e, rfl⟩ := p.2 i hi
        cases e with
        | zero => exact absurd hi h1
        | succ e =>
          simp only [Function.comp_apply, id_eq]
          rw [pow_succ, Nat.mul_div_cancel _ (by norm_num), mul_comm]
      have hs := congrArg Multiset.sum heq
      rw [p.1.parts_sum] at hs
      have hm : ((p.1.parts.map (· / 2)).map (fun x => 2 * x)).sum =
          2 * (p.1.parts.map (· / 2)).sum := by
        simpa using Multiset.sum_map_mul_left (s := p.1.parts.map (· / 2)) (a := 2) (f := id)
      rw [hm] at hs
      omega⟩,
    fun i hi => by
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hi
      obtain ⟨e, rfl⟩ := p.2 j hj
      cases e with
      | zero => exact absurd hj h1
      | succ e =>
        exact ⟨e, by rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]⟩⟩

/-- Doubling every part of a binary partition of `m`. -/
def doubleParts {m : ℕ} (p : BinPart m) : BinPart (2 * m) :=
  ⟨⟨p.1.parts.map (2 * ·),
    fun hi => by
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hi
      have := p.1.parts_pos hj
      omega,
    by
      have hm : (p.1.parts.map (fun x => 2 * x)).sum = 2 * p.1.parts.sum := by
        simpa using Multiset.sum_map_mul_left (s := p.1.parts) (a := 2) (f := id)
      rw [hm, p.1.parts_sum]⟩,
    fun i hi => by
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hi
      obtain ⟨e, rfl⟩ := p.2 j hj
      exact ⟨e + 1, by rw [pow_succ, mul_comm]⟩⟩

theorem one_notMem_doubleParts {m : ℕ} (p : BinPart m) : 1 ∉ (doubleParts p).1.parts := by
  intro h
  obtain ⟨i, hi, h2⟩ := Multiset.mem_map.mp h
  have := p.1.parts_pos hi
  omega

theorem binCount_even_succ (k : ℕ) :
    binCount (2 * (k + 1)) = binCount (2 * k + 1) + binCount (k + 1) := by
  classical
  have e : BinPart (2 * (k + 1)) ≃ BinPart (2 * k + 1) ⊕ BinPart (k + 1) :=
    { toFun := fun p =>
        if h : 1 ∈ p.1.parts then Sum.inl (dropOne p h) else Sum.inr (halfParts p h)
      invFun := fun s =>
        match s with
        | Sum.inl q => addOne q
        | Sum.inr q => doubleParts q
      left_inv := fun p => by
        by_cases h : 1 ∈ p.1.parts
        · simp only [h, ↓reduceDIte]
          exact binPart_ext (Multiset.cons_erase h)
        · simp only [h, ↓reduceDIte]
          apply binPart_ext
          show (p.1.parts.map (· / 2)).map (2 * ·) = p.1.parts
          rw [Multiset.map_map]
          conv_rhs => rw [← Multiset.map_id p.1.parts]
          refine Multiset.map_congr rfl fun i hi => ?_
          obtain ⟨e, rfl⟩ := p.2 i hi
          cases e with
          | zero => exact absurd hi h
          | succ e =>
            simp only [Function.comp_apply, id_eq]
            rw [pow_succ, Nat.mul_div_cancel _ (by norm_num), mul_comm]
      right_inv := fun s => by
        rcases s with q | q
        · have h1 : 1 ∈ (addOne q).1.parts := Multiset.mem_cons_self 1 _
          simp only [h1, ↓reduceDIte]
          congr 1
          exact binPart_ext (Multiset.erase_cons_head 1 q.1.parts)
        · have h1 : 1 ∉ (doubleParts q).1.parts := one_notMem_doubleParts q
          simp only [h1, ↓reduceDIte]
          congr 1
          apply binPart_ext
          show (q.1.parts.map (2 * ·)).map (· / 2) = q.1.parts
          rw [Multiset.map_map]
          conv_rhs => rw [← Multiset.map_id q.1.parts]
          refine Multiset.map_congr rfl fun i _ => ?_
          simp only [Function.comp_apply, id_eq]
          omega }
  unfold binCount
  rw [Nat.card_congr e, Nat.card_sum]

theorem zhuR_succ {n : ℕ} (hn : 1 ≤ n) : zhuR (n + 1) = zhuR n + binCount n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change binCount (2 * (k + 1)) = binCount (2 * k) + binCount (k + 1)
  rw [binCount_even_succ, binCount_odd]

/-! ## Binary partitions whose largest part has multiplicity at least `a` -/

/-- Binary partitions of `m` whose largest part has multiplicity at least `a`. -/
abbrev BigPart (m a : ℕ) : Type :=
  {p : BinPart m // ∃ e : ℕ, (∀ i ∈ p.1.parts, i ≤ 2 ^ e) ∧ a ≤ p.1.parts.count (2 ^ e)}

/-- Binary partitions of `m` whose largest part has multiplicity exactly `a`. -/
abbrev ExactPart (m a : ℕ) : Type :=
  {p : BinPart m // ∃ e : ℕ, (∀ i ∈ p.1.parts, i ≤ 2 ^ e) ∧ p.1.parts.count (2 ^ e) = a}

noncomputable def bigCount (m a : ℕ) : ℕ := Nat.card (BigPart m a)

theorem pow_two_inj {e e' : ℕ} (h : (2 : ℕ) ^ e = 2 ^ e') : e = e' :=
  Nat.pow_right_injective (by norm_num) h

/-- The exponent of the largest part is unique when its multiplicity is at least `1`. -/
theorem max_exp_unique {m : ℕ} (p : BinPart m) {e e' : ℕ}
    (he : ∀ i ∈ p.1.parts, i ≤ 2 ^ e) (hc : 1 ≤ p.1.parts.count (2 ^ e))
    (he' : ∀ i ∈ p.1.parts, i ≤ 2 ^ e') (hc' : 1 ≤ p.1.parts.count (2 ^ e')) : e = e' := by
  have hm1 : 2 ^ e ∈ p.1.parts := Multiset.count_pos.mp (by omega)
  have hm2 : 2 ^ e' ∈ p.1.parts := Multiset.count_pos.mp (by omega)
  exact pow_two_inj (le_antisymm (he' _ hm1) (he _ hm2))

theorem exists_max_part {m : ℕ} (hm : 1 ≤ m) (p : BinPart m) :
    ∃ e : ℕ, (∀ i ∈ p.1.parts, i ≤ 2 ^ e) ∧ 1 ≤ p.1.parts.count (2 ^ e) := by
  have hne : p.1.parts ≠ 0 := by
    intro h
    have := p.1.parts_sum
    rw [h, Multiset.sum_zero] at this
    omega
  have hne' : p.1.parts.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
  let M := p.1.parts.toFinset.max' hne'
  have hM : M ∈ p.1.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ hne')
  obtain ⟨e, he⟩ := p.2 M hM
  refine ⟨e, fun i hi => ?_, ?_⟩
  · rw [← he]
    exact Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hi)
  · rw [← he]
    exact Multiset.count_pos.mpr hM

theorem bigCount_one {m : ℕ} (hm : 1 ≤ m) : bigCount m 1 = binCount m := by
  apply Nat.card_congr
  refine
    { toFun := fun p => p.1
      invFun := fun p => ⟨p, exists_max_part hm p⟩
      left_inv := fun p => rfl
      right_inv := fun p => rfl }

theorem mul_pow_le_of_count {m a e : ℕ} (p : BinPart m) (hc : a ≤ p.1.parts.count (2 ^ e)) :
    a * 2 ^ e ≤ m := by
  have hle : Multiset.replicate a (2 ^ e) ≤ p.1.parts :=
    Multiset.le_count_iff_replicate_le.mp hc
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hle
  have hs := congrArg Multiset.sum hu
  rw [p.1.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
  omega

theorem bigCount_of_gt {m a : ℕ} (h : m < a) : bigCount m a = 0 := by
  have : IsEmpty (BigPart m a) := by
    refine ⟨fun x => ?_⟩
    rcases x with ⟨p, e, -, hc⟩
    have h1 := mul_pow_le_of_count p hc
    have h2 : 1 ≤ 2 ^ e := Nat.two_pow_pos e
    have : a ≤ a * 2 ^ e := Nat.le_mul_of_pos_right a (by omega)
    omega
  exact Nat.card_of_isEmpty

theorem bigCount_self {m : ℕ} (hm : 1 ≤ m) : bigCount m m = 1 := by
  let p0 : BinPart m :=
    ⟨⟨Multiset.replicate m 1,
      fun hi => by rw [Multiset.eq_of_mem_replicate hi]; norm_num,
      by rw [Multiset.sum_replicate, smul_eq_mul, mul_one]⟩,
      fun i hi => ⟨0, Multiset.eq_of_mem_replicate hi⟩⟩
  have hne : Nonempty (BigPart m m) :=
    ⟨⟨p0, 0, fun i hi => by rw [Multiset.eq_of_mem_replicate hi]; norm_num,
      by show m ≤ (Multiset.replicate m 1).count 1; rw [Multiset.count_replicate_self]⟩⟩
  have hsub : Subsingleton (BigPart m m) := by
    refine ⟨fun p q => Subtype.ext (binPart_ext ?_)⟩
    have hrep : ∀ r : BigPart m m, r.1.1.parts = Multiset.replicate m 1 := by
      rintro ⟨r, e, -, hc⟩
      have h1 := mul_pow_le_of_count r hc
      have he0 : e = 0 := by
        cases e with
        | zero => rfl
        | succ e =>
          have : 2 ≤ 2 ^ (e + 1) := by
            rw [pow_succ]
            have := Nat.two_pow_pos e
            omega
          have : 2 * m ≤ m * 2 ^ (e + 1) := by nlinarith
          omega
      subst he0
      have hle : Multiset.replicate m 1 ≤ r.1.parts :=
        Multiset.le_count_iff_replicate_le.mp (by simpa using hc)
      obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hle
      have hs := congrArg Multiset.sum hu
      rw [r.1.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
      have hu0 : u = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro i hi
        have hpos : 0 < i := r.1.parts_pos (by rw [hu]; exact Multiset.mem_add.mpr (Or.inr hi))
        have hle' : i ≤ u.sum := Multiset.le_sum_of_mem hi
        omega
      rw [hu, hu0, add_zero]
    rw [hrep p, hrep q]
  exact Nat.card_unique

/-- Splitting `a` copies of the largest part `2^e` into `2a` copies of `2^{e-1}`. -/
noncomputable def splitMax {m a : ℕ} (ham : a < m) (p : ExactPart m a) : BigPart m (2 * a) := by
  classical
  let e := Classical.choose p.2
  have he : (∀ i ∈ p.1.1.parts, i ≤ 2 ^ e) ∧ p.1.1.parts.count (2 ^ e) = a :=
    Classical.choose_spec p.2
  have he_pos : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    have hall : ∀ i ∈ p.1.1.parts, i = 1 := fun i hi => by
      have h1 := p.1.1.parts_pos hi
      have h2 := he.1 i hi
      rw [he0] at h2
      omega
    have hrep : p.1.1.parts = Multiset.replicate a 1 := by
      apply Multiset.ext'
      intro x
      by_cases hx : x = 1
      · subst hx
        rw [Multiset.count_replicate_self]
        simpa [he0] using he.2
      · rw [Multiset.count_replicate, ite_eq_right (Ne.symm hx), Multiset.count_eq_zero]
        intro hmem
        exact hx (hall x hmem)
    have hs := p.1.1.parts_sum
    rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
    omega
  let s := p.1.1.parts - Multiset.replicate a (2 ^ e) + Multiset.replicate (2 * a) (2 ^ (e - 1))
  have hle : Multiset.replicate a (2 ^ e) ≤ p.1.1.parts :=
    Multiset.le_count_iff_replicate_le.mp he.2.ge
  have hmem_sub : ∀ i ∈ p.1.1.parts - Multiset.replicate a (2 ^ e), i ∈ p.1.1.parts := fun i hi =>
    Multiset.mem_of_le (Multiset.sub_le_self _ _) hi
  have hne_pow : (2 : ℕ) ^ (e - 1) ≠ 2 ^ e := by
    intro h
    have := pow_two_inj h
    omega
  have hpow : 2 * 2 ^ (e - 1) = 2 ^ e := by
    obtain ⟨e', he'⟩ := Nat.exists_eq_add_of_le' he_pos
    rw [he', Nat.add_sub_cancel, pow_succ, mul_comm]
  refine ⟨⟨⟨s, ?_, ?_⟩, ?_⟩, e - 1, ?_, ?_⟩
  · intro i hi
    rcases Multiset.mem_add.mp hi with hi | hi
    · exact p.1.1.parts_pos (hmem_sub i hi)
    · rw [Multiset.eq_of_mem_replicate hi]
      exact Nat.two_pow_pos _
  · have hcancel := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.1.1.parts_sum] at hcancel
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    have hmul : 2 * a * 2 ^ (e - 1) = a * 2 ^ e := by
      rw [← hpow]
      ring
    omega
  · intro i hi
    rcases Multiset.mem_add.mp hi with hi | hi
    · exact p.1.2 i (hmem_sub i hi)
    · exact ⟨e - 1, Multiset.eq_of_mem_replicate hi⟩
  · intro i hi
    rcases Multiset.mem_add.mp hi with hi | hi
    · have him : i ∈ p.1.1.parts := hmem_sub i hi
      obtain ⟨k, rfl⟩ := p.1.2 i him
      have hk : k ≤ e := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (he.1 _ him)
      have hne : k ≠ e := by
        rintro rfl
        have hc0 : (p.1.1.parts - Multiset.replicate a (2 ^ e)).count (2 ^ e) = 0 := by
          rw [Multiset.count_sub, Multiset.count_replicate_self, he.2, Nat.sub_self]
        exact (Multiset.count_eq_zero.mp hc0) hi
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    · rw [Multiset.eq_of_mem_replicate hi]
  · rw [Multiset.count_add, Multiset.count_replicate_self]
    omega

/-- Merging `2a` copies of the largest part `2^{e'}` into `a` copies of `2^{e'+1}`. -/
noncomputable def mergeMax {m a : ℕ} (q : BigPart m (2 * a)) : ExactPart m a := by
  classical
  let e' := Classical.choose q.2
  have he' : (∀ i ∈ q.1.1.parts, i ≤ 2 ^ e') ∧ 2 * a ≤ q.1.1.parts.count (2 ^ e') :=
    Classical.choose_spec q.2
  let s := q.1.1.parts - Multiset.replicate (2 * a) (2 ^ e') + Multiset.replicate a (2 ^ (e' + 1))
  have hle : Multiset.replicate (2 * a) (2 ^ e') ≤ q.1.1.parts :=
    Multiset.le_count_iff_replicate_le.mp he'.2
  have hmem_sub : ∀ i ∈ q.1.1.parts - Multiset.replicate (2 * a) (2 ^ e'), i ∈ q.1.1.parts :=
    fun i hi => Multiset.mem_of_le (Multiset.sub_le_self _ _) hi
  have hlt : 2 ^ e' < 2 ^ (e' + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self e')
  refine ⟨⟨⟨s, ?_, ?_⟩, ?_⟩, e' + 1, ?_, ?_⟩
  · intro i hi
    rcases Multiset.mem_add.mp hi with hi | hi
    · exact q.1.1.parts_pos (hmem_sub i hi)
    · rw [Multiset.eq_of_mem_replicate hi]
      exact Nat.two_pow_pos _
  · have hcancel := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.1.1.parts_sum] at hcancel
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    have hmul : 2 * a * 2 ^ e' = a * 2 ^ (e' + 1) := by
      rw [pow_succ]
      ring
    omega
  · intro i hi
    rcases Multiset.mem_add.mp hi with hi | hi
    · exact q.1.2 i (hmem_sub i hi)
    · exact ⟨e' + 1, Multiset.eq_of_mem_replicate hi⟩
  · intro i hi
    rcases Multiset.mem_add.mp hi with hi | hi
    · exact le_trans (he'.1 i (hmem_sub i hi)) hlt.le
    · rw [Multiset.eq_of_mem_replicate hi]
  · have hc0 : q.1.1.parts.count (2 ^ (e' + 1)) = 0 := by
      rw [Multiset.count_eq_zero]
      intro hmem
      have := he'.1 _ hmem
      omega
    rw [Multiset.count_add, Multiset.count_sub, hc0, Nat.zero_sub, zero_add,
      Multiset.count_replicate_self]

theorem mergeMax_splitMax {m a : ℕ} (ha : 1 ≤ a) (ham : a < m) (p : ExactPart m a) :
    mergeMax (splitMax ham p) = p := by
  classical
  apply Subtype.ext
  apply binPart_ext
  let e := Classical.choose p.2
  have he : (∀ i ∈ p.1.1.parts, i ≤ 2 ^ e) ∧ p.1.1.parts.count (2 ^ e) = a :=
    Classical.choose_spec p.2
  let q := splitMax ham p
  let e' := Classical.choose q.2
  have he' : (∀ i ∈ q.1.1.parts, i ≤ 2 ^ e') ∧ 2 * a ≤ q.1.1.parts.count (2 ^ e') :=
    Classical.choose_spec q.2
  have he_pos : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    have hall : ∀ i ∈ p.1.1.parts, i = 1 := fun i hi => by
      have h1 := p.1.1.parts_pos hi
      have h2 := he.1 i hi
      rw [he0] at h2
      omega
    have hrep : p.1.1.parts = Multiset.replicate a 1 := by
      apply Multiset.ext'
      intro x
      by_cases hx : x = 1
      · subst hx
        rw [Multiset.count_replicate_self]
        simpa [he0] using he.2
      · rw [Multiset.count_replicate, ite_eq_right (Ne.symm hx), Multiset.count_eq_zero]
        intro hmem
        exact hx (hall x hmem)
    have hs := p.1.1.parts_sum
    rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
    omega
  have hq_parts : q.1.1.parts =
      p.1.1.parts - Multiset.replicate a (2 ^ e) + Multiset.replicate (2 * a) (2 ^ (e - 1)) := rfl
  have he'_eq : e' = e - 1 := by
    apply max_exp_unique q.1 he'.1 (by omega)
    · intro i hi
      rw [hq_parts] at hi
      rcases Multiset.mem_add.mp hi with hi | hi
      · have him := Multiset.mem_of_le (Multiset.sub_le_self _ _) hi
        obtain ⟨k, rfl⟩ := p.1.2 i him
        have hk : k ≤ e := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (he.1 _ him)
        have hne : k ≠ e := by
          rintro rfl
          have hc0 : (p.1.1.parts - Multiset.replicate a (2 ^ e)).count (2 ^ e) = 0 := by
            rw [Multiset.count_sub, Multiset.count_replicate_self, he.2, Nat.sub_self]
          exact (Multiset.count_eq_zero.mp hc0) hi
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      · rw [Multiset.eq_of_mem_replicate hi]
    · rw [hq_parts, Multiset.count_add, Multiset.count_replicate_self]
      omega
  change q.1.1.parts - Multiset.replicate (2 * a) (2 ^ e') + Multiset.replicate a (2 ^ (e' + 1)) =
    p.1.1.parts
  rw [hq_parts, he'_eq, Nat.sub_add_cancel he_pos]
  apply Multiset.ext'
  intro x
  simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_replicate]
  by_cases hx1 : 2 ^ e = x
  · subst hx1
    have hne : (2 : ℕ) ^ (e - 1) ≠ 2 ^ e := fun h => by have := pow_two_inj h; omega
    simp only [↓reduceIte, hne, he.2]
    omega
  · by_cases hx2 : 2 ^ (e - 1) = x
    · subst hx2
      simp only [↓reduceIte, hx1]
      omega
    · simp only [hx1, hx2, ↓reduceIte]
      omega

theorem splitMax_mergeMax {m a : ℕ} (ha : 1 ≤ a) (ham : a < m) (q : BigPart m (2 * a)) :
    splitMax ham (mergeMax q) = q := by
  classical
  apply Subtype.ext
  apply binPart_ext
  let e' := Classical.choose q.2
  have he' : (∀ i ∈ q.1.1.parts, i ≤ 2 ^ e') ∧ 2 * a ≤ q.1.1.parts.count (2 ^ e') :=
    Classical.choose_spec q.2
  let p := mergeMax q
  let e := Classical.choose p.2
  have he : (∀ i ∈ p.1.1.parts, i ≤ 2 ^ e) ∧ p.1.1.parts.count (2 ^ e) = a :=
    Classical.choose_spec p.2
  have hp_parts : p.1.1.parts =
      q.1.1.parts - Multiset.replicate (2 * a) (2 ^ e') + Multiset.replicate a (2 ^ (e' + 1)) := rfl
  have hlt : 2 ^ e' < 2 ^ (e' + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self e')
  have he_eq : e = e' + 1 := by
    apply max_exp_unique p.1 he.1 (by omega)
    · intro i hi
      rw [hp_parts] at hi
      rcases Multiset.mem_add.mp hi with hi | hi
      · exact le_trans (he'.1 i (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)) hlt.le
      · rw [Multiset.eq_of_mem_replicate hi]
    · rw [hp_parts, Multiset.count_add, Multiset.count_replicate_self]
      omega
  have hc0 : q.1.1.parts.count (2 ^ (e' + 1)) = 0 := by
    rw [Multiset.count_eq_zero]
    intro hmem
    have := he'.1 _ hmem
    omega
  change p.1.1.parts - Multiset.replicate a (2 ^ e) + Multiset.replicate (2 * a) (2 ^ (e - 1)) =
    q.1.1.parts
  rw [hp_parts, he_eq, Nat.add_sub_cancel]
  apply Multiset.ext'
  intro x
  simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_replicate]
  by_cases hx1 : 2 ^ (e' + 1) = x
  · subst hx1
    have hne : (2 : ℕ) ^ e' ≠ 2 ^ (e' + 1) := hlt.ne
    simp only [↓reduceIte, hne, hc0]
    omega
  · by_cases hx2 : 2 ^ e' = x
    · subst hx2
      have h2 := he'.2
      simp only [↓reduceIte, hx1]
      omega
    · simp only [hx1, hx2, ↓reduceIte]
      omega

theorem bigCount_rec {m a : ℕ} (ha : 1 ≤ a) (ham : a < m) :
    bigCount m a = bigCount m (a + 1) + bigCount m (2 * a) := by
  classical
  have e1 : BigPart m a ≃ BigPart m (a + 1) ⊕ ExactPart m a :=
    { toFun := fun p =>
        if h : ∃ e : ℕ, (∀ i ∈ p.1.1.parts, i ≤ 2 ^ e) ∧ a + 1 ≤ p.1.1.parts.count (2 ^ e) then
          Sum.inl ⟨p.1, h⟩
        else
          Sum.inr ⟨p.1, by
            obtain ⟨e, he, hc⟩ := p.2
            refine ⟨e, he, ?_⟩
            by_contra hne
            exact h ⟨e, he, by omega⟩⟩
      invFun := fun s =>
        match s with
        | Sum.inl q =>
          ⟨q.1, by
            obtain ⟨e, he, hc⟩ := q.2
            exact ⟨e, he, by omega⟩⟩
        | Sum.inr q =>
          ⟨q.1, by
            obtain ⟨e, he, hc⟩ := q.2
            exact ⟨e, he, hc.ge⟩⟩
      left_inv := fun p => by
        by_cases h : ∃ e : ℕ, (∀ i ∈ p.1.1.parts, i ≤ 2 ^ e) ∧ a + 1 ≤ p.1.1.parts.count (2 ^ e)
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte]
      right_inv := fun s => by
        rcases s with q | q
        · simp only [q.2, ↓reduceDIte]
        · have hnot : ¬ ∃ e : ℕ, (∀ i ∈ q.1.1.parts, i ≤ 2 ^ e) ∧
              a + 1 ≤ q.1.1.parts.count (2 ^ e) := by
            rintro ⟨e', he', hc'⟩
            obtain ⟨e, he, hc⟩ := q.2
            have := max_exp_unique q.1 he (by omega) he' (by omega)
            subst this
            omega
          simp only [hnot, ↓reduceDIte] }
  have e2 : ExactPart m a ≃ BigPart m (2 * a) :=
    { toFun := splitMax ham
      invFun := mergeMax
      left_inv := mergeMax_splitMax ha ham
      right_inv := splitMax_mergeMax ha ham }
  unfold bigCount
  rw [Nat.card_congr e1, Nat.card_sum, Nat.card_congr e2]

/-! ## `f_n(1) = r_n` -/

theorem zhuF_succ {n : ℕ} (hn : 1 ≤ n) : ∀ a : ℕ, 1 ≤ a →
    zhuF (n + 1) a = zhuF n a + bigCount n a := by
  suffices h : ∀ k a, n + 1 - a = k → 1 ≤ a → zhuF (n + 1) a = zhuF n a + bigCount n a from
    fun a ha => h _ a rfl ha
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a hk ha
    by_cases h1 : n + 1 ≤ a
    · rw [zhuF_of_le h1, zhuF_of_le (by omega), bigCount_of_gt (by omega)]
    · by_cases h2 : a = n
      · subst h2
        rw [zhuF_rec ha (by omega), zhuF_of_le (le_refl _), zhuF_of_le (by omega),
          zhuF_of_le (le_refl _), bigCount_self hn]
      · have han : a < n := by omega
        rw [zhuF_rec ha (by omega), zhuF_rec ha han,
          ih (n + 1 - (a + 1)) (by omega) (a + 1) rfl (by omega),
          ih (n + 1 - 2 * a) (by omega) (2 * a) rfl (by omega),
          bigCount_rec ha han]
        ring

/-- In-text claim before Theorem 9.17: `f_n(1) = r_n` for every `n ≥ 1`. -/
theorem fact_zhuF_one : Fact_zhuF_one := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [zhuF_of_le (le_refl 1), zhuR_eq_binCount]
    simpa using binCount_zero.symm
  | succ n hn ih =>
    rw [zhuF_succ hn 1 (le_refl 1), bigCount_one hn, ih, zhuR_succ hn]

end CapsetPaper.Shannon
