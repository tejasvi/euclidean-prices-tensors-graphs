module

public import CapsetPaper.Tensor.AsymptoticRank
public import CapsetPaper.Tensor.Graph

/-!
# Graph tensors: coefficients, restrictions, and `TauSpec`

* `diag_coeff` — closed form of the coefficients of `Δ_S(q)`: `1` if the indices at the parties of
  `S` have equal values, `0` otherwise (`S ≠ ∅`).
* `graphTensor_coeff` — `T(G,n)_i = ∏_{e∈E} [the two ends of e carry equal values]`.
* `graphTensor_mono` — `T(G,n) ≤ T(G,n')` for `n ≤ n'`.
* `graphTensor_tpow_le`, `le_graphTensor_tpow` — `T(G,n)^{⊗m}` and `T(G,n^m)` are
  restriction-equivalent (base-`n` digits).
* `tauSpec` — the statement `TauSpec K`: `R̃(T(G,n)) = n^{τ(G)}` for every `n ≥ 2`.
-/

@[expose] public section

namespace CapsetPaper

open Tensor Finset

universe u

section Diag

variable {K : Type u} [CommSemiring K] {J : Type} [Fintype J]

/-- Closed form of the coefficients of the shared label `Δ_S(q)` (`S = {j | P j} ≠ ∅`). -/
theorem Tensor.diag_coeff (P : J → Prop) [DecidablePred P] (q : ℕ) (hP : ∃ v, P v)
    (i : (j : J) → Fin (if P j then q else 1)) :
    (Tensor.diag P q : Tensor K J).coeff i =
      if ∀ v w, P v → P w → ((i v : ℕ) = (i w : ℕ)) then 1 else 0 := by
  classical
  show (∑ s : Fin q, ∏ j, if P j then (if ((i j : ℕ) = (s : ℕ)) then (1 : K) else 0) else 1) = _
  have hprod : ∀ s : Fin q, (∏ j, if P j then (if ((i j : ℕ) = (s : ℕ)) then (1 : K) else 0)
      else 1) = if ∀ j, P j → (i j : ℕ) = (s : ℕ) then 1 else 0 := by
    intro s
    rw [← Fintype.prod_boole]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : P j <;> simp [hj]
  simp_rw [hprod]
  obtain ⟨v₀, hv₀⟩ := hP
  have hlt : (i v₀ : ℕ) < q := by
    simpa [hv₀] using (i v₀).isLt
  by_cases h : ∀ v w, P v → P w → ((i v : ℕ) = (i w : ℕ))
  · rw [ite_eq_left h]
    have hiff : ∀ s : Fin q, (∀ j, P j → (i j : ℕ) = (s : ℕ)) ↔ s = ⟨(i v₀ : ℕ), hlt⟩ := by
      intro s
      constructor
      · intro hs
        exact Fin.ext (hs v₀ hv₀).symm
      · rintro rfl j hj
        exact h j v₀ hj hv₀
    simp_rw [hiff]
    simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [ite_eq_right]
    intro hs
    exact h fun v w hv hw => (hs v hv).trans (hs w hw).symm

end Diag

variable (K : Type u) [Field K] {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem Sym2.exists_mem' (e : Sym2 V) : ∃ v, v ∈ e := by
  induction e using Sym2.ind with
  | h a b => exact ⟨a, Sym2.mem_mk_left a b⟩

/-- Coefficients of the graph tensor: `T(G,n)_i = ∏_{e∈E} [the ends of e carry equal values]`. -/
theorem graphTensor_coeff (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ)
    (i : (v : V) → (e : G.edgeSet) → Fin (if v ∈ e.1 then n else 1)) :
    (graphTensor K G n).coeff i =
      ∏ e : G.edgeSet, if ∀ v w, v ∈ e.1 → w ∈ e.1 → ((i v e : ℕ) = (i w e : ℕ)) then 1 else 0 := by
  show ∏ e : G.edgeSet, (Tensor.wire e.1 n : Tensor K V).coeff (fun v => i v e) = _
  refine Finset.prod_congr rfl fun e _ => ?_
  exact Tensor.diag_coeff (· ∈ e.1) n (Sym2.exists_mem' e.1) (fun v => i v e)

/-! ### Base-`n` digits on one edge -/

/-- Base-`n` encoding of `m` digits at a vertex `v` and an edge `e` (`c` stands for `v ∈ e`):
`(x_t)_t ↦ ∑_t x_t n^t` when `c` holds, `0` otherwise. -/
def encIdx {n m : ℕ} {c : Prop} [Decidable c] (x : Fin m → Fin (if c then n else 1)) :
    Fin (if c then n ^ m else 1) :=
  if h : c then
    Fin.cast (ite_eq_left h).symm (finFunctionFinEquiv (fun t => Fin.cast (ite_eq_left h) (x t)))
  else ⟨0, by rw [ite_eq_right h]; exact Nat.one_pos⟩

/-- Base-`n` decoding, inverse to `encIdx` when `c` holds. -/
def decIdx {n m : ℕ} {c : Prop} [Decidable c] (y : Fin (if c then n ^ m else 1)) :
    Fin m → Fin (if c then n else 1) := fun t =>
  if h : c then
    Fin.cast (ite_eq_left h).symm (finFunctionFinEquiv.symm (Fin.cast (ite_eq_left h) y) t)
  else ⟨0, by rw [ite_eq_right h]; exact Nat.one_pos⟩

theorem encIdx_val_eq_iff {n m : ℕ} {c c' : Prop} [Decidable c] [Decidable c'] (h : c) (h' : c')
    (x : Fin m → Fin (if c then n else 1)) (y : Fin m → Fin (if c' then n else 1)) :
    ((encIdx x : Fin (if c then n ^ m else 1)) : ℕ) = ((encIdx y : Fin (if c' then n ^ m else 1)) : ℕ) ↔
      ∀ t, (x t : ℕ) = (y t : ℕ) := by
  simp only [encIdx, dite_eq_left h, dite_eq_left h', Fin.val_cast]
  rw [Fin.val_inj, Equiv.apply_eq_iff_eq, funext_iff]
  simp only [Fin.ext_iff, Fin.val_cast]

theorem decIdx_val_eq_iff {n m : ℕ} {c c' : Prop} [Decidable c] [Decidable c'] (h : c) (h' : c')
    (y : Fin (if c then n ^ m else 1)) (y' : Fin (if c' then n ^ m else 1)) :
    (∀ t, ((decIdx y t : Fin (if c then n else 1)) : ℕ) = ((decIdx y' t : Fin (if c' then n else 1)) : ℕ))
      ↔ (y : ℕ) = (y' : ℕ) := by
  simp only [decIdx, dite_eq_left h, dite_eq_left h', Fin.val_cast]
  constructor
  · intro H
    have h1 : finFunctionFinEquiv.symm (Fin.cast (ite_eq_left h) y) =
        finFunctionFinEquiv.symm (Fin.cast (ite_eq_left h') y') := funext fun t => Fin.ext (H t)
    have h2 := finFunctionFinEquiv.symm.injective h1
    simpa [Fin.ext_iff] using h2
  · intro H t
    have h1 : Fin.cast (ite_eq_left h) y = Fin.cast (ite_eq_left h') y' :=
      Fin.ext (by simpa using H)
    rw [h1]

/-- A product of `0/1` factors is the indicator of the conjunction. -/
theorem prod_ite_one_zero_eq {ι : Type*} [Fintype ι] {R : Type*} [CommMonoidWithZero R]
    (C : ι → Prop) [DecidablePred C] (D : Prop) [Decidable D] (h : D ↔ ∀ t, C t) :
    (∏ t, if C t then (1 : R) else 0) = if D then 1 else 0 := by
  by_cases hD : D
  · rw [ite_eq_left hD]
    exact Finset.prod_eq_one fun t _ => by rw [ite_eq_left (h.1 hD t)]
  · rw [ite_eq_right hD]
    obtain ⟨t, ht⟩ := not_forall.1 (fun H => hD (h.2 H))
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [ite_eq_right ht])

section GraphRestrict

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `T(G,n) ≤ T(G,n')` for `n ≤ n'` (value-preserving inclusions of the local bases). -/
theorem graphTensor_mono {n n' : ℕ} (h : n ≤ n') : graphTensor K G n ≤ graphTensor K G n' := by
  have hle : ∀ (v : V) (e : G.edgeSet),
      (if v ∈ e.1 then n else 1) ≤ (if v ∈ e.1 then n' else 1) := by
    intro v e; split_ifs <;> omega
  refine le_of_maps (X := graphTensor K G n) (Y := graphTensor K G n')
    (fun v (x : (e : G.edgeSet) → Fin (if v ∈ e.1 then n else 1)) e => Fin.castLE (hle v e) (x e))
    (fun (i : (v : V) → (e : G.edgeSet) → Fin (if v ∈ e.1 then n else 1)) => ?_)
  rw [graphTensor_coeff K G n i, graphTensor_coeff K G n']
  simp only [Fin.val_castLE]

/-- `T(G,n)` is nonzero for `n ≥ 1`. -/
theorem graphTensor_nonzero {n : ℕ} (hn : 1 ≤ n) : (graphTensor K G n).Nonzero := by
  refine ⟨(fun v e => ⟨0, by split_ifs <;> omega⟩ :
    (v : V) → (e : G.edgeSet) → Fin (if v ∈ e.1 then n else 1)), ?_⟩
  rw [graphTensor_coeff]
  simp

/-- `T(G,n)^{⊗m} ≤ T(G,n^m)` (base-`n` encoding of the `m` copies of each wire index). -/
theorem graphTensor_tpow_le (n m : ℕ) : (graphTensor K G n).tpow m ≤ graphTensor K G (n ^ m) := by
  refine le_of_maps (X := (graphTensor K G n).tpow m) (Y := graphTensor K G (n ^ m))
    (fun v (x : Fin m → (e : G.edgeSet) → Fin (if v ∈ e.1 then n else 1)) e =>
      encIdx (fun t => x t e))
    (fun (i : (v : V) → Fin m → (e : G.edgeSet) → Fin (if v ∈ e.1 then n else 1)) => ?_)
  show ∏ t, (graphTensor K G n).coeff (fun v => i v t) = _
  simp_rw [graphTensor_coeff K G n, graphTensor_coeff K G (n ^ m)]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun e _ => prod_ite_one_zero_eq _ _ ⟨fun H t v w hv hw => ?_,
    fun H v w hv hw => ?_⟩
  · exact (encIdx_val_eq_iff hv hw _ _).1 (H v w hv hw) t
  · exact (encIdx_val_eq_iff hv hw _ _).2 fun t => H t v w hv hw

/-- `T(G,n^m) ≤ T(G,n)^{⊗m}` (base-`n` decoding). -/
theorem le_graphTensor_tpow (n m : ℕ) : graphTensor K G (n ^ m) ≤ (graphTensor K G n).tpow m := by
  refine le_of_maps (X := graphTensor K G (n ^ m)) (Y := (graphTensor K G n).tpow m)
    (fun v (y : (e : G.edgeSet) → Fin (if v ∈ e.1 then n ^ m else 1)) (t : Fin m) e =>
      decIdx (y e) t)
    (fun (i : (v : V) → (e : G.edgeSet) → Fin (if v ∈ e.1 then n ^ m else 1)) => ?_)
  show _ = ∏ t, (graphTensor K G n).coeff (fun v e => decIdx (i v e) t)
  simp_rw [graphTensor_coeff K G n, graphTensor_coeff K G (n ^ m)]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun e _ => (prod_ite_one_zero_eq _ _ ⟨fun H t v w hv hw => ?_,
    fun H v w hv hw => ?_⟩).symm
  · exact (decIdx_val_eq_iff hv hw _ _).2 (H v w hv hw) t
  · exact (decIdx_val_eq_iff hv hw _ _).1 fun t => H t v w hv hw

end GraphRestrict

/-! ### `TauSpec` -/

/-- On an empty party set, a tensor with all coefficients `1` has asymptotic rank `1`. -/
theorem Tensor.asymptoticRank_eq_one_of_isEmpty {J : Type} [Fintype J] [IsEmpty J]
    (T : Tensor K J) (hT : ∀ i, T.coeff i = 1) : T.asymptoticRank = 1 := by
  have hrank : ∀ m : ℕ, (T.tpow m).rank = 1 := by
    intro m
    have hc : ∀ i, (T.tpow m).coeff i = 1 := fun i => by
      show ∏ k : Fin m, T.coeff (fun j => i j k) = 1
      simp [hT]
    have h1 : HasDecomp (T.tpow m) 1 := ⟨fun _ j => isEmptyElim j, fun i => by simp [hc]⟩
    refine le_antisymm (rank_le_of_hasDecomp h1) ?_
    by_contra h0
    have h0' : (T.tpow m).rank = 0 := by omega
    have hmem : HasDecomp (T.tpow m) (T.tpow m).rank := Nat.sInf_mem (s := {r | HasDecomp (T.tpow m) r}) ⟨1, h1⟩
    rw [h0'] at hmem
    obtain ⟨v, hv⟩ := hmem
    have := hv (fun j => isEmptyElim j)
    rw [hc] at this
    simp at this
  refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨1, Set.mem_Ici.2 le_rfl, ?_⟩) (le_csInf ⟨_, 1, Set.mem_Ici.2 le_rfl, rfl⟩ ?_)
  · rintro _ ⟨m, -, rfl⟩
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · simp [hrank]
  · rintro _ ⟨m, -, rfl⟩
    simp [hrank]

/-- If `c ≤ d/q` for every positive integer `q`, then `c ≤ 0`. -/
theorem le_zero_of_forall_le_div {c d : ℝ} (h : ∀ q : ℕ, 1 ≤ q → c ≤ d / q) : c ≤ 0 := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨q, hq⟩ := exists_nat_gt (d / c)
  have h1 := h (q + 1) (by omega)
  have hqpos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hqpos] at h1
  have h2 : d < q * c := (div_lt_iff₀ hc).1 hq
  push_cast at h1
  nlinarith

section Tau

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem asymptoticRank_graphTensor_pow [Nonempty V] (n m : ℕ) (hm : 0 < m) :
    (graphTensor K G (n ^ m)).asymptoticRank = (graphTensor K G n).asymptoticRank ^ m := by
  rw [← asymptoticRank_tpow _ hm]
  exact le_antisymm (asymptoticRank_mono (le_graphTensor_tpow K G n m))
    (asymptoticRank_mono (graphTensor_tpow_le K G n m))

/-- The key inequality: if `2^p ≤ n^q` then `p log R̃(T(G,2)) ≤ q log R̃(T(G,n))`. -/
theorem log_rt_le_of_pow_le [Nonempty V] {a b p q : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hq : 1 ≤ q)
    (h : a ^ p ≤ b ^ q) :
    p * Real.log (graphTensor K G a).asymptoticRank ≤
      q * Real.log (graphTensor K G b).asymptoticRank := by
  have hfb := one_le_asymptoticRank (graphTensor_nonzero K G hb)
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    simp only [Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hfb)
  rw [← Real.log_pow, ← Real.log_pow, ← asymptoticRank_graphTensor_pow K G a p hp,
    ← asymptoticRank_graphTensor_pow K G b q hq]
  exact Real.log_le_log (by linarith [one_le_asymptoticRank (graphTensor_nonzero K G
    (Nat.one_le_pow p a ha))]) (asymptoticRank_mono (graphTensor_mono K G h))

/-- **`TauSpec`** (the paper's "Its asymptotic rank is `n^{τ(G)}`"): `R̃(T(G,n)) = n^{τ(G)}` for
every graph and every `n ≥ 2`.  Proof: `f(n) = R̃(T(G,n))` satisfies `f(n^m) = f(n)^m`
(`T(G,n)^{⊗m} ≅ T(G,n^m)`) and is monotone (`T(G,n) ≤ T(G,n')`), so comparing `2^p` with `n^q`
for `p = ⌊q log₂ n⌋`, `⌈q log₂ n⌉` gives `log f(n) = log₂ n · log f(2)`. -/
theorem tauSpec : TauSpec K := by
  intro V _ _ G _ n hn
  rcases isEmpty_or_nonempty V with hV | hV
  · have hE : IsEmpty G.edgeSet := ⟨fun ⟨e, _⟩ => by
      induction e using Sym2.ind with
      | h a _ => exact isEmptyElim a⟩
    have h1 : ∀ k, (graphTensor K G k).asymptoticRank = 1 := fun k =>
      Tensor.asymptoticRank_eq_one_of_isEmpty K _ (fun i => by
        show ∏ e : G.edgeSet, _ = 1
        exact Finset.prod_of_isEmpty _)
    simp [tau, h1]
  · set a := Real.log (graphTensor K G 2).asymptoticRank with ha
    set b := Real.log (graphTensor K G n).asymptoticRank with hb
    have hf2 := one_le_asymptoticRank (graphTensor_nonzero K G (show 1 ≤ 2 by norm_num))
    have hfn := one_le_asymptoticRank (graphTensor_nonzero K G (show 1 ≤ n by omega))
    have ha0 : 0 ≤ a := Real.log_nonneg hf2
    have hn' : (0 : ℝ) < n := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    set x := Real.logb 2 n with hx
    have h2x : (2 : ℝ) ^ x = n := Real.rpow_logb (by norm_num) (by norm_num) hn'
    have hx1 : 1 ≤ x := by
      rw [hx, ← Real.logb_self_eq_one (b := 2) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
    have hlow : ∀ q : ℕ, 1 ≤ q → x * a - b ≤ a / q := by
      intro q hq
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      have hqx : 0 ≤ (q : ℝ) * x := by positivity
      have hp : ((⌊(q : ℝ) * x⌋₊ : ℕ) : ℝ) ≤ q * x := Nat.floor_le hqx
      have hp' : (q : ℝ) * x < ⌊(q : ℝ) * x⌋₊ + 1 := Nat.lt_floor_add_one _
      have hpow : 2 ^ ⌊(q : ℝ) * x⌋₊ ≤ n ^ q := by
        have h1 : (2 : ℝ) ^ ((⌊(q : ℝ) * x⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (x * (q : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hp])
        rw [Real.rpow_natCast, Real.rpow_mul (by norm_num), h2x, Real.rpow_natCast] at h1
        exact_mod_cast h1
      have key := log_rt_le_of_pow_le K G (show 1 ≤ 2 by norm_num) (show 1 ≤ n by omega) hq hpow
      have h3 : ((q : ℝ) * x - 1) * a ≤ (⌊(q : ℝ) * x⌋₊ : ℝ) * a :=
        mul_le_mul_of_nonneg_right (by linarith) ha0
      rw [le_div_iff₀ hq']
      nlinarith
    have hup : ∀ q : ℕ, 1 ≤ q → b - x * a ≤ a / q := by
      intro q hq
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      have hqx : 0 ≤ (q : ℝ) * x := by positivity
      have hp : (q : ℝ) * x ≤ ⌈(q : ℝ) * x⌉₊ := Nat.le_ceil _
      have hp' : ((⌈(q : ℝ) * x⌉₊ : ℕ) : ℝ) < q * x + 1 := Nat.ceil_lt_add_one hqx
      have hp1 : 1 ≤ ⌈(q : ℝ) * x⌉₊ := by
        have : (1 : ℝ) ≤ q * x := by
          have : (1 : ℝ) ≤ q := by exact_mod_cast hq
          nlinarith
        exact_mod_cast this.trans hp
      have hpow : n ^ q ≤ 2 ^ ⌈(q : ℝ) * x⌉₊ := by
        have h1 : (2 : ℝ) ^ (x * (q : ℝ)) ≤ (2 : ℝ) ^ ((⌈(q : ℝ) * x⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hp])
        rw [Real.rpow_mul (by norm_num), h2x, Real.rpow_natCast, Real.rpow_natCast] at h1
        exact_mod_cast h1
      have key := log_rt_le_of_pow_le K G (show 1 ≤ n by omega) (show 1 ≤ 2 by norm_num) hp1 hpow
      have h3 : (⌈(q : ℝ) * x⌉₊ : ℝ) * a ≤ ((q : ℝ) * x + 1) * a :=
        mul_le_mul_of_nonneg_right hp'.le ha0
      rw [le_div_iff₀ hq']
      nlinarith
    have hbx : b = x * a := by
      have h1 := le_zero_of_forall_le_div hlow
      have h2 := le_zero_of_forall_le_div hup
      linarith
    show (graphTensor K G n).asymptoticRank = (n : ℝ) ^ tau K G
    rw [Real.rpow_def_of_pos hn']
    have hlog : Real.log n * tau K G = b := by
      rw [hbx, hx]
      simp only [tau, Real.logb]
      ring
    rw [hlog, hb, Real.exp_log (by linarith)]

end Tau

end CapsetPaper

end
