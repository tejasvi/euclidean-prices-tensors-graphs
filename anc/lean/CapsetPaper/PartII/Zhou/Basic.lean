module

public import CapsetPaper.Hyp.PartII
public import CapsetPaper.Tensor.GraphLemmas
public import CapsetPaper.Tensor.Strassen.Main
public import CapsetPaper.Tensor.Strassen.RankLemmas
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Fintype.BigOperators

/-!
# Appendix C (`app:zhou`), Part 1: Tensor toolkit, degenerations, and polynomial multiplication

Formalizes §§C.1–C.4 of Paper II v7 (`FINAL_8`, lines 2297–2596) directly on `CapsetPaper.Tensor`:
* Basic spectral-point identities (`sp_map_bigTmul`, `sp_map_bigDsum`, `sp_d_self`, `sp_d_comm`,
  `sp_d_le_one`, `sp_delta_univ_eq_one`, `linear_comb_le_tmul_unit` = Lemma `lem:H14-elementary`(d)).
* Leg permutations (`permTensor`, `comapPerm` = Lemma `lem:H14-basic`(d)).
* Edge power law (`sp_map_wire_eq_rpow` = Lemma `lem:H14-power`) and positivity of the total edge
  exponent (`sum_d_ge_two` = Lemma `lem:H14-sum-ge-1`).
* Weight degenerations and monotonicity over infinite fields (`weightZero`, `sp_weightZero_le` =
  Lemma `lem:H14-degen-monotone`) via Lagrange interpolation (`lagrange_power_sum`).
* Polynomial multiplication tensors (`polyMul`, `polyMul_le_unit` = Lemma `lem:H14-rank-C`,
  `polyMul_single_restrEq_wire` and `polyMul_comp_perm` = Lemma `lem:H14-C-identities`).
-/

@[expose] public section

namespace CapsetPaper.PartII.Zhou

open CapsetPaper CapsetPaper.Tensor Finset NNReal

universe u

section SpectralBasics

variable {K : Type u} [Field K] {J : Type} [Fintype J] [DecidableEq J]

theorem sp_eq_of_restrEq (F : SpectralPoint K J) {X Y : Tensor K J} (h : RestrEq X Y) :
    F X = F Y :=
  le_antisymm (F.mono' _ _ h.1) (F.mono' _ _ h.2)

theorem sp_map_unit_zero (F : SpectralPoint K J) : F (Tensor.unit 0) = 0 := by
  simpa using F.map_unit' 0

theorem sp_map_unit_one (F : SpectralPoint K J) : F (Tensor.unit 1) = 1 := by
  simpa using F.map_unit' 1

theorem sp_map_tpow (F : SpectralPoint K J) (T : Tensor K J) :
    ∀ m : ℕ, F (T.tpow m) = (F T) ^ m
  | 0 => by rw [sp_eq_of_restrEq F (tpow_zero' T), sp_map_unit_one, pow_zero]
  | m + 1 => by
      rw [sp_eq_of_restrEq F (tpow_succ' T m), F.map_tmul', sp_map_tpow F T m, pow_succ]

theorem sp_one_le_of_nonzero [Nonempty J] (F : SpectralPoint K J) {X : Tensor K J}
    (h : X.Nonzero) : 1 ≤ F X := by
  have := F.mono' _ _ (unit_one_le h)
  rwa [sp_map_unit_one] at this

theorem sp_map_bigTmul (F : SpectralPoint K J) : ∀ (E : Type) [Fintype E] [DecidableEq E]
    (T : E → Tensor K J), F (bigTmul T) = ∏ e, F (T e) := by
  intro E _ _ T
  revert T
  refine Fintype.induction_empty_option
    (P := fun α _ => ∀ [DecidableEq α] (T : α → Tensor K J), F (bigTmul T) = ∏ e, F (T e))
    ?_ ?_ ?_ E
  · intro α β _ e ih _ T
    classical
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    have h1 := ih (T ∘ e)
    have hre : RestrEq (bigTmul T) (bigTmul (T ∘ e)) := by
      refine restrEq_of_equivs (fun j => (Equiv.piCongrLeft (fun b => (T b).idx j) e).symm) ?_
      intro i
      exact (Equiv.prod_comp e (fun b => (T b).coeff
        (fun j => (i j : (b : β) → (T b).idx j) b))).symm
    rw [sp_eq_of_restrEq F hre, h1]
    exact Equiv.prod_comp e (fun b => F (T b))
  · intro _ T
    have hre : RestrEq (bigTmul T) (Tensor.unit 1 : Tensor K J) := by
      refine restrEq_of_equivs (fun j => Equiv.ofUnique ((e : PEmpty) → (T e).idx j) (Fin 1)) ?_
      intro i
      calc (bigTmul T).coeff i =
            ∏ e : PEmpty, (T e).coeff (fun j => (i j : (e : PEmpty) → (T e).idx j) e) := rfl
        _ = 1 := Finset.prod_of_isEmpty _
        _ = _ := (unit_one_coeff _).symm
    rw [sp_eq_of_restrEq F hre, sp_map_unit_one]
    exact (Finset.prod_of_isEmpty _).symm
  · intro α _ ih _ T
    classical
    have h1 := ih (fun a => T (some a))
    have hre : RestrEq (bigTmul T) ((T none).tmul (bigTmul (fun a => T (some a)))) := by
      refine restrEq_of_equivs (fun j => Equiv.piOptionEquivProd) ?_
      intro i
      show ∏ o, (T o).coeff (fun j => i j o) =
        (T none).coeff (fun j => i j none) * ∏ a, (T (some a)).coeff (fun j => i j (some a))
      exact Fintype.prod_option _
    rw [sp_eq_of_restrEq F hre, F.map_tmul', h1]
    exact (Fintype.prod_option (fun o => F (T o))).symm

/-- `Δ_J(q)` is restriction-equivalent to `⟨q⟩` for every finite party set `J` (even empty). -/
theorem diag_univ_restrEq_unit (q : ℕ) :
    RestrEq (Tensor.diag (fun j : J => j ∈ (Finset.univ : Finset J)) q : Tensor K J)
      (Tensor.unit q) := by
  refine restrEq_of_equivs
    (fun j => finCongr (ite_eq_left (Finset.mem_univ j)))
    (fun (i : (j : J) → Fin (if j ∈ (Finset.univ : Finset J) then q else 1)) => ?_)
  show ∑ s : Fin q, ∏ j : J, (if j ∈ (Finset.univ : Finset J) then
      (if (i j).val = s.val then (1 : K) else 0) else 1) =
    ∑ s : Fin q, ∏ j : J, (if finCongr (ite_eq_left (Finset.mem_univ j)) (i j) = s then (1 : K) else 0)
  refine Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun j _ => ?_
  rw [ite_eq_left (Finset.mem_univ j)]
  congr 1
  exact propext (by simp [Fin.ext_iff])

/-- `1 = F.δ Finset.univ` holds unconditionally for every spectral point `F` on every finite `J`. -/
theorem sp_delta_univ_eq_one (F : SpectralPoint K J) : 1 = F.δ Finset.univ := by
  unfold SpectralPoint.δ SpectralPoint.price
  rw [sp_eq_of_restrEq F (diag_univ_restrEq_unit 2), F.map_unit' 2]
  norm_num

/-- Coefficient formula for `Tensor.wire e m`, typed directly at `(wire e m).idx`. -/
theorem wire_coeff (e : Sym2 J) (m : ℕ) (i : (j : J) → Fin (if j ∈ e then m else 1)) :
    (Tensor.wire e m : Tensor K J).coeff i =
      if ∀ v w, v ∈ e → w ∈ e → ((i v).val = (i w).val) then 1 else 0 :=
  Tensor.diag_coeff (· ∈ e) m (Sym2.exists_mem' e) i

/-- Any wire of dimension `m ≥ 1` is nonzero. -/
theorem wire_nonzero_of_pos (e : Sym2 J) {m : ℕ} (hm : 1 ≤ m) :
    (Tensor.wire e m : Tensor K J).Nonzero := by
  classical
  let i₀ : (j : J) → Fin (if j ∈ e then m else 1) := fun j => ⟨0, by split_ifs <;> omega⟩
  refine ⟨i₀, ?_⟩
  rw [wire_coeff]
  simp [i₀]

/-- `E_{a,a}(m) ≤ ⟨1⟩` for `m ≥ 1` (all entries equal `1`). -/
theorem wire_self_le_unit_one (a : J) {m : ℕ} (_hm : 1 ≤ m) :
    (Tensor.wire s(a, a) m : Tensor K J) ≤ Tensor.unit 1 := by
  classical
  refine le_unit_of_hasDecomp ⟨fun _ _ _ => 1,
    fun (i : (j : J) → Fin (if j ∈ s(a, a) then m else 1)) => ?_⟩
  rw [wire_coeff]
  have hcond : ∀ v w, v ∈ s(a, a) → w ∈ s(a, a) → ((i v).val = (i w).val) := by
    intro v w hv hw
    have hv' : v = a := by simpa using hv
    have hw' : w = a := by simpa using hw
    subst hv'; subst hw'; rfl
  rw [ite_eq_left hcond]
  simp

/-- `E_{a,b}(m) ≤ ⟨m⟩` for every pair `a, b` and every `m`. -/
theorem wire_le_unit (e : Sym2 J) (m : ℕ) :
    (Tensor.wire e m : Tensor K J) ≤ Tensor.unit m := by
  classical
  refine le_unit_of_hasDecomp
    ⟨fun s j (x : Fin (if j ∈ e then m else 1)) =>
        if j ∈ e then (if x.val = s.val then (1 : K) else 0) else 1,
      fun i => rfl⟩

/-- Monotonicity of wires: `m ≤ m' → E_e(m) ≤ E_e(m')`. -/
theorem wire_mono (e : Sym2 J) {m m' : ℕ} (h : m ≤ m') :
    (Tensor.wire e m : Tensor K J) ≤ Tensor.wire e m' := by
  classical
  have hle : ∀ j : J, (if j ∈ e then m else 1) ≤ (if j ∈ e then m' else 1) := fun j => by
    split_ifs <;> omega
  refine le_of_maps (X := Tensor.wire e m) (Y := Tensor.wire e m')
    (fun j (x : Fin (if j ∈ e then m else 1)) => Fin.castLE (hle j) x)
    (fun (i : (j : J) → Fin (if j ∈ e then m else 1)) => ?_)
  rw [wire_coeff, wire_coeff]
  simp only [Fin.val_castLE]

/-- Multiplicativity of wires: `E_e(m) ⊗ E_e(m') ~ E_e(m * m')`. -/
theorem wire_tmul_wire (e : Sym2 J) (m m' : ℕ) :
    RestrEq ((Tensor.wire e m : Tensor K J).tmul (Tensor.wire e m')) (Tensor.wire e (m * m')) := by
  classical
  let eqv : ∀ j : J, Fin (if j ∈ e then m else 1) × Fin (if j ∈ e then m' else 1) ≃
      Fin (if j ∈ e then m * m' else 1) := fun j =>
    if h : j ∈ e then
      (Equiv.prodCongr (finCongr (ite_eq_left h)) (finCongr (ite_eq_left h))).trans
        (finProdFinEquiv.trans (finCongr (ite_eq_left h).symm))
    else
      (Equiv.prodCongr (finCongr (ite_eq_right h)) (finCongr (ite_eq_right h))).trans
        (finProdFinEquiv.trans (finCongr (by rw [ite_eq_right h])))
  have heqv_val : ∀ (j : J) (hj : j ∈ e)
      (p : Fin (if j ∈ e then m else 1) × Fin (if j ∈ e then m' else 1)),
      (eqv j p).val = p.2.val + m' * p.1.val := by
    intro j hj p
    simp [eqv, dite_eq_left hj, finProdFinEquiv]
  refine restrEq_of_equivs eqv
    (fun (i : (j : J) → Fin (if j ∈ e then m else 1) × Fin (if j ∈ e then m' else 1)) => ?_)
  show (Tensor.wire e m : Tensor K J).coeff (fun j => (i j).1) *
      (Tensor.wire e m' : Tensor K J).coeff (fun j => (i j).2) =
    (Tensor.wire e (m * m') : Tensor K J).coeff (fun j => eqv j (i j))
  rw [wire_coeff, wire_coeff, wire_coeff]
  have hiff : ((∀ v w, v ∈ e → w ∈ e → ((i v).1).val = ((i w).1).val) ∧
      (∀ v w, v ∈ e → w ∈ e → ((i v).2).val = ((i w).2).val)) ↔
      (∀ v w, v ∈ e → w ∈ e → (eqv v (i v)).val = (eqv w (i w)).val) := by
    constructor
    · rintro ⟨h1, h2⟩ v w hv hw
      rw [heqv_val v hv, heqv_val w hw, h1 v w hv hw, h2 v w hv hw]
    · intro h
      constructor
      · intro v w hv hw
        have hvw := h v w hv hw
        rw [heqv_val v hv, heqv_val w hw] at hvw
        have hv2 : (i v).2.val < m' := by simpa [hv] using (i v).2.isLt
        have hw2 : (i w).2.val < m' := by simpa [hw] using (i w).2.isLt
        have hm'pos : 0 < m' := by omega
        have hq := congrArg (· / m') hvw
        rw [add_comm ((i v).2.val), add_comm ((i w).2.val),
          Nat.mul_add_div hm'pos, Nat.mul_add_div hm'pos,
          Nat.div_eq_of_lt hv2, Nat.div_eq_of_lt hw2, add_zero, add_zero] at hq
        exact hq
      · intro v w hv hw
        have hvw := h v w hv hw
        rw [heqv_val v hv, heqv_val w hw] at hvw
        have hv2 : (i v).2.val < m' := by simpa [hv] using (i v).2.isLt
        have hw2 : (i w).2.val < m' := by simpa [hw] using (i w).2.isLt
        have hr := congrArg (· % m') hvw
        rw [add_comm ((i v).2.val), add_comm ((i w).2.val),
          Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hv2, Nat.mod_eq_of_lt hw2] at hr
        exact hr
  by_cases h1 : ∀ v w, v ∈ e → w ∈ e → ((i v).1).val = ((i w).1).val
  · by_cases h2 : ∀ v w, v ∈ e → w ∈ e → ((i v).2).val = ((i w).2).val
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.1 ⟨h1, h2⟩), mul_one]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 (hiff.2 h).2), mul_zero]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.2 h).1), zero_mul]

theorem sp_d_self [Nonempty J] (F : SpectralPoint K J) (a : J) : F.d a a = 0 := by
  have h : F (Tensor.wire s(a, a) 2) = 1 := by
    rw [sp_eq_of_restrEq F ⟨wire_self_le_unit_one a (by omega),
      unit_one_le (wire_nonzero_of_pos _ (by omega))⟩, sp_map_unit_one]
  unfold SpectralPoint.d SpectralPoint.price
  rw [h]; simp

theorem sp_d_comm (F : SpectralPoint K J) (a b : J) : F.d a b = F.d b a := by
  unfold SpectralPoint.d; rw [Sym2.eq_swap]

theorem sp_one_le_wire [Nonempty J] (F : SpectralPoint K J) (e : Sym2 J) {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) ≤ (F (Tensor.wire e m) : ℝ) := by
  exact_mod_cast sp_one_le_of_nonzero F (wire_nonzero_of_pos e hm)

theorem sp_d_nonneg [Nonempty J] (F : SpectralPoint K J) (a b : J) : 0 ≤ F.d a b :=
  Real.logb_nonneg (by norm_num) (sp_one_le_wire F s(a, b) (by omega))

theorem sp_d_le_one [Nonempty J] (F : SpectralPoint K J) (a b : J) : F.d a b ≤ 1 := by
  have hle : (F (Tensor.wire s(a, b) 2) : ℝ) ≤ 2 := by
    have := F.mono' _ _ (wire_le_unit s(a, b) 2)
    rw [F.map_unit' 2] at this
    exact_mod_cast this
  have hpos : (0 : ℝ) < (F (Tensor.wire s(a, b) 2) : ℝ) :=
    lt_of_lt_of_le one_pos (sp_one_le_wire F s(a, b) (by omega))
  unfold SpectralPoint.d SpectralPoint.price
  calc Real.logb 2 (F (Tensor.wire s(a, b) 2) : ℝ)
      ≤ Real.logb 2 2 := Real.logb_le_logb_of_le (by norm_num) hpos hle
    _ = 1 := Real.logb_self_eq_one (by norm_num)

/-- **Lemma `lem:H14-power`** (Edge power law): for any `m ≥ 1`, `F(E_{a,b}(m)) = m^{d_F(a,b)}`. -/
theorem sp_map_wire_eq_rpow [Nonempty J] (F : SpectralPoint K J) (a b : J) {m : ℕ} (hm : 1 ≤ m) :
    (F (Tensor.wire s(a, b) m) : ℝ) = (m : ℝ) ^ (F.d a b) := by
  have hmul : ∀ u v : ℕ, F (Tensor.wire s(a, b) (u * v)) =
      F (Tensor.wire s(a, b) u) * F (Tensor.wire s(a, b) v) := fun u v => by
    rw [← F.map_tmul', sp_eq_of_restrEq F (wire_tmul_wire s(a, b) u v).symm]
  have hpow : ∀ u r : ℕ, F (Tensor.wire s(a, b) (u ^ r)) = (F (Tensor.wire s(a, b) u)) ^ r := by
    intro u r; induction r with
    | zero =>
        rw [pow_zero, pow_zero]
        have h1 : RestrEq (Tensor.wire s(a, b) 1 : Tensor K J) (Tensor.unit 1) :=
          ⟨wire_le_unit _ 1, unit_one_le (wire_nonzero_of_pos _ le_rfl)⟩
        rw [sp_eq_of_restrEq F h1, sp_map_unit_one]
    | succ r ih => rw [pow_succ, pow_succ, hmul, ih]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have h1 : RestrEq (Tensor.wire s(a, b) 1 : Tensor K J) (Tensor.unit 1) :=
      ⟨wire_le_unit _ 1, unit_one_le (wire_nonzero_of_pos _ le_rfl)⟩
    rw [sp_eq_of_restrEq F h1, sp_map_unit_one]
    simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hfm_ge : (1 : ℝ) ≤ (F (Tensor.wire s(a, b) m) : ℝ) := sp_one_le_wire F _ hm
    have hf2_ge : (1 : ℝ) ≤ (F (Tensor.wire s(a, b) 2) : ℝ) := sp_one_le_wire F _ (by omega)
    set α := Real.logb 2 (F (Tensor.wire s(a, b) m) : ℝ)
    set p := F.d a b
    set x := Real.logb 2 (m : ℝ)
    have hx_pos : 0 < x := Real.logb_pos (by norm_num) (by exact_mod_cast hm2)
    have hp_nn : 0 ≤ p := sp_d_nonneg F a b
    have h2x : (2 : ℝ) ^ x = (m : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hm_pos
    have hdiff_le : ∀ r : ℕ, 1 ≤ r → |α - p * x| ≤ p / (r : ℝ) := by
      intro r hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      set l := ⌊(r : ℝ) * x⌋₊
      have hl_le : (l : ℝ) ≤ (r : ℝ) * x := Nat.floor_le (by positivity)
      have hl_lt : (r : ℝ) * x < (l : ℝ) + 1 := Nat.lt_floor_add_one _
      have hpow1 : 2 ^ l ≤ m ^ r := by
        have h1 : (2 : ℝ) ^ (l : ℝ) ≤ (2 : ℝ) ^ (x * (r : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rw [Real.rpow_natCast, Real.rpow_mul (by norm_num), h2x, Real.rpow_natCast] at h1
        exact_mod_cast h1
      have hpow2 : m ^ r ≤ 2 ^ (l + 1) := by
        have h1 : (2 : ℝ) ^ (x * (r : ℝ)) ≤ (2 : ℝ) ^ ((l + 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
        rw [Real.rpow_mul (by norm_num), h2x, Real.rpow_natCast, Real.rpow_natCast] at h1
        exact_mod_cast h1
      have hm1 : (F (Tensor.wire s(a, b) 2) : ℝ) ^ l ≤ (F (Tensor.wire s(a, b) m) : ℝ) ^ r := by
        have := F.mono' _ _ (wire_mono s(a, b) hpow1)
        rw [hpow, hpow] at this
        exact_mod_cast this
      have hm2' : (F (Tensor.wire s(a, b) m) : ℝ) ^ r ≤ (F (Tensor.wire s(a, b) 2) : ℝ) ^ (l + 1) := by
        have := F.mono' _ _ (wire_mono s(a, b) hpow2)
        rw [hpow, hpow] at this
        exact_mod_cast this
      have hlog1 : (l : ℝ) * p ≤ (r : ℝ) * α := by
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num)
          (by positivity : (0 : ℝ) < (F (Tensor.wire s(a, b) 2) : ℝ) ^ l) hm1
        rw [Real.logb_pow, Real.logb_pow] at this
        exact this
      have hlog2 : (r : ℝ) * α ≤ ((l : ℝ) + 1) * p := by
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num)
          (by positivity : (0 : ℝ) < (F (Tensor.wire s(a, b) m) : ℝ) ^ r) hm2'
        rw [Real.logb_pow, Real.logb_pow] at this
        push_cast at this; exact this
      rw [abs_le]
      constructor
      · have h1 : ((r : ℝ) * x - 1) * p ≤ (l : ℝ) * p :=
          mul_le_mul_of_nonneg_right (by linarith) hp_nn
        have h3 : p * x - α ≤ p / (r : ℝ) := (le_div_iff₀ hr_pos).2 (by nlinarith)
        linarith
      · rw [le_div_iff₀ hr_pos]
        have h1 : ((l : ℝ) + 1) * p ≤ ((r : ℝ) * x + 1) * p :=
          mul_le_mul_of_nonneg_right (by linarith) hp_nn
        nlinarith
    have hα : α = p * x := by
      have hzero : |α - p * x| ≤ 0 := le_zero_of_forall_le_div hdiff_le
      have : |α - p * x| = 0 := le_antisymm hzero (abs_nonneg _)
      exact sub_eq_zero.1 (abs_eq_zero.1 this)
    have h2α : (2 : ℝ) ^ α = (F (Tensor.wire s(a, b) m) : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) (lt_of_lt_of_le one_pos hfm_ge)
    rw [← h2α, hα, mul_comm p x, Real.rpow_mul (by norm_num), h2x]

/-! ### Big direct sum (`bigDsum`) -/

/-- Direct sum of a finite family of tensors `(T h)_{h : H}`, taken partywise with local basis
`Σ h : H, (T h).idx j`. -/
noncomputable def bigDsum {H : Type} [Fintype H] [DecidableEq H]
    (T : H → Tensor K J) : Tensor K J where
  idx j := Σ h : H, (T h).idx j
  coeff i := by
    classical
    exact if h : ∃ h₀ : H, ∀ j, (i j).1 = h₀ then
      (T h.choose).coeff (fun j => cast (congrArg (fun x => (T x).idx j) (h.choose_spec j)) (i j).2)
    else 0

omit [DecidableEq J] in
theorem bigDsum_coeff_same [Nonempty J] {H : Type} [Fintype H] [DecidableEq H]
    (T : H → Tensor K J) (h₀ : H) (a : (j : J) → (T h₀).idx j) :
    (bigDsum T).coeff (fun j => ⟨h₀, a j⟩) = (T h₀).coeff a := by
  classical
  unfold bigDsum
  dsimp only
  have hex : ∃ h₁ : H, ∀ j : J, (⟨h₀, a j⟩ : Σ h : H, (T h).idx j).1 = h₁ := ⟨h₀, fun _ => rfl⟩
  rw [dite_eq_left hex]
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  have heq : hex.choose = h₀ := (hex.choose_spec j₀).symm
  generalize_proofs pf
  revert pf
  rw [heq]
  intro _
  rfl

omit [DecidableEq J] in
theorem bigDsum_coeff_mixed {H : Type} [Fintype H] [DecidableEq H]
    (T : H → Tensor K J) {i : (j : J) → Σ h : H, (T h).idx j}
    (hm : ¬ ∃ h₀ : H, ∀ j, (i j).1 = h₀) :
    (bigDsum T).coeff i = 0 := by
  classical
  unfold bigDsum
  dsimp only
  rw [dite_eq_right hm]

/-- `F(⨁_h T_h) = ∑_h F(T_h)` for a nonempty party set `J`. -/
theorem sp_map_bigDsum [Nonempty J] (F : SpectralPoint K J) :
    ∀ (H : Type) [Fintype H] [DecidableEq H] (T : H → Tensor K J),
      F (bigDsum T) = ∑ h, F (T h) := by
  intro H _ _ T
  revert T
  refine Fintype.induction_empty_option
    (P := fun α _ => ∀ [DecidableEq α] (T : α → Tensor K J), F (bigDsum T) = ∑ h, F (T h))
    ?_ ?_ ?_ H
  · intro α β _ e ih _ T
    classical
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    have h1 := ih (T ∘ e)
    let eqv : ∀ j : J, (Σ h : β, (T h).idx j) ≃ (Σ a : α, (T (e a)).idx j) := fun j =>
      { toFun := fun p => ⟨e.symm p.1, cast (congrArg (fun x => (T x).idx j) (e.apply_symm_apply p.1).symm) p.2⟩
        invFun := fun q => ⟨e q.1, q.2⟩
        left_inv := fun ⟨h, x⟩ => by
          refine Sigma.ext (e.apply_symm_apply h) ?_
          exact cast_heq _ _
        right_inv := fun ⟨a, x⟩ => by
          refine Sigma.ext (e.symm_apply_apply a) ?_
          exact cast_heq _ _ }
    have hre : RestrEq (bigDsum T) (bigDsum (T ∘ e)) := by
      refine restrEq_of_equivs eqv (fun (i : (j : J) → Σ h : β, (T h).idx j) => ?_)
      by_cases hex : ∃ h₀ : β, ∀ j, (i j).1 = h₀
      · obtain ⟨h₀, hh₀⟩ := hex
        let a : (j : J) → (T h₀).idx j := fun j =>
          cast (congrArg (fun x => (T x).idx j) (hh₀ j)) (i j).2
        have hi : i = fun j => ⟨h₀, a j⟩ := by
          funext j; exact Sigma.ext (hh₀ j) (cast_heq _ _).symm
        rw [hi, bigDsum_coeff_same]
        have hR := bigDsum_coeff_same (T ∘ e) (e.symm h₀)
          (fun j => cast (congrArg (fun x => (T x).idx j) (e.apply_symm_apply h₀).symm) (a j))
        have hL_gen : ∀ (x y : β) (hxy : x = y) (b : (j : J) → (T x).idx j),
            (T x).coeff b = (T y).coeff (fun j => cast (congrArg (fun z => (T z).idx j) hxy) (b j)) := by
          rintro x _ rfl b; rfl
        exact (hL_gen h₀ (e (e.symm h₀)) (e.apply_symm_apply h₀).symm a).trans hR.symm
      · have hmixed : ¬ ∃ a₀ : α, ∀ j, (eqv j (i j)).1 = a₀ := by
          rintro ⟨a₀, ha₀⟩
          exact hex ⟨e a₀, fun j => (e.apply_symm_apply (i j).1).symm.trans (congrArg e (ha₀ j))⟩
        exact (bigDsum_coeff_mixed T hex).trans (bigDsum_coeff_mixed (T ∘ e) hmixed).symm
    rw [sp_eq_of_restrEq F hre, h1]
    exact Equiv.sum_comp e (fun b => F (T b))
  · intro _ T
    have hre : RestrEq (bigDsum T) (Tensor.unit 0 : Tensor K J) := by
      refine restrEq_of_equivs
        (fun j => Equiv.equivOfIsEmpty (Σ h : PEmpty, (T h).idx j) (Fin 0)) ?_
      intro i
      obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
      exact PEmpty.elim (i j₀).1
    rw [sp_eq_of_restrEq F hre, sp_map_unit_zero]
    exact (Finset.sum_empty).symm
  · intro α _ ih _ T
    classical
    have h1 := ih (fun a => T (some a))
    let eqv : ∀ j : J, (Σ o : Option α, (T o).idx j) ≃
        (T none).idx j ⊕ (Σ a : α, (T (some a)).idx j) := fun j =>
      { toFun := fun p => match p with
          | ⟨none, x⟩ => Sum.inl x
          | ⟨some a, x⟩ => Sum.inr ⟨a, x⟩
        invFun := fun q => match q with
          | Sum.inl x => ⟨none, x⟩
          | Sum.inr ⟨a, x⟩ => ⟨some a, x⟩
        left_inv := fun p => by rcases p with ⟨none | a, x⟩ <;> rfl
        right_inv := fun q => by rcases q with x | ⟨a, x⟩ <;> rfl }
    have hre : RestrEq (bigDsum T) ((T none).dsum (bigDsum (fun a => T (some a)))) := by
      refine restrEq_of_equivs eqv (fun (i : (j : J) → Σ o : Option α, (T o).idx j) => ?_)
      show (bigDsum T).coeff i =
        ((T none).dsum (bigDsum (fun a => T (some a)))).coeff (fun j => eqv j (i j))
      by_cases hex : ∃ o₀ : Option α, ∀ j, (i j).1 = o₀
      · obtain ⟨o₀, ho₀⟩ := hex
        let a : (j : J) → (T o₀).idx j := fun j =>
          cast (congrArg (fun x => (T x).idx j) (ho₀ j)) (i j).2
        have hi : i = fun j => ⟨o₀, a j⟩ := by
          funext j; exact Sigma.ext (ho₀ j) (cast_heq _ _).symm
        rw [hi, bigDsum_coeff_same]
        cases o₀ with
        | none =>
            have hL : (fun j => eqv j ⟨none, a j⟩) = fun j => Sum.inl (a j) := rfl
            rw [hL]
            exact (dsum_inl (T none) (bigDsum (fun b => T (some b))) a).symm
        | some a₀ =>
            have hR : (fun j => eqv j ⟨some a₀, a j⟩) = fun j => Sum.inr ⟨a₀, a j⟩ := rfl
            rw [hR]
            exact (bigDsum_coeff_same (fun b => T (some b)) a₀ a).symm.trans
              (dsum_inr (T none) (bigDsum (fun b => T (some b))) (fun j => ⟨a₀, a j⟩)).symm
      · rw [bigDsum_coeff_mixed T hex]
        rcases pi_sum_cases (fun j => eqv j (i j)) with ⟨u, hu⟩ | ⟨v, hv⟩ | ⟨hl, hr⟩
        · exfalso; apply hex; refine ⟨none, fun j => ?_⟩
          have hj := congrFun hu j
          rcases hij : i j with ⟨o, x⟩
          rw [hij] at hj
          cases o with
          | none => rfl
          | some a => simp [eqv] at hj
        · rw [hv]
          have hm : ¬ ∃ a₀ : α, ∀ j, (v j).1 = a₀ := by
            rintro ⟨a₀, ha₀⟩
            apply hex; refine ⟨some a₀, fun j => ?_⟩
            have hj := congrFun hv j
            rcases hij : i j with ⟨o, x⟩
            rw [hij] at hj
            cases o with
            | none => simp [eqv] at hj
            | some a =>
                have hvv : (⟨a, x⟩ : Σ b : α, (T (some b)).idx j) = v j := Sum.inr_injective hj
                have := ha₀ j; rw [← hvv] at this; exact congrArg some this
          exact (bigDsum_coeff_mixed (fun b => T (some b)) hm).symm.trans
            (dsum_inr (T none) (bigDsum (fun b => T (some b))) v).symm
        · exact (dsum_mixed (T none) (bigDsum (fun b => T (some b))) hl hr).symm
    rw [sp_eq_of_restrEq F hre, F.map_dsum', h1]
    exact (Fintype.sum_option (fun o => F (T o))).symm

/-! ### Linear combinations (`lem:H14-elementary`(d)) -/

/-- **Lemma `lem:H14-elementary`(d)**: a linear combination of `m` restrictions of `T` on the same
local basis restricts from `T ⊗ ⟨m⟩`. -/
theorem linear_comb_le_tmul_unit [Nonempty J] {idx : J → Type} [∀ j, Fintype (idx j)]
    {m : ℕ} (T : Tensor K J) (R : Fin m → ((j : J) → idx j) → K) (c : Fin m → K)
    (hle : ∀ r : Fin m, ({ idx := idx, coeff := R r } : Tensor K J) ≤ T) :
    ({ idx := idx, coeff := fun i => ∑ r : Fin m, c r * R r i } : Tensor K J) ≤
      T.tmul (Tensor.unit m) := by
  classical
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  have hle' : ∀ r : Fin m, ∃ A : (j : J) → Matrix (idx j) (T.idx j) K,
      ∀ i : (j : J) → idx j, R r i = ∑ i', (∏ j, A j (i j) (i' j)) * T.coeff i' := hle
  choose A hA using hle'
  refine ⟨fun j a (p : T.idx j × Fin m) => (if j = j₀ then c p.2 else 1) * A p.2 j a p.1,
    fun (i : (j : J) → idx j) => ?_⟩
  show ∑ r : Fin m, c r * R r i =
    ∑ i' : (j : J) → T.idx j × Fin m,
      (∏ j, (if j = j₀ then c (i' j).2 else 1) * A (i' j).2 j (i j) (i' j).1) *
        (T.coeff (fun j => (i' j).1) * (Tensor.unit m : Tensor K J).coeff (fun j => (i' j).2))
  let eProd := Equiv.arrowProdEquivProdArrow J T.idx (fun _ => Fin m)
  rw [← Equiv.sum_comp eProd.symm, Fintype.sum_prod_type]
  have hunit_sum : ∀ b : (j : J) → T.idx j,
      ∑ s : (j : J) → Fin m,
        (∏ j, (if j = j₀ then c (s j) else 1) * A (s j) j (i j) (b j)) *
          (T.coeff b * (Tensor.unit m : Tensor K J).coeff s) =
      ∑ r : Fin m,
        c r * ((∏ j, A r j (i j) (b j)) * T.coeff b) := by
    intro b
    have hcoeff : ∀ s : (j : J) → Fin m,
        (Tensor.unit m : Tensor K J).coeff s =
          if s = (fun _ => s j₀) then 1 else 0 := by
      intro s
      rw [unit_coeff]
      congr 1
      apply propext
      constructor
      · rintro ⟨r, hr⟩; funext j; rw [hr j, hr j₀]
      · intro hs; exact ⟨s j₀, fun j => congrFun hs j⟩
    simp_rw [hcoeff]
    have hterm : ∀ s : (j : J) → Fin m,
        (∏ j, (if j = j₀ then c (s j) else 1) * A (s j) j (i j) (b j)) *
          (T.coeff b * if s = (fun _ => s j₀) then 1 else 0) =
        ∑ r : Fin m, if s = (fun _ => r) then
          c r * ((∏ j, A r j (i j) (b j)) * T.coeff b) else 0 := by
      intro s
      by_cases hs : s = (fun _ => s j₀)
      · rw [ite_eq_left hs, mul_one, Finset.sum_eq_single (s j₀)]
        · rw [ite_eq_left hs]
          conv_lhs => rw [hs]
          rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq', mul_assoc]
        · intro r _ hne
          rw [ite_eq_right]
          intro hsr; exact hne (congrFun hsr j₀).symm
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [ite_eq_right hs, mul_zero, mul_zero]
        symm
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [ite_eq_right]
        intro hsr
        apply hs; rw [hsr]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp
  have hrew : ∀ (b : (j : J) → T.idx j) (s : (j : J) → Fin m),
      (∏ j, (if j = j₀ then c ((eProd.symm (b, s) j).2) else 1) *
        A ((eProd.symm (b, s) j).2) j (i j) ((eProd.symm (b, s) j).1)) *
        (T.coeff (fun j => (eProd.symm (b, s) j).1) *
          (Tensor.unit m : Tensor K J).coeff (fun j => (eProd.symm (b, s) j).2)) =
      (∏ j, (if j = j₀ then c (s j) else 1) * A (s j) j (i j) (b j)) *
        (T.coeff b * (Tensor.unit m : Tensor K J).coeff s) := fun _ _ => rfl
  simp_rw [hrew, hunit_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum, hA r i]

end SpectralBasics

/-! ### Leg permutations (`permTensor` & `comapPerm`) -/

section Perm

variable {K : Type u} [Field K] {J : Type} [Fintype J] [DecidableEq J]

/-- Leg permutation `π · T`: leg `i` of `T` moves to party `π i`. Implemented via
`Equiv.piCongrLeft'` (whose forward map is definitionally `fun f j => f (π.symm j)`). -/
def permTensor (π : Equiv.Perm J) (T : Tensor K J) : Tensor K J where
  idx j := T.idx (π.symm j)
  fintype j := T.fintype (π.symm j)
  coeff g := T.coeff ((Equiv.piCongrLeft' T.idx π).symm g)

omit [Field K] [Fintype J] [DecidableEq J] in
theorem permTensor_coeff_pull (π : Equiv.Perm J) (T : Tensor K J)
    (f : (i : J) → T.idx i) :
    (permTensor π T).coeff (fun j => f (π.symm j)) = T.coeff f := by
  show T.coeff ((Equiv.piCongrLeft' T.idx π).symm (Equiv.piCongrLeft' T.idx π f)) = T.coeff f
  rw [Equiv.symm_apply_apply]

theorem permTensor_mono (π : Equiv.Perm J) {X Y : Tensor K J} (h : X ≤ Y) :
    permTensor π X ≤ permTensor π Y := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun j => A (π.symm j), fun g => ?_⟩
  obtain ⟨f, rfl⟩ := (Equiv.piCongrLeft' X.idx π).surjective g
  change (permTensor π X).coeff (fun j => f (π.symm j)) = _
  rw [permTensor_coeff_pull, hA f]
  symm
  refine Fintype.sum_equiv (Equiv.piCongrLeft' Y.idx π).symm _ _ fun g' => ?_
  obtain ⟨f', rfl⟩ := (Equiv.piCongrLeft' Y.idx π).surjective g'
  rw [Equiv.symm_apply_apply]
  change (∏ j, A (π.symm j) (f (π.symm j)) (f' (π.symm j))) *
      (permTensor π Y).coeff (fun j => f' (π.symm j)) = (∏ i, A i (f i) (f' i)) * Y.coeff f'
  rw [permTensor_coeff_pull, Equiv.prod_comp π.symm (fun i => A i (f i) (f' i))]

theorem permTensor_tmul (π : Equiv.Perm J) (X Y : Tensor K J) :
    RestrEq (permTensor π (X.tmul Y)) ((permTensor π X).tmul (permTensor π Y)) := by
  refine restrEq_of_equivs (fun j => Equiv.refl _) (fun g => ?_)
  obtain ⟨f, rfl⟩ := (Equiv.piCongrLeft' (X.tmul Y).idx π).surjective g
  change (permTensor π (X.tmul Y)).coeff (fun j => f (π.symm j)) =
    (permTensor π X).coeff (fun j => (f (π.symm j)).1) *
      (permTensor π Y).coeff (fun j => (f (π.symm j)).2)
  rw [permTensor_coeff_pull, permTensor_coeff_pull π X (fun i => (f i).1),
    permTensor_coeff_pull π Y (fun i => (f i).2)]
  rfl

theorem permTensor_dsum (π : Equiv.Perm J) (X Y : Tensor K J) :
    RestrEq (permTensor π (X.dsum Y)) ((permTensor π X).dsum (permTensor π Y)) := by
  refine restrEq_of_equivs (fun j => Equiv.refl _) (fun g => ?_)
  obtain ⟨f, rfl⟩ := (Equiv.piCongrLeft' (X.dsum Y).idx π).surjective g
  change (permTensor π (X.dsum Y)).coeff (fun j => f (π.symm j)) =
    ((permTensor π X).dsum (permTensor π Y)).coeff (fun j => f (π.symm j))
  rw [permTensor_coeff_pull]
  by_cases hne : Nonempty J
  · rcases pi_sum_cases f with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨hl, hr⟩
    · exact (dsum_inl X Y a).trans
        ((permTensor_coeff_pull π X a).symm.trans
          (dsum_inl (permTensor π X) (permTensor π Y) (fun j => a (π.symm j))).symm)
    · exact (dsum_inr X Y b).trans
        ((permTensor_coeff_pull π Y b).symm.trans
          (dsum_inr (permTensor π X) (permTensor π Y) (fun j => b (π.symm j))).symm)
    · have hl' : ¬ ∀ j : J, (f (π.symm j)).isLeft := fun h => hl fun i => by
        have := h (π i); rwa [Equiv.symm_apply_apply] at this
      have hr' : ¬ ∀ j : J, (f (π.symm j)).isRight := fun h => hr fun i => by
        have := h (π i); rwa [Equiv.symm_apply_apply] at this
      exact (dsum_mixed X Y hl hr).trans
        (dsum_mixed (permTensor π X) (permTensor π Y) hl' hr').symm
  · have hEmp : IsEmpty J := not_nonempty_iff.1 hne
    have hL1 : ∀ i : J, (f i).isLeft = true := fun i => isEmptyElim i
    have hR1 : ∀ i : J, (f i).isRight = true := fun i => isEmptyElim i
    let f' : (j : J) → (permTensor π X).idx j ⊕ (permTensor π Y).idx j := fun j => f (π.symm j)
    have hL2 : ∀ j : J, (f' j).isLeft = true := fun j => isEmptyElim j
    have hR2 : ∀ j : J, (f' j).isRight = true := fun j => isEmptyElim j
    have h1 := dsum_coeff X Y f
    have h2 := dsum_coeff (permTensor π X) (permTensor π Y) f'
    rw [dite_eq_left hL1, dite_eq_left hR1] at h1
    have h2' : ((permTensor π X).dsum (permTensor π Y)).coeff f' =
        (permTensor π X).coeff (fun j => (f' j).getLeft (hL2 j)) +
        (permTensor π Y).coeff (fun j => (f' j).getRight (hR2 j)) := by
      exact h2.trans (congrArg₂ (· + ·) (dite_eq_left hL2) (dite_eq_left hR2))
    clear h2; rename' h2' => h2
    rw [h1, h2]
    congr 1
    · show X.coeff _ = X.coeff _; congr 1; funext i; exact isEmptyElim i
    · show Y.coeff _ = Y.coeff _; congr 1; funext i; exact isEmptyElim i

theorem permTensor_unit (π : Equiv.Perm J) (r : ℕ) :
    RestrEq (permTensor π (Tensor.unit r : Tensor K J)) (Tensor.unit r) := by
  classical
  refine restrEq_of_equivs (fun _ => Equiv.refl _) (fun g => ?_)
  obtain ⟨f, rfl⟩ := (Equiv.piCongrLeft' (fun _ : J => Fin r) π).surjective g
  refine (permTensor_coeff_pull π (Tensor.unit r) f).trans ?_
  show ∑ s : Fin r, ∏ i : J, (if f i = s then (1 : K) else 0) =
    ∑ s : Fin r, ∏ j : J, (if f (π.symm j) = s then (1 : K) else 0)
  refine Finset.sum_congr rfl fun s _ =>
    (Equiv.prod_comp π.symm (fun i => if f i = s then (1 : K) else 0)).symm

theorem permTensor_comp (π σ : Equiv.Perm J) (T : Tensor K J) :
    RestrEq (permTensor (π * σ) T) (permTensor π (permTensor σ T)) := by
  refine restrEq_of_equivs (fun _ => Equiv.refl _) (fun g => ?_)
  obtain ⟨f, rfl⟩ := (Equiv.piCongrLeft' T.idx (π * σ)).surjective g
  change (permTensor (π * σ) T).coeff (fun j => f ((π * σ).symm j)) =
    (permTensor π (permTensor σ T)).coeff (fun j => f (σ.symm (π.symm j)))
  rw [permTensor_coeff_pull, permTensor_coeff_pull π (permTensor σ T) (fun j => f (σ.symm j)),
    permTensor_coeff_pull]

theorem permTensor_wire (π : Equiv.Perm J) (a b : J) (m : ℕ) :
    RestrEq (permTensor π (Tensor.wire s(a, b) m : Tensor K J))
      (Tensor.wire s(π a, π b) m) := by
  classical
  have hmem : ∀ j : J, π.symm j ∈ s(a, b) ↔ j ∈ s(π a, π b) := fun j => by
    simp only [Sym2.mem_iff]
    constructor
    · rintro (h | h) <;> [left; right] <;> exact (π.symm_apply_eq.1 h)
    · rintro (h | h) <;> [left; right] <;> exact (π.symm_apply_eq.2 h)
  let eqv : ∀ j : J, Fin (if π.symm j ∈ s(a, b) then m else 1) ≃
      Fin (if j ∈ s(π a, π b) then m else 1) :=
    fun j => finCongr (if_congr (hmem j) rfl rfl)
  refine restrEq_of_equivs eqv (fun g => ?_)
  obtain ⟨f, rfl⟩ := (Equiv.piCongrLeft' (fun j : J => Fin (if j ∈ s(a, b) then m else 1)) π).surjective g
  refine (permTensor_coeff_pull π (Tensor.wire s(a, b) m) f).trans ?_
  show (Tensor.wire s(a, b) m : Tensor K J).coeff f =
    (Tensor.wire s(π a, π b) m : Tensor K J).coeff (fun j => eqv j (f (π.symm j)))
  rw [wire_coeff, wire_coeff]
  congr 1; apply propext
  have hval : ∀ j : J, (eqv j (f (π.symm j))).val = (f (π.symm j)).val := fun j => by simp [eqv]
  simp_rw [hval]
  constructor
  · intro H v w hv hw
    exact H (π.symm v) (π.symm w) ((hmem v).2 hv) ((hmem w).2 hw)
  · intro H v w hv hw
    have h1 := H (π v) (π w) ((hmem (π v)).1 (by simpa using hv)) ((hmem (π w)).1 (by simpa using hw))
    have hfv : ∀ x : J, (f (π.symm (π x))).val = (f x).val := fun x => by
      have hx : π.symm (π x) = x := π.symm_apply_apply x
      revert hx; generalize π.symm (π x) = y; rintro rfl; rfl
    rwa [hfv v, hfv w] at h1

/-- **Lemma `lem:H14-basic`(d)**: pulling back a spectral point by a leg permutation `π`. -/
def comapPerm (F : SpectralPoint K J) (π : Equiv.Perm J) : SpectralPoint K J where
  toFun T := F (permTensor π T)
  map_unit' r := by rw [sp_eq_of_restrEq F (permTensor_unit π r), F.map_unit' r]
  mono' _ _ h := F.mono' _ _ (permTensor_mono π h)
  map_dsum' X Y := by rw [sp_eq_of_restrEq F (permTensor_dsum π X Y), F.map_dsum']
  map_tmul' X Y := by rw [sp_eq_of_restrEq F (permTensor_tmul π X Y), F.map_tmul']

theorem comapPerm_d (F : SpectralPoint K J) (π : Equiv.Perm J) (a b : J) :
    (comapPerm F π).d a b = F.d (π a) (π b) := by
  unfold SpectralPoint.d SpectralPoint.price comapPerm
  dsimp only
  rw [sp_eq_of_restrEq F (permTensor_wire π a b 2)]

end Perm

/-! ### Positivity of total edge exponent (`lem:H14-sum-ge-1`) -/

section SumEdgeGeOne

variable {K : Type u} [Field K]

theorem unit_le_graphTensor_top {n : ℕ} (hn : 2 ≤ n) :
    (Tensor.unit 2 : Tensor K (Fin n)) ≤ graphTensor K (⊤ : SimpleGraph (Fin n)) 2 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine le_of_maps (X := Tensor.unit 2) (Y := graphTensor K (⊤ : SimpleGraph (Fin n)) 2)
    (fun v (c : Fin 2) (e : (⊤ : SimpleGraph (Fin n)).edgeSet) =>
      if h : v ∈ e.1 then Fin.cast (ite_eq_left h).symm c
      else ⟨0, by rw [ite_eq_right h]; norm_num⟩)
    (fun (i : (j : Fin n) → Fin 2) => ?_)
  let g : (v : Fin n) → (e : (⊤ : SimpleGraph (Fin n)).edgeSet) → Fin (if v ∈ e.1 then 2 else 1) :=
    fun v e => if h : v ∈ e.1 then Fin.cast (ite_eq_left h).symm (i v)
      else ⟨0, by rw [ite_eq_right h]; norm_num⟩
  have hgval : ∀ (v : Fin n) (e : (⊤ : SimpleGraph (Fin n)).edgeSet) (hv : v ∈ e.1),
      (g v e).val = (i v).val := fun v e hv => by
    simp only [g, dite_eq_left hv, Fin.val_cast]
  have hG := graphTensor_coeff K (⊤ : SimpleGraph (Fin n)) 2 g
  have hU := unit_coeff (K := K) (J := Fin n) 2 i
  change (Tensor.unit 2 : Tensor K (Fin n)).coeff i = (graphTensor K (⊤ : SimpleGraph (Fin n)) 2).coeff g
  rw [hU, hG]
  by_cases hconst : ∃ s : Fin 2, ∀ v : Fin n, i v = s
  · rw [ite_eq_left hconst]
    symm
    refine Finset.prod_eq_one fun e _ => ?_
    rcases hconst with ⟨s, hs⟩
    rw [ite_eq_left fun v w hv hw => by rw [hgval v e hv, hgval w e hw, hs v, hs w]]
  · rw [ite_eq_right hconst]
    symm
    have hex : ∃ v : Fin n, i v ≠ i ⟨0, by omega⟩ := by
      by_contra hall; push Not at hall; exact hconst ⟨i ⟨0, by omega⟩, hall⟩
    obtain ⟨v, hv⟩ := hex
    have hv0 : v ≠ ⟨0, by omega⟩ := fun h => hv (by rw [h])
    have hadj : (⊤ : SimpleGraph (Fin n)).Adj v ⟨0, by omega⟩ := hv0
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨s(v, ⟨0, by omega⟩), hadj⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet)) ?_
    rw [ite_eq_right]
    intro H
    have h := H v ⟨0, by omega⟩ (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    rw [hgval v _ (Sym2.mem_mk_left _ _), hgval _ _ (Sym2.mem_mk_right _ _)] at h
    exact hv (Fin.ext h)

/-- **Lemma `lem:H14-sum-ge-1`**: for `n ≥ 2` and any spectral point `F` on `Fin n`,
`∑_{i, j} d_F(i, j) ≥ 2` (equivalently `∑_{i < j} d_F(i, j) ≥ 1`). -/
theorem sum_d_ge_two {n : ℕ} (hn : 2 ≤ n) (F : SpectralPoint K (Fin n)) :
    2 ≤ ∑ i : Fin n, ∑ j : Fin n, F.d i j := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hle := F.mono' _ _ (unit_le_graphTensor_top (K := K) hn)
  rw [F.map_unit' 2] at hle
  unfold graphTensor at hle
  rw [sp_map_bigTmul] at hle
  have hleR : (2 : ℝ) ≤ ∏ e : (⊤ : SimpleGraph (Fin n)).edgeSet, (F (Tensor.wire e.1 2) : ℝ) := by
    exact_mod_cast hle
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hleR
  rw [Real.logb_self_eq_one (by norm_num),
    Real.logb_prod _ _ (fun e _ => ne_of_gt (lt_of_lt_of_le one_pos (sp_one_le_wire F e.1 (by omega))))] at hlog
  -- Relate `2 * ∑_{e ∈ E(K_n)} d(e)` to `∑_{i, j} d(i, j)`.
  have hedge : 2 * ∑ e : (⊤ : SimpleGraph (Fin n)).edgeSet, Real.logb 2 (F (Tensor.wire e.1 2) : ℝ) =
      ∑ i : Fin n, ∑ j : Fin n, F.d i j := by
    have hsplit : ∑ i : Fin n, ∑ j : Fin n, F.d i j =
        ∑ i : Fin n, ∑ j : Fin n,
          ((if i < j then F.d i j else 0) + (if j < i then F.d i j else 0)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, not_lt.2 h.le]
      · simp [sp_d_self]
      · simp [h, not_lt.2 h.le]
    rw [hsplit]
    simp_rw [Finset.sum_add_distrib]
    have hsym : ∑ i : Fin n, ∑ j : Fin n, (if j < i then F.d i j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, (if i < j then F.d i j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [sp_d_comm F j i]
    rw [hsym, ← two_mul]
    congr 1
    let S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
    have hsum_S : ∑ i : Fin n, ∑ j : Fin n, (if i < j then F.d i j else 0) =
        ∑ p ∈ S, F.d p.1 p.2 := by
      rw [← Fintype.sum_prod_type', Finset.sum_filter]
    rw [hsum_S]
    symm
    refine Finset.sum_bij (fun p hp =>
        (⟨s(p.1, p.2), by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ne_of_lt hp⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet)) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hsym2 : s(p₁.1, p₁.2) = s(p₂.1, p₂.2) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.1 hsym2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso; rw [h1, h2] at hp₁; exact lt_asymm hp₁ hp₂
    · intro e _
      obtain ⟨⟨u, v⟩, huv⟩ := Quot.exists_rep e.1
      have hne : u ≠ v := by
        have hmem : e.1 ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := e.2
        rw [← huv] at hmem; exact hmem
      rcases lt_or_gt_of_ne hne with h | h
      · refine ⟨(u, v), by simp [S, h], Subtype.ext huv⟩
      · refine ⟨(v, u), by simp [S, h], Subtype.ext (by show s(v, u) = e.1; rw [Sym2.eq_swap]; exact huv)⟩
    · intro p _; rfl
  linarith

end SumEdgeGeOne

/-! ### Lagrange interpolation & weight degenerations (`lem:H14-degen-monotone`) -/

section LagrangeAndDegen

variable {K : Type u} [Field K]

/-- In an infinite field, there exist `N` pairwise distinct nonzero elements. -/
theorem exists_distinct_nonzero_of_infinite [Infinite K] (N : ℕ) :
    ∃ ξ : Fin N → K, Function.Injective ξ ∧ ∀ r, ξ r ≠ 0 := by
  let f : ℕ ↪ K := Infinite.natEmbedding K
  by_cases h0 : ∃ m : ℕ, f m = 0
  · obtain ⟨m₀, hm₀⟩ := h0
    refine ⟨fun r => f (r.val + m₀ + 1), ?_, ?_⟩
    · intro a b hab
      have := f.injective hab
      exact Fin.ext (by omega)
    · intro r hzero
      have := f.injective (hzero.trans hm₀.symm)
      omega
  · refine ⟨fun r => f r.val, fun a b hab => Fin.ext (f.injective hab),
      fun r hzero => h0 ⟨r.val, hzero⟩⟩

/-- Lagrange basis coefficients for `D` distinct nodes `ξ : Fin D → K`:
`∑_r (ξ r)^m * λ(r, k) = δ_{m, k}` for all `m, k < D`. -/
theorem lagrange_power_sum {D : ℕ} (ξ : Fin D → K) (hinj : Function.Injective ξ) :
    ∃ lam : Fin D → ℕ → K,
      ∀ m k : ℕ, m < D → k < D →
        ∑ r : Fin D, (ξ r) ^ m * lam r k = if m = k then 1 else 0 := by
  classical
  refine ⟨fun r k => (Lagrange.basis Finset.univ ξ r).coeff k, fun m k hm _ => ?_⟩
  have hvs : Set.InjOn ξ (Finset.univ : Finset (Fin D)) := fun a _ b _ h => hinj h
  have hdeg : (Polynomial.X ^ m : Polynomial K).degree < #(Finset.univ : Finset (Fin D)) := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hm
  have heq : (Polynomial.X ^ m : Polynomial K) =
      ∑ r : Fin D, Polynomial.C ((ξ r) ^ m) * Lagrange.basis Finset.univ ξ r := by
    have h1 := Lagrange.eq_interpolate (f := (Polynomial.X ^ m : Polynomial K)) hvs hdeg
    change Polynomial.X ^ m = ∑ r : Fin D,
      Polynomial.C ((Polynomial.X ^ m : Polynomial K).eval (ξ r)) * Lagrange.basis Finset.univ ξ r at h1
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using h1
  have hcoeff := congrArg (fun p : Polynomial K => p.coeff k) heq
  rw [Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff] at hcoeff
  simp only [Polynomial.coeff_C_mul] at hcoeff
  rw [← hcoeff]
  by_cases hmk : m = k
  · simp [hmk]
  · simp [hmk, Ne.symm hmk]

/-- Product of integer powers of a nonzero field element equals the power of the sum. -/
theorem finset_prod_zpow {ι : Type*} (s : Finset ι) {a : K} (ha : a ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ha]

/-- Weight-zero part `T^{[0]}` of a tensor `T` with respect to integer weights `w`. -/
def weightZero {J : Type} [Fintype J] (T : Tensor K J) (w : (j : J) → T.idx j → ℤ) : Tensor K J where
  idx := T.idx
  fintype := T.fintype
  coeff i := if ∑ j, w j (i j) = 0 then T.coeff i else 0

/-- **Lemma `lem:H14-degen-monotone`**: over an infinite field `K`, if all nonzero terms of `T`
have nonnegative total weight under `w`, then `F(T^{[0]}) ≤ F(T)` for every spectral point `F`. -/
theorem sp_weightZero_le [Infinite K] {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (F : SpectralPoint K J) (T : Tensor K J) (w : (j : J) → T.idx j → ℤ)
    (hw : ∀ i, T.coeff i ≠ 0 → 0 ≤ ∑ j, w j (i j)) :
    F (weightZero T w) ≤ F T := by
  classical
  set L : ℕ := (Finset.univ : Finset ((j : J) → T.idx j)).sup fun i => (∑ j, w j (i j)).toNat
  let F_eps : K → Tensor K J := fun ε =>
    { idx := T.idx
      fintype := T.fintype
      coeff := fun i => ε ^ (∑ j, w j (i j)) * T.coeff i }
  have hF_eps_le : ∀ ε : K, ε ≠ 0 → F_eps ε ≤ T := by
    intro ε hε
    refine ⟨fun j a b => if a = b then ε ^ (w j a) else 0, fun i => ?_⟩
    show ε ^ (∑ j, w j (i j)) * T.coeff i =
      ∑ i' : (j : J) → T.idx j, (∏ j, if i j = i' j then ε ^ (w j (i j)) else 0) * T.coeff i'
    have hkey : ∀ i' : (j : J) → T.idx j,
        (∏ j, if i j = i' j then ε ^ (w j (i j)) else 0) * T.coeff i' =
          if i' = i then ε ^ (∑ j, w j (i j)) * T.coeff i else 0 := by
      intro i'
      by_cases hi : i' = i
      · subst hi
        simp only [ite_true]
        rw [finset_prod_zpow _ hε]
      · rw [ite_eq_right hi]
        have hex : ∃ j, i j ≠ i' j := by
          by_contra hall; push Not at hall; exact hi (funext fun j => (hall j).symm)
        obtain ⟨j, hj⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), zero_mul]
    simp_rw [hkey]
    simp
  have hpow_bound : ∀ m : ℕ, 1 ≤ m →
      (F (weightZero T w) : ℝ) ^ m ≤ ((m * L + 1 : ℕ) : ℝ) * (F T : ℝ) ^ m := by
    intro m hm
    set N := m * L + 1
    obtain ⟨ε, hinj, hε0⟩ := exists_distinct_nonzero_of_infinite (K := K) N
    obtain ⟨lam, hlam⟩ := lagrange_power_sum ε hinj
    let totWt : ((j : J) → Fin m → T.idx j) → ℕ :=
      fun i => ∑ t : Fin m, (∑ j : J, w j (i j t)).toNat
    have htot_le : ∀ i, totWt i ≤ m * L := fun i => by
      calc ∑ t : Fin m, (∑ j : J, w j (i j t)).toNat
          ≤ ∑ _t : Fin m, L := Finset.sum_le_sum fun t _ =>
              Finset.le_sup (f := fun g : (j : J) → T.idx j => (∑ j, w j (g j)).toNat)
                (Finset.mem_univ (fun j => i j t))
        _ = m * L := by simp
    have hcoeff_comb : ∀ i : (j : J) → Fin m → T.idx j,
        ((weightZero T w).tpow m).coeff i =
          ∑ r : Fin N, lam r 0 * ((F_eps (ε r)).tpow m).coeff i := by
      intro i
      by_cases hT0 : (T.tpow m).coeff i = 0
      · have hT0' : ∏ t : Fin m, T.coeff (fun j => i j t) = 0 := hT0
        have hL0 : ((weightZero T w).tpow m).coeff i = 0 := by
          show ∏ t : Fin m, (if ∑ j, w j (i j t) = 0 then T.coeff (fun j => i j t) else 0) = 0
          obtain ⟨t, _, ht⟩ := Finset.prod_eq_zero_iff.1 hT0'
          exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
        have hR0 : ∀ r : Fin N, ((F_eps (ε r)).tpow m).coeff i = 0 := fun r => by
          show ∏ t : Fin m, (ε r ^ (∑ j, w j (i j t)) * T.coeff (fun j => i j t)) = 0
          rw [Finset.prod_mul_distrib, hT0', mul_zero]
        rw [hL0]
        symm
        exact Finset.sum_eq_zero fun r _ => by rw [hR0 r, mul_zero]
      · have hne : ∀ t : Fin m, T.coeff (fun j => i j t) ≠ 0 := fun t ht =>
          hT0 (Finset.prod_eq_zero (Finset.mem_univ t) ht)
        have hnn : ∀ t : Fin m, 0 ≤ ∑ j, w j (i j t) := fun t => hw _ (hne t)
        have hFeps_eq : ∀ r : Fin N, ((F_eps (ε r)).tpow m).coeff i =
            (ε r) ^ (totWt i) * (T.tpow m).coeff i := fun r => by
          show ∏ t : Fin m, (ε r ^ (∑ j, w j (i j t)) * T.coeff (fun j => i j t)) = _
          rw [Finset.prod_mul_distrib]
          congr 1
          have h1 : ∀ t : Fin m, ε r ^ (∑ j, w j (i j t)) =
              ε r ^ (∑ j, w j (i j t)).toNat := fun t => by
            rw [← zpow_natCast, Int.toNat_of_nonneg (hnn t)]
          simp_rw [h1, Finset.prod_pow_eq_pow_sum]
          rfl
        have hT0_eq : ((weightZero T w).tpow m).coeff i =
            (if totWt i = 0 then (1 : K) else 0) * (T.tpow m).coeff i := by
          show ∏ t : Fin m, (if ∑ j, w j (i j t) = 0 then T.coeff (fun j => i j t) else 0) = _
          have hiff : totWt i = 0 ↔ ∀ t : Fin m, ∑ j, w j (i j t) = 0 := by
            simp only [totWt, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
            constructor
            · intro h t; have := h t; have := hnn t; omega
            · intro h t; rw [h t]; rfl
          by_cases hz : totWt i = 0
          · rw [ite_eq_left hz, one_mul]
            exact Finset.prod_congr rfl fun t _ => by rw [ite_eq_left (hiff.1 hz t)]
          · rw [ite_eq_right hz, zero_mul]
            have hex : ∃ t : Fin m, ∑ j, w j (i j t) ≠ 0 := by
              by_contra hall; push Not at hall; exact hz (hiff.2 hall)
            obtain ⟨t, ht⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [ite_eq_right ht])
        rw [hT0_eq]
        simp_rw [hFeps_eq, ← mul_assoc, ← Finset.sum_mul]
        congr 1
        have hlt_tot : totWt i < N := Nat.lt_succ_of_le (htot_le i)
        have hsum := hlam (totWt i) 0 hlt_tot (Nat.succ_pos _)
        simp_rw [mul_comm (lam _ 0) ((ε _) ^ totWt i)]
        exact hsum.symm
    have hcomb_le : (weightZero T w).tpow m ≤ (T.tpow m).tmul (Tensor.unit N) := by
      have h1 := linear_comb_le_tmul_unit (T := T.tpow m)
        (idx := fun j => Fin m → T.idx j)
        (R := fun r => ((F_eps (ε r)).tpow m).coeff)
        (c := fun r => lam r 0)
        (fun r => tpow_mono (hF_eps_le (ε r) (hε0 r)) m)
      let S : Tensor K J :=
        { idx := fun j => Fin m → T.idx j
          coeff := fun i => ∑ r : Fin N, lam r 0 * ((F_eps (ε r)).tpow m).coeff i }
      have hleS : (weightZero T w).tpow m ≤ S :=
        le_of_maps (X := (weightZero T w).tpow m) (Y := S) (fun _ x => x) hcoeff_comb
      exact Tensor.le_trans' hleS h1
    have hFm := F.mono' _ _ hcomb_le
    rw [F.map_tmul', F.map_unit' N, sp_map_tpow, sp_map_tpow] at hFm
    have hFmR : (F (weightZero T w) : ℝ) ^ m ≤ (F T : ℝ) ^ m * (N : ℝ) := by
      exact_mod_cast hFm
    linarith
  change (F (weightZero T w) : ℝ) ≤ (F T : ℝ)
  set a : ℝ := (F (weightZero T w) : ℝ)
  set b : ℝ := (F T : ℝ)
  have ha0 : 0 ≤ a := NNReal.coe_nonneg _
  have hb0 : 0 ≤ b := NNReal.coe_nonneg _
  by_contra hlt
  rw [not_le] at hlt
  rcases eq_or_lt_of_le hb0 with hb | hb
  · have h1 := hpow_bound 1 le_rfl
    rw [← hb] at h1
    simp at h1
    linarith
  · set δ : ℝ := (a - b) / b
    have hδ : 0 < δ := div_pos (by linarith) hb
    have hab : a / b = 1 + δ := by
      dsimp only [δ]; field_simp; ring
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * ((L : ℝ) + 2) / δ ^ 2 + 2)
    have h2le : (2 : ℝ) ≤ 2 * ((L : ℝ) + 2) / δ ^ 2 + 2 := by
      have : (0 : ℝ) ≤ 2 * ((L : ℝ) + 2) / δ ^ 2 := by positivity
      linarith
    have hm2 : 2 ≤ m := by
      have : (2 : ℝ) < (m : ℝ) := lt_of_le_of_lt h2le hm
      exact_mod_cast this.le
    have h1 := hpow_bound m (by omega)
    have hratio : (1 + δ) ^ m ≤ (m : ℝ) * (L : ℝ) + 1 := by
      have hdiv : (a / b) ^ m ≤ ((m * L + 1 : ℕ) : ℝ) := by
        rw [div_pow, div_le_iff₀ (pow_pos hb m)]
        exact h1
      rw [hab] at hdiv
      push_cast at hdiv
      exact hdiv
    have hquad : ∀ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hlin : 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := by
          clear ih
          induction k with
          | zero => simp
          | succ r ihr =>
              rw [pow_succ]; push_cast
              have h1 : (1 + (r : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ r * (1 + δ) :=
                mul_le_mul_of_nonneg_right ihr (by linarith)
              have h2 : 0 ≤ (r : ℝ) * δ ^ 2 := by positivity
              nlinarith
        have hstep : (1 + δ) ^ (k + 1) = (1 + δ) ^ k + δ * (1 + δ) ^ k := by ring
        rw [hstep]
        push_cast
        have h1' : δ * (1 + (k : ℝ) * δ) ≤ δ * (1 + δ) ^ k :=
          mul_le_mul_of_nonneg_left hlin hδ.le
        nlinarith
    have hq := hquad m
    have hm_gt : 2 * ((L : ℝ) + 2) / δ ^ 2 < (m : ℝ) - 1 := by linarith
    have hm_mul : 2 * ((L : ℝ) + 2) < ((m : ℝ) - 1) * δ ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos hδ)).1 hm_gt
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hbig : (m : ℝ) * ((L : ℝ) + 2) < (m : ℝ) * ((m : ℝ) - 1) / 2 * δ ^ 2 := by
      have := mul_lt_mul_of_pos_left hm_mul hm_pos
      linarith
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith

end LagrangeAndDegen

/-! ### Polynomial multiplication tensors `C_n(a)` (`def:H14-C`, `lem:H14-rank-C`, `lem:H14-C-identities`) -/

section PolyMul

variable (K : Type u) [Field K]

/-- Output dimension `D(a) = 1 + ∑_{j=0}^{l} (a_j - 1)` of `C_{l+2}(a)`. -/
def polyDim {l : ℕ} (a : Fin (l + 1) → ℕ) : ℕ :=
  1 + ∑ j : Fin (l + 1), (a j - 1)

theorem polyDim_pos {l : ℕ} (a : Fin (l + 1) → ℕ) : 1 ≤ polyDim a := by
  unfold polyDim; omega

/-- Leg-by-leg local dimensions of `C_{l+2}(a)`: `a j` on input leg `j < l + 1`, `polyDim a` on
output leg `l + 1`. -/
def polyDimAt {l : ℕ} (a : Fin (l + 1) → ℕ) (i : Fin (l + 2)) : ℕ :=
  if h : i.val < l + 1 then a ⟨i.val, h⟩ else polyDim a

theorem polyDimAt_castSucc {l : ℕ} (a : Fin (l + 1) → ℕ) (j : Fin (l + 1)) :
    polyDimAt a j.castSucc = a j := by
  unfold polyDimAt
  rw [dite_eq_left (show (j.castSucc : Fin (l + 2)).val < l + 1 from j.isLt)]
  rfl

theorem polyDimAt_last {l : ℕ} (a : Fin (l + 1) → ℕ) :
    polyDimAt a (Fin.last (l + 1)) = polyDim a := by
  unfold polyDimAt
  rw [dite_eq_right (show ¬ (Fin.last (l + 1) : Fin (l + 2)).val < l + 1 from Nat.lt_irrefl _)]

/-- **Polynomial multiplication tensor** `C_{l+2}(a)` (`def:H14-C`) on `l + 2` parties:
input legs `0, …, l` of dimensions `a 0, …, a l`, output leg `l + 1` of dimension `D(a)`,
coefficient `1` if `∑_{j ≤ l} g_j = g_{l+1}` and `0` otherwise. -/
def polyMul {l : ℕ} (a : Fin (l + 1) → ℕ) : Tensor K (Fin (l + 2)) :=
  Tensor.ofArray (polyDimAt a) fun g =>
    if (∑ j : Fin (l + 1), (g j.castSucc).val) = (g (Fin.last (l + 1))).val then 1 else 0

theorem polyMul_nonzero {l : ℕ} (a : Fin (l + 1) → ℕ) (ha : ∀ j, 1 ≤ a j) :
    (polyMul K a).Nonzero := by
  have hpos : ∀ i : Fin (l + 2), 0 < polyDimAt a i := fun i => by
    unfold polyDimAt
    split_ifs with h
    · exact Nat.lt_of_lt_of_le Nat.zero_lt_one (ha ⟨i.val, h⟩)
    · exact polyDim_pos a
  refine ⟨fun i => ⟨0, hpos i⟩, ?_⟩
  show (if (∑ _j : Fin (l + 1), (0 : ℕ)) = 0 then (1 : K) else 0) ≠ 0
  simp

/-- **Lemma `lem:H14-rank-C`** (upper bound over infinite fields): `C_{l+2}(a) ≤ ⟨D(a)⟩`. -/
theorem polyMul_le_unit [Infinite K] {l : ℕ} (a : Fin (l + 1) → ℕ) (ha : ∀ j, 1 ≤ a j) :
    polyMul K a ≤ Tensor.unit (polyDim a) := by
  classical
  set D := polyDim a
  obtain ⟨ξ, hinj, _⟩ := exists_distinct_nonzero_of_infinite (K := K) D
  obtain ⟨lam, hlam⟩ := lagrange_power_sum ξ hinj
  refine le_unit_of_hasDecomp
    ⟨fun r i (x : Fin (polyDimAt a i)) =>
        if i.val < l + 1 then (ξ r) ^ x.val else lam r x.val,
      fun (g : (i : Fin (l + 2)) → Fin (polyDimAt a i)) => ?_⟩
  show (if (∑ j : Fin (l + 1), (g j.castSucc).val) = (g (Fin.last (l + 1))).val then (1 : K) else 0) =
    ∑ r : Fin D, ∏ i : Fin (l + 2), if i.val < l + 1 then (ξ r) ^ (g i).val else lam r (g i).val
  have hprod : ∀ r : Fin D,
      (∏ i : Fin (l + 2), if i.val < l + 1 then (ξ r) ^ (g i).val else lam r (g i).val) =
      (ξ r) ^ (∑ j : Fin (l + 1), (g j.castSucc).val) * lam r (g (Fin.last (l + 1))).val := by
    intro r
    rw [Fin.prod_univ_castSucc]
    have hlt : ∀ j : Fin (l + 1), (j.castSucc : Fin (l + 2)).val < l + 1 := fun j => j.isLt
    have hlast : ¬ (Fin.last (l + 1) : Fin (l + 2)).val < l + 1 := Nat.lt_irrefl _
    simp only [hlt, hlast, ite_true, ite_false, Finset.prod_pow_eq_pow_sum]
  simp_rw [hprod]
  have hsum_lt : (∑ j : Fin (l + 1), (g j.castSucc).val) < D := by
    have hle : ∑ j : Fin (l + 1), (g j.castSucc).val ≤ ∑ j : Fin (l + 1), (a j - 1) :=
      Finset.sum_le_sum fun j _ => by
        have hlt : (g j.castSucc).val < a j :=
          lt_of_lt_of_eq (g j.castSucc).isLt (polyDimAt_castSucc a j)
        have := ha j; omega
    change _ < 1 + ∑ j : Fin (l + 1), (a j - 1)
    omega
  have hk_lt : (g (Fin.last (l + 1))).val < D :=
    lt_of_lt_of_eq (g (Fin.last (l + 1))).isLt (polyDimAt_last a)
  exact (hlam _ _ hsum_lt hk_lt).symm

/-- **Lemma `lem:H14-C-identities`(a)**: for `b ≥ 1`, `C_{l+2}(1, …, 1, b) ~ E_{l, l+1}(b)`. -/
theorem polyMul_single_restrEq_wire {l : ℕ} {b : ℕ} (hb : 1 ≤ b) :
    RestrEq (polyMul K (Fin.snoc (fun _ : Fin l => 1) b))
      (Tensor.wire s((Fin.last l).castSucc, Fin.last (l + 1)) b) := by
  classical
  let a : Fin (l + 1) → ℕ := Fin.snoc (fun _ : Fin l => 1) b
  have hD : polyDim a = b := by
    unfold polyDim
    rw [Fin.sum_univ_castSucc]
    have h0 : ∑ j : Fin l, (a j.castSucc - 1) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [a]
    rw [h0, zero_add]
    have hlast : a (Fin.last l) = b := by simp [a]
    rw [hlast]
    omega
  let e : Sym2 (Fin (l + 2)) := s((Fin.last l).castSucc, Fin.last (l + 1))
  have hlast_mem : Fin.last (l + 1) ∈ e := Sym2.mem_mk_right _ _
  have hpen_mem : (Fin.last l).castSucc ∈ e := Sym2.mem_mk_left _ _
  have hdim_eq : ∀ i : Fin (l + 2), polyDimAt a i = if i ∈ e then b else 1 := fun i => by
    by_cases hi : i.val < l + 1
    · have heq : i = (⟨i.val, hi⟩ : Fin (l + 1)).castSucc := Fin.ext rfl
      rw [heq, polyDimAt_castSucc]
      by_cases hil : i.val = l
      · have h1 : (⟨i.val, hi⟩ : Fin (l + 1)) = Fin.last l := Fin.ext hil
        rw [h1, ite_eq_left hpen_mem]
        simp [a]
      · have hlt : i.val < l := by omega
        have h1 : (⟨i.val, hi⟩ : Fin (l + 1)) = (⟨i.val, hlt⟩ : Fin l).castSucc := Fin.ext rfl
        have hnmem : (⟨i.val, hi⟩ : Fin (l + 1)).castSucc ∉ e := by
          intro hm
          rcases Sym2.mem_iff.1 hm with h | h <;> { have := congrArg Fin.val h; simp at this; omega }
        rw [ite_eq_right hnmem, h1]
        dsimp only [a]; rw [Fin.snoc_castSucc]
    · have h1 : i = Fin.last (l + 1) := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
      rw [h1, polyDimAt_last, hD, ite_eq_left hlast_mem]
  let eqv : ∀ i : Fin (l + 2), Fin (polyDimAt a i) ≃ Fin (if i ∈ e then b else 1) :=
    fun i => finCongr (hdim_eq i)
  refine restrEq_of_equivs eqv (fun (g : (i : Fin (l + 2)) → Fin (polyDimAt a i)) => ?_)
  show (if (∑ j : Fin (l + 1), (g j.castSucc).val) = (g (Fin.last (l + 1))).val then (1 : K) else 0) =
    (Tensor.wire e b : Tensor K (Fin (l + 2))).coeff (fun i => eqv i (g i))
  rw [wire_coeff]
  have hsum : (∑ j : Fin (l + 1), (g j.castSucc).val) = (g (Fin.last l).castSucc).val := by
    rw [Fin.sum_univ_castSucc]
    have h0 : ∑ j : Fin l, (g j.castSucc.castSucc).val = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hlt : (g j.castSucc.castSucc).val < a j.castSucc :=
          lt_of_lt_of_eq (g j.castSucc.castSucc).isLt (polyDimAt_castSucc a j.castSucc)
        have ha1 : a j.castSucc = 1 := by dsimp only [a]; rw [Fin.snoc_castSucc]
        omega
    rw [h0, zero_add]
  rw [hsum]
  congr 1; apply propext
  have hval : ∀ i : Fin (l + 2), (eqv i (g i)).val = (g i).val := fun i => by simp [eqv]
  simp_rw [hval]
  constructor
  · intro heq v w hv hw
    rcases Sym2.mem_iff.1 hv with rfl | rfl <;> rcases Sym2.mem_iff.1 hw with rfl | rfl
    · rfl
    · exact heq
    · exact heq.symm
    · rfl
  · intro H
    exact H (Fin.last l).castSucc (Fin.last (l + 1)) hpen_mem hlast_mem

/-- Extend a permutation `κ` of the `l + 1` input legs to a permutation of all `l + 2` legs fixing
the output leg `Fin.last (l + 1)`. -/
def extendPerm {l : ℕ} (κ : Equiv.Perm (Fin (l + 1))) : Equiv.Perm (Fin (l + 2)) :=
  { toFun := Fin.lastCases (Fin.last (l + 1)) (fun j => (κ j).castSucc)
    invFun := Fin.lastCases (Fin.last (l + 1)) (fun j => (κ.symm j).castSucc)
    left_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i
    right_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i }

/-- **Lemma `lem:H14-C-identities`(b)**: rearranging input dimensions of `C_{l+2}(a)` permutes
the input legs. -/
theorem polyMul_comp_perm {l : ℕ} (a : Fin (l + 1) → ℕ) (κ : Equiv.Perm (Fin (l + 1))) :
    RestrEq (polyMul K (a ∘ κ)) (permTensor (extendPerm κ.symm) (polyMul K a)) := by
  have hD : polyDim (a ∘ κ) = polyDim a := by
    unfold polyDim; congr 1
    exact Equiv.sum_comp κ (fun j => a j - 1)
  have hsymm_last : (extendPerm κ.symm).symm (Fin.last (l + 1)) = Fin.last (l + 1) := by
    simp [extendPerm]
  have hsymm_cast : ∀ j : Fin (l + 1),
      (extendPerm κ.symm).symm j.castSucc = (κ j).castSucc := fun j => by
    simp [extendPerm]
  have hdim_eq : ∀ i : Fin (l + 2),
      polyDimAt (a ∘ κ) i = polyDimAt a ((extendPerm κ.symm).symm i) := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [hsymm_last, polyDimAt_last, polyDimAt_last, hD]
    · rw [hsymm_cast j, polyDimAt_castSucc, polyDimAt_castSucc]; rfl
  let eqv : ∀ i : Fin (l + 2),
      Fin (polyDimAt (a ∘ κ) i) ≃ Fin (polyDimAt a ((extendPerm κ.symm).symm i)) :=
    fun i => finCongr (hdim_eq i)
  refine restrEq_of_equivs eqv (fun (g : (i : Fin (l + 2)) → Fin (polyDimAt (a ∘ κ) i)) => ?_)
  let f : (i : Fin (l + 2)) → Fin (polyDimAt a i) := fun i =>
    Fin.cast (by
      have := hdim_eq (extendPerm κ.symm i)
      rw [Equiv.symm_apply_apply] at this
      exact this) (g (extendPerm κ.symm i))
  have hf_eq : (fun j => eqv j (g j)) =
      fun j => f ((extendPerm κ.symm).symm j) := by
    funext j
    apply Fin.ext
    have hj : extendPerm κ.symm ((extendPerm κ.symm).symm j) = j :=
      (extendPerm κ.symm).apply_symm_apply j
    simp only [eqv, f, finCongr_apply, Fin.val_cast]
    exact (congrArg (fun k => (g k).val) hj).symm
  show (polyMul K (a ∘ κ)).coeff g =
    (permTensor (extendPerm κ.symm) (polyMul K a)).coeff (fun j => eqv j (g j))
  refine Eq.trans ?_ ((permTensor_coeff_pull (extendPerm κ.symm) (polyMul K a) f).symm.trans
    (congrArg (permTensor (extendPerm κ.symm) (polyMul K a)).coeff hf_eq.symm))
  show (if (∑ j : Fin (l + 1), (g j.castSucc).val) = (g (Fin.last (l + 1))).val then (1 : K) else 0) =
    if (∑ j : Fin (l + 1), (f j.castSucc).val) = (f (Fin.last (l + 1))).val then 1 else 0
  congr 1; apply propext
  have hflast : (f (Fin.last (l + 1))).val = (g (Fin.last (l + 1))).val := by
    dsimp only [f]; rw [Fin.val_cast]
    exact congrArg (fun k => (g k).val) (by simp [extendPerm])
  have hfcast : ∀ j : Fin (l + 1), (f j.castSucc).val = (g (κ.symm j).castSucc).val := fun j => by
    dsimp only [f]; rw [Fin.val_cast]
    exact congrArg (fun k => (g k).val) (by simp [extendPerm])
  rw [hflast]
  simp_rw [hfcast]
  have hsum : ∑ j : Fin (l + 1), (g (κ.symm j).castSucc).val =
      ∑ j : Fin (l + 1), (g j.castSucc).val :=
    Equiv.sum_comp κ.symm (fun j => (g j.castSucc).val)
  rw [hsum]

end PolyMul

end CapsetPaper.PartII.Zhou

end
