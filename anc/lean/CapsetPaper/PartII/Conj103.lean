module

public import CapsetPaper.PartII.Prop82
public import CapsetPaper.PartII.Prop84
public import CapsetPaper.PartII.Prop810
public import CapsetPaper.PartII.Lemma89

/-!
# Evidence for Conjecture 10.3 (Paper II v2)

The v2 open-problems section states the conjecture `τ(C̄_{2m+1}) = L_m`, equivalently
`(n−3)(n+2)²/(4(n+1))` with `n = 2m+1`, and as evidence the two-sided bound
`L_m ≤ τ(C̄_{2m+1}) ≤ L_m + (m−1)/(2m(m+1))` for every `m ≥ 2`: the lower bound from Proposition 8.2
and Lemma 8.9 under (H13), the upper bound from Proposition 8.4 and Proposition 8.11 (b) under (H14).
The file is frozen as a whole (its SHA-256 is in `tools/STATEMENT_HASHES.txt`): the statement
`Conj_10_3_evidence` and the theorems below that prove it.
-/

@[expose] public section

namespace CapsetPaper.PartII

open CapsetPaper

universe u

/-- **Evidence for Conjecture 10.3** (Paper II v2, open problems).

"For every `m ≥ 2`, `L_m ≤ τ(C̄_{2m+1}) ≤ L_m + (m−1)/(2m(m+1))`, with the lower bound under
(H:rect) and the upper under (H:zhou)."  Over every field, both hypotheses as premises (the lower
bound uses only (H13), `tau_cbar_ge`; the upper only (H14), `tau_cbar_le`). -/
def Conj_10_3_evidence : Prop :=
  ∀ (K : Type u) [Field K], H_rect K → H_zhou K → ∀ m : ℕ, 2 ≤ m →
    Lm m ≤ tau K (cycleCompl (2 * m + 1)) ∧
      tau K (cycleCompl (2 * m + 1)) ≤ Lm m + ((m : ℝ) - 1) / (2 * m * ((m : ℝ) + 1))

/-- `L_m = (n−3)(n+2)²/(4(n+1))` for `n = 2m+1`. -/
theorem Lm_eq_of_n (m : ℕ) :
    Lm m = (((2 * m + 1 : ℕ) : ℝ) - 3) * (((2 * m + 1 : ℕ) : ℝ) + 2) ^ 2 /
      (4 * (((2 * m + 1 : ℕ) : ℝ) + 1)) := by
  unfold Lm
  push_cast
  have h : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  field_simp
  ring

/-- The lower bound, under (H13): `L_m ≤ L(C̄_{2m+1}) ≤ τ(C̄_{2m+1})`. -/
theorem tau_cbar_ge (K : Type u) [Field K] (hR : H_rect K) {m : ℕ} (hm : 2 ≤ m) :
    Lm m ≤ tau K (cycleCompl (2 * m + 1)) := by
  have h := lemma_8_9 m hm
  rw [← h.2.2]
  exact h.2.1.trans (CapsetPaper.prop_8_2.1 K hR (Fin (2 * m + 1)) (cycleCompl (2 * m + 1)))

/-- The upper bound, under (H14): `τ(C̄_{2m+1}) ≤ κ_m(C̄_{2m+1}) = L_m + (m−1)/(2m(m+1))`. -/
theorem tau_cbar_le (K : Type u) [Field K] (hZ : H_zhou K) {m : ℕ} (hm : 2 ≤ m) :
    tau K (cycleCompl (2 * m + 1)) ≤ Lm m + ((m : ℝ) - 1) / (2 * m * ((m : ℝ) + 1)) := by
  have h := prop_8_10_b m hm
  rw [← h.2, ← h.1]
  exact CapsetPaper.prop_8_4.2 K hZ (Fin (2 * m + 1)) (cycleCompl (2 * m + 1))

/-- **Evidence for Conjecture 10.3.** -/
theorem conj_10_3_evidence : Conj_10_3_evidence.{u} := fun K _ hR hZ _ hm =>
  ⟨tau_cbar_ge K hR hm, tau_cbar_le K hZ hm⟩

end CapsetPaper.PartII

end
