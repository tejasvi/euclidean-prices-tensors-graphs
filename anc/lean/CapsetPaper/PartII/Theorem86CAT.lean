module

public import CapsetPaper.PartII.Theorem86Full
public import CapsetPaper.PartII.Box.Data.K1K3K2.Graph

/-!
# Theorem 8.6 (i), unconditional: the CAT(0) certificates of `K₁ ∨ (K₃ ⊔ K₂)`

`k1k3k2_cat0 : K1K3K2_CAT0`: every configuration of six points in a CAT(0) space satisfies
`∑_E d ≤ L C(d)` for `K₁ ∨ (K₃ ⊔ K₂)` (`L = 49/8`).  The certificate files
`graphs/cbar/certs/K1K3K2_F015_*` (39417 leaves, with Berg–Nikolaev, book and symmetry-chain rows)
are kernel-checked in `Box.Data.K1K3K2`; configurations in CAT(0) spaces satisfy the rows by
`cat0_Ptolemaic`, `cat0_bergNikolaev` and `cat0_book_row` (`Box.catRows_of_cat0`).
-/

@[expose] public section

namespace CapsetPaper.PartII

universe v

theorem w_tabK1K3K2 : ((49 / 8 : ℚ) : ℝ) ≤ L tabK1K3K2 := by
  have := L_ge_of_weights tabK1K3K2 ![0, 1, 0, 1, 2, 2] 3 3 2
    (by rw [crossWeight_eq_sum]; decide) (by rw [crossWeight_eq_sum]; decide)
    (by rw [crossWeight_eq_sum]; decide)
  have hv : ωQ ((3 : ℕ) : ℚ) ((3 : ℕ) : ℚ) ((2 : ℕ) : ℚ) = 49 / 8 := by
    norm_num [ωQ]
  rwa [hv] at this

/-- The CAT(0) inequality for `K₁ ∨ (K₃ ⊔ K₂)` (CAT(0) box certificates). -/
theorem k1k3k2_cat0 : K1K3K2_CAT0.{v} := by
  intro Y _ hY x
  have hb := Box.Data.K1K3K2.cat_bound _ (Box.catRows_of_cat0 hY x)
  have hc : ((Box.Data.K1K3K2.Lc : ℚ) : ℝ) ≤ L tabK1K3K2 := by
    rw [show (Box.Data.K1K3K2.Lc : ℚ) = 49 / 8 by rfl]; exact w_tabK1K3K2
  exact hb.trans (mul_le_mul_of_nonneg_right hc (Cq_nonneg (dist_pseudometric x).nonneg))

/-- **Theorem 8.6 (i)**. -/
theorem theorem_8_6_i : Theorem_8_6_i.{v} := theorem_8_6_i_of_K1K3K2 k1k3k2_cat0

end CapsetPaper.PartII

end
