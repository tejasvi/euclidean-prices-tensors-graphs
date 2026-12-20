import CapsetPaper.PartI.QH.MatStab
import CapsetPaper.PartII.Zhou.Main
import CapsetPaper.PartII.Statements

/-!
# Unified `(H14)`-free wrapper for Paper II v7 §§7.5–7.7 and Part II

Wires `CapsetPaper.PartII.Zhou.zhou_of_H_field` (Appendix C, `app:zhou`) directly into:
1. All 7 `H_zhou`-dependent results of Part I §§7.5–7.7 (`thm74_balanced`, `cor75_oddcubic_upper`,
   `cor75_oddcubic`, `prop78_balanced`, `prop78_oddcubic`, `rem79_m0_6279`, `rem79_uniform_2691`),
   yielding versions with **zero `H_zhou K` (`(H14)`) premise** and **no extra hypotheses** (since
   all 7 already assume `H_field K (AlgebraicClosure K)` = `(H3)`). Combined with the already
   `H_zhou`-free Lemma 7.3 (`QuadHeight`), Corollary 7.7 & Proposition 7.10 (`Cor77Corner`),
   Proposition 7.8 corner (`AsympAndM0`/`Cor77Corner`), and Proposition 7.11 (`MatStab`), this
   discharges `(H14)` across 100% of Paper II v7 §§7.5–7.7.
2. Part II's `CapsetPaper.PartII.Theorem_8_3`, `CapsetPaper.PartII.TheoremC`, and
   `CapsetPaper.PartII.Proposition_8_4` from Paper II Lean v2.4 (`CapsetPaper/PartII/Statements.lean`),
   confirming exact type-level instantiation of Part II's `H_zhou` premise from `(H3)` (`H_field`)
   alone (and unconditionally over infinite fields via `Zhou.zhou_infinite`).
-/

namespace CapsetPaper.PartI.QH

open CapsetPaper CapsetPaper.PartII CapsetPaper.PartII.Zhou

universe u

/-! ### Part I §§7.5–7.7 with `(H14)` (`H_zhou K`) discharged via Appendix C -/

/-- **Theorem 7.4 (`thm:balanced`), `(H14)`-free**: assumes only `(H1)` (at `K` and
`AlgebraicClosure K`), `(H2)`, `(H3)`, `(H5)`, `(H6)`, `(H9)`, `(H10)` (no `H_zhou K`). -/
theorem thm74_balanced_noZhou :
    ∃ (δ₀ C : ℝ), 0 < δ₀ ∧
      ∀ (K : Type u) [Field K], H_calc K → H_calc (AlgebraicClosure K) → H_limits K →
        H_field K (AlgebraicClosure K) → H_geod K → H_cat K → H_patch K →
        H_tripod (AlgebraicClosure K) →
        ∀ (k : ℕ), 2 ≤ k → ∀ (n : Fin k → ℕ), (∀ i, 1 ≤ n i) → 0 < formatWeight n →
          let δ := balance (formatWeights n)
          let Kb := 1 / 2 - δ
          0 < δ → δ ≤ δ₀ →
            Real.logb 2 (formatSup K n) / formatWeight n ≤ Kb + C * δ ^ 2 ∧
            ∀ T : Tensor K (Fin k), (∀ i, Fintype.card (T.idx i) ≤ n i) →
              T.asymptoticRank ≤ (2 : ℝ) ^ (formatWeight n * (Kb + C * δ ^ 2)) := by
  obtain ⟨δ₀, C, hδ₀, h⟩ := thm74_balanced.{u}
  exact ⟨δ₀, C, hδ₀, fun K _ hcalc hcalcK hlim hfield hgeod hcat hpatch htri =>
    h K hcalc hcalcK hlim hfield hgeod hcat hpatch htri (zhou_of_H_field hfield)⟩

/-- **Corollary 7.5, upper bound, `(H14)`-free**: assumes only `(H1)` (at `K` and
`AlgebraicClosure K`), `(H2)`, `(H3)`, `(H5)`, `(H6)`, `(H9)`, `(H10)` (no `H_zhou K`). -/
theorem cor75_oddcubic_upper_noZhou :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K], H_calc K → H_calc (AlgebraicClosure K) → H_limits K →
      H_field K (AlgebraicClosure K) → H_geod K → H_cat K → H_patch K →
      H_tripod (AlgebraicClosure K) →
      ∀ m : ℕ, m₀ ≤ m →
        oddCubicExp K m ≤ (m : ℝ) + 2 / (g0 * (m : ℝ)) ∧
          (m : ℝ) + 2 / (g0 * (m : ℝ)) < (m : ℝ) + 31 / (10 * (m : ℝ)) := by
  obtain ⟨m₀, hm₀⟩ := cor75_oddcubic_upper.{u}
  exact ⟨m₀, fun K _ hcalc hcalcK hlim hfield hgeod hcat hpatch htri =>
    hm₀ K hcalc hcalcK hlim hfield hgeod hcat hpatch htri (zhou_of_H_field hfield)⟩

/-- **Corollary 7.5 (`cor:oddcubic`, combined), `(H14)`-free**: upper bound under `(H1)`–`(H3)`,
`(H5)`, `(H6)`, `(H9)`, `(H10)` (no `H_zhou K`), plus Zhou's lower bound under `(H4)`, `(H7)`,
`(H11)`. -/
theorem cor75_oddcubic_noZhou :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K], H_calc K → H_calc (AlgebraicClosure K) → H_limits K →
      H_field K (AlgebraicClosure K) → H_geod K → H_cat K → H_patch K →
      H_tripod (AlgebraicClosure K) →
      (∀ m : ℕ, m₀ ≤ m →
        oddCubicExp K m ≤ (m : ℝ) + 2 / (g0 * (m : ℝ)) ∧
          (m : ℝ) + 2 / (g0 * (m : ℝ)) < (m : ℝ) + 31 / (10 * (m : ℝ))) ∧
      (H_star K → H_euclid K → H_hull K → ∀ m : ℕ, 1 ≤ m →
        ((m : ℝ) ^ 2) / Real.sqrt ((m : ℝ) ^ 2 - 1 / 4) ≤ oddCubicExp K m) := by
  obtain ⟨m₀, hm₀⟩ := cor75_oddcubic.{u}
  exact ⟨m₀, fun K _ hcalc hcalcK hlim hfield hgeod hcat hpatch htri =>
    hm₀ K hcalc hcalcK hlim hfield hgeod hcat hpatch htri (zhou_of_H_field hfield)⟩

/-- **Proposition 7.8, nearly balanced `5/16` bound, `(H14)`-free**: assumes only `(H1)` (at `K`
and `AlgebraicClosure K`), `(H2)`, `(H3)`, `(H5)`, `(H6)`, `(H9)`, `(H10)` (no `H_zhou K`). -/
theorem prop78_balanced_noZhou :
    ∃ (δ₀ C : ℝ), 0 < δ₀ ∧ 0 < C ∧
      ∀ (K : Type u) [Field K], H_calc K → H_calc (AlgebraicClosure K) → H_limits K →
        H_field K (AlgebraicClosure K) → H_geod K → H_cat K → H_patch K →
        H_tripod (AlgebraicClosure K) →
        ∀ (k : ℕ), 2 ≤ k → ∀ (n : Fin k → ℕ), (∀ i, 1 ≤ n i) → 0 < formatWeight n →
          let δ := balance (formatWeights n)
          let Kb := 1 / 2 - δ
          0 < δ → δ ≤ δ₀ →
            Real.logb 2 (formatSup K n) / formatWeight n ≤
              Kb + (5 + C * δ ^ (1 / 4 : ℝ)) * δ ^ 2 / Kb := by
  obtain ⟨δ₀, C, hδ₀, hC, h⟩ := prop78_balanced.{u}
  exact ⟨δ₀, C, hδ₀, hC, fun K _ hcalc hcalcK hlim hfield hgeod hcat hpatch htri =>
    h K hcalc hcalcK hlim hfield hgeod hcat hpatch htri (zhou_of_H_field hfield)⟩

/-- **Proposition 7.8, odd-cubic `5/16` bound, `(H14)`-free**: assumes only `(H1)` (at `K` and
`AlgebraicClosure K`), `(H2)`, `(H3)`, `(H5)`, `(H6)`, `(H9)`, `(H10)` (no `H_zhou K`). -/
theorem prop78_oddcubic_noZhou :
    ∃ (m₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ (K : Type u) [Field K], H_calc K → H_calc (AlgebraicClosure K) → H_limits K →
        H_field K (AlgebraicClosure K) → H_geod K → H_cat K → H_patch K →
        H_tripod (AlgebraicClosure K) →
        ∀ m : ℕ, m₀ ≤ m →
          oddCubicExp K m ≤ (m : ℝ) + (5 / 16 + C * (m : ℝ) ^ (-(1 / 4 : ℝ))) / (m : ℝ) := by
  obtain ⟨m₀, C, hC, h⟩ := prop78_oddcubic.{u}
  exact ⟨m₀, C, hC, fun K _ hcalc hcalcK hlim hfield hgeod hcat hpatch htri =>
    h K hcalc hcalcK hlim hfield hgeod hcat hpatch htri (zhou_of_H_field hfield)⟩

/-- **Remark 7.9, explicit `m₀ = 6279`, `(H14)`-free**: assumes only `(H1)` (at `K` and
`AlgebraicClosure K`), `(H2)`, `(H3)`, `(H5)`, `(H6)`, `(H9)`, `(H10)` (no `H_zhou K`). -/
theorem rem79_m0_6279_noZhou (K : Type u) [Field K] (hcalc : H_calc K)
    (hcalcK : H_calc (AlgebraicClosure K)) (hlim : H_limits K)
    (hfield : H_field K (AlgebraicClosure K)) (hgeod : H_geod K) (hcat : H_cat K)
    (hpatch : H_patch K) (htri : H_tripod (AlgebraicClosure K))
    (m : ℕ) (hm : 6279 ≤ m) :
    oddCubicExp K m ≤ (m : ℝ) + 2 / (g0 * (m : ℝ)) ∧
      (m : ℝ) + 2 / (g0 * (m : ℝ)) < (m : ℝ) + 31 / (10 * (m : ℝ)) :=
  rem79_m0_6279 K hcalc hcalcK hlim hfield hgeod hcat hpatch htri (zhou_of_H_field hfield) m hm

/-- **Remark 7.9, uniform bound `m + 2691 / m`, `(H14)`-free**: assumes `(H1)` (at `K` and
`AlgebraicClosure K`), `(H2)`, `(H3)`, `(H5)`, `(H6)`, `(H9)`, `(H10)` and `H_liu_odd_first K`
(no `H_zhou K`). -/
theorem rem79_uniform_2691_noZhou (K : Type u) [Field K] (hcalc : H_calc K)
    (hcalcK : H_calc (AlgebraicClosure K)) (hlim : H_limits K)
    (hfield : H_field K (AlgebraicClosure K)) (hgeod : H_geod K) (hcat : H_cat K)
    (hpatch : H_patch K) (htri : H_tripod (AlgebraicClosure K))
    (hliu : H_liu_odd_first K) (m : ℕ) (hm : 1 ≤ m) :
    oddCubicExp K m ≤ (m : ℝ) + 2691 / (m : ℝ) :=
  rem79_uniform_2691 K hcalc hcalcK hlim hfield hgeod hcat hpatch htri
    (zhou_of_H_field hfield) hliu m hm

/-! ### Part II instantiation checks (`Theorem_8_3`, `TheoremC`, `Proposition_8_4`) -/

/-- Exact instantiation of Paper II v2.4's `PartII.Theorem_8_3` (`∀ K, H_zhou K`) from `(H3)`
(`∀ K, H_field K (AlgebraicClosure K)`). -/
theorem partII_theorem_8_3_of_H_field
    (hfield_all : ∀ (K : Type u) [Field K], H_field K (AlgebraicClosure K)) :
    PartII.Theorem_8_3.{u} :=
  fun K _ => zhou_of_H_field (hfield_all K)

/-- Generic `(H14)`-elimination combinator for any Part II theorem parametrized by `H_zhou K`. -/
theorem partII_elim_H_zhou {P : ∀ (K : Type u) [Field K], Prop}
    (h : ∀ (K : Type u) [Field K], H_zhou K → P K) :
    ∀ (K : Type u) [Field K], H_field K (AlgebraicClosure K) → P K :=
  fun K _ hfield => h K (zhou_of_H_field hfield)

/-- Direct instantiation of `PartII.TheoremC` replacing `H_zhou K` with `H_field K (AlgebraicClosure K)`. -/
theorem partII_theoremC_noZhou (hC : PartII.TheoremC.{u}) :
    ∀ (K : Type u) [Field K], H_calc K → H_field K (AlgebraicClosure K) → H_geod K → H_cat K →
      H_rect K → H_wclg K →
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          Fintype.card V ≤ 6 → tau K G = L G) ∧
        tau K (cycleCompl 7) = 81 / 8 ∧ tau K (cycleCompl 9) = 363 / 20 ∧
        tau K (cycleCompl 11) = 169 / 6 ∧ tau K (cycleCompl 13) = 1125 / 28 ∧
        tau K (cycleCompl 15) = 867 / 16 :=
  fun K _ hcalc hfield hgeod hcat hrect hwclg =>
    hC K hcalc hgeod hcat hrect (zhou_of_H_field hfield) hwclg

/-- Direct instantiation of `PartII.Proposition_8_4` replacing `H_zhou K` with
`H_field K (AlgebraicClosure K)` (and unconditionally over infinite fields). -/
theorem partII_prop_8_4_noZhou (h84 : PartII.Proposition_8_4.{u}) :
    (∀ (K : Type u) [Field K], H_calc K → H_field K (AlgebraicClosure K) → H_geod K → H_cat K →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        tau K G ≤ kappa G) ∧
    (∀ (K : Type u) [Field K], H_field K (AlgebraicClosure K) →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        tau K G ≤ kappaM G) ∧
    (∀ (K : Type u) [Field K] [Infinite K],
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        tau K G ≤ kappaM G) :=
  ⟨fun K _ hcalc hfield hgeod hcat => h84.1 K hcalc hgeod hcat (zhou_of_H_field hfield),
   fun K _ hfield => h84.2 K (zhou_of_H_field hfield),
   fun K _ _ => h84.2 K zhou_infinite⟩

end CapsetPaper.PartI.QH
