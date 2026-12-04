module

public import CapsetPaper.PartII.Box.Data.C15bar.F3_0
public import CapsetPaper.PartII.Box.Data.C15bar.F3_1
public import CapsetPaper.PartII.Box.Data.C15bar.F3_2
public import CapsetPaper.PartII.Box.Data.C15bar.F3_3
public import CapsetPaper.PartII.Box.Data.C15bar.F3_4
public import CapsetPaper.PartII.Box.Data.C15bar.F3_5
public import CapsetPaper.PartII.Box.Data.C15bar.F3_6
public import CapsetPaper.PartII.Box.Data.C15bar.F3_7
public import CapsetPaper.PartII.Box.Data.C15bar.F3_8
public import CapsetPaper.PartII.Box.Data.C15bar.F3_9
public import CapsetPaper.PartII.Box.Data.C15bar.F3_10
public import CapsetPaper.PartII.Box.Data.C15bar.F3_11
public import CapsetPaper.PartII.Box.Data.C15bar.F3_12
public import CapsetPaper.PartII.Box.Data.C15bar.F3_13
public import CapsetPaper.PartII.Box.Data.C15bar.F3_14
public import CapsetPaper.PartII.Box.Data.C15bar.F3_15
public import CapsetPaper.PartII.Box.Data.C15bar.F3_16
public import CapsetPaper.PartII.Box.Data.C15bar.F3_17
public import CapsetPaper.PartII.Box.Data.C15bar.F3_18
public import CapsetPaper.PartII.Box.Data.C15bar.F3_19
public import CapsetPaper.PartII.Box.Data.C15bar.F3_20
public import CapsetPaper.PartII.Box.Data.C15bar.F3_21
public import CapsetPaper.PartII.Box.Data.C15bar.F3_22
public import CapsetPaper.PartII.Box.Data.C15bar.F3_23
public import CapsetPaper.PartII.Box.Data.C15bar.F3_24
public import CapsetPaper.PartII.Box.Data.C15bar.F3_25
public import CapsetPaper.PartII.Box.Data.C15bar.F3_26
public import CapsetPaper.PartII.Box.Data.C15bar.F3_27
public import CapsetPaper.PartII.Box.Data.C15bar.F3_28
public import CapsetPaper.PartII.Box.Data.C15bar.F3_29
public import CapsetPaper.PartII.Box.Data.C15bar.F3_30
public import CapsetPaper.PartII.Box.Data.C15bar.F3_31
public import CapsetPaper.PartII.Box.Data.C15bar.F3_32
public import CapsetPaper.PartII.Box.Data.C15bar.F3_33
public import CapsetPaper.PartII.Box.Data.C15bar.F3_34
public import CapsetPaper.PartII.Box.Data.C15bar.F3_35
public import CapsetPaper.PartII.Box.Data.C15bar.F3_36
public import CapsetPaper.PartII.Box.Data.C15bar.F3_37
public import CapsetPaper.PartII.Box.Data.C15bar.F3_38
public import CapsetPaper.PartII.Box.Data.C15bar.F3_39
public import CapsetPaper.PartII.Box.Data.C15bar.F3_40
public import CapsetPaper.PartII.Box.Data.C15bar.F3_41
public import CapsetPaper.PartII.Box.Data.C15bar.F3_42
public import CapsetPaper.PartII.Box.Data.C15bar.F3_43
public import CapsetPaper.PartII.Box.Data.C15bar.F3_44
public import CapsetPaper.PartII.Box.Data.C15bar.F3_45

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CapsetPaper.PartII.Box.Data.C15bar.F3

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census
open CapsetPaper.PartII.Box.Data.C15bar

noncomputable def leafAt (i : ℕ) : Leaf :=
  match i / 40 with
  | 0 => leaves_0.getD (i % 40) ⟨[], [], [], true, []⟩
  | 1 => leaves_1.getD (i % 40) ⟨[], [], [], true, []⟩
  | 2 => leaves_2.getD (i % 40) ⟨[], [], [], true, []⟩
  | 3 => leaves_3.getD (i % 40) ⟨[], [], [], true, []⟩
  | 4 => leaves_4.getD (i % 40) ⟨[], [], [], true, []⟩
  | 5 => leaves_5.getD (i % 40) ⟨[], [], [], true, []⟩
  | 6 => leaves_6.getD (i % 40) ⟨[], [], [], true, []⟩
  | 7 => leaves_7.getD (i % 40) ⟨[], [], [], true, []⟩
  | 8 => leaves_8.getD (i % 40) ⟨[], [], [], true, []⟩
  | 9 => leaves_9.getD (i % 40) ⟨[], [], [], true, []⟩
  | 10 => leaves_10.getD (i % 40) ⟨[], [], [], true, []⟩
  | 11 => leaves_11.getD (i % 40) ⟨[], [], [], true, []⟩
  | 12 => leaves_12.getD (i % 40) ⟨[], [], [], true, []⟩
  | 13 => leaves_13.getD (i % 40) ⟨[], [], [], true, []⟩
  | 14 => leaves_14.getD (i % 40) ⟨[], [], [], true, []⟩
  | 15 => leaves_15.getD (i % 40) ⟨[], [], [], true, []⟩
  | 16 => leaves_16.getD (i % 40) ⟨[], [], [], true, []⟩
  | 17 => leaves_17.getD (i % 40) ⟨[], [], [], true, []⟩
  | 18 => leaves_18.getD (i % 40) ⟨[], [], [], true, []⟩
  | 19 => leaves_19.getD (i % 40) ⟨[], [], [], true, []⟩
  | 20 => leaves_20.getD (i % 40) ⟨[], [], [], true, []⟩
  | 21 => leaves_21.getD (i % 40) ⟨[], [], [], true, []⟩
  | 22 => leaves_22.getD (i % 40) ⟨[], [], [], true, []⟩
  | 23 => leaves_23.getD (i % 40) ⟨[], [], [], true, []⟩
  | 24 => leaves_24.getD (i % 40) ⟨[], [], [], true, []⟩
  | 25 => leaves_25.getD (i % 40) ⟨[], [], [], true, []⟩
  | 26 => leaves_26.getD (i % 40) ⟨[], [], [], true, []⟩
  | 27 => leaves_27.getD (i % 40) ⟨[], [], [], true, []⟩
  | 28 => leaves_28.getD (i % 40) ⟨[], [], [], true, []⟩
  | 29 => leaves_29.getD (i % 40) ⟨[], [], [], true, []⟩
  | 30 => leaves_30.getD (i % 40) ⟨[], [], [], true, []⟩
  | 31 => leaves_31.getD (i % 40) ⟨[], [], [], true, []⟩
  | 32 => leaves_32.getD (i % 40) ⟨[], [], [], true, []⟩
  | 33 => leaves_33.getD (i % 40) ⟨[], [], [], true, []⟩
  | 34 => leaves_34.getD (i % 40) ⟨[], [], [], true, []⟩
  | 35 => leaves_35.getD (i % 40) ⟨[], [], [], true, []⟩
  | 36 => leaves_36.getD (i % 40) ⟨[], [], [], true, []⟩
  | 37 => leaves_37.getD (i % 40) ⟨[], [], [], true, []⟩
  | 38 => leaves_38.getD (i % 40) ⟨[], [], [], true, []⟩
  | 39 => leaves_39.getD (i % 40) ⟨[], [], [], true, []⟩
  | 40 => leaves_40.getD (i % 40) ⟨[], [], [], true, []⟩
  | 41 => leaves_41.getD (i % 40) ⟨[], [], [], true, []⟩
  | 42 => leaves_42.getD (i % 40) ⟨[], [], [], true, []⟩
  | 43 => leaves_43.getD (i % 40) ⟨[], [], [], true, []⟩
  | 44 => leaves_44.getD (i % 40) ⟨[], [], [], true, []⟩
  | 45 => leaves_45.getD (i % 40) ⟨[], [], [], true, []⟩
  | _ => ⟨[], [], [], true, []⟩

theorem leaves_ok : ∀ i < numLeaves, ctx.leafOK (boxes.getD i []) (leafAt i) = true := by
  intro i hi
  have hm : i = 40 * (i / 40) + i % 40 := (Nat.div_add_mod i 40).symm
  have hj : i % 40 < 40 := Nat.mod_lt _ (by norm_num)
  have hnl : numLeaves = 1814 := rfl
  have hc : i / 40 < 46 := by omega
  unfold leafAt
  generalize hq : i / 40 = c at hc hm
  generalize hr : i % 40 = r at hj hm
  subst hm
  match c, hc with
  | 0, _ => exact leaves_0_ok r (by rw [hnl] at hi; omega)
  | 1, _ => exact leaves_1_ok r (by rw [hnl] at hi; omega)
  | 2, _ => exact leaves_2_ok r (by rw [hnl] at hi; omega)
  | 3, _ => exact leaves_3_ok r (by rw [hnl] at hi; omega)
  | 4, _ => exact leaves_4_ok r (by rw [hnl] at hi; omega)
  | 5, _ => exact leaves_5_ok r (by rw [hnl] at hi; omega)
  | 6, _ => exact leaves_6_ok r (by rw [hnl] at hi; omega)
  | 7, _ => exact leaves_7_ok r (by rw [hnl] at hi; omega)
  | 8, _ => exact leaves_8_ok r (by rw [hnl] at hi; omega)
  | 9, _ => exact leaves_9_ok r (by rw [hnl] at hi; omega)
  | 10, _ => exact leaves_10_ok r (by rw [hnl] at hi; omega)
  | 11, _ => exact leaves_11_ok r (by rw [hnl] at hi; omega)
  | 12, _ => exact leaves_12_ok r (by rw [hnl] at hi; omega)
  | 13, _ => exact leaves_13_ok r (by rw [hnl] at hi; omega)
  | 14, _ => exact leaves_14_ok r (by rw [hnl] at hi; omega)
  | 15, _ => exact leaves_15_ok r (by rw [hnl] at hi; omega)
  | 16, _ => exact leaves_16_ok r (by rw [hnl] at hi; omega)
  | 17, _ => exact leaves_17_ok r (by rw [hnl] at hi; omega)
  | 18, _ => exact leaves_18_ok r (by rw [hnl] at hi; omega)
  | 19, _ => exact leaves_19_ok r (by rw [hnl] at hi; omega)
  | 20, _ => exact leaves_20_ok r (by rw [hnl] at hi; omega)
  | 21, _ => exact leaves_21_ok r (by rw [hnl] at hi; omega)
  | 22, _ => exact leaves_22_ok r (by rw [hnl] at hi; omega)
  | 23, _ => exact leaves_23_ok r (by rw [hnl] at hi; omega)
  | 24, _ => exact leaves_24_ok r (by rw [hnl] at hi; omega)
  | 25, _ => exact leaves_25_ok r (by rw [hnl] at hi; omega)
  | 26, _ => exact leaves_26_ok r (by rw [hnl] at hi; omega)
  | 27, _ => exact leaves_27_ok r (by rw [hnl] at hi; omega)
  | 28, _ => exact leaves_28_ok r (by rw [hnl] at hi; omega)
  | 29, _ => exact leaves_29_ok r (by rw [hnl] at hi; omega)
  | 30, _ => exact leaves_30_ok r (by rw [hnl] at hi; omega)
  | 31, _ => exact leaves_31_ok r (by rw [hnl] at hi; omega)
  | 32, _ => exact leaves_32_ok r (by rw [hnl] at hi; omega)
  | 33, _ => exact leaves_33_ok r (by rw [hnl] at hi; omega)
  | 34, _ => exact leaves_34_ok r (by rw [hnl] at hi; omega)
  | 35, _ => exact leaves_35_ok r (by rw [hnl] at hi; omega)
  | 36, _ => exact leaves_36_ok r (by rw [hnl] at hi; omega)
  | 37, _ => exact leaves_37_ok r (by rw [hnl] at hi; omega)
  | 38, _ => exact leaves_38_ok r (by rw [hnl] at hi; omega)
  | 39, _ => exact leaves_39_ok r (by rw [hnl] at hi; omega)
  | 40, _ => exact leaves_40_ok r (by rw [hnl] at hi; omega)
  | 41, _ => exact leaves_41_ok r (by rw [hnl] at hi; omega)
  | 42, _ => exact leaves_42_ok r (by rw [hnl] at hi; omega)
  | 43, _ => exact leaves_43_ok r (by rw [hnl] at hi; omega)
  | 44, _ => exact leaves_44_ok r (by rw [hnl] at hi; omega)
  | 45, _ => exact leaves_45_ok r (by rw [hnl] at hi; omega)
  | _ + 46, h => exact absurd h (by omega)

theorem file_ok : ∀ d : Fin 15 → Fin 15 → ℝ, IsPseudometric d → IsPtolemaic d →
    ∀ a b : Fin 15, (a : ℕ) = 0 → (b : ℕ) = 5 → d a b = 1 → (∀ u v, Gr.Adj u v → d u v ≤ 1) →
      edgeSum Gr d ≤ (Lc : ℝ) * Cq d := by
  intro d hd hpt a b ha hb hab1 hcap
  have hab : a ≠ b := by intro h; rw [h] at ha; omega
  have hke : ctx.ke = pix ctx.n a b := by rw [ha, hb]; decide
  exact @Ctx.file_bound ctx pairsOK hN hN4 Gr instDecGr hG numLeaves boxes root tree tree_ok leafAt
    leaves_ok paths paths_ok root_ok d hd hpt a b hab hke hab1 hcap

end CapsetPaper.PartII.Box.Data.C15bar.F3

end
