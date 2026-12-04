module

public import CapsetPaper.PartII.Box.Data.C11bar.F3_0
public import CapsetPaper.PartII.Box.Data.C11bar.F3_1
public import CapsetPaper.PartII.Box.Data.C11bar.F3_2
public import CapsetPaper.PartII.Box.Data.C11bar.F3_3
public import CapsetPaper.PartII.Box.Data.C11bar.F3_4
public import CapsetPaper.PartII.Box.Data.C11bar.F3_5
public import CapsetPaper.PartII.Box.Data.C11bar.F3_6
public import CapsetPaper.PartII.Box.Data.C11bar.F3_7
public import CapsetPaper.PartII.Box.Data.C11bar.F3_8
public import CapsetPaper.PartII.Box.Data.C11bar.F3_9
public import CapsetPaper.PartII.Box.Data.C11bar.F3_10
public import CapsetPaper.PartII.Box.Data.C11bar.F3_11
public import CapsetPaper.PartII.Box.Data.C11bar.F3_12
public import CapsetPaper.PartII.Box.Data.C11bar.F3_13
public import CapsetPaper.PartII.Box.Data.C11bar.F3_14
public import CapsetPaper.PartII.Box.Data.C11bar.F3_15
public import CapsetPaper.PartII.Box.Data.C11bar.F3_16
public import CapsetPaper.PartII.Box.Data.C11bar.F3_17
public import CapsetPaper.PartII.Box.Data.C11bar.F3_18
public import CapsetPaper.PartII.Box.Data.C11bar.F3_19
public import CapsetPaper.PartII.Box.Data.C11bar.F3_20
public import CapsetPaper.PartII.Box.Data.C11bar.F3_21
public import CapsetPaper.PartII.Box.Data.C11bar.F3_22
public import CapsetPaper.PartII.Box.Data.C11bar.F3_23
public import CapsetPaper.PartII.Box.Data.C11bar.F3_24
public import CapsetPaper.PartII.Box.Data.C11bar.F3_25
public import CapsetPaper.PartII.Box.Data.C11bar.F3_26
public import CapsetPaper.PartII.Box.Data.C11bar.F3_27

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CapsetPaper.PartII.Box.Data.C11bar.F3

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census
open CapsetPaper.PartII.Box.Data.C11bar

def leafAt (i : ℕ) : Leaf :=
  match i / 20 with
  | 0 => leaves_0.getD (i % 20) ⟨[], [], [], true, []⟩
  | 1 => leaves_1.getD (i % 20) ⟨[], [], [], true, []⟩
  | 2 => leaves_2.getD (i % 20) ⟨[], [], [], true, []⟩
  | 3 => leaves_3.getD (i % 20) ⟨[], [], [], true, []⟩
  | 4 => leaves_4.getD (i % 20) ⟨[], [], [], true, []⟩
  | 5 => leaves_5.getD (i % 20) ⟨[], [], [], true, []⟩
  | 6 => leaves_6.getD (i % 20) ⟨[], [], [], true, []⟩
  | 7 => leaves_7.getD (i % 20) ⟨[], [], [], true, []⟩
  | 8 => leaves_8.getD (i % 20) ⟨[], [], [], true, []⟩
  | 9 => leaves_9.getD (i % 20) ⟨[], [], [], true, []⟩
  | 10 => leaves_10.getD (i % 20) ⟨[], [], [], true, []⟩
  | 11 => leaves_11.getD (i % 20) ⟨[], [], [], true, []⟩
  | 12 => leaves_12.getD (i % 20) ⟨[], [], [], true, []⟩
  | 13 => leaves_13.getD (i % 20) ⟨[], [], [], true, []⟩
  | 14 => leaves_14.getD (i % 20) ⟨[], [], [], true, []⟩
  | 15 => leaves_15.getD (i % 20) ⟨[], [], [], true, []⟩
  | 16 => leaves_16.getD (i % 20) ⟨[], [], [], true, []⟩
  | 17 => leaves_17.getD (i % 20) ⟨[], [], [], true, []⟩
  | 18 => leaves_18.getD (i % 20) ⟨[], [], [], true, []⟩
  | 19 => leaves_19.getD (i % 20) ⟨[], [], [], true, []⟩
  | 20 => leaves_20.getD (i % 20) ⟨[], [], [], true, []⟩
  | 21 => leaves_21.getD (i % 20) ⟨[], [], [], true, []⟩
  | 22 => leaves_22.getD (i % 20) ⟨[], [], [], true, []⟩
  | 23 => leaves_23.getD (i % 20) ⟨[], [], [], true, []⟩
  | 24 => leaves_24.getD (i % 20) ⟨[], [], [], true, []⟩
  | 25 => leaves_25.getD (i % 20) ⟨[], [], [], true, []⟩
  | 26 => leaves_26.getD (i % 20) ⟨[], [], [], true, []⟩
  | 27 => leaves_27.getD (i % 20) ⟨[], [], [], true, []⟩
  | _ => ⟨[], [], [], true, []⟩

theorem leaves_ok : ∀ i < numLeaves, ctx.leafOK (boxes.getD i []) (leafAt i) = true := by
  intro i hi
  have hm : i = 20 * (i / 20) + i % 20 := (Nat.div_add_mod i 20).symm
  have hj : i % 20 < 20 := Nat.mod_lt _ (by norm_num)
  have hnl : numLeaves = 545 := rfl
  have hc : i / 20 < 28 := by omega
  unfold leafAt
  generalize hq : i / 20 = c at hc hm
  generalize hr : i % 20 = r at hj hm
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
  | _ + 28, h => exact absurd h (by omega)

theorem file_ok : ∀ d : Fin 11 → Fin 11 → ℝ, IsPseudometric d → IsPtolemaic d →
    ∀ a b : Fin 11, (a : ℕ) = 0 → (b : ℕ) = 5 → d a b = 1 → (∀ u v, Gr.Adj u v → d u v ≤ 1) →
      edgeSum Gr d ≤ (Lc : ℝ) * Cq d := by
  intro d hd hpt a b ha hb hab1 hcap
  have hab : a ≠ b := by intro h; rw [h] at ha; omega
  have hke : ctx.ke = pix ctx.n a b := by rw [ha, hb]; decide
  exact @Ctx.file_bound ctx pairsOK hN hN4 Gr instDecGr hG numLeaves boxes root tree tree_ok leafAt
    leaves_ok paths paths_ok root_ok d hd hpt a b hab hke hab1 hcap

end CapsetPaper.PartII.Box.Data.C11bar.F3

end
