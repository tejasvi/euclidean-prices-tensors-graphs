module

public import CapsetPaper.PartII.Seven.Box7.G229.F3_0
public import CapsetPaper.PartII.Seven.Box7.G229.F3_1
public import CapsetPaper.PartII.Seven.Box7.G229.F3_2
public import CapsetPaper.PartII.Seven.Box7.G229.F3_3
public import CapsetPaper.PartII.Seven.Box7.G229.F3_4
public import CapsetPaper.PartII.Seven.Box7.G229.F3_5
public import CapsetPaper.PartII.Seven.Box7.G229.F3_6
public import CapsetPaper.PartII.Seven.Box7.G229.F3_7
public import CapsetPaper.PartII.Seven.Box7.G229.F3_8
public import CapsetPaper.PartII.Seven.Box7.G229.F3_9
public import CapsetPaper.PartII.Seven.Box7.G229.F3_10
public import CapsetPaper.PartII.Seven.Box7.G229.F3_11
public import CapsetPaper.PartII.Seven.Box7.G229.F3_12
public import CapsetPaper.PartII.Seven.Box7.G229.F3_13
public import CapsetPaper.PartII.Seven.Box7.G229.F3_14
public import CapsetPaper.PartII.Seven.Box7.G229.F3_15
public import CapsetPaper.PartII.Seven.Box7.G229.F3_16

@[expose] public section

namespace CapsetPaper.PartII.Seven.Box7.G229.F3

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census CapsetPaper.PartII.Seven
open CapsetPaper.PartII.Seven.Box7.G229

def leafAt (i : ℕ) : Leaf :=
  match i / 24 with
  | 0 => leaves_0.getD (i % 24) ⟨[], [], [], true, []⟩
  | 1 => leaves_1.getD (i % 24) ⟨[], [], [], true, []⟩
  | 2 => leaves_2.getD (i % 24) ⟨[], [], [], true, []⟩
  | 3 => leaves_3.getD (i % 24) ⟨[], [], [], true, []⟩
  | 4 => leaves_4.getD (i % 24) ⟨[], [], [], true, []⟩
  | 5 => leaves_5.getD (i % 24) ⟨[], [], [], true, []⟩
  | 6 => leaves_6.getD (i % 24) ⟨[], [], [], true, []⟩
  | 7 => leaves_7.getD (i % 24) ⟨[], [], [], true, []⟩
  | 8 => leaves_8.getD (i % 24) ⟨[], [], [], true, []⟩
  | 9 => leaves_9.getD (i % 24) ⟨[], [], [], true, []⟩
  | 10 => leaves_10.getD (i % 24) ⟨[], [], [], true, []⟩
  | 11 => leaves_11.getD (i % 24) ⟨[], [], [], true, []⟩
  | 12 => leaves_12.getD (i % 24) ⟨[], [], [], true, []⟩
  | 13 => leaves_13.getD (i % 24) ⟨[], [], [], true, []⟩
  | 14 => leaves_14.getD (i % 24) ⟨[], [], [], true, []⟩
  | 15 => leaves_15.getD (i % 24) ⟨[], [], [], true, []⟩
  | 16 => leaves_16.getD (i % 24) ⟨[], [], [], true, []⟩
  | _ => ⟨[], [], [], true, []⟩

theorem leaves_ok : ∀ i < numLeaves, ctx.leafOK (boxes.getD i []) (leafAt i) = true := by
  intro i hi
  have hm : i = 24 * (i / 24) + i % 24 :=
    (Nat.div_add_mod i 24).symm
  have hj : i % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have hnl : numLeaves = 397 := rfl
  have hc : i / 24 < 17 := by omega
  unfold leafAt
  generalize hq : i / 24 = c at hc hm
  generalize hr : i % 24 = r at hj hm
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
  | _ + 17, h => exact absurd h (by omega)

theorem file_ok : ∀ d : Fin 7 → Fin 7 → ℝ, IsPseudometric d → IsPtolemaic d →
    ∀ a b : Fin 7, (a : ℕ) = 1 → (b : ℕ) = 6 → d a b = 1 → (∀ u v, (g7 229).Adj u v → d u v ≤ 1) →
      edgeSum (g7 229) d ≤ (Lc : ℝ) * Cq d := by
  intro d hd hpt a b ha hb hab1 hcap
  have hab : a ≠ b := by intro h; rw [h] at ha; omega
  have hke : ctx.ke = pix ctx.n a b := by rw [ha, hb]; decide +kernel
  exact @Ctx.file_bound ctx pairsOK hN hN4 (g7 229) (inferInstanceAs (DecidableRel (g7 229).Adj)) hG
    numLeaves boxes root tree tree_ok leafAt
    leaves_ok paths paths_ok root_ok d hd hpt a b hab hke hab1 hcap

end CapsetPaper.PartII.Seven.Box7.G229.F3

end
