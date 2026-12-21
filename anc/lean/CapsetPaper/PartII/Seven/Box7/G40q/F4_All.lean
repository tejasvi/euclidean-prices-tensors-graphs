module

public import CapsetPaper.PartII.Seven.Box7.G40q.F4_0
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_1
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_2
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_3
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_4
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_5
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_6
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_7
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_8
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_9
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_10
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_11
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_12
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_13
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_14
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_15
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_16
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_17
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_18
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_19
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_20
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_21
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_22
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_23
public import CapsetPaper.PartII.Seven.Box7.G40q.F4_24

@[expose] public section

namespace CapsetPaper.PartII.Seven.Box7.G40q.F4

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census CapsetPaper.PartII.Seven
open CapsetPaper.PartII.Seven.WBox
open CapsetPaper.PartII.Seven.Box7.G40q

def leafAt (i : ℕ) : LeafC :=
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
  | 17 => leaves_17.getD (i % 24) ⟨[], [], [], true, []⟩
  | 18 => leaves_18.getD (i % 24) ⟨[], [], [], true, []⟩
  | 19 => leaves_19.getD (i % 24) ⟨[], [], [], true, []⟩
  | 20 => leaves_20.getD (i % 24) ⟨[], [], [], true, []⟩
  | 21 => leaves_21.getD (i % 24) ⟨[], [], [], true, []⟩
  | 22 => leaves_22.getD (i % 24) ⟨[], [], [], true, []⟩
  | 23 => leaves_23.getD (i % 24) ⟨[], [], [], true, []⟩
  | 24 => leaves_24.getD (i % 24) ⟨[], [], [], true, []⟩
  | _ => ⟨[], [], [], true, []⟩

theorem leaves_ok : ∀ i < numLeaves, wleafOKC ctx wp [] (boxes.getD i []) (leafAt i) = true := by
  intro i hi
  have hm : i = 24 * (i / 24) + i % 24 :=
    (Nat.div_add_mod i 24).symm
  have hj : i % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have hnl : numLeaves = 589 := rfl
  have hc : i / 24 < 25 := by omega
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
  | 17, _ => exact leaves_17_ok r (by rw [hnl] at hi; omega)
  | 18, _ => exact leaves_18_ok r (by rw [hnl] at hi; omega)
  | 19, _ => exact leaves_19_ok r (by rw [hnl] at hi; omega)
  | 20, _ => exact leaves_20_ok r (by rw [hnl] at hi; omega)
  | 21, _ => exact leaves_21_ok r (by rw [hnl] at hi; omega)
  | 22, _ => exact leaves_22_ok r (by rw [hnl] at hi; omega)
  | 23, _ => exact leaves_23_ok r (by rw [hnl] at hi; omega)
  | 24, _ => exact leaves_24_ok r (by rw [hnl] at hi; omega)
  | _ + 25, h => exact absurd h (by omega)

theorem file_ok : ∀ d : Fin 6 → Fin 6 → ℝ, CatRows d →
    ∀ a b : Fin 6, (a : ℕ) = 2 → (b : ℕ) = 5 → d a b = 1 → (∀ u v, Q.Adj u v → d u v ≤ 1) →
      wedge 6 adj wp d ≤ (Lc : ℝ) * Cq d := by
  intro d hC a b ha hb hab1 hcap
  have hab : a ≠ b := by intro h; rw [h] at ha; omega
  have hke : ctx.ke = pix ctx.n a b := by rw [ha, hb]; decide +kernel
  have h := @wfileC_bound ctx wp pairsOK hN hN4 Q (inferInstanceAs (DecidableRel (Q : SimpleGraph (Fin 6)).Adj))
    hG [] numLeaves boxes root tree tree_ok leafAt leaves_ok paths paths_ok root_ok d hC
    (fun t ht => absurd ht List.not_mem_nil) a b hab hke hab1 hcap
  rw [wsum_eq_wedge ctx wp hN d] at h
  exact h

end CapsetPaper.PartII.Seven.Box7.G40q.F4

end
