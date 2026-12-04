module

public import CapsetPaper.PartII.Box.Data.K1K3K2.F0P123_0
public import CapsetPaper.PartII.Box.Data.K1K3K2.F0P123_1
public import CapsetPaper.PartII.Box.Data.K1K3K2.F0P123_2
public import CapsetPaper.PartII.Box.Data.K1K3K2.F0P123_3
public import CapsetPaper.PartII.Box.Data.K1K3K2.F0P123_4
public import CapsetPaper.PartII.Box.Data.K1K3K2.F0P123_5
public import CapsetPaper.PartII.Box.Data.K1K3K2.F0P123_6
public import CapsetPaper.PartII.Box.Data.K1K3K2.F0P123_7
public import CapsetPaper.PartII.Box.Data.K1K3K2.F0P123_8
public import CapsetPaper.PartII.Box.Data.K1K3K2.F0P123_9

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CapsetPaper.PartII.Box.Data.K1K3K2.F0.P123

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census
open CapsetPaper.PartII.Box.Data.K1K3K2 CapsetPaper.PartII.Box.Data.K1K3K2.F0

noncomputable def leafAt (i : ℕ) : LeafC :=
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
  | _ => ⟨[], [], [], true, []⟩

theorem leaves_ok : ∀ i < numLeaves, ctx.leafOKC chains (boxes.getD i []) (leafAt i) = true := by
  intro i hi
  have hm : i = 40 * (i / 40) + i % 40 := (Nat.div_add_mod i 40).symm
  have hj : i % 40 < 40 := Nat.mod_lt _ (by norm_num)
  have hnl : numLeaves = 397 := rfl
  have hc : i / 40 < 10 := by omega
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
  | _ + 10, h => exact absurd h (by omega)

theorem part_ok : ∀ d : Fin 6 → Fin 6 → ℝ, CatRows d → ChainsHold chains d →
    Dv ctx.n d ctx.ke = 1 → (∀ k, ctx.isEdge k = true → Dv ctx.n d k ≤ 1) →
    (∀ k, Dv ctx.n d k ≤ 1000000) →
    (∀ s ∈ boxv B, (s.2.1 : ℝ) ≤ Dv ctx.n d s.1 ∧ Dv ctx.n d s.1 ≤ s.2.2) →
    edgeSum Gr d ≤ (ctx.L : ℝ) * Cq d := by
  intro d hC hch hke hcap hbig hB
  exact @Ctx.partC_bound ctx pairsOK hN hN4 Gr instDecGr hG chains numLeaves boxes B tree
    tree_ok leafAt leaves_ok d hC hch hke hcap hbig hB

end CapsetPaper.PartII.Box.Data.K1K3K2.F0.P123

end
