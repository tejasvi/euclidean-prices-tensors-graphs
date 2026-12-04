module

public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P0_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P1_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P2_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P3_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P4_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P5_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P6_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P7_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P8_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P9_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P10_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P11_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P12_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P13_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P14_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P15_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P16_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P17_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P18_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P19_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P20_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P21_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P22_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P23_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P24_All
public import CapsetPaper.PartII.Box.Data.K1K3K2.F2P25_All

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CapsetPaper.PartII.Box.Data.K1K3K2.F2

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census
open CapsetPaper.PartII.Box.Data.K1K3K2

def root : List (ℕ × ℚ × ℚ) := boxv [(0, (0, 1), (1, 1)), (1, (0, 1), (1, 1)), (2, (0, 1), (1, 1)), (3, (0, 1), (1, 1)), (4, (0, 1), (1, 1)), (5, (0, 1), (2, 1)), (6, (0, 1), (2, 1)), (7, (0, 1), (2, 1)), (11, (0, 1), (2, 1)), (13, (0, 1), (2, 1)), (14, (0, 1), (2, 1))]

def pboxes : List (List (ℕ × QQ × QQ)) := [P0.B, P1.B, P2.B, P3.B, P4.B, P5.B, P6.B, P7.B, P8.B, P9.B, P10.B, P11.B, P12.B, P13.B, P14.B, P15.B, P16.B, P17.B, P18.B, P19.B, P20.B, P21.B, P22.B, P23.B, P24.B, P25.B]

noncomputable def tree0 : BTree := (.node 3 (1, 2) (.leaf 0) (.node 4 (1, 2) (.leaf 1) (.node 7 (1, 1) (.node 11 (1, 1) (.node 13 (1, 1) (.node 2 (1, 2) (.leaf 2) (.node 6 (1, 1) (.node 1 (1, 2) (.leaf 3) (.node 5 (1, 1) (.node 0 (1, 2) (.leaf 4) (.node 0 (3, 4) (.leaf 5) (.node 1 (3, 4) (.leaf 6) (.node 2 (3, 4) (.leaf 7) (.node 3 (3, 4) (.leaf 8) (.node 4 (3, 4) (.leaf 9) (.node 5 (1, 2) (.leaf 10) (.node 6 (1, 2) (.leaf 11) (.leaf 12))))))))) (.leaf 13))) (.leaf 14))) (.leaf 15)) (.node 13 (1, 1) (.node 2 (1, 2) (.leaf 16) (.node 6 (1, 1) (.node 14 (1, 1) (.node 0 (1, 2) (.leaf 17) (.node 1 (1, 2) (.leaf 18) (.node 5 (1, 1) (.node 0 (3, 4) (.leaf 19) (.leaf 20)) (.leaf 21)))) (.leaf 22)) (.leaf 23))) (.leaf 24))) (.leaf 25))))

def numParts : ℕ := 26

theorem tree0_ok : Ctx.treeOK numParts (fun p => pboxes.getD p []) root tree0 = true := by decide +kernel

theorem root_ok : root.all (fun s => decide (s.2.1 ≤ 0) && decide (s.1 < ctx.N) &&
    decide ((((paths.getD s.1 []).length - 1 : ℕ) : ℚ) ≤ s.2.2)) = true := by decide +kernel

theorem hparts : ∀ p < numParts, ∀ d : Fin 6 → Fin 6 → ℝ, CatRows d → ChainsHold chains d →
    Dv ctx.n d ctx.ke = 1 → (∀ k, ctx.isEdge k = true → Dv ctx.n d k ≤ 1) →
    (∀ k, Dv ctx.n d k ≤ 1000000) →
    (∀ s ∈ boxv (pboxes.getD p []), (s.2.1 : ℝ) ≤ Dv ctx.n d s.1 ∧ Dv ctx.n d s.1 ≤ s.2.2) →
    edgeSum Gr d ≤ (ctx.L : ℝ) * Cq d := by
  intro p hp
  match p, hp with
  | 0, _ => exact P0.part_ok
  | 1, _ => exact P1.part_ok
  | 2, _ => exact P2.part_ok
  | 3, _ => exact P3.part_ok
  | 4, _ => exact P4.part_ok
  | 5, _ => exact P5.part_ok
  | 6, _ => exact P6.part_ok
  | 7, _ => exact P7.part_ok
  | 8, _ => exact P8.part_ok
  | 9, _ => exact P9.part_ok
  | 10, _ => exact P10.part_ok
  | 11, _ => exact P11.part_ok
  | 12, _ => exact P12.part_ok
  | 13, _ => exact P13.part_ok
  | 14, _ => exact P14.part_ok
  | 15, _ => exact P15.part_ok
  | 16, _ => exact P16.part_ok
  | 17, _ => exact P17.part_ok
  | 18, _ => exact P18.part_ok
  | 19, _ => exact P19.part_ok
  | 20, _ => exact P20.part_ok
  | 21, _ => exact P21.part_ok
  | 22, _ => exact P22.part_ok
  | 23, _ => exact P23.part_ok
  | 24, _ => exact P24.part_ok
  | 25, _ => exact P25.part_ok
  | _ + 26, h => exact absurd h (by simp [numParts])

theorem file_chains : ∀ d : Fin 6 → Fin 6 → ℝ, CatRows d → ChainsHold chains d →
    d ⟨1, by decide⟩ ⟨5, by decide⟩ = 1 → (∀ u v, Gr.Adj u v → d u v ≤ 1) →
      edgeSum Gr d ≤ (Lc : ℝ) * Cq d := by
  intro d hC hch hab1 hcap
  have hke : ctx.ke = pix ctx.n 1 5 := by decide
  exact @Ctx.fileC_parts ctx pairsOK hN Gr instDecGr hG chains numParts pboxes root tree0
    tree0_ok hparts paths paths_ok root_ok d hC hch ⟨1, by decide⟩ ⟨5, by decide⟩
    (fun h => absurd (congrArg Fin.val h) (by decide)) hke hab1 hcap

theorem file_ok : ∀ d : Fin 6 → Fin 6 → ℝ, CatRows d →
    ∀ a b : Fin 6, (a : ℕ) = 1 → (b : ℕ) = 5 → d a b = 1 → (∀ u v, Gr.Adj u v → d u v ≤ 1) →
      edgeSum Gr d ≤ (Lc : ℝ) * Cq d := by
  intro d hC a b ha hb hab1 hcap
  have e1 : a = ⟨1, by decide⟩ := Fin.ext ha
  have e2 : b = ⟨5, by decide⟩ := Fin.ext hb
  subst e1 e2
  exact fileC_chains Gr adj hG (Lc : ℝ) chains (1, 5) (by decide) (by decide) file_chains perms
    perms_ok chains_ok sort_ok d hC hab1 hcap

end CapsetPaper.PartII.Box.Data.K1K3K2.F2

end
