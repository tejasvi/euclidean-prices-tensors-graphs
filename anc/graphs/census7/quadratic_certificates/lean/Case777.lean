import CertSupport
namespace G.Case777
open G
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s : Lin := [(1,20), (3,20), (4,20), (5,20), (7,20), (8,20), (12,20), (13,20), (14,20), (16,20), (19,20), (20,20), (21,-169)]
noncomputable def edgeSum (ρ : α → α → ℝ) (v0 v1 v2 v3 v4 v5 v6 : α) : ℝ := ρ v0 v2 + ρ v0 v4 + ρ v0 v5 + ρ v0 v6 + ρ v1 v3 + ρ v1 v4 + ρ v2 v4 + ρ v2 v5 + ρ v2 v6 + ρ v3 v5 + ρ v4 v6 + ρ v5 v6
def brootf0 : Lin := [(1,20), (3,20), (4,20), (5,20), (7,20), (8,20), (12,20), (13,20), (14,20), (16,20), (19,20), (20,20), (21,-169)]
def brootf1 : Lin := [(7,1), (8,1), (15,-1)]
def brootf2 : Lin := [(8,1), (18,1), (9,-1)]
def brootf3 : Lin := [(11,1), (14,1), (17,-1)]
def brootf4 : Lin := [(12,1), (18,1), (13,-1)]
def brootf5 : Lin := [(1,1), (6,1), (0,-1)]
def brootf6 : Lin := [(6,1), (8,1), (12,-1)]
def brootf7 : Lin := [(5,1), (14,1), (1,-1)]
def brootf8 : Lin := [(7,1), (9,1), (16,-1)]
def brootf9 : Lin := [(7,1), (15,1), (8,-1)]
def brootf10 : Lin := [(11,1), (17,1), (14,-1)]
def brootf11 : Lin := [(17,1), (20,1), (16,-1)]
def brootf12 : Lin := [(0,1), (6,1), (1,-1)]
def brootf13 : Lin := [(6,1), (10,1), (14,-1)]
def brootf14 : Lin := [(0,1), (10,1), (5,-1)]
def brootf15 : Lin := [(6,1), (12,1), (8,-1)]
def brootf16 : Lin := [(6,1), (7,1), (11,-1)]
def brootf17 : Lin := [(2,1), (17,1), (5,-1)]
def brootf18 : Lin := [(11,1), (15,1), (12,-1)]
def brootf19 : Lin := [(6,1), (9,1), (13,-1)]
def brootf20 : Lin := [(6,1), (11,1), (7,-1)]
def brootf21 : Lin := [(15,1), (18,1), (16,-1)]
def brootf22 : Lin := [(10,1), (17,1), (7,-1)]
def brootf23 : Lin := [(9,1), (10,1), (20,-1)]
def brootf24 : Lin := [(21,169), (12,-32), (13,-48), (14,-64), (18,-24), (19,-32), (20,-48)]
def brootf25 : Lin := [(13,1), (18,1), (12,-1)]
def brootf26 : Lin := [(7,1), (17,1), (10,-1)]
def brootf27 : Lin := [(20,1), (19,-1)]
def brootf28 : Lin := [(0,1), (2,1), (7,-1)]
def brootf29 : Lin := [(7,1), (10,1), (17,-1)]
def brootf30 : Lin := [(18,1), (19,1), (20,-1)]
def brootf31 : Lin := [(0,1), (7,1), (2,-1)]
def brootf32 : Lin := [(21,169), (0,-24), (3,-40), (4,-24), (8,-60), (9,-36), (18,-60)]
def brootf33 : Lin := [(14,1), (20,1), (13,-1)]
def brootf34 : Lin := [(21,81), (7,-24), (8,-48), (15,-32)]
def brootf35 : Lin := [(10,1), (19,1), (8,-1)]
def brootf36 : Lin := [(2,1), (7,1), (0,-1)]
def brootf37 : Lin := [(9,1), (18,1), (8,-1)]
def brootf38 : Lin := [(6,1), (14,1), (10,-1)]
def brootf39 : Lin := [(4,1), (18,1), (3,-1)]
def brootf40 : Lin := [(2,1), (11,1), (1,-1)]
def brootf41 : Lin := [(16,1), (17,1), (20,-1)]
def brootf42 : Lin := [(1,1), (11,1), (2,-1)]
def brootf43 : Lin := [(3,1), (18,1), (4,-1)]
def brootf44 : Lin := [(10,1), (14,1), (6,-1)]
def brootf45 : Lin := [(11,1), (12,1), (15,-1)]
def brootf46 : Lin := [(11,1), (16,1), (13,-1)]
def brootf47 : Lin := [(21,81), (4,-32), (5,-24), (20,-48)]
def brootf48 : Lin := [(21,169), (0,-8), (1,-16), (2,-8), (3,-24), (4,-16), (5,-16), (6,-8), (7,-4), (8,-12), (9,-8), (10,-8), (11,-8), (12,-24), (13,-16), (14,-16), (15,-12), (16,-8), (17,-8), (18,-24), (19,-24), (20,-16)]
def brootf49 : Lin := [(21,169), (0,-8), (1,-16), (2,-8), (3,-16), (4,-24), (5,-16), (6,-8), (7,-4), (8,-8), (9,-12), (10,-8), (11,-8), (12,-16), (13,-24), (14,-16), (15,-8), (16,-12), (17,-8), (18,-24), (19,-16), (20,-24)]
def brootf50 : Lin := [(7,1)]
def brootf51 : Lin := [(6,1), (13,1), (9,-1)]
def brootf52 : Lin := [(14,1), (5,-1)]
def brootf53 : Lin := [(7,1), (16,1), (9,-1)]
def brootf54 : Lin := [(11,1)]
def brootf55 : Lin := [(7,1), (11,1), (6,-1)]
def brootf56 : Lin := [(11,1), (13,1), (16,-1)]
def brootf57 : Lin := [(21,169), (1,-12), (3,-72), (5,-36), (12,-24), (14,-12), (19,-72)]
def brootf58 : Lin := [(21,169), (0,-8), (1,-16), (2,-8), (3,-40), (5,-16), (6,-8), (7,-4), (8,-20), (10,-8), (11,-8), (12,-40), (14,-16), (15,-20), (17,-8), (19,-40)]
def brootf59 : Lin := [(6,1)]
def brootf60 : Lin := [(17,1)]
def brootn : ℕ := 2504
def brootrows : List Row := [
  .p 244080 0 11 2 6 1 7,
  .p 146448 0 17 2 10 5 7,
  .p 292896 6 17 10 11 7 14,
  .m 504 brootf0 brootf0,
  .m 13809 brootf0 brootf1,
  .m 720 brootf0 brootf2,
  .m 9486 brootf0 brootf3,
  .m 5760 brootf0 brootf4,
  .m 6060 brootf0 brootf5,
  .m 10560 brootf0 brootf6,
  .m 7152 brootf0 brootf7,
  .m 3312 brootf0 brootf8,
  .m 20625 brootf0 brootf9,
  .m 14922 brootf0 brootf10,
  .m 6768 brootf0 brootf11,
  .m 7788 brootf0 brootf12,
  .m 12204 brootf0 brootf13,
  .m 51867 brootf14 brootf15,
  .m 57969 brootf14 brootf16,
  .m 70173 brootf17 brootf18,
  .m 73224 brootf12 brootf13,
  .m 106785 brootf19 brootf20,
  .m 24408 brootf21 brootf22,
  .m 97632 brootf10 brootf22,
  .m 48816 brootf23 brootf22,
  .m 90 brootf24 brootf0,
  .m 12204 brootf5 brootf25,
  .m 12204 brootf26 brootf27,
  .m 158652 brootf28 brootf29,
  .m 61020 brootf29 brootf30,
  .m 33561 brootf31 brootf20,
  .m 72 brootf32 brootf0,
  .m 12204 brootf3 brootf27,
  .m 42714 brootf4 brootf33,
  .m 213 brootf34 brootf0,
  .m 12204 brootf12 brootf25,
  .m 48816 brootf22 brootf35,
  .m 259335 brootf36 brootf37,
  .m 36612 brootf5 brootf10,
  .m 112887 brootf18 brootf37,
  .m 42714 brootf38 brootf25,
  .m 12204 brootf5 brootf39,
  .m 122040 brootf21 brootf7,
  .m 6102 brootf4 brootf22,
  .m 176958 brootf40 brootf21,
  .m 48816 brootf40 brootf22,
  .m 42714 brootf41 brootf4,
  .m 12204 brootf13 brootf42,
  .m 48816 brootf43 brootf44,
  .m 112887 brootf45 brootf37,
  .m 158652 brootf28 brootf26,
  .m 6102 brootf46 brootf4,
  .m 261 brootf47 brootf0,
  .m 6102 brootf1 brootf20,
  .m 61020 brootf8 brootf22,
  .m 329508 brootf16 brootf21,
  .m 122040 brootf36 brootf21,
  .m 12204 brootf12 brootf39,
  .m 51867 brootf14 brootf6,
  .m 12204 brootf48 brootf29,
  .m 27459 brootf49 brootf50,
  .m 61020 brootf40 brootf26,
  .m 112887 brootf20 brootf51,
  .m 298998 brootf42 brootf21,
  .m 24408 brootf28 brootf16,
  .m 57969 brootf29 brootf20,
  .m 259335 brootf31 brootf37,
  .m 97632 brootf16 brootf22,
  .m 122040 brootf14 brootf21,
  .m 24408 brootf31 brootf22,
  .m 204417 brootf19 brootf37,
  .m 7368 brootf0 brootf52,
  .m 122040 brootf10 brootf21,
  .m 61020 brootf53 brootf22,
  .m 97632 brootf13 brootf27,
  .m 27459 brootf48 brootf54,
  .m 12204 brootf40 brootf10,
  .m 15255 brootf17 brootf55,
  .m 94581 brootf20 brootf40,
  .m 6102 brootf20 brootf18,
  .m 73224 brootf20 brootf10,
  .m 70173 brootf45 brootf17,
  .m 36612 brootf12 brootf3,
  .m 48816 brootf22 brootf52,
  .m 9153 brootf42 brootf20,
  .m 24408 brootf13 brootf30,
  .m 61020 brootf10 brootf30,
  .m 48816 brootf37 brootf22,
  .m 204417 brootf51 brootf37,
  .m 48816 brootf56 brootf4,
  .m 48816 brootf10 brootf43,
  .m 100 brootf57 brootf0,
  .m 3051 brootf58 brootf16,
  .m 33561 brootf49 brootf59,
  .m 24408 brootf48 brootf60]
theorem brootcert : checkCert s brootn brootrows = true := by decide +kernel
theorem brootproof {α : Type} {ρ : α → α → ℝ} {z : ℝ} (H : Bounds ρ z) (hz : 0 < z) (v0 v1 v2 v3 v4 v5 v6 : α) (ha0 : ρ v4 v6 ≤ ρ v0 v4) (ha1 : ρ v4 v6 ≤ ρ v0 v5) (ha2 : ρ v4 v6 ≤ ρ v2 v4) (ha3 : ρ v4 v6 ≤ ρ v2 v5) (ha4 : ρ v4 v6 ≤ ρ v5 v6) (ha5 : ρ v0 v6 ≤ ρ v2 v6)  (hs : 0 < ev (coords ρ z v0 v1 v2 v3 v4 v5 v6) s) : False := by
  let x := coords ρ z v0 v1 v2 v3 v4 v5 v6
  have hbrootf0 : 0 ≤ ev x brootf0 := by exact hs.le
  have hbrootf1 : 0 ≤ ev x brootf1 := by apply tri x 7 8 15; have h := H.triangle v1 v3 v4; exact h
  have hbrootf2 : 0 ≤ ev x brootf2 := by apply tri x 8 18 9; have h := H.triangle v4 v1 v5; rw [H.symm v4 v1] at h; exact h
  have hbrootf3 : 0 ≤ ev x brootf3 := by apply tri x 11 14 17; have h := H.triangle v2 v3 v6; exact h
  have hbrootf4 : 0 ≤ ev x brootf4 := by apply tri x 12 18 13; have h := H.triangle v4 v2 v5; rw [H.symm v4 v2] at h; exact h
  have hbrootf5 : 0 ≤ ev x brootf5 := by apply tri x 1 6 0; have h := H.triangle v2 v0 v1; rw [H.symm v2 v0, H.symm v2 v1] at h; exact h
  have hbrootf6 : 0 ≤ ev x brootf6 := by apply tri x 6 8 12; have h := H.triangle v1 v2 v4; exact h
  have hbrootf7 : 0 ≤ ev x brootf7 := by apply tri x 5 14 1; have h := H.triangle v6 v0 v2; rw [H.symm v6 v0, H.symm v6 v2] at h; exact h
  have hbrootf8 : 0 ≤ ev x brootf8 := by apply tri x 7 9 16; have h := H.triangle v1 v3 v5; exact h
  have hbrootf9 : 0 ≤ ev x brootf9 := by apply tri x 7 15 8; have h := H.triangle v3 v1 v4; rw [H.symm v3 v1] at h; exact h
  have hbrootf10 : 0 ≤ ev x brootf10 := by apply tri x 11 17 14; have h := H.triangle v3 v2 v6; rw [H.symm v3 v2] at h; exact h
  have hbrootf11 : 0 ≤ ev x brootf11 := by apply tri x 17 20 16; have h := H.triangle v6 v3 v5; rw [H.symm v6 v3, H.symm v6 v5] at h; exact h
  have hbrootf12 : 0 ≤ ev x brootf12 := by apply tri x 0 6 1; have h := H.triangle v1 v0 v2; rw [H.symm v1 v0] at h; exact h
  have hbrootf13 : 0 ≤ ev x brootf13 := by apply tri x 6 10 14; have h := H.triangle v1 v2 v6; exact h
  have hbrootf14 : 0 ≤ ev x brootf14 := by apply tri x 0 10 5; have h := H.triangle v1 v0 v6; rw [H.symm v1 v0] at h; exact h
  have hbrootf15 : 0 ≤ ev x brootf15 := by apply tri x 6 12 8; have h := H.triangle v2 v1 v4; rw [H.symm v2 v1] at h; exact h
  have hbrootf16 : 0 ≤ ev x brootf16 := by apply tri x 6 7 11; have h := H.triangle v1 v2 v3; exact h
  have hbrootf17 : 0 ≤ ev x brootf17 := by apply tri x 2 17 5; have h := H.triangle v3 v0 v6; rw [H.symm v3 v0] at h; exact h
  have hbrootf18 : 0 ≤ ev x brootf18 := by apply tri x 11 15 12; have h := H.triangle v3 v2 v4; rw [H.symm v3 v2] at h; exact h
  have hbrootf19 : 0 ≤ ev x brootf19 := by apply tri x 6 9 13; have h := H.triangle v1 v2 v5; exact h
  have hbrootf20 : 0 ≤ ev x brootf20 := by apply tri x 6 11 7; have h := H.triangle v2 v1 v3; rw [H.symm v2 v1] at h; exact h
  have hbrootf21 : 0 ≤ ev x brootf21 := by apply tri x 15 18 16; have h := H.triangle v4 v3 v5; rw [H.symm v4 v3] at h; exact h
  have hbrootf22 : 0 ≤ ev x brootf22 := by apply tri x 10 17 7; have h := H.triangle v6 v1 v3; rw [H.symm v6 v1, H.symm v6 v3] at h; exact h
  have hbrootf23 : 0 ≤ ev x brootf23 := by apply tri x 9 10 20; have h := H.triangle v1 v5 v6; exact h
  have hbrootf24 : 0 ≤ ev x brootf24 := by exact (trim_ok x (fullMass 0 0 4 0 2 3 4)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 0 0 4 0 2 3 4
  have hbrootf25 : 0 ≤ ev x brootf25 := by apply tri x 13 18 12; have h := H.triangle v5 v2 v4; rw [H.symm v5 v2, H.symm v5 v4] at h; exact h
  have hbrootf26 : 0 ≤ ev x brootf26 := by apply tri x 7 17 10; have h := H.triangle v3 v1 v6; rw [H.symm v3 v1] at h; exact h
  have hbrootf27 : 0 ≤ ev x brootf27 := by exact diff x 20 19 ha4
  have hbrootf28 : 0 ≤ ev x brootf28 := by apply tri x 0 2 7; have h := H.triangle v0 v1 v3; exact h
  have hbrootf29 : 0 ≤ ev x brootf29 := by apply tri x 7 10 17; have h := H.triangle v1 v3 v6; exact h
  have hbrootf30 : 0 ≤ ev x brootf30 := by apply tri x 18 19 20; have h := H.triangle v4 v5 v6; exact h
  have hbrootf31 : 0 ≤ ev x brootf31 := by apply tri x 0 7 2; have h := H.triangle v1 v0 v3; rw [H.symm v1 v0] at h; exact h
  have hbrootf32 : 0 ≤ ev x brootf32 := by exact (trim_ok x (fullMass 2 3 0 0 5 3 0)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 2 3 0 0 5 3 0
  have hbrootf33 : 0 ≤ ev x brootf33 := by apply tri x 14 20 13; have h := H.triangle v6 v2 v5; rw [H.symm v6 v2, H.symm v6 v5] at h; exact h
  have hbrootf34 : 0 ≤ ev x brootf34 := by exact (trim_ok x (fullMass 0 3 0 2 4 0 0)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 0 3 0 2 4 0 0
  have hbrootf35 : 0 ≤ ev x brootf35 := by apply tri x 10 19 8; have h := H.triangle v6 v1 v4; rw [H.symm v6 v1, H.symm v6 v4] at h; exact h
  have hbrootf36 : 0 ≤ ev x brootf36 := by apply tri x 2 7 0; have h := H.triangle v3 v0 v1; rw [H.symm v3 v0, H.symm v3 v1] at h; exact h
  have hbrootf37 : 0 ≤ ev x brootf37 := by apply tri x 9 18 8; have h := H.triangle v5 v1 v4; rw [H.symm v5 v1, H.symm v5 v4] at h; exact h
  have hbrootf38 : 0 ≤ ev x brootf38 := by apply tri x 6 14 10; have h := H.triangle v2 v1 v6; rw [H.symm v2 v1] at h; exact h
  have hbrootf39 : 0 ≤ ev x brootf39 := by apply tri x 4 18 3; have h := H.triangle v5 v0 v4; rw [H.symm v5 v0, H.symm v5 v4] at h; exact h
  have hbrootf40 : 0 ≤ ev x brootf40 := by apply tri x 2 11 1; have h := H.triangle v3 v0 v2; rw [H.symm v3 v0, H.symm v3 v2] at h; exact h
  have hbrootf41 : 0 ≤ ev x brootf41 := by apply tri x 16 17 20; have h := H.triangle v3 v5 v6; exact h
  have hbrootf42 : 0 ≤ ev x brootf42 := by apply tri x 1 11 2; have h := H.triangle v2 v0 v3; rw [H.symm v2 v0] at h; exact h
  have hbrootf43 : 0 ≤ ev x brootf43 := by apply tri x 3 18 4; have h := H.triangle v4 v0 v5; rw [H.symm v4 v0] at h; exact h
  have hbrootf44 : 0 ≤ ev x brootf44 := by apply tri x 10 14 6; have h := H.triangle v6 v1 v2; rw [H.symm v6 v1, H.symm v6 v2] at h; exact h
  have hbrootf45 : 0 ≤ ev x brootf45 := by apply tri x 11 12 15; have h := H.triangle v2 v3 v4; exact h
  have hbrootf46 : 0 ≤ ev x brootf46 := by apply tri x 11 16 13; have h := H.triangle v3 v2 v5; rw [H.symm v3 v2] at h; exact h
  have hbrootf47 : 0 ≤ ev x brootf47 := by exact (trim_ok x (fullMass 2 0 0 0 0 4 3)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 2 0 0 0 0 4 3
  have hbrootf48 : 0 ≤ ev x brootf48 := by exact (trim_ok x (fullMass 2 1 2 1 3 2 2)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 2 1 2 1 3 2 2
  have hbrootf49 : 0 ≤ ev x brootf49 := by exact (trim_ok x (fullMass 2 1 2 1 2 3 2)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 2 1 2 1 2 3 2
  have hbrootf50 : 0 ≤ ev x brootf50 := by exact single x 7 (H.nn v1 v3)
  have hbrootf51 : 0 ≤ ev x brootf51 := by apply tri x 6 13 9; have h := H.triangle v2 v1 v5; rw [H.symm v2 v1] at h; exact h
  have hbrootf52 : 0 ≤ ev x brootf52 := by exact diff x 14 5 ha5
  have hbrootf53 : 0 ≤ ev x brootf53 := by apply tri x 7 16 9; have h := H.triangle v3 v1 v5; rw [H.symm v3 v1] at h; exact h
  have hbrootf54 : 0 ≤ ev x brootf54 := by exact single x 11 (H.nn v2 v3)
  have hbrootf55 : 0 ≤ ev x brootf55 := by apply tri x 7 11 6; have h := H.triangle v3 v1 v2; rw [H.symm v3 v1, H.symm v3 v2] at h; exact h
  have hbrootf56 : 0 ≤ ev x brootf56 := by apply tri x 11 13 16; have h := H.triangle v2 v3 v5; exact h
  have hbrootf57 : 0 ≤ ev x brootf57 := by exact (trim_ok x (fullMass 3 0 1 0 6 0 3)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 3 0 1 0 6 0 3
  have hbrootf58 : 0 ≤ ev x brootf58 := by exact (trim_ok x (fullMass 2 1 2 1 5 0 2)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 2 1 2 1 5 0 2
  have hbrootf59 : 0 ≤ ev x brootf59 := by exact single x 6 (H.nn v1 v2)
  have hbrootf60 : 0 ≤ ev x brootf60 := by exact single x 17 (H.nn v3 v6)
  have hp1 : x 1 * x 7 ≤ x 0 * x 11 + x 2 * x 6 := by
    have h := H.pt v0 v2 v1 v3
    rw [H.symm v2 v1] at h
    exact h
  have hp20 : x 5 * x 7 ≤ x 0 * x 17 + x 2 * x 10 := by
    have h := H.pt v0 v6 v1 v3
    rw [H.symm v6 v3, H.symm v6 v1] at h
    exact h
  have hp67 : x 7 * x 14 ≤ x 6 * x 17 + x 10 * x 11 := by
    have h := H.pt v1 v3 v2 v6
    rw [H.symm v3 v2] at h
    exact h
  apply finish x s brootn brootrows brootcert (by decide) hz hs
  exact ⟨hp1,
    hp20,
    hp67,
    ⟨hbrootf0, hbrootf0⟩,
    ⟨hbrootf0, hbrootf1⟩,
    ⟨hbrootf0, hbrootf2⟩,
    ⟨hbrootf0, hbrootf3⟩,
    ⟨hbrootf0, hbrootf4⟩,
    ⟨hbrootf0, hbrootf5⟩,
    ⟨hbrootf0, hbrootf6⟩,
    ⟨hbrootf0, hbrootf7⟩,
    ⟨hbrootf0, hbrootf8⟩,
    ⟨hbrootf0, hbrootf9⟩,
    ⟨hbrootf0, hbrootf10⟩,
    ⟨hbrootf0, hbrootf11⟩,
    ⟨hbrootf0, hbrootf12⟩,
    ⟨hbrootf0, hbrootf13⟩,
    ⟨hbrootf14, hbrootf15⟩,
    ⟨hbrootf14, hbrootf16⟩,
    ⟨hbrootf17, hbrootf18⟩,
    ⟨hbrootf12, hbrootf13⟩,
    ⟨hbrootf19, hbrootf20⟩,
    ⟨hbrootf21, hbrootf22⟩,
    ⟨hbrootf10, hbrootf22⟩,
    ⟨hbrootf23, hbrootf22⟩,
    ⟨hbrootf24, hbrootf0⟩,
    ⟨hbrootf5, hbrootf25⟩,
    ⟨hbrootf26, hbrootf27⟩,
    ⟨hbrootf28, hbrootf29⟩,
    ⟨hbrootf29, hbrootf30⟩,
    ⟨hbrootf31, hbrootf20⟩,
    ⟨hbrootf32, hbrootf0⟩,
    ⟨hbrootf3, hbrootf27⟩,
    ⟨hbrootf4, hbrootf33⟩,
    ⟨hbrootf34, hbrootf0⟩,
    ⟨hbrootf12, hbrootf25⟩,
    ⟨hbrootf22, hbrootf35⟩,
    ⟨hbrootf36, hbrootf37⟩,
    ⟨hbrootf5, hbrootf10⟩,
    ⟨hbrootf18, hbrootf37⟩,
    ⟨hbrootf38, hbrootf25⟩,
    ⟨hbrootf5, hbrootf39⟩,
    ⟨hbrootf21, hbrootf7⟩,
    ⟨hbrootf4, hbrootf22⟩,
    ⟨hbrootf40, hbrootf21⟩,
    ⟨hbrootf40, hbrootf22⟩,
    ⟨hbrootf41, hbrootf4⟩,
    ⟨hbrootf13, hbrootf42⟩,
    ⟨hbrootf43, hbrootf44⟩,
    ⟨hbrootf45, hbrootf37⟩,
    ⟨hbrootf28, hbrootf26⟩,
    ⟨hbrootf46, hbrootf4⟩,
    ⟨hbrootf47, hbrootf0⟩,
    ⟨hbrootf1, hbrootf20⟩,
    ⟨hbrootf8, hbrootf22⟩,
    ⟨hbrootf16, hbrootf21⟩,
    ⟨hbrootf36, hbrootf21⟩,
    ⟨hbrootf12, hbrootf39⟩,
    ⟨hbrootf14, hbrootf6⟩,
    ⟨hbrootf48, hbrootf29⟩,
    ⟨hbrootf49, hbrootf50⟩,
    ⟨hbrootf40, hbrootf26⟩,
    ⟨hbrootf20, hbrootf51⟩,
    ⟨hbrootf42, hbrootf21⟩,
    ⟨hbrootf28, hbrootf16⟩,
    ⟨hbrootf29, hbrootf20⟩,
    ⟨hbrootf31, hbrootf37⟩,
    ⟨hbrootf16, hbrootf22⟩,
    ⟨hbrootf14, hbrootf21⟩,
    ⟨hbrootf31, hbrootf22⟩,
    ⟨hbrootf19, hbrootf37⟩,
    ⟨hbrootf0, hbrootf52⟩,
    ⟨hbrootf10, hbrootf21⟩,
    ⟨hbrootf53, hbrootf22⟩,
    ⟨hbrootf13, hbrootf27⟩,
    ⟨hbrootf48, hbrootf54⟩,
    ⟨hbrootf40, hbrootf10⟩,
    ⟨hbrootf17, hbrootf55⟩,
    ⟨hbrootf20, hbrootf40⟩,
    ⟨hbrootf20, hbrootf18⟩,
    ⟨hbrootf20, hbrootf10⟩,
    ⟨hbrootf45, hbrootf17⟩,
    ⟨hbrootf12, hbrootf3⟩,
    ⟨hbrootf22, hbrootf52⟩,
    ⟨hbrootf42, hbrootf20⟩,
    ⟨hbrootf13, hbrootf30⟩,
    ⟨hbrootf10, hbrootf30⟩,
    ⟨hbrootf37, hbrootf22⟩,
    ⟨hbrootf51, hbrootf37⟩,
    ⟨hbrootf56, hbrootf4⟩,
    ⟨hbrootf10, hbrootf43⟩,
    ⟨hbrootf57, hbrootf0⟩,
    ⟨hbrootf58, hbrootf16⟩,
    ⟨hbrootf49, hbrootf59⟩,
    ⟨hbrootf48, hbrootf60⟩, True.intro⟩
theorem ordered {α : Type} {ρ : α → α → ℝ} {z : ℝ} (H : Bounds ρ z) (hz : 0 < z) (v0 v1 v2 v3 v4 v5 v6 : α) (ha0 : ρ v4 v6 ≤ ρ v0 v4) (ha1 : ρ v4 v6 ≤ ρ v0 v5) (ha2 : ρ v4 v6 ≤ ρ v2 v4) (ha3 : ρ v4 v6 ≤ ρ v2 v5) (ha4 : ρ v4 v6 ≤ ρ v5 v6) (ha5 : ρ v0 v6 ≤ ρ v2 v6)  : 20 * edgeSum ρ v0 v1 v2 v3 v4 v5 v6 ≤ 169 * z := by
  by_contra! hs
  let x := coords ρ z v0 v1 v2 v3 v4 v5 v6
  have hsx : 0 < ev x s := by simp [x, s, ev, coords]; unfold edgeSum at hs; linarith only [hs]
  exact brootproof H hz v0 v1 v2 v3 v4 v5 v6 ha0 ha1 ha2 ha3 ha4 ha5 hsx
theorem stage1 {α : Type} {ρ : α → α → ℝ} {z : ℝ} (H : Bounds ρ z) (hz : 0 < z) (v0 v1 v2 v3 v4 v5 v6 : α) (ha0 : ρ v4 v6 ≤ ρ v0 v4) (ha1 : ρ v4 v6 ≤ ρ v0 v5) (ha2 : ρ v4 v6 ≤ ρ v2 v4) (ha3 : ρ v4 v6 ≤ ρ v2 v5) (ha4 : ρ v4 v6 ≤ ρ v5 v6)  : 20 * edgeSum ρ v0 v1 v2 v3 v4 v5 v6 ≤ 169 * z := by
  obtain ⟨m, hm, hmin⟩ := min_mem (ρ v0 v6) [ρ v2 v6]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm
  · have hh := ordered H hz v0 v1 v2 v3 v4 v5 v6
      (ha0)
      (ha1)
      (ha2)
      (ha3)
      (ha4)
      (by simpa only [hm] using (hmin (ρ v2 v6) (by simp)))
    unfold edgeSum at hh ⊢
    linarith only [hh]
  · have hh := ordered H hz v2 v1 v0 v3 v4 v5 v6
      (ha2)
      (ha3)
      (ha0)
      (ha1)
      (ha4)
      (by simpa only [hm] using (hmin (ρ v0 v6) (by simp)))
    unfold edgeSum at hh ⊢
    rw [H.symm v2 v0] at hh
    linarith only [hh]
theorem stage0 {α : Type} {ρ : α → α → ℝ} {z : ℝ} (H : Bounds ρ z) (hz : 0 < z) (v0 v1 v2 v3 v4 v5 v6 : α)   : 20 * edgeSum ρ v0 v1 v2 v3 v4 v5 v6 ≤ 169 * z := by
  obtain ⟨m, hm, hmin⟩ := min_mem (ρ v0 v4) [ρ v0 v5, ρ v2 v4, ρ v2 v5, ρ v4 v6, ρ v5 v6]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm | hm | hm | hm | hm
  · have hh := stage1 H hz v2 v1 v6 v3 v4 v5 v0
      (by simpa only [hm, H.symm v4 v0] using (hmin (ρ v2 v4) (by simp)))
      (by simpa only [hm, H.symm v4 v0] using (hmin (ρ v2 v5) (by simp)))
      (by simpa only [hm, H.symm v4 v0, H.symm v6 v4] using (hmin (ρ v4 v6) (by simp)))
      (by simpa only [hm, H.symm v4 v0, H.symm v6 v5] using (hmin (ρ v5 v6) (by simp)))
      (by simpa only [hm, H.symm v4 v0, H.symm v5 v0] using (hmin (ρ v0 v5) (by simp)))
    unfold edgeSum at hh ⊢
    rw [H.symm v2 v0, H.symm v6 v4, H.symm v6 v5, H.symm v6 v0, H.symm v4 v0, H.symm v5 v0] at hh
    linarith only [hh]
  · have hh := stage1 H hz v2 v3 v6 v1 v5 v4 v0
      (by simpa only [hm, H.symm v5 v0] using (hmin (ρ v2 v5) (by simp)))
      (by simpa only [hm, H.symm v5 v0] using (hmin (ρ v2 v4) (by simp)))
      (by simpa only [hm, H.symm v5 v0, H.symm v6 v5] using (hmin (ρ v5 v6) (by simp)))
      (by simpa only [hm, H.symm v5 v0, H.symm v6 v4] using (hmin (ρ v4 v6) (by simp)))
      (by simpa only [hm, H.symm v5 v0, H.symm v4 v0] using (hmin (ρ v0 v4) (by simp)))
    unfold edgeSum at hh ⊢
    rw [H.symm v2 v0, H.symm v3 v1, H.symm v6 v5, H.symm v6 v4, H.symm v6 v0, H.symm v5 v0, H.symm v4 v0] at hh
    linarith only [hh]
  · have hh := stage1 H hz v0 v1 v6 v3 v4 v5 v2
      (by simpa only [hm, H.symm v4 v2] using (hmin (ρ v0 v4) (by simp)))
      (by simpa only [hm, H.symm v4 v2] using (hmin (ρ v0 v5) (by simp)))
      (by simpa only [hm, H.symm v4 v2, H.symm v6 v4] using (hmin (ρ v4 v6) (by simp)))
      (by simpa only [hm, H.symm v4 v2, H.symm v6 v5] using (hmin (ρ v5 v6) (by simp)))
      (by simpa only [hm, H.symm v4 v2, H.symm v5 v2] using (hmin (ρ v2 v5) (by simp)))
    unfold edgeSum at hh ⊢
    rw [H.symm v6 v4, H.symm v6 v5, H.symm v6 v2, H.symm v4 v2, H.symm v5 v2] at hh
    linarith only [hh]
  · have hh := stage1 H hz v0 v3 v6 v1 v5 v4 v2
      (by simpa only [hm, H.symm v5 v2] using (hmin (ρ v0 v5) (by simp)))
      (by simpa only [hm, H.symm v5 v2] using (hmin (ρ v0 v4) (by simp)))
      (by simpa only [hm, H.symm v5 v2, H.symm v6 v5] using (hmin (ρ v5 v6) (by simp)))
      (by simpa only [hm, H.symm v5 v2, H.symm v6 v4] using (hmin (ρ v4 v6) (by simp)))
      (by simpa only [hm, H.symm v5 v2, H.symm v4 v2] using (hmin (ρ v2 v4) (by simp)))
    unfold edgeSum at hh ⊢
    rw [H.symm v3 v1, H.symm v6 v5, H.symm v6 v4, H.symm v6 v2, H.symm v5 v2, H.symm v4 v2] at hh
    linarith only [hh]
  · have hh := stage1 H hz v0 v1 v2 v3 v4 v5 v6
      (by simpa only [hm] using (hmin (ρ v0 v4) (by simp)))
      (by simpa only [hm] using (hmin (ρ v0 v5) (by simp)))
      (by simpa only [hm] using (hmin (ρ v2 v4) (by simp)))
      (by simpa only [hm] using (hmin (ρ v2 v5) (by simp)))
      (by simpa only [hm] using (hmin (ρ v5 v6) (by simp)))
    unfold edgeSum at hh ⊢
    linarith only [hh]
  · have hh := stage1 H hz v0 v3 v2 v1 v5 v4 v6
      (by simpa only [hm] using (hmin (ρ v0 v5) (by simp)))
      (by simpa only [hm] using (hmin (ρ v0 v4) (by simp)))
      (by simpa only [hm] using (hmin (ρ v2 v5) (by simp)))
      (by simpa only [hm] using (hmin (ρ v2 v4) (by simp)))
      (by simpa only [hm] using (hmin (ρ v4 v6) (by simp)))
    unfold edgeSum at hh ⊢
    rw [H.symm v3 v1] at hh
    linarith only [hh]
theorem upper {α : Type} {ρ : α → α → ℝ} {z : ℝ} (H : Bounds ρ z) (hz : 0 < z) (v0 v1 v2 v3 v4 v5 v6 : α)   : 20 * edgeSum ρ v0 v1 v2 v3 v4 v5 v6 ≤ 169 * z := by
  exact stage0 H hz v0 v1 v2 v3 v4 v5 v6
#print axioms upper
end G.Case777
