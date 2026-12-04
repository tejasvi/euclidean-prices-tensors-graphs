module

public import CapsetPaper.PartII.Identity

/-! Identity certificates for the disconnected graphs `K₃ ⊔ K₃`, `diamond ⊔ K₂`, `K₄ ⊔ K₂` of
Corollary 8.7: the sums of the identities of the components (`K₃`: uniform vector; `K₂`: the two
ends; `diamond`, `K₄`: records 4.5, 4.6 of `graphs/census6/r13_certificates.json`, relabelled).
"The sum of the identities (gr:eq:cert) of the components is an identity for the union."  Each
certificate is checked by `decide +kernel`.

Reproduction (written by hand, no generator): take the cut `(4, [1/4,1/4,1/4,1/4])` of records 4.5
and 4.6 (and `rho = {23: 1}` of 4.5), relabel the diamond by `0 ↦ 1, 1 ↦ 2, 2 ↦ 0, 3 ↦ 3` (so its
missing edge `23` becomes `03`), put the `K₂` on vertices `4, 5` with the cut
`(1, [0,0,0,0,1/2,1/2])`, use the triangle identity `(9/4, uniform 1/3)` on each `K₃` of `K₃ ⊔ K₃`,
and let `L` be the sum of the component values and `colour` the union of colourings attaining them. -/

@[expose] public section

namespace CapsetPaper.PartII.Data

open CapsetPaper.PartII

/-- `K₃ ⊔ K₃` (`L = 9/2`). -/
def idcert_K3K3 : IdCert 6 where
  edges := [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)]
  L := 9/2
  cuts := [(9/4, [1/3, 1/3, 1/3, 0, 0, 0]), (9/4, [0, 0, 0, 1/3, 1/3, 1/3])]
  tris := []
  rho := []
  colour := [0, 1, 2, 0, 1, 2]

theorem idcert_K3K3_check : idcert_K3K3.check = true := by decide +kernel

/-- `diamond ⊔ K₂` (`L = 5`). -/
def idcert_diamondK2 : IdCert 6 where
  edges := [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (4, 5)]
  L := 5
  cuts := [(4, [1/4, 1/4, 1/4, 1/4, 0, 0]), (1, [0, 0, 0, 0, 1/2, 1/2])]
  tris := []
  rho := [(1, 0, 3)]
  colour := [0, 1, 1, 0, 0, 1]

theorem idcert_diamondK2_check : idcert_diamondK2.check = true := by decide +kernel

/-- `K₄ ⊔ K₂` (`L = 5`). -/
def idcert_K4K2 : IdCert 6 where
  edges := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5)]
  L := 5
  cuts := [(4, [1/4, 1/4, 1/4, 1/4, 0, 0]), (1, [0, 0, 0, 0, 1/2, 1/2])]
  tris := []
  rho := []
  colour := [0, 0, 1, 1, 0, 1]

theorem idcert_K4K2_check : idcert_K4K2.check = true := by decide +kernel

end CapsetPaper.PartII.Data

end
