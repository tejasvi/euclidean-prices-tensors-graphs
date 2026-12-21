module

public import CapsetPaper.PartII.Seven.Box7.G30q.F2

@[expose] public section

namespace CapsetPaper.PartII.Seven.Box7.G30q.F2

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Seven.WBox
open CapsetPaper.PartII.Seven.Box7.G30q

def lf_8_0 : LeafC :=
  { trace := [(2, 2, 0, 6), (2, 2, 1, 9), (2, 3, 0, 7), (2, 3, 1, 10), (0, 5, 0, 1), (0, 6, 0, 2), (0, 7, 0, 3), (0, 9, 1, 2), (0, 10, 1, 3), (0, 12, 2, 3), (0, 12, 13, 14)], lo := [(0, 1), (0, 1), (20, 21), (20, 21), (1, 1), (0, 1), (2539, 2688), (2539, 2688), (255, 256), (2539, 2688), (2539, 2688), (255, 256), (0, 1), (2, 7), (2, 7)], hi := [(1, 128), (1, 128), (107, 112), (107, 112), (1, 1), (1, 64), (863, 896), (863, 896), (1, 1), (863, 896), (863, 896), (1, 1), (517, 896), (517, 1792), (517, 1792)], empty := false, rows := [(.old (.tri 2 0 6), (398850455, 1122518806)), (.old (.tri 2 1 9), (2008850525, 6735112836)), (.old (.tri 3 1 10), (31963, 69054)), (.old (.tri 13 12 14), (1, 3)), (.old (.pd 3 5 0 2), (896, 11509)), (.old (.pd 3 5 1 2), (18166946432, 860410664799)), (.old (.pd 4 5 1 2), (285794036992, 860410664799)), (.sqs 4, (6722444680771, 13470225672)), (.sqt 4 (1, 1), (6722444680771, 13470225672)), (.old (.epi [(1, 13), (4, 13), (1, 13), (1, 13), (2, 13), (4, 13)]), (12144320227, 26940451344)), (.old (.epi [(1, 13), (5, 13), (0, 1), (1, 13), (2, 13), (4, 13)]), (301848027, 132061036)), (.old (.epi [(2, 13), (0, 1), (4, 13), (1, 13), (2, 13), (4, 13)]), (45999157009, 13470225672)), (.old (.epi [(2, 13), (1, 13), (3, 13), (1, 13), (2, 13), (4, 13)]), (23986046461, 26940451344))] }

def leaves_8 : List LeafC := [lf_8_0]

theorem leaves_8_g0 : ∀ i < 1, 0 ≤ i → wleafOKC ctx wp [] (boxes.getD (192 + i) []) (leaves_8.getD i ⟨[], [], [], true, []⟩) = true := by
  decide +kernel

theorem leaves_8_ok : ∀ i < 1, wleafOKC ctx wp [] (boxes.getD (192 + i) []) (leaves_8.getD i ⟨[], [], [], true, []⟩) = true := by
  intro i hi
  by_cases h0 : i < 1
  · exact leaves_8_g0 i h0 (by omega)
  omega

end CapsetPaper.PartII.Seven.Box7.G30q.F2

end
