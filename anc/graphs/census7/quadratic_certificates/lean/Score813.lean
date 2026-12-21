import ScoreFast
namespace G.Score813
open G
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def edges : EdgeList := [(0,2), (0,3), (0,4), (0,6), (1,3), (1,4), (1,5), (1,6), (2,4), (2,5), (3,5), (3,6), (4,6)]
theorem chunk0 : scoreOK edges (2209/240 : ℚ) 0 = true := by decide +kernel
theorem chunk1 : scoreOK edges (2209/240 : ℚ) 1 = true := by decide +kernel
theorem chunk2 : scoreOK edges (2209/240 : ℚ) 2 = true := by decide +kernel
theorem chunk3 : scoreOK edges (2209/240 : ℚ) 3 = true := by decide +kernel
theorem chunk4 : scoreOK edges (2209/240 : ℚ) 4 = true := by decide +kernel
theorem chunk5 : scoreOK edges (2209/240 : ℚ) 5 = true := by decide +kernel
theorem chunk6 : scoreOK edges (2209/240 : ℚ) 6 = true := by decide +kernel
theorem chunk7 : scoreOK edges (2209/240 : ℚ) 7 = true := by decide +kernel
theorem chunk8 : scoreOK edges (2209/240 : ℚ) 8 = true := by decide +kernel
theorem chunk9 : scoreOK edges (2209/240 : ℚ) 9 = true := by decide +kernel
theorem chunk10 : scoreOK edges (2209/240 : ℚ) 10 = true := by decide +kernel
theorem chunk11 : scoreOK edges (2209/240 : ℚ) 11 = true := by decide +kernel
theorem chunk12 : scoreOK edges (2209/240 : ℚ) 12 = true := by decide +kernel
theorem chunk13 : scoreOK edges (2209/240 : ℚ) 13 = true := by decide +kernel
theorem chunk14 : scoreOK edges (2209/240 : ℚ) 14 = true := by decide +kernel
theorem chunk15 : scoreOK edges (2209/240 : ℚ) 15 = true := by decide +kernel
theorem chunk16 : scoreOK edges (2209/240 : ℚ) 16 = true := by decide +kernel
theorem chunk17 : scoreOK edges (2209/240 : ℚ) 17 = true := by decide +kernel
theorem chunk18 : scoreOK edges (2209/240 : ℚ) 18 = true := by decide +kernel
theorem chunk19 : scoreOK edges (2209/240 : ℚ) 19 = true := by decide +kernel
theorem chunk20 : scoreOK edges (2209/240 : ℚ) 20 = true := by decide +kernel
theorem chunk21 : scoreOK edges (2209/240 : ℚ) 21 = true := by decide +kernel
theorem chunk22 : scoreOK edges (2209/240 : ℚ) 22 = true := by decide +kernel
theorem chunk23 : scoreOK edges (2209/240 : ℚ) 23 = true := by decide +kernel
theorem chunk24 : scoreOK edges (2209/240 : ℚ) 24 = true := by decide +kernel
theorem chunk25 : scoreOK edges (2209/240 : ℚ) 25 = true := by decide +kernel
theorem chunk26 : scoreOK edges (2209/240 : ℚ) 26 = true := by decide +kernel
theorem chunks (k : Fin 27) : scoreOK edges (2209/240 : ℚ) k.val = true := by
  fin_cases k
  · exact chunk0
  · exact chunk1
  · exact chunk2
  · exact chunk3
  · exact chunk4
  · exact chunk5
  · exact chunk6
  · exact chunk7
  · exact chunk8
  · exact chunk9
  · exact chunk10
  · exact chunk11
  · exact chunk12
  · exact chunk13
  · exact chunk14
  · exact chunk15
  · exact chunk16
  · exact chunk17
  · exact chunk18
  · exact chunk19
  · exact chunk20
  · exact chunk21
  · exact chunk22
  · exact chunk23
  · exact chunk24
  · exact chunk25
  · exact chunk26
theorem bound (t : Coloring) : threeScore edges t ≤ (2209/240 : ℚ) := by
  obtain ⟨n,hn⟩ := decode_complete t
  rw [← hn]
  exact scoreOK_sound edges _ chunks n
theorem attain : threeScore edges (decode 596) = (2209/240 : ℚ) := by decide +kernel
#print axioms bound
#print axioms attain
end G.Score813
