import SharpShapes
import Case240
import Case275
import Case358
import Case446
import Case471
import Case473
import Case487
import Case521
import Case620
import Case729
import Case732
import Case734
import Case751
import Case752
import Case756
import Case757
import Case761
import Case771
import Case777
import Case780
import Case781
import Case793
import Case804
import Case813
namespace G
set_option maxHeartbeats 0
theorem sharp240 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case240.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169 / 24 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 0 else 0
  refine ⟨tripod arms0,v,shape0,?_⟩
  norm_num [v,Case240.edgeSum,tripod,arms0]
#print axioms sharp240
theorem sharp275 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case275.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169 / 24 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 0 else 0
  refine ⟨tripod arms0,v,shape0,?_⟩
  norm_num [v,Case275.edgeSum,tripod,arms0]
#print axioms sharp275
theorem sharp358 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case358.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169 / 20 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 2 else if i = 1 then 2 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 0 else 0
  refine ⟨tripod arms1,v,shape1,?_⟩
  norm_num [v,Case358.edgeSum,tripod,arms1]
#print axioms sharp358
theorem sharp446 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case446.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169 / 20 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 2 else if i = 5 then 0 else 0
  refine ⟨tripod arms1,v,shape1,?_⟩
  norm_num [v,Case446.edgeSum,tripod,arms1]
#print axioms sharp446
theorem sharp471 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case471.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (9 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 0 else if i = 3 then 0 else if i = 4 then 1 else if i = 5 then 1 else 1
  refine ⟨tripod arms2,v,shape2,?_⟩
  norm_num [v,Case471.edgeSum,tripod,arms2]
#print axioms sharp471
theorem sharp473 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case473.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (25 / 3 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 2 else if i = 1 then 2 else if i = 2 then 2 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 0 else 0
  refine ⟨tripod arms3,v,shape3,?_⟩
  norm_num [v,Case473.edgeSum,tripod,arms3]
#print axioms sharp473
theorem sharp487 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case487.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169 / 24 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 1 else if i = 3 then 0 else if i = 4 then 0 else if i = 5 then 0 else 1
  refine ⟨tripod arms0,v,shape0,?_⟩
  norm_num [v,Case487.edgeSum,tripod,arms0]
#print axioms sharp487
theorem sharp521 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case521.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (9 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 0 else if i = 3 then 0 else if i = 4 then 1 else if i = 5 then 1 else 1
  refine ⟨tripod arms2,v,shape2,?_⟩
  norm_num [v,Case521.edgeSum,tripod,arms2]
#print axioms sharp521
theorem sharp620 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case620.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (9 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 0 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 1 else 0
  refine ⟨tripod arms2,v,shape2,?_⟩
  norm_num [v,Case620.edgeSum,tripod,arms2]
#print axioms sharp620
theorem sharp729 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case729.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169 / 24 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 1 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 2 else if i = 4 then 0 else if i = 5 then 0 else 0
  refine ⟨tripod arms0,v,shape0,?_⟩
  norm_num [v,Case729.edgeSum,tripod,arms0]
#print axioms sharp729
theorem sharp732 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case732.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (49 / 6 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 0 else if i = 4 then 0 else if i = 5 then 0 else 1
  refine ⟨tripod arms4,v,shape4,?_⟩
  norm_num [v,Case732.edgeSum,tripod,arms4]
#print axioms sharp732
theorem sharp734 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case734.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (49 / 6 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 0 else if i = 4 then 0 else if i = 5 then 0 else 1
  refine ⟨tripod arms4,v,shape4,?_⟩
  norm_num [v,Case734.edgeSum,tripod,arms4]
#print axioms sharp734
theorem sharp751 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case751.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169 / 20 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 2 else if i = 1 then 2 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 0 else 0
  refine ⟨tripod arms1,v,shape1,?_⟩
  norm_num [v,Case751.edgeSum,tripod,arms1]
#print axioms sharp751
theorem sharp752 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case752.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (49 / 6 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 0 else if i = 4 then 1 else if i = 5 then 0 else 0
  refine ⟨tripod arms4,v,shape4,?_⟩
  norm_num [v,Case752.edgeSum,tripod,arms4]
#print axioms sharp752
theorem sharp756 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case756.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (2209 / 240 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 2 else if i = 1 then 2 else if i = 2 then 0 else if i = 3 then 0 else if i = 4 then 1 else if i = 5 then 1 else 0
  refine ⟨tripod arms5,v,shape5,?_⟩
  norm_num [v,Case756.edgeSum,tripod,arms5]
#print axioms sharp756
theorem sharp757 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case757.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (2209 / 240 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 2 else if i = 1 then 2 else if i = 2 then 1 else if i = 3 then 0 else if i = 4 then 0 else if i = 5 then 0 else 1
  refine ⟨tripod arms5,v,shape5,?_⟩
  norm_num [v,Case757.edgeSum,tripod,arms5]
#print axioms sharp757
theorem sharp761 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case761.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (64 / 7 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 0 else if i = 4 then 0 else if i = 5 then 0 else 1
  refine ⟨tripod arms6,v,shape6,?_⟩
  norm_num [v,Case761.edgeSum,tripod,arms6]
#print axioms sharp761
theorem sharp771 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case771.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (2209 / 240 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 1 else if i = 1 then 1 else if i = 2 then 2 else if i = 3 then 0 else if i = 4 then 0 else if i = 5 then 2 else 0
  refine ⟨tripod arms5,v,shape5,?_⟩
  norm_num [v,Case771.edgeSum,tripod,arms5]
#print axioms sharp771
theorem sharp777 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case777.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169 / 20 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 2 else if i = 1 then 2 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 0 else if i = 5 then 0 else 1
  refine ⟨tripod arms1,v,shape1,?_⟩
  norm_num [v,Case777.edgeSum,tripod,arms1]
#print axioms sharp777
theorem sharp780 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case780.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (2209 / 240 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 2 else if i = 1 then 2 else if i = 2 then 0 else if i = 3 then 0 else if i = 4 then 1 else if i = 5 then 1 else 0
  refine ⟨tripod arms5,v,shape5,?_⟩
  norm_num [v,Case780.edgeSum,tripod,arms5]
#print axioms sharp780
theorem sharp781 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case781.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (2209 / 240 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 2 else if i = 1 then 2 else if i = 2 then 1 else if i = 3 then 0 else if i = 4 then 0 else if i = 5 then 0 else 1
  refine ⟨tripod arms5,v,shape5,?_⟩
  norm_num [v,Case781.edgeSum,tripod,arms5]
#print axioms sharp781
theorem sharp793 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case793.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (81 / 8 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 0 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 0 else 0
  refine ⟨tripod arms7,v,shape7,?_⟩
  norm_num [v,Case793.edgeSum,tripod,arms7]
#print axioms sharp793
theorem sharp804 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case804.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (81 / 8 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 0 else if i = 5 then 0 else 0
  refine ⟨tripod arms7,v,shape7,?_⟩
  norm_num [v,Case804.edgeSum,tripod,arms7]
#print axioms sharp804
theorem sharp813 : ∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧ Case813.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (2209 / 240 : ℝ) := by
  let v : Fin 7 → Fin 3 := fun i => if i = 0 then 2 else if i = 1 then 0 else if i = 2 then 0 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 2 else 0
  refine ⟨tripod arms5,v,shape5,?_⟩
  norm_num [v,Case813.edgeSum,tripod,arms5]
#print axioms sharp813
end G
