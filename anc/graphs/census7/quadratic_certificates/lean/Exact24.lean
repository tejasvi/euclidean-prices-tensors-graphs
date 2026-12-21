import ExactBounds24
import Score240
import Score275
import Score358
import Score446
import Score471
import Score473
import Score487
import Score521
import Score620
import Score729
import Score732
import Score734
import Score751
import Score752
import Score756
import Score757
import Score761
import Score771
import Score777
import Score780
import Score781
import Score793
import Score804
import Score813
namespace G
set_option maxHeartbeats 0
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact240 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case240.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (169/24 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case240.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169/24 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score240.edges t ≤ (169/24 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score240.edges t = (169/24 : ℚ)) := by
  exact ⟨exactBounds240.1, exactBounds240.2, Score240.bound, ⟨_, Score240.attain⟩⟩
#print axioms exact240
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact275 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case275.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (169/24 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case275.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169/24 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score275.edges t ≤ (169/24 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score275.edges t = (169/24 : ℚ)) := by
  exact ⟨exactBounds275.1, exactBounds275.2, Score275.bound, ⟨_, Score275.attain⟩⟩
#print axioms exact275
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact358 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case358.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (169/20 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case358.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169/20 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score358.edges t ≤ (169/20 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score358.edges t = (169/20 : ℚ)) := by
  exact ⟨exactBounds358.1, exactBounds358.2, Score358.bound, ⟨_, Score358.attain⟩⟩
#print axioms exact358
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact446 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case446.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (169/20 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case446.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169/20 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score446.edges t ≤ (169/20 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score446.edges t = (169/20 : ℚ)) := by
  exact ⟨exactBounds446.1, exactBounds446.2, Score446.bound, ⟨_, Score446.attain⟩⟩
#print axioms exact446
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact471 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case471.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (9 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case471.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (9 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score471.edges t ≤ (9/1 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score471.edges t = (9/1 : ℚ)) := by
  exact ⟨exactBounds471.1, exactBounds471.2, Score471.bound, ⟨_, Score471.attain⟩⟩
#print axioms exact471
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact473 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case473.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (25/3 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case473.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (25/3 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score473.edges t ≤ (25/3 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score473.edges t = (25/3 : ℚ)) := by
  exact ⟨exactBounds473.1, exactBounds473.2, Score473.bound, ⟨_, Score473.attain⟩⟩
#print axioms exact473
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact487 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case487.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (169/24 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case487.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169/24 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score487.edges t ≤ (169/24 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score487.edges t = (169/24 : ℚ)) := by
  exact ⟨exactBounds487.1, exactBounds487.2, Score487.bound, ⟨_, Score487.attain⟩⟩
#print axioms exact487
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact521 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case521.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (9 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case521.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (9 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score521.edges t ≤ (9/1 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score521.edges t = (9/1 : ℚ)) := by
  exact ⟨exactBounds521.1, exactBounds521.2, Score521.bound, ⟨_, Score521.attain⟩⟩
#print axioms exact521
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact620 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case620.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (9 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case620.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (9 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score620.edges t ≤ (9/1 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score620.edges t = (9/1 : ℚ)) := by
  exact ⟨exactBounds620.1, exactBounds620.2, Score620.bound, ⟨_, Score620.attain⟩⟩
#print axioms exact620
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact729 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case729.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (169/24 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case729.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169/24 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score729.edges t ≤ (169/24 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score729.edges t = (169/24 : ℚ)) := by
  exact ⟨exactBounds729.1, exactBounds729.2, Score729.bound, ⟨_, Score729.attain⟩⟩
#print axioms exact729
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact732 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case732.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (49/6 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case732.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (49/6 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score732.edges t ≤ (49/6 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score732.edges t = (49/6 : ℚ)) := by
  exact ⟨exactBounds732.1, exactBounds732.2, Score732.bound, ⟨_, Score732.attain⟩⟩
#print axioms exact732
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact734 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case734.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (49/6 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case734.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (49/6 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score734.edges t ≤ (49/6 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score734.edges t = (49/6 : ℚ)) := by
  exact ⟨exactBounds734.1, exactBounds734.2, Score734.bound, ⟨_, Score734.attain⟩⟩
#print axioms exact734
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact751 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case751.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (169/20 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case751.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169/20 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score751.edges t ≤ (169/20 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score751.edges t = (169/20 : ℚ)) := by
  exact ⟨exactBounds751.1, exactBounds751.2, Score751.bound, ⟨_, Score751.attain⟩⟩
#print axioms exact751
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact752 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case752.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (49/6 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case752.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (49/6 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score752.edges t ≤ (49/6 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score752.edges t = (49/6 : ℚ)) := by
  exact ⟨exactBounds752.1, exactBounds752.2, Score752.bound, ⟨_, Score752.attain⟩⟩
#print axioms exact752
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact756 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case756.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (2209/240 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case756.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (2209/240 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score756.edges t ≤ (2209/240 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score756.edges t = (2209/240 : ℚ)) := by
  exact ⟨exactBounds756.1, exactBounds756.2, Score756.bound, ⟨_, Score756.attain⟩⟩
#print axioms exact756
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact757 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case757.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (2209/240 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case757.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (2209/240 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score757.edges t ≤ (2209/240 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score757.edges t = (2209/240 : ℚ)) := by
  exact ⟨exactBounds757.1, exactBounds757.2, Score757.bound, ⟨_, Score757.attain⟩⟩
#print axioms exact757
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact761 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case761.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (64/7 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case761.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (64/7 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score761.edges t ≤ (64/7 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score761.edges t = (64/7 : ℚ)) := by
  exact ⟨exactBounds761.1, exactBounds761.2, Score761.bound, ⟨_, Score761.attain⟩⟩
#print axioms exact761
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact771 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case771.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (2209/240 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case771.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (2209/240 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score771.edges t ≤ (2209/240 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score771.edges t = (2209/240 : ℚ)) := by
  exact ⟨exactBounds771.1, exactBounds771.2, Score771.bound, ⟨_, Score771.attain⟩⟩
#print axioms exact771
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact777 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case777.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (169/20 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case777.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169/20 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score777.edges t ≤ (169/20 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score777.edges t = (169/20 : ℚ)) := by
  exact ⟨exactBounds777.1, exactBounds777.2, Score777.bound, ⟨_, Score777.attain⟩⟩
#print axioms exact777
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact780 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case780.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (2209/240 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case780.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (2209/240 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score780.edges t ≤ (2209/240 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score780.edges t = (2209/240 : ℚ)) := by
  exact ⟨exactBounds780.1, exactBounds780.2, Score780.bound, ⟨_, Score780.attain⟩⟩
#print axioms exact780
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact781 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case781.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (2209/240 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case781.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (2209/240 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score781.edges t ≤ (2209/240 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score781.edges t = (2209/240 : ℚ)) := by
  exact ⟨exactBounds781.1, exactBounds781.2, Score781.bound, ⟨_, Score781.attain⟩⟩
#print axioms exact781
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact793 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case793.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (81/8 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case793.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (81/8 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score793.edges t ≤ (81/8 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score793.edges t = (81/8 : ℚ)) := by
  exact ⟨exactBounds793.1, exactBounds793.2, Score793.bound, ⟨_, Score793.attain⟩⟩
#print axioms exact793
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact804 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case804.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (81/8 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case804.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (81/8 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score804.edges t ≤ (81/8 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score804.edges t = (81/8 : ℚ)) := by
  exact ⟨exactBounds804.1, exactBounds804.2, Score804.bound, ⟨_, Score804.attain⟩⟩
#print axioms exact804
/-- The exact normalized Ptolemaic bounds optimum, and the exact three-block score maximum. -/
theorem exact813 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case813.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (2209/240 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case813.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (2209/240 : ℝ)) ∧
    (∀ t : Coloring, threeScore Score813.edges t ≤ (2209/240 : ℚ)) ∧
    (∃ t : Coloring, threeScore Score813.edges t = (2209/240 : ℚ)) := by
  exact ⟨exactBounds813.1, exactBounds813.2, Score813.bound, ⟨_, Score813.attain⟩⟩
#print axioms exact813
end G
