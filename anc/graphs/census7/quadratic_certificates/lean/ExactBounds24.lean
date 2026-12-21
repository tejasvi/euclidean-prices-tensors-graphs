import Sharp24
namespace G
set_option maxHeartbeats 0
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds240 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case240.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (169/24 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case240.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169/24 : ℝ)) := by
  refine ⟨?_, sharp240⟩
  intro α ρ v H
  have h := Case240.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds240
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds275 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case275.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (169/24 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case275.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169/24 : ℝ)) := by
  refine ⟨?_, sharp275⟩
  intro α ρ v H
  have h := Case275.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds275
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds358 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case358.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (169/20 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case358.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169/20 : ℝ)) := by
  refine ⟨?_, sharp358⟩
  intro α ρ v H
  have h := Case358.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds358
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds446 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case446.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (169/20 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case446.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169/20 : ℝ)) := by
  refine ⟨?_, sharp446⟩
  intro α ρ v H
  have h := Case446.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds446
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds471 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case471.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (9 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case471.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (9 : ℝ)) := by
  refine ⟨?_, sharp471⟩
  intro α ρ v H
  have h := Case471.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds471
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds473 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case473.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (25/3 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case473.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (25/3 : ℝ)) := by
  refine ⟨?_, sharp473⟩
  intro α ρ v H
  have h := Case473.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds473
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds487 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case487.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (169/24 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case487.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169/24 : ℝ)) := by
  refine ⟨?_, sharp487⟩
  intro α ρ v H
  have h := Case487.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds487
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds521 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case521.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (9 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case521.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (9 : ℝ)) := by
  refine ⟨?_, sharp521⟩
  intro α ρ v H
  have h := Case521.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds521
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds620 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case620.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (9 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case620.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (9 : ℝ)) := by
  refine ⟨?_, sharp620⟩
  intro α ρ v H
  have h := Case620.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds620
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds729 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case729.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (169/24 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case729.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169/24 : ℝ)) := by
  refine ⟨?_, sharp729⟩
  intro α ρ v H
  have h := Case729.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds729
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds732 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case732.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (49/6 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case732.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (49/6 : ℝ)) := by
  refine ⟨?_, sharp732⟩
  intro α ρ v H
  have h := Case732.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds732
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds734 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case734.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (49/6 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case734.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (49/6 : ℝ)) := by
  refine ⟨?_, sharp734⟩
  intro α ρ v H
  have h := Case734.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds734
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds751 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case751.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (169/20 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case751.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169/20 : ℝ)) := by
  refine ⟨?_, sharp751⟩
  intro α ρ v H
  have h := Case751.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds751
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds752 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case752.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (49/6 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case752.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (49/6 : ℝ)) := by
  refine ⟨?_, sharp752⟩
  intro α ρ v H
  have h := Case752.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds752
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds756 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case756.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (2209/240 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case756.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (2209/240 : ℝ)) := by
  refine ⟨?_, sharp756⟩
  intro α ρ v H
  have h := Case756.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds756
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds757 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case757.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (2209/240 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case757.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (2209/240 : ℝ)) := by
  refine ⟨?_, sharp757⟩
  intro α ρ v H
  have h := Case757.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds757
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds761 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case761.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (64/7 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case761.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (64/7 : ℝ)) := by
  refine ⟨?_, sharp761⟩
  intro α ρ v H
  have h := Case761.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds761
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds771 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case771.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (2209/240 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case771.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (2209/240 : ℝ)) := by
  refine ⟨?_, sharp771⟩
  intro α ρ v H
  have h := Case771.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds771
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds777 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case777.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (169/20 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case777.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (169/20 : ℝ)) := by
  refine ⟨?_, sharp777⟩
  intro α ρ v H
  have h := Case777.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds777
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds780 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case780.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (2209/240 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case780.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (2209/240 : ℝ)) := by
  refine ⟨?_, sharp780⟩
  intro α ρ v H
  have h := Case780.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds780
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds781 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case781.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (2209/240 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case781.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (2209/240 : ℝ)) := by
  refine ⟨?_, sharp781⟩
  intro α ρ v H
  have h := Case781.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds781
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds793 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case793.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (81/8 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case793.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (81/8 : ℝ)) := by
  refine ⟨?_, sharp793⟩
  intro α ρ v H
  have h := Case793.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds793
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds804 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case804.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (81/8 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case804.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (81/8 : ℝ)) := by
  refine ⟨?_, sharp804⟩
  intro α ρ v H
  have h := Case804.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds804
/-- Exact optimum in the homogeneous Ptolemaic bounds formulation. -/
theorem exactBounds813 :
    (∀ (α : Type) (ρ : α → α → ℝ) (v : Fin 7 → α), Bounds ρ 1 →
      Case813.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ≤ (2209/240 : ℝ)) ∧
    (∃ (ρ : Fin 3 → Fin 3 → ℝ) (v : Fin 7 → Fin 3), Bounds ρ 1 ∧
      Case813.edgeSum ρ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = (2209/240 : ℝ)) := by
  refine ⟨?_, sharp813⟩
  intro α ρ v H
  have h := Case813.upper H (by norm_num) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  linarith only [h]
#print axioms exactBounds813
end G
