module

public import CapsetPaper.PartII.Seven.Census

/-!
# The graphs of Theorem 8.34 (iii) cover the census except the 27 open graphs
-/

@[expose] public section

namespace CapsetPaper.PartII.Seven

/-- Every graph `G7.k`, `k < 853`, is in one of the classes of Theorem 8.34 (iii) or among the 27
open graphs of Remark 8.35. -/
theorem census_cover : ∀ k < 853,
    k ∈ metricIdx ++ boxIdx ++ cbar7Idx ++ subaddIdx ++ degTwoIdx ∨ k ∈ openIdx := by
  decide +kernel

/-- The class sizes: 752, 59, 1, 3, 11 (823 + 3 = 826 graphs) and 27 open graphs. -/
theorem census_counts : metricIdx.length = 752 ∧ boxIdx.length = 59 ∧ cbar7Idx.length = 1 ∧
    subaddIdx.length = 3 ∧ degTwoIdx.length = 11 ∧ openIdx.length = 27 := by
  decide +kernel

end CapsetPaper.PartII.Seven

end
