module

public import CapsetPaper.PartII.OddCycle.Region

/-!
# The triangle through the longest edge (Lemma 3.6 of the proof of Theorem 8.31)

If the longest edge `A₀A₁` lies on a triangle `A₀A₁c`, the window `{c}` with both coordinate edges and
the face vector `λ = (N − 2, N − 2, 1) / (2N − 3)` has `F ≡ 0`: the certificate has no multiplier and
holds for every `κ ∈ [0, 1]`, i.e. for every `N ≥ 3`.
-/

@[expose] public section

namespace CapsetPaper.PartII.OddCycle.Certs.Tri

open CapsetPaper.PartII.OddCycle

/-- Window `{c}` joined to both anchors. -/
def spec_T : WinSpec := ⟨1, [], [(0, 0), (0, 1)], 1⟩

def leaf_T_0 : WinLeaf :=
  { box := ⟨[2, -2], [2, 4]⟩,
    mix := ⟨1, [⟨1, [2], 0⟩]⟩,
    cert0 := ⟨1, []⟩,
    cert1 := ⟨1, []⟩,
    fixedOnly := false }

theorem leaf_T_0_ok : leafOK spec_T leaf_T_0 = true := by decide +kernel

theorem tree_T_cover :
    (SplitT.leaf leaf_T_0).cover (2 * spec_T.nw) (regLo [0]) (regHi [0]) = true := by
  decide +kernel

def region_T : RegionCert spec_T where
  sv := [0]
  tree := .leaf leaf_T_0
  free := true
  wf := by decide +kernel
  cover := tree_T_cover
  ok := by
    intro lf hlf
    simp only [SplitT.leaves, List.mem_cons, List.not_mem_nil, or_false] at hlf
    subst hlf
    exact leaf_T_0_ok
  hfree := by
    intro _ lf hlf
    simp only [SplitT.leaves, List.mem_cons, List.not_mem_nil, or_false] at hlf
    subst hlf
    rfl

end CapsetPaper.PartII.OddCycle.Certs.Tri
