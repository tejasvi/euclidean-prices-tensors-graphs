module

public import CapsetPaper.PartII.OddCycle.WindowCert

/-!
# Window certificates `r43_small_IIa_m1_certs.json` (Theorem 8.31)

Generated from the ancillary certificate file; every leaf is checked by kernel `decide`.
-/

@[expose] public section

namespace CapsetPaper.PartII.OddCycle.Certs.SmallIIam1

open CapsetPaper.PartII.OddCycle

/-- Window `y1b`: labels `[2, 3]`. -/
def spec_y1b : WinSpec := ⟨2, [(0, 1)], [(0, 1), (1, 1)], 2⟩

def leaf_y1b_0 : WinLeaf :=
  { box := ⟨[2, 0, 2, 0], [2, 2, 2, 2]⟩,
    mix := ⟨11, [⟨6, [2, 2], 0⟩, ⟨4, [2, 4], 2⟩, ⟨1, [4, 2], 2⟩]⟩,
    cert0 := ⟨121, [(.UP 0 1, 96), (.ME 0 1, 25)]⟩,
    cert1 := ⟨11, [(.UP 0 1, 3)]⟩,
    fixedOnly := false }

theorem leaf_y1b_0_ok : leafOK spec_y1b leaf_y1b_0 = true := by decide +kernel

/-- Window `y1a`: labels `[2, 3]`. -/
def spec_y1a : WinSpec := ⟨2, [(0, 1)], [(0, 1), (1, 1)], 2⟩

def leaf_y1a_0 : WinLeaf :=
  { box := ⟨[2, 0, 2, -2], [2, 2, 2, 2]⟩,
    mix := ⟨3, [⟨2, [2, 2], 2⟩, ⟨1, [2, 4], 4⟩]⟩,
    cert0 := ⟨3, [(.U0 0 1, 1), (.UP 0 1, 2)]⟩,
    cert1 := ⟨3, [(.UP 0 1, 1)]⟩,
    fixedOnly := false }

theorem leaf_y1a_0_ok : leafOK spec_y1a leaf_y1a_0 = true := by decide +kernel

/-- Window `y2`: labels `[2, 3]`. -/
def spec_y2 : WinSpec := ⟨2, [(0, 1)], [(0, 1), (1, 1)], 2⟩

def leaf_y2_0 : WinLeaf :=
  { box := ⟨[2, -2, 2, -2], [2, 2, 2, 2]⟩,
    mix := ⟨1, [⟨1, [2, 2], 2⟩]⟩,
    cert0 := ⟨1, [(.U0 0 1, 1)]⟩,
    cert1 := ⟨2, [(.U0 0 1, 1)]⟩,
    fixedOnly := false }

theorem leaf_y2_0_ok : leafOK spec_y2 leaf_y2_0 = true := by decide +kernel

/-- Window `y3`: labels `[2, 3]`. -/
def spec_y3 : WinSpec := ⟨2, [(0, 1)], [(0, 1), (1, 1)], 2⟩

def leaf_y3_0 : WinLeaf :=
  { box := ⟨[2, -2, 2, 0], [2, 2, 2, 2]⟩,
    mix := ⟨1, [⟨1, [2, 2], 2⟩]⟩,
    cert0 := ⟨1, [(.U0 0 1, 1)]⟩,
    cert1 := ⟨2, [(.U0 0 1, 1)]⟩,
    fixedOnly := false }

theorem leaf_y3_0_ok : leafOK spec_y3 leaf_y3_0 = true := by decide +kernel

end CapsetPaper.PartII.OddCycle.Certs.SmallIIam1

end
