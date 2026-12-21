module

public import CapsetPaper.PartII.OddCycle.WindowCert

/-!
# Window certificates `r43_small_I_m2_certs.json` (Theorem 8.31)

Generated from the ancillary certificate file; every leaf is checked by kernel `decide`.
-/

@[expose] public section

namespace CapsetPaper.PartII.OddCycle.Certs.SmallIm2

open CapsetPaper.PartII.OddCycle

/-- Window `y1b`: labels `[2, 3, 4]`. -/
def spec_y1b : WinSpec := ⟨3, [(0, 1), (1, 2)], [(0, 1), (2, 0)], 4⟩

def leaf_y1b_0 : WinLeaf :=
  { box := ⟨[2, 0, 2, 0, 2, -2], [2, 2, 2, 2, 2, 4]⟩,
    mix := ⟨1, [⟨1, [2, 2, 2], 2⟩]⟩,
    cert0 := ⟨15, [(.UP 0 1, 8), (.U1 1 2, 13), (.UP 1 2, 2), (.ME 0 1, 7), (.C0 2, 2)]⟩,
    cert1 := ⟨60, [(.UP 0 1, 33), (.LPm 0 2, 15), (.U1 1 2, 28), (.ME 0 1, 12), (.ME 1 2, 17), (.C0 2, 2)]⟩,
    fixedOnly := false }

theorem leaf_y1b_0_ok : leafOK spec_y1b leaf_y1b_0 = true := by decide +kernel

/-- Window `y1a`: labels `[2, 3, 4]`. -/
def spec_y1a : WinSpec := ⟨3, [(0, 1), (1, 2)], [(0, 1), (2, 0)], 4⟩

def leaf_y1a_0 : WinLeaf :=
  { box := ⟨[2, 0, 2, -2, 2, -2], [2, 2, 2, 2, 2, 4]⟩,
    mix := ⟨1, [⟨1, [2, 4, 2], 4⟩]⟩,
    cert0 := ⟨1, [(.U0 0 1, 1), (.U1 1 2, 1)]⟩,
    cert1 := ⟨4, [(.UP 0 1, 2), (.L1p 0 2, 1), (.U1 1 2, 2), (.C0 2, 2)]⟩,
    fixedOnly := false }

theorem leaf_y1a_0_ok : leafOK spec_y1a leaf_y1a_0 = true := by decide +kernel

/-- Window `y2b`: labels `[2, 3, 4]`. -/
def spec_y2b : WinSpec := ⟨3, [(0, 1), (1, 2)], [(0, 1), (2, 0)], 4⟩

def leaf_y2b_0 : WinLeaf :=
  { box := ⟨[2, -2, 2, -2, 2, -2], [2, 2, 2, 2, 2, 2]⟩,
    mix := ⟨1, [⟨1, [2, 2, 2], 4⟩]⟩,
    cert0 := ⟨15, [(.U0 0 1, 13), (.UP 0 1, 2), (.UP 1 2, 8), (.ME 1 2, 7), (.C1 0, 2)]⟩,
    cert1 := ⟨60, [(.UP 0 1, 45), (.L1p 0 2, 15), (.UP 1 2, 8), (.ME 1 2, 37), (.C1 0, 15)]⟩,
    fixedOnly := false }

theorem leaf_y2b_0_ok : leafOK spec_y2b leaf_y2b_0 = true := by decide +kernel

/-- Window `y2a`: labels `[2, 3, 4]`. -/
def spec_y2a : WinSpec := ⟨3, [(0, 1), (1, 2)], [(0, 1), (2, 0)], 4⟩

def leaf_y2a_0 : WinLeaf :=
  { box := ⟨[2, -2, 2, -2, 2, 0], [2, 2, 2, 2, 2, 2]⟩,
    mix := ⟨1, [⟨1, [2, 2, 4], 2⟩]⟩,
    cert0 := ⟨1, [(.U0 0 1, 1), (.U1 1 2, 1)]⟩,
    cert1 := ⟨4, [(.U0 0 1, 3), (.L1p 0 2, 2), (.UP 1 2, 2)]⟩,
    fixedOnly := false }

theorem leaf_y2a_0_ok : leafOK spec_y2a leaf_y2a_0 = true := by decide +kernel

/-- Window `y3`: labels `[2, 3, 4]`. -/
def spec_y3 : WinSpec := ⟨3, [(0, 1), (1, 2)], [(0, 1), (2, 0)], 4⟩

def leaf_y3_0 : WinLeaf :=
  { box := ⟨[2, -2, 2, 0, 2, 0], [2, 2, 2, 2, 2, 2]⟩,
    mix := ⟨1, [⟨1, [4, 2, 2], 4⟩]⟩,
    cert0 := ⟨1, [(.U0 0 1, 1), (.U1 1 2, 1)]⟩,
    cert1 := ⟨4, [(.UP 0 1, 2), (.L0m 0 2, 2), (.U1 1 2, 3)]⟩,
    fixedOnly := false }

theorem leaf_y3_0_ok : leafOK spec_y3 leaf_y3_0 = true := by decide +kernel

/-- Window `y4`: labels `[2, 3, 4]`. -/
def spec_y4 : WinSpec := ⟨3, [(0, 1), (1, 2)], [(0, 1), (2, 0)], 4⟩

def leaf_y4_0 : WinLeaf :=
  { box := ⟨[2, -2, 2, 0, 2, -2], [2, 2, 2, 2, 2, 2]⟩,
    mix := ⟨17, [⟨8, [0, 4, 2], 0⟩, ⟨2, [2, 0, 2], 2⟩, ⟨7, [4, 4, 2], 4⟩]⟩,
    cert0 := ⟨17, [(.U0 0 1, 15), (.UP 0 1, 2), (.U1 1 2, 17), (.C1 0, 2)]⟩,
    cert1 := ⟨34, [(.U1 0 1, 2), (.UP 0 1, 18), (.L0m 0 2, 8), (.UP 1 2, 19), (.C1 0, 27)]⟩,
    fixedOnly := false }

theorem leaf_y4_0_ok : leafOK spec_y4 leaf_y4_0 = true := by decide +kernel

end CapsetPaper.PartII.OddCycle.Certs.SmallIm2

end
