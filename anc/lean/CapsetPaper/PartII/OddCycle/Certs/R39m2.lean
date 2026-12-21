module

public import CapsetPaper.PartII.OddCycle.WindowCert

/-!
# Window certificates `r39_small_m2_certs.json` (Theorem 8.31)

Generated from the ancillary certificate file; every leaf is checked by kernel `decide`.
-/

@[expose] public section

namespace CapsetPaper.PartII.OddCycle.Certs.R39m2

open CapsetPaper.PartII.OddCycle

/-- Window `y1b`: labels `[2, 3, 4]`. -/
def spec_y1b : WinSpec := ⟨3, [(0, 1), (1, 2)], [(0, 1), (2, 0)], 3⟩

def leaf_y1b_0 : WinLeaf :=
  { box := ⟨[2, 0, 2, 0, 2, -2], [2, 2, 2, 2, 2, 4]⟩,
    mix := ⟨1, [⟨1, [2, 2, 2], 2⟩]⟩,
    cert0 := ⟨1, []⟩,
    cert1 := ⟨45, [(.UP 0 1, 24), (.LPm 0 2, 15), (.U1 1 2, 14), (.ME 0 1, 6), (.ME 1 2, 16), (.C0 2, 1)]⟩,
    fixedOnly := true }

theorem leaf_y1b_0_ok : leafOK spec_y1b leaf_y1b_0 = true := by decide +kernel

/-- Window `y1a`: labels `[2, 3, 4]`. -/
def spec_y1a : WinSpec := ⟨3, [(0, 1), (1, 2)], [(0, 1), (2, 0)], 3⟩

def leaf_y1a_0 : WinLeaf :=
  { box := ⟨[2, 0, 2, -2, 2, -2], [2, 2, 2, 2, 2, 4]⟩,
    mix := ⟨128, [⟨6, [2, 1, 6], 1⟩, ⟨95, [2, 3, 4], 3⟩, ⟨3, [2, 5, 0], 5⟩, ⟨24, [2, 5, 3], 5⟩]⟩,
    cert0 := ⟨1, []⟩,
    cert1 := ⟨384, [(.UP 0 1, 171), (.L1p 0 2, 244), (.C0 2, 36)]⟩,
    fixedOnly := true }

theorem leaf_y1a_0_ok : leafOK spec_y1a leaf_y1a_0 = true := by decide +kernel

/-- Window `y2b`: labels `[2, 3, 4]`. -/
def spec_y2b : WinSpec := ⟨3, [(0, 1), (1, 2)], [(0, 1), (2, 0)], 3⟩

def leaf_y2b_0 : WinLeaf :=
  { box := ⟨[2, -2, 2, -2, 2, -2], [2, 2, 2, 2, 2, 2]⟩,
    mix := ⟨1, [⟨1, [2, 2, 2], 2⟩]⟩,
    cert0 := ⟨1, []⟩,
    cert1 := ⟨45, [(.U0 0 1, 18), (.UP 0 1, 12), (.L1p 0 2, 10), (.LPm 0 2, 5), (.UP 1 2, 8), (.ME 1 2, 22), (.C1 0, 7)]⟩,
    fixedOnly := true }

theorem leaf_y2b_0_ok : leafOK spec_y2b leaf_y2b_0 = true := by decide +kernel

/-- Window `y2a`: labels `[2, 3, 4]`. -/
def spec_y2a : WinSpec := ⟨3, [(0, 1), (1, 2)], [(0, 1), (2, 0)], 3⟩

def leaf_y2a_0 : WinLeaf :=
  { box := ⟨[2, -2, 2, -2, 2, 0], [1, 1, 2, 2, 2, 2]⟩,
    mix := ⟨1, [⟨1, [2, 2, 3], 2⟩]⟩,
    cert0 := ⟨1, []⟩,
    cert1 := ⟨6, [(.U0 0 1, 4), (.LPm 0 2, 3), (.UP 1 2, 3)]⟩,
    fixedOnly := true }

theorem leaf_y2a_0_ok : leafOK spec_y2a leaf_y2a_0 = true := by decide +kernel

def leaf_y2a_1 : WinLeaf :=
  { box := ⟨[2, -1, 2, -2, 2, 0], [1, 1, 2, 2, 2, 2]⟩,
    mix := ⟨173, [⟨66, [2, 1, 1], 1⟩, ⟨41, [2, 3, 4], 3⟩, ⟨7, [2, 4, 3], 4⟩, ⟨59, [2, 4, 5], 4⟩]⟩,
    cert0 := ⟨1, []⟩,
    cert1 := ⟨1038, [(.UP 0 1, 585), (.LPm 0 2, 546), (.UP 1 2, 127)]⟩,
    fixedOnly := true }

theorem leaf_y2a_1_ok : leafOK spec_y2a leaf_y2a_1 = true := by decide +kernel

def leaf_y2a_2 : WinLeaf :=
  { box := ⟨[3, -2, 2, -2, 2, 0], [1, 2, 2, 2, 2, 2]⟩,
    mix := ⟨31, [⟨24, [3, 2, 3], 3⟩, ⟨7, [4, 2, 2], 4⟩]⟩,
    cert0 := ⟨1, []⟩,
    cert1 := ⟨93, [(.U0 0 1, 11), (.UP 0 1, 32), (.L1p 0 2, 20), (.LPm 0 2, 48), (.U1 1 2, 4), (.UP 1 2, 14), (.ME 1 2, 32), (.C0 2, 4)]⟩,
    fixedOnly := true }

theorem leaf_y2a_2_ok : leafOK spec_y2a leaf_y2a_2 = true := by decide +kernel

/-- Window `y3`: labels `[2, 3, 4]`. -/
def spec_y3 : WinSpec := ⟨3, [(0, 1), (1, 2)], [(0, 1), (2, 0)], 3⟩

def leaf_y3_0 : WinLeaf :=
  { box := ⟨[2, -2, 2, 0, 2, 0], [1, 1, 1, 1, 2, 2]⟩,
    mix := ⟨29, [⟨5, [2, 2, 3], 2⟩, ⟨6, [3, 2, 2], 3⟩, ⟨18, [3, 2, 3], 3⟩]⟩,
    cert0 := ⟨1, []⟩,
    cert1 := ⟨174, [(.UP 0 1, 92), (.L1p 0 2, 14), (.LPm 0 2, 100), (.UP 1 2, 93), (.C1 0, 14)]⟩,
    fixedOnly := true }

theorem leaf_y3_0_ok : leafOK spec_y3 leaf_y3_0 = true := by decide +kernel

def leaf_y3_1 : WinLeaf :=
  { box := ⟨[2, -2, 2, 1, 2, 0], [1, 1, 1, 1, 2, 2]⟩,
    mix := ⟨1, [⟨1, [3, 2, 2], 3⟩]⟩,
    cert0 := ⟨1, []⟩,
    cert1 := ⟨6, [(.UP 0 1, 3), (.LPm 0 2, 3), (.U1 1 2, 4)]⟩,
    fixedOnly := true }

theorem leaf_y3_1_ok : leafOK spec_y3 leaf_y3_1 = true := by decide +kernel

def leaf_y3_2 : WinLeaf :=
  { box := ⟨[2, -2, 3, 0, 2, 0], [1, 1, 1, 2, 2, 2]⟩,
    mix := ⟨1, [⟨1, [4, 3, 2], 4⟩]⟩,
    cert0 := ⟨1, []⟩,
    cert1 := ⟨144, [(.L0m 0 2, 94), (.LPm 0 2, 2), (.U1 1 2, 60), (.UP 1 2, 12), (.C0 2, 11)]⟩,
    fixedOnly := true }

theorem leaf_y3_2_ok : leafOK spec_y3 leaf_y3_2 = true := by decide +kernel

def leaf_y3_3 : WinLeaf :=
  { box := ⟨[2, -1, 2, 0, 2, 0], [1, 1, 2, 2, 2, 2]⟩,
    mix := ⟨12248, [⟨3927, [2, 2, 4], 2⟩, ⟨7579, [2, 3, 2], 2⟩, ⟨742, [3, 3, 2], 3⟩]⟩,
    cert0 := ⟨1, []⟩,
    cert1 := ⟨4262304, [(.UP 0 1, 2294364), (.LPm 0 2, 1919336), (.U1 1 2, 32985), (.UP 1 2, 1747287), (.ME 1 2, 123114)]⟩,
    fixedOnly := true }

theorem leaf_y3_3_ok : leafOK spec_y3 leaf_y3_3 = true := by decide +kernel

def leaf_y3_4 : WinLeaf :=
  { box := ⟨[3, -2, 2, 0, 2, 0], [1, 2, 2, 2, 2, 2]⟩,
    mix := ⟨1956089, [⟨941640, [2, 2, 3], 2⟩, ⟨32509, [3, 2, 2], 3⟩, ⟨684400, [3, 2, 3], 3⟩, ⟨297540, [3, 3, 2], 3⟩]⟩,
    cert0 := ⟨1, []⟩,
    cert1 := ⟨498719740433188896168179538, [(.UP 0 1, 38631641704421889321180617), (.LPm 0 2, 292983114142672770764895969), (.UP 1 2, 250724015751871252134613406), (.ME 0 1, 231776252488311634910857462), (.ME 1 2, 17257189049009501035226), (.C0 2, 606905300374008773007576), (.C1 0, 243598312256028415355552172)]⟩,
    fixedOnly := true }

theorem leaf_y3_4_ok : leafOK spec_y3 leaf_y3_4 = true := by decide +kernel

/-- Window `y4`: labels `[2, 3, 4]`. -/
def spec_y4 : WinSpec := ⟨3, [(0, 1), (1, 2)], [(0, 1), (2, 0)], 3⟩

def leaf_y4_0 : WinLeaf :=
  { box := ⟨[2, -2, 2, 0, 2, -2], [2, 2, 2, 2, 2, 2]⟩,
    mix := ⟨109363, [⟨9116, [1, 6, 2], 1⟩, ⟨92880, [4, 3, 2], 4⟩, ⟨5088, [4, 5, 2], 4⟩, ⟨2279, [6, 3, 2], 6⟩]⟩,
    cert0 := ⟨1, []⟩,
    cert1 := ⟨1312356, [(.UP 0 1, 318), (.L0m 0 2, 829324), (.U1 1 2, 231), (.UP 1 2, 580899), (.C1 0, 136740)]⟩,
    fixedOnly := true }

theorem leaf_y4_0_ok : leafOK spec_y4 leaf_y4_0 = true := by decide +kernel

end CapsetPaper.PartII.OddCycle.Certs.R39m2

end
