module

public import CapsetPaper.PartII.OddCycle.WindowCert

/-!
# Window certificates `r43_small_IIa_m2_certs.json` (Theorem 8.31)

Generated from the ancillary certificate file; every leaf is checked by kernel `decide`.
-/

@[expose] public section

namespace CapsetPaper.PartII.OddCycle.Certs.SmallIIam2

open CapsetPaper.PartII.OddCycle

/-- Window `y1b`: labels `[2, 3, 4, 5]`. -/
def spec_y1b : WinSpec := ⟨4, [(0, 1), (1, 2), (2, 3)], [(0, 1), (3, 1)], 4⟩

def leaf_y1b_0 : WinLeaf :=
  { box := ⟨[2, 0, 2, 0, 2, -2, 2, -2], [2, 2, 2, 2, 2, 4, 2, 4]⟩,
    mix := ⟨1, [⟨1, [2, 2, 2, 2], 4⟩]⟩,
    cert0 := ⟨18, [(.UP 0 1, 11), (.U1 1 2, 17), (.U0 2 3, 17), (.ME 0 1, 7), (.ME 1 2, 1), (.ME 2 3, 1), (.C1 3, 1)]⟩,
    cert1 := ⟨360, [(.UP 0 1, 100), (.L1p 0 2, 15), (.L0p 0 3, 15), (.U1 1 2, 135), (.UP 1 2, 135), (.LPp 1 3, 90), (.U0 2 3, 62), (.LPp 2 3, 2), (.Tri 2 3 0, 75), (.ME 0 1, 170), (.ME 2 3, 135), (.C1 3, 9)]⟩,
    fixedOnly := false }

theorem leaf_y1b_0_ok : leafOK spec_y1b leaf_y1b_0 = true := by decide +kernel

/-- Window `y1a`: labels `[2, 3, 4, 5]`. -/
def spec_y1a : WinSpec := ⟨4, [(0, 1), (1, 2), (2, 3)], [(0, 1), (3, 1)], 4⟩

def leaf_y1a_0 : WinLeaf :=
  { box := ⟨[2, 0, 2, -2, 2, -2, 2, -2], [2, 2, 2, 2, 2, 4, 2, 4]⟩,
    mix := ⟨18, [⟨7, [2, 2, 4, 4], 6⟩, ⟨2, [2, 4, 2, 4], 8⟩, ⟨9, [2, 4, 4, 2], 6⟩]⟩,
    cert0 := ⟨1, [(.U0 0 1, 1), (.U1 1 2, 1), (.U0 2 3, 1)]⟩,
    cert1 := ⟨72, [(.UP 0 1, 22), (.L1p 0 2, 34), (.L0p 0 3, 6), (.U1 1 2, 21), (.UP 1 2, 2), (.L1m 1 3, 14), (.U0 2 3, 17), (.Tri 0 1 3, 21), (.Tri 2 3 1, 5)]⟩,
    fixedOnly := false }

theorem leaf_y1a_0_ok : leafOK spec_y1a leaf_y1a_0 = true := by decide +kernel

/-- Window `y2b`: labels `[2, 3, 4, 5]`. -/
def spec_y2b : WinSpec := ⟨4, [(0, 1), (1, 2), (2, 3)], [(0, 1), (3, 1)], 4⟩

def leaf_y2b_0 : WinLeaf :=
  { box := ⟨[2, -2, 2, -2, 2, -2, 2, -2], [2, 2, 2, 2, 2, 2, 2, 4]⟩,
    mix := ⟨1, [⟨1, [2, 2, 2, 2], 4⟩]⟩,
    cert0 := ⟨38, [(.U0 0 1, 36), (.UP 1 2, 22), (.U0 2 3, 19), (.UP 2 3, 19), (.ME 0 1, 2), (.ME 1 2, 16), (.C1 0, 2), (.C1 3, 19)]⟩,
    cert1 := ⟨76, [(.UP 0 1, 37), (.UP 1 2, 31), (.L1m 1 3, 19), (.U0 2 3, 37), (.Tri 2 3 0, 19), (.ME 0 1, 20), (.ME 1 2, 26), (.ME 2 3, 1), (.C1 0, 57), (.C1 3, 1)]⟩,
    fixedOnly := false }

theorem leaf_y2b_0_ok : leafOK spec_y2b leaf_y2b_0 = true := by decide +kernel

/-- Window `y2a`: labels `[2, 3, 4, 5]`. -/
def spec_y2a : WinSpec := ⟨4, [(0, 1), (1, 2), (2, 3)], [(0, 1), (3, 1)], 4⟩

def leaf_y2a_0 : WinLeaf :=
  { box := ⟨[2, -2, 2, -2, 2, 0, 2, -2], [2, 2, 2, 2, 2, 2, 2, 4]⟩,
    mix := ⟨1, [⟨1, [2, 2, 4, 4], 6⟩]⟩,
    cert0 := ⟨2, [(.U0 0 1, 2), (.UP 0 2, 1), (.L1p 0 2, 1), (.U1 1 2, 1), (.UP 1 2, 1), (.U0 2 3, 2)]⟩,
    cert1 := ⟨4, [(.U0 0 1, 1), (.L1p 0 2, 2), (.UP 1 2, 2), (.U0 2 3, 1), (.L0p 2 3, 1), (.Tri 0 1 3, 2)]⟩,
    fixedOnly := false }

theorem leaf_y2a_0_ok : leafOK spec_y2a leaf_y2a_0 = true := by decide +kernel

/-- Window `y3b`: labels `[2, 3, 4, 5]`. -/
def spec_y3b : WinSpec := ⟨4, [(0, 1), (1, 2), (2, 3)], [(0, 1), (3, 1)], 4⟩

def leaf_y3b_0 : WinLeaf :=
  { box := ⟨[2, -2, 2, 0, 2, 0, 2, 0], [2, 2, 2, 2, 2, 2, 2, 2]⟩,
    mix := ⟨1, [⟨1, [2, 2, 2, 2], 2⟩]⟩,
    cert0 := ⟨36, [(.UP 0 1, 17), (.LPm 0 1, 17), (.UP 1 2, 36), (.UP 2 3, 20), (.ME 0 1, 36), (.ME 2 3, 16), (.C1 0, 2)]⟩,
    cert1 := ⟨144, [(.UP 0 1, 36), (.U0 0 2, 17), (.LPm 0 2, 53), (.UP 1 2, 108), (.UP 2 3, 20), (.Tri 0 1 3, 36), (.ME 0 1, 36), (.ME 2 3, 88), (.C1 0, 57)]⟩,
    fixedOnly := false }

theorem leaf_y3b_0_ok : leafOK spec_y3b leaf_y3b_0 = true := by decide +kernel

/-- Window `y3a`: labels `[2, 3, 4, 5]`. -/
def spec_y3a : WinSpec := ⟨4, [(0, 1), (1, 2), (2, 3)], [(0, 1), (3, 1)], 4⟩

def leaf_y3a_0 : WinLeaf :=
  { box := ⟨[2, -2, 2, 0, 2, 0, 2, -2], [1, 1, 1, 1, 2, 2, 2, 2]⟩,
    mix := ⟨43, [⟨1, [0, 2, 0, 0], 0⟩, ⟨2, [2, 2, 2, 4], 6⟩, ⟨24, [2, 2, 4, 4], 6⟩, ⟨14, [4, 2, 2, 4], 8⟩, ⟨2, [4, 2, 4, 2], 6⟩]⟩,
    cert0 := ⟨2236, [(.U0 0 1, 1268), (.UP 0 1, 968), (.U0 0 2, 453), (.UP 0 2, 484), (.L1p 0 2, 937), (.U0 0 3, 1045), (.L0m 0 3, 31), (.LPp 0 3, 1014), (.U1 1 2, 1873), (.UP 1 2, 484), (.L1p 1 2, 121), (.UP 2 3, 2236), (.C1 3, 208)]⟩,
    cert1 := ⟨86, [(.UP 0 1, 16), (.L1p 0 2, 23), (.LPm 0 2, 4), (.UP 0 3, 8), (.L0p 0 3, 7), (.UP 1 2, 52), (.UP 2 3, 4), (.Tri 0 1 3, 41), (.Tri 2 3 0, 16)]⟩,
    fixedOnly := false }

theorem leaf_y3a_0_ok : leafOK spec_y3a leaf_y3a_0 = true := by decide +kernel

def leaf_y3a_1 : WinLeaf :=
  { box := ⟨[2, -2, 2, 1, 2, 0, 2, -2], [1, 1, 1, 1, 2, 2, 2, 2]⟩,
    mix := ⟨3, [⟨1, [2, 2, 2, 2], 4⟩, ⟨2, [2, 2, 2, 4], 6⟩]⟩,
    cert0 := ⟨1, [(.U0 0 1, 1), (.U1 1 2, 1), (.U0 2 3, 1)]⟩,
    cert1 := ⟨12, [(.UP 0 1, 6), (.LPm 0 2, 1), (.U1 1 2, 9), (.LPp 1 3, 2), (.UP 2 3, 5), (.Tri 0 1 3, 3), (.Tri 2 3 0, 2), (.C1 0, 8)]⟩,
    fixedOnly := false }

theorem leaf_y3a_1_ok : leafOK spec_y3a leaf_y3a_1 = true := by decide +kernel

def leaf_y3a_2 : WinLeaf :=
  { box := ⟨[2, -2, 3, 0, 2, 0, 2, -2], [1, 1, 1, 2, 2, 2, 2, 2]⟩,
    mix := ⟨1027, [⟨0, [0, 4, 2, 2], 2⟩, ⟨792, [2, 4, 2, 4], 6⟩, ⟨235, [4, 4, 2, 2], 6⟩]⟩,
    cert0 := ⟨172536, [(.U0 0 1, 158158), (.U0 0 3, 7189), (.L1p 0 3, 7189), (.U1 1 2, 158158), (.UP 1 3, 71924), (.L0p 1 3, 71924), (.U0 2 3, 100612), (.UP 2 3, 57546), (.ME 0 1, 14378), (.ME 1 2, 14378), (.ME 2 3, 14378)]⟩,
    cert1 := ⟨271128, [(.L1p 0 2, 25427), (.LPm 0 2, 46959), (.LPm 0 3, 20114), (.UP 1 2, 135564), (.L0p 1 3, 120124), (.LPp 1 3, 15440), (.UP 2 3, 4604), (.Tri 0 1 3, 104544), (.Tri 2 3 0, 10906), (.ME 2 3, 135564), (.C1 0, 28263), (.C1 3, 27904)]⟩,
    fixedOnly := false }

theorem leaf_y3a_2_ok : leafOK spec_y3a leaf_y3a_2 = true := by decide +kernel

def leaf_y3a_3 : WinLeaf :=
  { box := ⟨[2, -1, 2, 0, 2, 0, 2, -2], [1, 1, 2, 2, 2, 2, 2, 2]⟩,
    mix := ⟨11030, [⟨1634, [2, 2, 4, 2], 4⟩, ⟨5805, [2, 2, 4, 4], 6⟩, ⟨3591, [4, 4, 2, 0], 4⟩]⟩,
    cert0 := ⟨44120, [(.UP 0 1, 44120), (.UP 1 2, 51327), (.L0m 1 2, 7207), (.U0 2 3, 44120)]⟩,
    cert1 := ⟨529440, [(.UP 0 1, 267804), (.L1p 0 2, 144532), (.L0p 0 3, 38733), (.L1m 0 3, 7), (.U1 1 2, 44634), (.UP 1 2, 220086), (.L1m 1 3, 53244), (.LPp 1 3, 105684), (.UP 2 3, 49846), (.Tri 2 3 0, 120188), (.ME 2 3, 41550), (.C1 3, 86538)]⟩,
    fixedOnly := false }

theorem leaf_y3a_3_ok : leafOK spec_y3a leaf_y3a_3 = true := by decide +kernel

def leaf_y3a_4 : WinLeaf :=
  { box := ⟨[3, -2, 2, 0, 2, 0, 2, -2], [1, 2, 2, 2, 2, 2, 2, 2]⟩,
    mix := ⟨10042, [⟨410, [4, 2, 2, 2], 6⟩, ⟨735, [4, 4, 2, 0], 4⟩, ⟨8897, [4, 4, 2, 2], 6⟩]⟩,
    cert0 := ⟨200840, [(.UP 0 1, 150630), (.UP 0 3, 4162), (.LPp 0 3, 4162), (.U1 1 2, 150630), (.UP 1 2, 50210), (.UP 2 3, 150630), (.ME 0 1, 50210), (.ME 2 3, 50210), (.C1 0, 200840), (.C1 3, 190435)]⟩,
    cert1 := ⟨6226040, [(.UP 0 1, 123596), (.L1p 0 2, 1228405), (.LPm 0 2, 177208), (.L0p 0 3, 1002535), (.LPp 0 3, 175228), (.U1 1 2, 187146), (.UP 1 2, 2989424), (.L1m 1 3, 2821620), (.UP 2 3, 175228), (.Tri 2 3 0, 1707407), (.ME 0 1, 3504), (.ME 2 3, 2900820), (.C1 0, 2985920), (.C1 3, 632908)]⟩,
    fixedOnly := false }

theorem leaf_y3a_4_ok : leafOK spec_y3a leaf_y3a_4 = true := by decide +kernel

/-- Window `y4`: labels `[2, 3, 4, 5]`. -/
def spec_y4 : WinSpec := ⟨4, [(0, 1), (1, 2), (2, 3)], [(0, 1), (3, 1)], 4⟩

def leaf_y4_0 : WinLeaf :=
  { box := ⟨[2, -2, 2, 0, 2, -2, 2, -2], [2, 2, 2, 2, 2, 2, 2, 2]⟩,
    mix := ⟨1, [⟨1, [4, 4, 2, 2], 6⟩]⟩,
    cert0 := ⟨10, [(.UP 0 1, 8), (.U0 0 2, 7), (.U0 0 3, 7), (.UP 1 2, 14), (.L1m 1 2, 4), (.U0 2 3, 3), (.Tri 2 3 0, 7), (.ME 0 1, 2)]⟩,
    cert1 := ⟨4, [(.UP 1 2, 2), (.L1m 1 3, 2), (.U0 2 3, 1), (.Tri 2 3 0, 2), (.C1 0, 2)]⟩,
    fixedOnly := false }

theorem leaf_y4_0_ok : leafOK spec_y4 leaf_y4_0 = true := by decide +kernel

/-- Window `y5`: labels `[2, 3, 4, 5]`. -/
def spec_y5 : WinSpec := ⟨4, [(0, 1), (1, 2), (2, 3)], [(0, 1), (3, 1)], 4⟩

def leaf_y5_0 : WinLeaf :=
  { box := ⟨[2, -2, 2, 0, 2, -2, 2, 0], [2, 2, 2, 2, 2, 2, 2, 2]⟩,
    mix := ⟨117187, [⟨1947, [0, 0, 0, 2], 0⟩, ⟨31860, [2, 4, 4, 2], 6⟩, ⟨25960, [4, 2, 4, 2], 8⟩, ⟨57420, [4, 4, 2, 2], 6⟩]⟩,
    cert0 := ⟨2, [(.U0 0 1, 1), (.U1 0 1, 1), (.UP 1 2, 2), (.U0 2 3, 2), (.C1 0, 2)]⟩,
    cert1 := ⟨703122, [(.U1 0 1, 81892), (.UP 0 1, 4012), (.L0m 0 2, 90968), (.L1p 0 2, 137529), (.L1m 0 2, 24249), (.L0m 0 3, 127076), (.UP 1 2, 261822), (.L1m 1 3, 306780), (.U0 2 3, 50720), (.UP 2 3, 221958), (.Tri 2 3 0, 170854), (.ME 0 1, 99238)]⟩,
    fixedOnly := false }

theorem leaf_y5_0_ok : leafOK spec_y5 leaf_y5_0 = true := by decide +kernel

end CapsetPaper.PartII.OddCycle.Certs.SmallIIam2

end
