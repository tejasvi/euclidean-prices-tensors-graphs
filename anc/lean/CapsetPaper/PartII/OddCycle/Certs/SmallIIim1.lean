module

public import CapsetPaper.PartII.OddCycle.WindowCert

/-!
# Window certificates `r43_small_IIi_m1_certs.json` (Theorem 8.31)

Generated from the ancillary certificate file; every leaf is checked by kernel `decide`.
-/

@[expose] public section

namespace CapsetPaper.PartII.OddCycle.Certs.SmallIIim1

open CapsetPaper.PartII.OddCycle

/-- Window `s+++`: labels `[1, 2, 3]`. -/
def spec_sppp : WinSpec := ⟨3, [(0, 1), (0, 2), (1, 2)], [], 3⟩

def leaf_sppp_0 : WinLeaf :=
  { box := ⟨[2, 0, 2, 0, 2, 0], [2, 2, 2, 2, 2, 2]⟩,
    mix := ⟨67686, [⟨34410, [2, 2, 2], 2⟩, ⟨31093, [2, 4, 4], 4⟩, ⟨2183, [4, 4, 2], 4⟩]⟩,
    cert0 := ⟨169215, [(.UP 0 1, 169215), (.UP 0 2, 157946), (.UP 1 2, 100005), (.ME 0 2, 11269), (.ME 1 2, 69210)]⟩,
    cert1 := ⟨101529, [(.UP 0 1, 48865), (.UP 0 2, 51048), (.UP 1 2, 19955)]⟩,
    fixedOnly := false }

theorem leaf_sppp_0_ok : leafOK spec_sppp leaf_sppp_0 = true := by decide +kernel

/-- Window `s++-`: labels `[1, 2, 3]`. -/
def spec_sppm : WinSpec := ⟨3, [(0, 1), (0, 2), (1, 2)], [], 3⟩

def leaf_sppm_0 : WinLeaf :=
  { box := ⟨[2, 0, 2, 0, 2, -2], [1, 1, 2, 2, 2, 2]⟩,
    mix := ⟨56, [⟨8, [2, 0, 0], 0⟩, ⟨3, [2, 2, 0], 0⟩, ⟨21, [2, 2, 4], 4⟩, ⟨3, [2, 4, 0], 0⟩, ⟨21, [2, 4, 4], 4⟩]⟩,
    cert0 := ⟨7, [(.UP 0 1, 7), (.UP 0 2, 7), (.UP 1 2, 6), (.ME 1 2, 1)]⟩,
    cert1 := ⟨28, [(.UP 0 1, 16), (.UP 0 2, 14), (.UP 1 2, 7)]⟩,
    fixedOnly := false }

theorem leaf_sppm_0_ok : leafOK spec_sppm leaf_sppm_0 = true := by decide +kernel

def leaf_sppm_1 : WinLeaf :=
  { box := ⟨[2, 1, 2, 0, 2, -2], [1, 1, 1, 2, 2, 2]⟩,
    mix := ⟨5, [⟨3, [2, 2, 2], 2⟩, ⟨2, [2, 2, 4], 4⟩]⟩,
    cert0 := ⟨2, [(.U1 0 1, 2), (.UP 0 2, 2), (.U0 1 2, 1), (.UP 1 2, 1)]⟩,
    cert1 := ⟨15, [(.U1 0 1, 10), (.UP 0 2, 8), (.UP 1 2, 8)]⟩,
    fixedOnly := false }

theorem leaf_sppm_1_ok : leafOK spec_sppm leaf_sppm_1 = true := by decide +kernel

def leaf_sppm_2 : WinLeaf :=
  { box := ⟨[2, 1, 3, 0, 2, -2], [1, 1, 1, 2, 2, 2]⟩,
    mix := ⟨8, [⟨2, [2, 4, 4], 4⟩, ⟨2, [4, 2, 4], 4⟩, ⟨2, [4, 4, 2], 4⟩, ⟨1, [4, 4, 4], 4⟩, ⟨1, [4, 4, 4], 6⟩]⟩,
    cert0 := ⟨2, [(.UP 0 1, 2), (.U0 0 2, 1), (.UP 0 2, 1), (.UP 1 2, 2)]⟩,
    cert1 := ⟨1, []⟩,
    fixedOnly := false }

theorem leaf_sppm_2_ok : leafOK spec_sppm leaf_sppm_2 = true := by decide +kernel

def leaf_sppm_3 : WinLeaf :=
  { box := ⟨[3, 0, 2, 0, 2, -2], [1, 2, 2, 2, 2, 2]⟩,
    mix := ⟨1649, [⟨50, [4, 2, 4], 4⟩, ⟨231, [4, 0, 0], 0⟩, ⟨180, [4, 0, 0], 2⟩, ⟨396, [4, 2, 4], 6⟩, ⟨792, [4, 4, 4], 4⟩]⟩,
    cert0 := ⟨235807, [(.U1 0 1, 111097), (.UP 0 1, 124710), (.UP 0 2, 222194), (.U0 1 2, 111097), (.UP 1 2, 111097), (.ME 0 2, 13613), (.ME 1 2, 13613)]⟩,
    cert1 := ⟨4947, [(.UP 0 1, 977), (.L1p 0 1, 90), (.L0p 0 2, 5), (.UP 1 2, 887)]⟩,
    fixedOnly := false }

theorem leaf_sppm_3_ok : leafOK spec_sppm leaf_sppm_3 = true := by decide +kernel

end CapsetPaper.PartII.OddCycle.Certs.SmallIIim1

end
