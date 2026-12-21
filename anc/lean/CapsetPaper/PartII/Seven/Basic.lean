module

public import CapsetPaper.PartII.Seven.Census
public import CapsetPaper.PartII.Identity

/-!
# Checked certificate lists for Theorem 8.34 (i)

`CertsOK l`: every entry `(k, c)` of `l` passes the identity-certificate checker `IdCert.check` of the
package and certifies the census graph `G7.k` (`c.edges = g7E k`).  Then `∑_E d ≤ L(G7.k) C(d)` for every
pseudometric (`IdCert.bound`).
-/

@[expose] public section

namespace CapsetPaper.PartII.Seven

open CapsetPaper.PartII

/-- Every certificate passes the checker and certifies its census graph. -/
def CertsOK (l : List (ℕ × IdCert 7)) : Bool :=
  l.all fun p => p.2.check && (p.2.edges == g7E p.1)

theorem CertsOK_append (l₁ l₂ : List (ℕ × IdCert 7)) :
    CertsOK (l₁ ++ l₂) = (CertsOK l₁ && CertsOK l₂) := by
  unfold CertsOK; rw [List.all_append]

theorem certsOK_sound {l : List (ℕ × IdCert 7)} (h : CertsOK l = true) {p : ℕ × IdCert 7}
    (hp : p ∈ l) {d : Fin 7 → Fin 7 → ℝ} (hd : IsPseudometric d) :
    edgeSum (g7 p.1) d ≤ L (g7 p.1) * Cq d := by
  unfold CertsOK at h
  rw [List.all_eq_true] at h
  have h2 := h p hp
  rw [Bool.and_eq_true] at h2
  have he : p.2.edges = g7E p.1 := beq_iff_eq.mp h2.2
  have hb := p.2.bound h2.1 hd
  show edgeSum (ofEdges 7 (g7E p.1)) d ≤ L (ofEdges 7 (g7E p.1)) * Cq d
  rw [← he]
  exact hb

end CapsetPaper.PartII.Seven

end
