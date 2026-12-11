module

public import CapsetPaper.PartII.Colour.Basic

/-!
# Theorem 8.23, (i) ⇒ (ii): a proper `3`-colouring has weights `(t, t, t)`

"A proper `3`-colouring `π` makes every triangle of the partition rainbow, so `w(π) = (t,t,t)` and
`L(G) ≥ ω(t,t,t) = 9t/4`."

* `rainbow_count` — the three edges of a rainbow triangle have the three types `{i,j}` once each;
* `crossWeight_of_coloring` — `w_ij(π) = t` for a proper colouring `π`;
* `ω_diag` — `ω(x,x,x) = 9x/4` for `x > 0`;
* `L_ge_of_colorable` — `L(G) ≥ 9t/4` if `G` is `3`-colourable.
-/

@[expose] public section

namespace CapsetPaper.PartII.Colour

open Finset CapsetPaper.PartII

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The three edges of a rainbow triangle meet each type `{i,j}` (`i ≠ j`) exactly once. -/
theorem rainbow_count : ∀ (p q r : Fin 3), p ≠ q → p ≠ r → q ≠ r → ∀ (i j : Fin 3), i ≠ j →
    (if s(p, q) = s(i, j) then 1 else 0) + (if s(p, r) = s(i, j) then 1 else 0) +
      (if s(q, r) = s(i, j) then 1 else 0) = (1 : ℕ) := by
  decide

/-- A proper `3`-colouring `π` has `w_ij(π) = t` for `i ≠ j`. -/
theorem crossWeight_of_coloring {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}
    (hT : IsTriangleDecomposition G T) (C : G.Coloring (Fin 3)) {i j : Fin 3} (hij : i ≠ j) :
    crossWeight G C i j = T.card := by
  rw [crossWeight_eq_sum hT, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 (hT.card_eq_three Q hQ)
  rw [sum_triEdges_three _ hab hac hbc]
  simp only [Sym2.map_mk]
  have hcl := hT.isClique _ hQ
  have h1 : C a ≠ C b := C.valid (hcl (by simp) (by simp) hab)
  have h2 : C a ≠ C c := C.valid (hcl (by simp) (by simp) hac)
  have h3 : C b ≠ C c := C.valid (hcl (by simp) (by simp) hbc)
  exact rainbow_count _ _ _ h1 h2 h3 i j hij

/-- `ω(x,x,x) = 9x/4` for `x > 0`. -/
theorem ω_diag {x : ℝ} (hx : 0 < x) : ω x x x = 9 / 4 * x := by
  simp only [ω]
  rw [max_self, max_self, min_self, min_self]
  rw [ite_eq_left (by nlinarith)]
  field_simp
  ring

/-- (i) ⇒ `L(G) ≥ 9t/4`: a proper `3`-colouring has weights `(t,t,t)`. -/
theorem L_ge_of_colorable {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Finset V)}
    (hT : IsTriangleDecomposition G T) (hT1 : 1 ≤ T.card) (hc : G.Colorable 3) :
    9 / 4 * (T.card : ℝ) ≤ L G := by
  obtain ⟨C⟩ := hc
  have h := le_L G C
  rw [crossWeight_of_coloring hT C (by decide : (0 : Fin 3) ≠ 1),
    crossWeight_of_coloring hT C (by decide : (0 : Fin 3) ≠ 2),
    crossWeight_of_coloring hT C (by decide : (1 : Fin 3) ≠ 2)] at h
  have ht : (0 : ℝ) < T.card := by exact_mod_cast hT1
  rw [ω_diag ht] at h
  exact h

end CapsetPaper.PartII.Colour

end
