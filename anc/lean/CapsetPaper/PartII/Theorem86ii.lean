module

public import CapsetPaper.PartII.G10
public import CapsetPaper.PartII.Theorem86CAT

/-!
# Theorem 8.6 (ii): `τ(G) = L(G)` on connected graphs with at most six vertices

Under (H1), (H5), (H6), (H13), (H14): `τ ≤ κ` (Proposition 8.4), `κ ≤ L` (Theorem 8.6 (i), first
assertion), `L ≤ τ` (Proposition 8.2).
-/

@[expose] public section

namespace CapsetPaper

open PartII

universe u

variable {V : Type} [Fintype V] [DecidableEq V]

theorem L_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ L G := by
  have h := le_L G (fun _ => 0)
  have hz : ∀ j : Fin 3, j ≠ 0 → crossWeight G (fun _ => (0 : Fin 3)) 0 j = 0 := by
    intro j hj
    unfold crossWeight
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _
    induction e using Sym2.ind with
    | h a b => simp [Sym2.map_mk, Sym2.eq_iff, Ne.symm hj]
  have hz12 : crossWeight G (fun _ => (0 : Fin 3)) 1 2 = 0 := by
    unfold crossWeight
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _
    induction e using Sym2.ind with
    | h a b => simp [Sym2.map_mk, Sym2.eq_iff]
  rw [hz 1 (by decide), hz 2 (by decide), hz12] at h
  simpa [ω_x_zero_zero] using h

/-- **Theorem 8.6 (ii)**. -/
theorem theorem_8_6_ii : Theorem_8_6_ii.{u} := by
  intro K _ hcalc hgeod hcat hR hZ V _ _ G _ hconn hcard
  apply le_antisymm
  · refine (prop_8_4.1 K hcalc hgeod hcat hZ V G).trans ?_
    unfold kappa
    refine kappaOver_le _ IsCAT0Config (fun d hd => isPseudometric_of_cat0Config hd)
      (L_nonneg G) (fun d hd => ?_)
    obtain ⟨Y, _, hY, x, hx⟩ := hd
    have e : d = fun u v => dist (x u) (x v) := funext fun u => funext fun v => hx u v
    rw [e]
    exact (theorem_8_6_i.{0} V G hconn hcard).1 Y hY x
  · exact prop_8_2.1 K hR V G

end CapsetPaper

end
