module

public import CapsetPaper.PartII.Defs

/-!
# Paper II v2: the statement of Proposition 8.10 (Proposition L)

The statement only; the proof is `proposition_L` (`PartII/PropLProof.lean`).  It uses the frozen
definitions `L`, `ω`, `crossWeight`, `cycleCompl` and `Lm` of `PartII/Defs.lean`, and defines the arcs
of the cycle of sides (`IsCycArc`).
-/

@[expose] public section

namespace CapsetPaper.PartII

open Finset

/-- `S` is an **arc of the cycle of sides** `(0, 1, …, n−1)`: the `ℓ` consecutive vertices
`s, s+1, …, s+ℓ−1` of `ℤ/n` (as `Fin n`, in its cyclic order, indices mod `n`) for some start `s` and
length `0 < ℓ < n`; equivalently, the vertices `u` at position `(u − s) mod n < ℓ` after `s`. -/
def IsCycArc {n : ℕ} (S : Finset (Fin n)) : Prop :=
  ∃ (s : Fin n) (ℓ : ℕ), 0 < ℓ ∧ ℓ < n ∧ ∀ u : Fin n, u ∈ S ↔ ((u : ℕ) + n - s) % n < ℓ

/-- **Proposition 8.10** (Paper II v2, label `gr:prop:Lcbar`, placed right after Lemma 8.9;
"Proposition L" in the research notes).

"For every `m ≥ 2`, `L(C̄_{2m+1}) = L_m`.  A map `π` attains this value if and only if its three
classes are arcs of the cycle of sides `(0, 1, …, 2m)` with `m`, `m` and `1` vertices."

Lean: `L`, `ω`, `crossWeight`, `cycleCompl` and `Lm` are those of `PartII/Defs.lean`
(Definition 8.1, §8.3); the classes `1, 2, 3` of the paper are `0, 1, 2 : Fin 3`, so "`π` attains
this value" is `ω(w₁₂(π), w₁₃(π), w₂₃(π)) = L_m`.  "With `m`, `m` and `1` vertices" lists the three
orders `(m, m, 1)`, `(m, 1, m)`, `(1, m, m)` of the class sizes.

**Reading of "arcs of the cycle of sides"** (`IsCycArc`): sets of consecutive vertices of `ℤ/(2m+1)`
in its cyclic order `0, 1, …, 2m` (the sides are the pairs `{u, u+1}` removed from the complete graph
to form `C̄_{2m+1}`), not arcs of the graph `C̄_{2m+1}` itself.  This matters at `m = 2`, where `C̄₅`
is itself a `5`-cycle: the optimal class `{0, 1}` is an arc of the cycle of sides but an independent
set of `C̄₅`. -/
def Proposition_L : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    L (cycleCompl (2 * m + 1)) = Lm m ∧
      ∀ π : Fin (2 * m + 1) → Fin 3,
        (ω (crossWeight (cycleCompl (2 * m + 1)) π 0 1) (crossWeight (cycleCompl (2 * m + 1)) π 0 2)
            (crossWeight (cycleCompl (2 * m + 1)) π 1 2) = Lm m ↔
          (IsCycArc (univ.filter (π · = 0)) ∧ IsCycArc (univ.filter (π · = 1)) ∧
              IsCycArc (univ.filter (π · = 2))) ∧
            (((univ.filter (π · = 0)).card = m ∧ (univ.filter (π · = 1)).card = m ∧
                (univ.filter (π · = 2)).card = 1) ∨
              ((univ.filter (π · = 0)).card = m ∧ (univ.filter (π · = 1)).card = 1 ∧
                (univ.filter (π · = 2)).card = m) ∨
              ((univ.filter (π · = 0)).card = 1 ∧ (univ.filter (π · = 1)).card = m ∧
                (univ.filter (π · = 2)).card = m)))

end CapsetPaper.PartII

end
