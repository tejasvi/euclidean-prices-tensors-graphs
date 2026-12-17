import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FinCases
namespace G
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev Coloring := Fin 7 → Fin 3
abbrev EdgeList := List (Fin 7 × Fin 7)

def crossCount (E : EdgeList) (t : Coloring) (i j : Fin 3) : ℕ :=
  (E.filter fun e => (t e.1 == i && t e.2 == j) || (t e.1 == j && t e.2 == i)).length

def threeScore (E : EdgeList) (t : Coloring) : ℚ :=
  let x := crossCount E t 0 1
  let y := crossCount E t 0 2
  let z := crossCount E t 1 2
  let a := max x (max y z)
  let c := min x (min y z)
  let b := x+y+z-a-c
  if (a+b)*c > a*b then
    ((a*b+a*c+b*c : ℕ) : ℚ)^2 / ((4*a*b*c : ℕ) : ℚ)
  else ((a+b : ℕ) : ℚ)

-- A real color assignment is represented by seven base-three digits.
def decode (n : ℕ) (i : Fin 7) : Fin 3 :=
  ⟨n / 3^i.val % 3, Nat.mod_lt _ (by decide)⟩

theorem decode_complete (t : Coloring) :
    ∃ n : Fin 2187, decode n.val = t := by
  let n := (t 0).val + 3*(t 1).val + 9*(t 2).val + 27*(t 3).val +
    81*(t 4).val + 243*(t 5).val + 729*(t 6).val
  have h0 := (t 0).isLt
  have h1 := (t 1).isLt
  have h2 := (t 2).isLt
  have h3 := (t 3).isLt
  have h4 := (t 4).isLt
  have h5 := (t 5).isLt
  have h6 := (t 6).isLt
  have hn : n < 2187 := by dsimp [n]; omega
  refine ⟨⟨n,hn⟩,?_⟩
  funext i
  apply Fin.ext
  fin_cases i <;> simp [decode,n] <;> omega

end G
