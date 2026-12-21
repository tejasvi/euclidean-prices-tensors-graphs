import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace G
set_option maxHeartbeats 2000000
abbrev Lin := List (ℕ × ℤ)
noncomputable def ev (x : ℕ → ℝ) : Lin → ℝ
| [] => 0
| (i,a)::t => a * x i + ev x t

def key (i j : ℕ) := if i ≤ j then Nat.pair i j else Nat.pair j i
noncomputable def quad (x : ℕ → ℝ) (k : ℕ) := x k.unpair.1 * x k.unpair.2
theorem qkey (x : ℕ → ℝ) (i j) : quad x (key i j) = x i * x j := by
  unfold key quad
  split <;> simp [Nat.unpair_pair, mul_comm]

inductive Tree where
| nil
| fork (l r : Tree)
| raw (k : ℕ) (a : ℤ) (t : Tree)
open Tree

def inc (k : ℕ) (a : ℤ) : Tree → Tree
| raw j b t => if k == j then raw k (a+b) t else raw k a (raw j b t)
| t => raw k a t

def ins : ℕ → ℕ → ℤ → Tree → Tree
| 0,k,a,t => inc k a t
| n+1,k,a,nil => if k%2 = 0 then fork (ins n (k/2) a nil) nil else fork nil (ins n (k/2) a nil)
| n+1,k,a,fork l r => if k%2 = 0 then fork (ins n (k/2) a l) r else fork l (ins n (k/2) a r)
| _+1,k,a,raw j b t => inc k a (raw j b t)
noncomputable def val (x : ℕ → ℝ) : Tree → ℝ
| nil => 0
| raw k a t => a*x k + val x t
| fork l r => val (fun i => x (2*i)) l + val (fun i => x (2*i+1)) r

theorem vinc (x : ℕ → ℝ) k a t : val x (inc k a t) = a*x k + val x t := by
  cases t with
  | raw j b t =>
    by_cases h : k = j
    · subst j; simp [inc,val,add_mul,add_assoc]
    · simp [inc,val,h]
  | _ => rfl

theorem vins (x : ℕ → ℝ) n k a t : val x (ins n k a t) = a*x k + val x t := by
  induction n generalizing x k t with
  | zero => exact vinc x k a t
  | succ n ih =>
    cases t with
    | raw j b t => exact vinc x k a _
    | _ =>
      by_cases h : k%2 = 0
      · have e : 2*(k/2) = k := by omega
        simp [ins,h,val,ih,e,add_assoc]
      · have e : 2*(k/2)+1 = k := by omega
        simp [ins,h,val,ih,e,add_left_comm]

def clearT : Tree → Bool
| nil => true
| raw _ a t => a == 0 && clearT t
| fork l r => clearT l && clearT r
theorem vzero (x : ℕ → ℝ) (t) (h : clearT t = true) : val x t = 0 := by
  induction t generalizing x with
  | nil => rfl
  | raw k a t ih =>
    simp [clearT] at h
    simp [val,h.1,ih x h.2]
  | fork l r il ir =>
    simp [clearT] at h
    simp [val,il _ h.1,ir _ h.2]

def mono (w : ℤ) (i : ℕ) : Lin → Tree → Tree
| [],t => t
| (j,b)::r,t => ins 12 (key i j) (w*b) (mono w i r t)
def prodT (w : ℤ) (b : Lin) : Lin → Tree → Tree
| [],t => t
| (i,a)::r,t => mono (w*a) i b (prodT w b r t)

theorem vm (x : ℕ → ℝ) w i b t :
    val (quad x) (mono w i b t) = w*x i*ev x b + val (quad x) t := by
  induction b with
  | nil => simp [mono, ev]
  | cons p r ih => rcases p with ⟨j,b⟩; simp [mono,vins,qkey,ih,ev]; ring
theorem vp (x : ℕ → ℝ) w b a t :
    val (quad x) (prodT w b a t) = w*ev x a*ev x b + val (quad x) t := by
  induction a with
  | nil => simp [prodT, ev]
  | cons p r ih => rcases p with ⟨j,c⟩; simp [prodT,vm,ih,ev]; ring
end G
