import Reflect
namespace G
set_option maxHeartbeats 2000000
inductive Row where
| m (w : ℕ) (a b : Lin)
| p (w i j k l u v : ℕ)
def step : Row → Tree → Tree
| .m w a b,t => prodT w b a t
| .p w i j k l u v,t => ins 12 (key i j) w (ins 12 (key k l) w (ins 12 (key u v) (-↑w) t))
def Good (x : ℕ → ℝ) : Row → Prop
| .m _ a b => 0 ≤ ev x a ∧ 0 ≤ ev x b
| .p _ i j k l u v => x u*x v ≤ x i*x j + x k*x l
theorem vstep (x : ℕ → ℝ) (r : Row) (t : Tree) (h : Good x r) :
    val (quad x) t ≤ val (quad x) (step r t) := by
  cases r with
  | m w a b =>
    change 0 ≤ ev x a ∧ 0 ≤ ev x b at h
    rw [step,vp]
    exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by simp) h.1) h.2)
  | p w i j k l u v =>
    simp only [Good] at h
    simp only [step,vins,qkey,Int.cast_neg,Int.cast_natCast]
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) w)]
def run : List Row → Tree
| [] => .nil
| r::rs => step r (run rs)
def All (x : ℕ → ℝ) : List Row → Prop
| [] => True
| r::rs => Good x r ∧ All x rs
theorem pos (x : ℕ → ℝ) (rs : List Row) (h : All x rs) :
    0 ≤ val (quad x) (run rs) := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih => rw [All] at h; exact le_trans (ih h.2) (vstep x r _ h.1)
def checkCert (s : Lin) (n : ℕ) (rs : List Row) :=
  clearT (prodT n [(21,1)] s (run rs))
theorem finish (x : ℕ → ℝ) (s : Lin) (n : ℕ) (rs : List Row)
    (hc : checkCert s n rs = true) (hn : 0 < n) (hz : 0 < x 21)
    (hs : 0 < ev x s) (h : All x rs) : False := by
  have he := vzero (quad x) _ hc
  rw [vp] at he
  have hp : 0 < ev x [(21,1)] := by simpa [ev] using hz
  exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos (mul_pos
    (by simpa using (Nat.cast_pos (α := ℝ)).mpr hn) hs) hp) (pos x rs h))) he
end G
