import ScoreSupport
namespace G
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def scoreOK (E : EdgeList) (q : ℚ) (k : ℕ) : Bool :=
  (List.range 81).all (fun n => decide (threeScore E (decode (81*k+n)) ≤ q))

theorem scoreOK_sound (E : EdgeList) (q : ℚ) (h : ∀ k : Fin 27, scoreOK E q k.val = true)
    (n : Fin 2187) : threeScore E (decode n.val) ≤ q := by
  let k : Fin 27 := ⟨n.val / 81, by have := n.isLt; omega⟩
  have hk := h k
  have hm : n.val % 81 ∈ List.range 81 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hd := (List.all_eq_true.mp hk) _ hm
  have he : 81*k.val + n.val % 81 = n.val := by dsimp [k]; omega
  rw [he] at hd
  exact of_decide_eq_true hd
end G
