module

public import CapsetPaper.PartII.Seven.Box7.G490q.F2_0
public import CapsetPaper.PartII.Seven.Box7.G490q.F2_1
public import CapsetPaper.PartII.Seven.Box7.G490q.F2_2
public import CapsetPaper.PartII.Seven.Box7.G490q.F2_3
public import CapsetPaper.PartII.Seven.Box7.G490q.F2_4
public import CapsetPaper.PartII.Seven.Box7.G490q.F2_5

@[expose] public section

namespace CapsetPaper.PartII.Seven.Box7.G490q.F2

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census CapsetPaper.PartII.Seven
open CapsetPaper.PartII.Seven.WBox
open CapsetPaper.PartII.Seven.Box7.G490q

def leafAt (i : ℕ) : Leaf :=
  match i / 24 with
  | 0 => leaves_0.getD (i % 24) ⟨[], [], [], true, []⟩
  | 1 => leaves_1.getD (i % 24) ⟨[], [], [], true, []⟩
  | 2 => leaves_2.getD (i % 24) ⟨[], [], [], true, []⟩
  | 3 => leaves_3.getD (i % 24) ⟨[], [], [], true, []⟩
  | 4 => leaves_4.getD (i % 24) ⟨[], [], [], true, []⟩
  | 5 => leaves_5.getD (i % 24) ⟨[], [], [], true, []⟩
  | _ => ⟨[], [], [], true, []⟩

theorem leaves_ok : ∀ i < numLeaves, wleafOK ctx wp (boxes.getD i []) (leafAt i) = true := by
  intro i hi
  have hm : i = 24 * (i / 24) + i % 24 :=
    (Nat.div_add_mod i 24).symm
  have hj : i % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have hnl : numLeaves = 143 := rfl
  have hc : i / 24 < 6 := by omega
  unfold leafAt
  generalize hq : i / 24 = c at hc hm
  generalize hr : i % 24 = r at hj hm
  subst hm
  match c, hc with
  | 0, _ => exact leaves_0_ok r (by rw [hnl] at hi; omega)
  | 1, _ => exact leaves_1_ok r (by rw [hnl] at hi; omega)
  | 2, _ => exact leaves_2_ok r (by rw [hnl] at hi; omega)
  | 3, _ => exact leaves_3_ok r (by rw [hnl] at hi; omega)
  | 4, _ => exact leaves_4_ok r (by rw [hnl] at hi; omega)
  | 5, _ => exact leaves_5_ok r (by rw [hnl] at hi; omega)
  | _ + 6, h => exact absurd h (by omega)

theorem file_ok : ∀ d : Fin 6 → Fin 6 → ℝ, IsPseudometric d → IsPtolemaic d →
    ∀ a b : Fin 6, (a : ℕ) = 1 → (b : ℕ) = 5 → d a b = 1 → (∀ u v, Q.Adj u v → d u v ≤ 1) →
      wedge 6 adj wp d ≤ (Lc : ℝ) * Cq d := by
  intro d hd hpt a b ha hb hab1 hcap
  have hab : a ≠ b := by intro h; rw [h] at ha; omega
  have hke : ctx.ke = pix ctx.n a b := by rw [ha, hb]; decide +kernel
  have h := @wfile_bound ctx wp pairsOK hN hN4 Q (inferInstanceAs (DecidableRel (Q : SimpleGraph (Fin 6)).Adj))
    hG numLeaves boxes root tree tree_ok leafAt leaves_ok paths paths_ok root_ok d hd hpt a b hab hke hab1 hcap
  rw [wsum_eq_wedge ctx wp hN d] at h
  exact h

end CapsetPaper.PartII.Seven.Box7.G490q.F2

end
