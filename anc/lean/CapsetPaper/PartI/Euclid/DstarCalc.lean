module

public import CapsetPaper.PartI.Statements

/-!
# Lemma 5.2, second part: calculus of `D*`

On `ℝ³_{>0}`, `D*(α) = α₁ + α₂ + α₃ - H`, `H = (α₁⁻¹ + α₂⁻¹ + α₃⁻¹)⁻¹`.  In one coordinate
`t = α_m`, with `A` the sum and `B > 0` the sum of the inverses of the other two arms,
`D* = ψ(t) = t + A - (t⁻¹ + B)⁻¹`, `ψ'(t) = 1 - ((t⁻¹ + B)⁻¹ / t)²`, and `(t⁻¹ + B)⁻¹ / t =
1/(1 + Bt) ∈ (0, 1]`.
-/

@[expose] public section

namespace CapsetPaper.PartI.Euclid

open Set Filter Topology

/-- The one-coordinate form `ψ(t) = t + A - (t⁻¹ + B)⁻¹` (with `D*`'s convention at `t = 0`). -/
noncomputable def dstarCoord (A B t : ℝ) : ℝ := t + A - (if t = 0 then 0 else (t⁻¹ + B)⁻¹)

theorem harm_div_pos {B t : ℝ} (hB : 0 < B) (ht : 0 < t) :
    0 < (t⁻¹ + B)⁻¹ / t ∧ (t⁻¹ + B)⁻¹ / t ≤ 1 := by
  have h1 : 0 < t⁻¹ + B := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_one ht, inv_le_comm₀ h1 ht]
  linarith

theorem dstarCoord_monotoneOn {A B : ℝ} (hB : 0 < B) :
    MonotoneOn (dstarCoord A B) (Ioi 0) := by
  intro s hs t ht hst
  simp only [mem_Ioi] at hs ht
  simp only [dstarCoord, hs.ne', ht.ne', ite_false]
  have e : ∀ u : ℝ, 0 < u → (u⁻¹ + B)⁻¹ = u / (1 + B * u) := by
    intro u hu
    field_simp
  rw [e s hs, e t ht]
  have h1 : 0 < 1 + B * s := by positivity
  have h2 : 0 < 1 + B * t := by positivity
  have key : s - t ≤ s / (1 + B * s) - t / (1 + B * t) := by
    rw [div_sub_div _ _ h1.ne' h2.ne', le_div_iff₀ (mul_pos h1 h2)]
    have hb : 0 ≤ (1 + B * s) * (1 + B * t) - 1 := by nlinarith [mul_pos hB hs, mul_pos hB ht]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hst) hb]
  linarith

theorem dstarCoord_hasDerivAt {A B t : ℝ} (hB : 0 < B) (ht : 0 < t) :
    HasDerivAt (dstarCoord A B) (1 - ((t⁻¹ + B)⁻¹ / t) ^ 2) t := by
  have h1 : t⁻¹ + B ≠ 0 := (by positivity : (0 : ℝ) < t⁻¹ + B).ne'
  -- the smooth form
  have hd : HasDerivAt (fun u : ℝ => u + A - (u⁻¹ + B)⁻¹) (1 - ((t⁻¹ + B)⁻¹ / t) ^ 2) t := by
    have hinv : HasDerivAt (fun u : ℝ => u⁻¹ + B) (-(t ^ 2)⁻¹) t := by
      simpa using (hasDerivAt_inv ht.ne').add_const B
    have hinv2 := hinv.inv h1
    have := ((hasDerivAt_id t).add_const A).sub hinv2
    have e1 : ((fun x => id x + A) - (fun u => u⁻¹ + B)⁻¹) =
        (fun u : ℝ => u + A - (u⁻¹ + B)⁻¹) := by
      funext u; simp [Pi.sub_apply, Pi.inv_apply]
    rw [e1] at this
    convert this using 1
    have ht0 : t ≠ 0 := ht.ne'
    field_simp
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  simp [dstarCoord, hu.ne']

/-- `Dstar` in the coordinate `m`, as `dstarCoord`. -/
theorem dstar_update_eq (α : Fin 3 → ℝ) (hα : ∀ i, 0 < α i) (m : Fin 3) (t : ℝ) :
    CapsetPaper.Dstar (Function.update α m t) =
      dstarCoord (∑ i, α i - α m) (∑ i, (α i)⁻¹ - (α m)⁻¹) t := by
  have h0 := (hα 0).ne'
  have h1 := (hα 1).ne'
  have h2 := (hα 2).ne'
  fin_cases m <;>
    simp [CapsetPaper.Dstar, dstarCoord, Function.update, Fin.sum_univ_three, h0, h1, h2] <;>
    (try split_ifs) <;> (try simp_all) <;> (try ring_nf)

/-- **Lemma 5.2**, second part (the calculus of `D*`, (13)). -/
theorem lemma_5_2_calc : ∀ α : Fin 3 → ℝ, (∀ i, 0 < α i) → ∀ m : Fin 3,
    MonotoneOn (fun t => CapsetPaper.Dstar (Function.update α m t)) (Ioi 0) ∧
      HasDerivAt (fun t => CapsetPaper.Dstar (Function.update α m t))
        (1 - (((α 0)⁻¹ + (α 1)⁻¹ + (α 2)⁻¹)⁻¹ / α m) ^ 2) (α m) ∧
      1 - (((α 0)⁻¹ + (α 1)⁻¹ + (α 2)⁻¹)⁻¹ / α m) ^ 2 ∈ Icc (0 : ℝ) 1 ∧
      ((α 0)⁻¹ + (α 1)⁻¹ + (α 2)⁻¹)⁻¹ ≤ α m := by
  intro α hα m
  have hB : 0 < ∑ i, (α i)⁻¹ - (α m)⁻¹ := by
    have := Finset.sum_erase_add Finset.univ (fun i => (α i)⁻¹) (Finset.mem_univ m)
    rw [← this, add_sub_cancel_right]
    have hne : (Finset.univ.erase m).Nonempty := by
      fin_cases m
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
    exact Finset.sum_pos (fun i _ => inv_pos.2 (hα i)) hne
  have hH : ((α m)⁻¹ + (∑ i, (α i)⁻¹ - (α m)⁻¹))⁻¹ = ((α 0)⁻¹ + (α 1)⁻¹ + (α 2)⁻¹)⁻¹ := by
    rw [Fin.sum_univ_three]; ring_nf
  have hfun : (fun t => CapsetPaper.Dstar (Function.update α m t)) =
      dstarCoord (∑ i, α i - α m) (∑ i, (α i)⁻¹ - (α m)⁻¹) := by
    funext t; exact dstar_update_eq α hα m t
  obtain ⟨hpos, hle1⟩ := harm_div_pos hB (hα m)
  rw [hH] at hpos hle1
  refine ⟨hfun ▸ dstarCoord_monotoneOn hB, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [hfun, ← hH]
    exact dstarCoord_hasDerivAt hB (hα m)
  · nlinarith
  · nlinarith
  · rwa [div_le_one (hα m)] at hle1

end CapsetPaper.PartI.Euclid

end
