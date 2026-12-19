import Valid
namespace G
set_option maxHeartbeats 0
set_option maxRecDepth 50000
variable {α : Type}
theorem tri (x : ℕ → ℝ) (i j k : ℕ) (h : x k ≤ x i + x j) :
    0 ≤ ev x [(i,1),(j,1),(k,-1)] := by simp [ev]; linarith
theorem diff (x : ℕ → ℝ) (i j : ℕ) (h : x j ≤ x i) :
    0 ≤ ev x [(i,1),(j,-1)] := by simp [ev]; linarith
theorem single (x : ℕ → ℝ) (i : ℕ) (h : 0 ≤ x i) :
    0 ≤ ev x [(i,1)] := by simpa [ev] using h

/-- Upper bounds on the diameter and on quadratic mass, in homogeneous form.
The seven sites can repeat. Only natural weights are needed. -/
structure Bounds (ρ : α → α → ℝ) (z : ℝ) : Prop where
  symm : ∀ a b, ρ a b = ρ b a
  nn : ∀ a b, 0 ≤ ρ a b
  diam : ∀ a b, ρ a b ≤ z
  triangle : ∀ a b c, ρ b c ≤ ρ a b + ρ a c
  pt : ∀ a b c d, ρ a b * ρ c d ≤ ρ a c * ρ b d + ρ a d * ρ b c
  mass : ∀ (v0 v1 v2 v3 v4 v5 v6 : α) (a b c d e f g : ℕ),
    4 * (a : ℝ) * b * ρ v0 v1 +
    4 * (a : ℝ) * c * ρ v0 v2 +
    4 * (a : ℝ) * d * ρ v0 v3 +
    4 * (a : ℝ) * e * ρ v0 v4 +
    4 * (a : ℝ) * f * ρ v0 v5 +
    4 * (a : ℝ) * g * ρ v0 v6 +
    4 * (b : ℝ) * c * ρ v1 v2 +
    4 * (b : ℝ) * d * ρ v1 v3 +
    4 * (b : ℝ) * e * ρ v1 v4 +
    4 * (b : ℝ) * f * ρ v1 v5 +
    4 * (b : ℝ) * g * ρ v1 v6 +
    4 * (c : ℝ) * d * ρ v2 v3 +
    4 * (c : ℝ) * e * ρ v2 v4 +
    4 * (c : ℝ) * f * ρ v2 v5 +
    4 * (c : ℝ) * g * ρ v2 v6 +
    4 * (d : ℝ) * e * ρ v3 v4 +
    4 * (d : ℝ) * f * ρ v3 v5 +
    4 * (d : ℝ) * g * ρ v3 v6 +
    4 * (e : ℝ) * f * ρ v4 v5 +
    4 * (e : ℝ) * g * ρ v4 v6 +
    4 * (f : ℝ) * g * ρ v5 v6 ≤
    ((a : ℝ) + b + c + d + e + f + g)^2 * z

noncomputable def edge (ρ : α → α → ℝ) (v0 v1 v2 v3 v4 v5 v6 : α) : ℝ :=
  ρ v0 v3 + ρ v0 v5 + ρ v0 v6 + ρ v1 v4 + ρ v1 v6 + ρ v2 v6 + ρ v3 v5 + ρ v3 v6 + ρ v4 v6 + ρ v5 v6
noncomputable def coords (ρ : α → α → ℝ) (z : ℝ) (v0 v1 v2 v3 v4 v5 v6 : α) : ℕ → ℝ
| 0 => ρ v0 v1
| 1 => ρ v0 v2
| 2 => ρ v0 v3
| 3 => ρ v0 v4
| 4 => ρ v0 v5
| 5 => ρ v0 v6
| 6 => ρ v1 v2
| 7 => ρ v1 v3
| 8 => ρ v1 v4
| 9 => ρ v1 v5
| 10 => ρ v1 v6
| 11 => ρ v2 v3
| 12 => ρ v2 v4
| 13 => ρ v2 v5
| 14 => ρ v2 v6
| 15 => ρ v3 v4
| 16 => ρ v3 v5
| 17 => ρ v3 v6
| 18 => ρ v4 v5
| 19 => ρ v4 v6
| 20 => ρ v5 v6
| _ => z

variable {ρ : α → α → ℝ} {z : ℝ}
theorem valid (H : Bounds ρ z) (hz : 0 < z) (v0 v1 v2 v3 v4 v5 v6 : α)
    (s1 : ρ v0 v6 ≤ ρ v3 v6) (s2 : ρ v3 v6 ≤ ρ v5 v6) (s3 : ρ v1 v6 ≤ ρ v4 v6) :
    Valid (coords ρ z v0 v1 v2 v3 v4 v5 v6) := by
  let x := coords ρ z v0 v1 v2 v3 v4 v5 v6
  constructor
  · exact hz
  · intro a b c d e f g
    simp [fullMass, ev, coords]
    linarith only [H.mass v0 v1 v2 v3 v4 v5 v6 a b c d e f g]
  · apply tri x 7 16 9; have h := H.triangle v3 v1 v5; rw [H.symm v3 v1] at h; exact h
  · apply tri x 0 6 1; have h := H.triangle v1 v0 v2; rw [H.symm v1 v0] at h; exact h
  · exact diff x 21 8 (H.diam v1 v4)
  · apply tri x 3 18 4; have h := H.triangle v4 v0 v5; rw [H.symm v4 v0] at h; exact h
  · apply tri x 8 15 7; have h := H.triangle v4 v1 v3; rw [H.symm v4 v1, H.symm v4 v3] at h; exact h
  · apply tri x 11 13 16; exact H.triangle v2 v3 v5
  · apply tri x 0 5 10; exact H.triangle v0 v1 v6
  · apply tri x 7 9 16; exact H.triangle v1 v3 v5
  · apply tri x 1 13 4; have h := H.triangle v2 v0 v5; rw [H.symm v2 v0] at h; exact h
  · apply tri x 1 11 2; have h := H.triangle v2 v0 v3; rw [H.symm v2 v0] at h; exact h
  · apply tri x 9 18 8; have h := H.triangle v5 v1 v4; rw [H.symm v5 v1, H.symm v5 v4] at h; exact h
  · apply tri x 0 7 2; have h := H.triangle v1 v0 v3; rw [H.symm v1 v0] at h; exact h
  · apply tri x 0 9 4; have h := H.triangle v1 v0 v5; rw [H.symm v1 v0] at h; exact h
  · apply tri x 15 18 16; have h := H.triangle v4 v3 v5; rw [H.symm v4 v3] at h; exact h
  · apply tri x 9 10 20; exact H.triangle v1 v5 v6
  · apply tri x 7 10 17; exact H.triangle v1 v3 v6
  · apply tri x 6 9 13; exact H.triangle v1 v2 v5
  · exact diff x 20 17 s2
  · apply tri x 12 13 18; exact H.triangle v2 v4 v5
  · apply tri x 13 18 12; have h := H.triangle v5 v2 v4; rw [H.symm v5 v2, H.symm v5 v4] at h; exact h
  · apply tri x 6 13 9; have h := H.triangle v2 v1 v5; rw [H.symm v2 v1] at h; exact h
  · apply tri x 0 3 8; exact H.triangle v0 v1 v4
  · apply tri x 6 12 8; have h := H.triangle v2 v1 v4; rw [H.symm v2 v1] at h; exact h
  · apply tri x 6 11 7; have h := H.triangle v2 v1 v3; rw [H.symm v2 v1] at h; exact h
  · apply tri x 3 15 2; have h := H.triangle v4 v0 v3; rw [H.symm v4 v0, H.symm v4 v3] at h; exact h
  · exact diff x 17 5 s1
  · apply tri x 6 8 12; exact H.triangle v1 v2 v4
  · exact diff x 19 10 s3
  · apply tri x 12 18 13; have h := H.triangle v4 v2 v5; rw [H.symm v4 v2] at h; exact h
  · apply tri x 7 15 8; have h := H.triangle v3 v1 v4; rw [H.symm v3 v1] at h; exact h
  · apply tri x 8 18 9; have h := H.triangle v4 v1 v5; rw [H.symm v4 v1] at h; exact h
  · apply tri x 9 13 6; have h := H.triangle v5 v1 v2; rw [H.symm v5 v1, H.symm v5 v2] at h; exact h
  · apply tri x 7 11 6; have h := H.triangle v3 v1 v2; rw [H.symm v3 v1, H.symm v3 v2] at h; exact h
  · apply tri x 3 5 19; exact H.triangle v0 v4 v6
  · apply tri x 1 12 3; have h := H.triangle v2 v0 v4; rw [H.symm v2 v0] at h; exact h
  · apply tri x 4 18 3; have h := H.triangle v5 v0 v4; rw [H.symm v5 v0, H.symm v5 v4] at h; exact h
  · apply tri x 11 12 15; exact H.triangle v2 v3 v4
  · apply tri x 15 19 17; have h := H.triangle v4 v3 v6; rw [H.symm v4 v3] at h; exact h
  · apply tri x 18 20 19; have h := H.triangle v5 v4 v6; rw [H.symm v5 v4] at h; exact h
  · apply tri x 11 17 14; have h := H.triangle v3 v2 v6; rw [H.symm v3 v2] at h; exact h
  · apply tri x 1 5 14; exact H.triangle v0 v2 v6
  · apply tri x 0 10 5; have h := H.triangle v1 v0 v6; rw [H.symm v1 v0] at h; exact h
  · apply tri x 16 18 15; have h := H.triangle v5 v3 v4; rw [H.symm v5 v3, H.symm v5 v4] at h; exact h
  · apply tri x 9 20 10; have h := H.triangle v5 v1 v6; rw [H.symm v5 v1] at h; exact h
  · apply tri x 6 7 11; exact H.triangle v1 v2 v3
  · exact diff x 21 14 (H.diam v2 v6)
  · apply tri x 3 12 1; have h := H.triangle v4 v0 v2; rw [H.symm v4 v0, H.symm v4 v2] at h; exact h
  · exact diff x 21 19 (H.diam v4 v6)
  · apply tri x 15 17 19; exact H.triangle v3 v4 v6
  · apply tri x 1 6 0; have h := H.triangle v2 v0 v1; rw [H.symm v2 v0, H.symm v2 v1] at h; exact h
  · apply tri x 12 14 19; exact H.triangle v2 v4 v6
  · apply tri x 8 9 18; exact H.triangle v1 v4 v5
  · apply tri x 1 14 5; have h := H.triangle v2 v0 v6; rw [H.symm v2 v0] at h; exact h
  · apply tri x 13 20 14; have h := H.triangle v5 v2 v6; rw [H.symm v5 v2] at h; exact h
  · apply tri x 1 2 11; exact H.triangle v0 v2 v3
  · apply tri x 7 17 10; have h := H.triangle v3 v1 v6; rw [H.symm v3 v1] at h; exact h
  · apply tri x 5 19 3; have h := H.triangle v6 v0 v4; rw [H.symm v6 v0, H.symm v6 v4] at h; exact h
  · apply tri x 10 17 7; have h := H.triangle v6 v1 v3; rw [H.symm v6 v1, H.symm v6 v3] at h; exact h
  · apply tri x 14 17 11; have h := H.triangle v6 v2 v3; rw [H.symm v6 v2, H.symm v6 v3] at h; exact h
  · apply tri x 17 20 16; have h := H.triangle v6 v3 v5; rw [H.symm v6 v3, H.symm v6 v5] at h; exact h
  · apply tri x 1 3 12; exact H.triangle v0 v2 v4
  · apply tri x 2 3 15; exact H.triangle v0 v3 v4
  · apply tri x 16 17 20; exact H.triangle v3 v5 v6
  · exact diff x 21 16 (H.diam v3 v5)
  · apply tri x 6 14 10; have h := H.triangle v2 v1 v6; rw [H.symm v2 v1] at h; exact h
  · apply tri x 9 16 7; have h := H.triangle v5 v1 v3; rw [H.symm v5 v1, H.symm v5 v3] at h; exact h
  · apply tri x 5 20 4; have h := H.triangle v6 v0 v5; rw [H.symm v6 v0, H.symm v6 v5] at h; exact h
  · apply tri x 4 16 2; have h := H.triangle v5 v0 v3; rw [H.symm v5 v0, H.symm v5 v3] at h; exact h
  · apply tri x 12 15 11; have h := H.triangle v4 v2 v3; rw [H.symm v4 v2, H.symm v4 v3] at h; exact h
  · exact single x 21 hz.le
  · apply tri x 17 19 15; have h := H.triangle v6 v3 v4; rw [H.symm v6 v3, H.symm v6 v4] at h; exact h
  · exact single x 5 (H.nn v0 v6)
  · apply tri x 13 16 11; have h := H.triangle v5 v2 v3; rw [H.symm v5 v2, H.symm v5 v3] at h; exact h
  · apply tri x 8 12 6; have h := H.triangle v4 v1 v2; rw [H.symm v4 v1, H.symm v4 v2] at h; exact h
  · apply tri x 4 13 1; have h := H.triangle v5 v0 v2; rw [H.symm v5 v0, H.symm v5 v2] at h; exact h
  · apply tri x 5 17 2; have h := H.triangle v6 v0 v3; rw [H.symm v6 v0, H.symm v6 v3] at h; exact h
  · apply tri x 14 20 13; have h := H.triangle v6 v2 v5; rw [H.symm v6 v2, H.symm v6 v5] at h; exact h
  · exact diff x 21 20 (H.diam v5 v6)
  · exact diff x 21 10 (H.diam v1 v6)
  · apply tri x 0 4 9; exact H.triangle v0 v1 v5
  · apply tri x 4 5 20; exact H.triangle v0 v5 v6
  · exact diff x 21 7 (H.diam v1 v3)
  · apply tri x 2 5 17; exact H.triangle v0 v3 v6
  · apply tri x 12 19 14; have h := H.triangle v4 v2 v6; rw [H.symm v4 v2] at h; exact h
  · exact single x 7 (H.nn v1 v3)
  · exact single x 18 (H.nn v4 v5)
  · apply tri x 10 19 8; have h := H.triangle v6 v1 v4; rw [H.symm v6 v1, H.symm v6 v4] at h; exact h
  · exact diff x 21 4 (H.diam v0 v5)
  · exact diff x 21 2 (H.diam v0 v3)
  · apply tri x 0 1 6; exact H.triangle v0 v1 v2
  · apply tri x 5 10 0; have h := H.triangle v6 v0 v1; rw [H.symm v6 v0, H.symm v6 v1] at h; exact h
  · have h := H.pt v0 v3 v1 v4; rw [H.symm v3 v1] at h; exact h
  · have h := H.pt v0 v3 v1 v6; rw [H.symm v3 v1] at h; exact h
  · have h := H.pt v0 v5 v1 v4; rw [H.symm v5 v4, H.symm v5 v1] at h; exact h
  · have h := H.pt v0 v5 v1 v6; rw [H.symm v5 v1] at h; exact h
  · have h := H.pt v0 v3 v2 v6; rw [H.symm v3 v2] at h; exact h
  · have h := H.pt v0 v5 v2 v6; rw [H.symm v5 v2] at h; exact h
  · exact H.pt v0 v3 v4 v6
  · have h := H.pt v0 v5 v4 v6; rw [H.symm v5 v4] at h; exact h
  · have h := H.pt v1 v4 v2 v6; rw [H.symm v4 v2] at h; exact h
  · have h := H.pt v1 v4 v3 v5; rw [H.symm v4 v3] at h; exact h
  · have h := H.pt v2 v6 v3 v5; rw [H.symm v6 v5, H.symm v6 v3] at h; exact h
  · exact H.pt v1 v4 v5 v6
  · have h := H.pt v1 v6 v3 v5; rw [H.symm v6 v5, H.symm v6 v3] at h; exact h
  · have h := H.pt v3 v5 v4 v6; rw [H.symm v5 v4] at h; exact h

end G
