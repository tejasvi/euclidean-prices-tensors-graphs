module

public import CapsetPaper.PartI.Statements

/-!
# `ConeCert`: chart identities, normalization, and the `D*` bridge

Pure computation for the assembly of Theorems A and B (§6.1, Appendix A).

* `harm3_bridge` — for nonnegative arms, `ConeCert.Dstar α₁ α₂ α₃ = CapsetPaper.Dstar ![α₁, α₂, α₃]`.
* `eMu_eq`, `xNu_eq` — `e_μ(r, c) = tri(r, 1/μ, c) - 1/μ`, `x_ν(r, c) = tri(r, 1/ν, -c) - 1/ν`
  (`μ, ν > 0`).
* Radius forms of the leaf predicates: `DstarBoundR` (the chart-F bound at radii `r₁, r₂, r₃`) and
  `SideCertR` (the chart-F side certificate at radii `r₁, r₂, r₃`, with the guard `h > 0`; the case
  `h = 0` is the second clause of Lemma 5.4).  Both are invariant under scaling the radii.
* Chart B is chart F divided by `r₁ = 1/μ`: `dstarBound_B` and `sideCert_B` turn the chart-B
  predicates at `μ > 0` into the radius forms at `(1/μ, 1 - σ, σ)`.
* `certified_radii` — **normalization**: if every point of both chart domains is certified
  (the content of `ConeCert` at one point of Table 2), then every configuration with radii
  `r₁, r₂, r₃ > 0` and angles in the domain is infeasible, or satisfies the `D*`/distance bound, or
  a side certificate, at its own radii.  (`μ = 0` is never needed: actual configurations have
  `r₁ < ∞`.)
-/

@[expose] public section

namespace CapsetPaper.PartI.Euclid

open Set CapsetPaper.CompHyp.ConeCert

/-! ### The `D*` bridge -/

/-- For nonnegative arms the two `D*` conventions agree. -/
theorem harm3_bridge {α₁ α₂ α₃ : ℝ} (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (h₃ : 0 ≤ α₃) :
    CompHyp.ConeCert.Dstar α₁ α₂ α₃ = CapsetPaper.Dstar ![α₁, α₂, α₃] := by
  unfold CompHyp.ConeCert.Dstar harm3 CapsetPaper.Dstar
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]
  by_cases h : 0 < α₁ ∧ 0 < α₂ ∧ 0 < α₃
  · rw [ite_eq_left h, ite_eq_right]
    rintro (h' | h' | h') <;> linarith [h.1, h.2.1, h.2.2]
  · rw [ite_eq_right h, ite_eq_left]
    by_contra h'
    push Not at h'
    exact h ⟨lt_of_le_of_ne h₁ (Ne.symm h'.1), lt_of_le_of_ne h₂ (Ne.symm h'.2.1),
      lt_of_le_of_ne h₃ (Ne.symm h'.2.2)⟩

/-! ### Building blocks -/

theorem tri_smul {t : ℝ} (ht : 0 ≤ t) (x y c : ℝ) : tri (t * x) (t * y) c = t * tri x y c := by
  unfold tri
  rw [show (t * x - t * y) ^ 2 + 2 * (t * x) * (t * y) * (1 - c) =
      t ^ 2 * ((x - y) ^ 2 + 2 * x * y * (1 - c)) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

theorem tri_nonneg (x y c : ℝ) : 0 ≤ tri x y c := Real.sqrt_nonneg _

theorem tri_comm (x y c : ℝ) : tri x y c = tri y x c := by
  unfold tri; congr 1; ring

theorem tri_sq {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : c ≤ 1) :
    tri x y c ^ 2 = (x - y) ^ 2 + 2 * x * y * (1 - c) :=
  Real.sq_sqrt (by have := mul_nonneg (mul_nonneg hx hy) (sub_nonneg.2 hc); nlinarith [sq_nonneg (x - y)])

/-- `e_μ(r, c) = tri(r, 1/μ, c) - 1/μ`. -/
theorem eMu_eq {μ r c : ℝ} (hμ : 0 < μ) (hr : 0 ≤ r) (hc : c ≤ 1) :
    eMu μ r c = tri r (1 / μ) c - 1 / μ := by
  set D := Real.sqrt ((1 - μ * r) ^ 2 + 2 * μ * r * (1 - c)) with hD
  have hrad : 0 ≤ (1 - μ * r) ^ 2 + 2 * μ * r * (1 - c) := by
    have := mul_nonneg (mul_nonneg hμ.le hr) (sub_nonneg.2 hc); nlinarith [sq_nonneg (1 - μ * r)]
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hD2 : D ^ 2 = (1 - μ * r) ^ 2 + 2 * μ * r * (1 - c) := Real.sq_sqrt hrad
  have htri : tri r (1 / μ) c = (1 / μ) * D := by
    unfold tri
    rw [show (r - 1 / μ) ^ 2 + 2 * r * (1 / μ) * (1 - c) =
        (1 / μ) ^ 2 * ((1 - μ * r) ^ 2 + 2 * μ * r * (1 - c)) by field_simp; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [htri]
  unfold eMu
  rw [← hD]
  have h1 : 0 < 1 + D := by linarith
  rw [div_eq_iff h1.ne']
  field_simp
  nlinarith [hD2]

/-- `x_ν(r, c) = tri(r, 1/ν, -c) - 1/ν`. -/
theorem xNu_eq {ν r c : ℝ} (hν : 0 < ν) (hr : 0 ≤ r) (hc : -1 ≤ c) :
    xNu ν r c = tri r (1 / ν) (-c) - 1 / ν := by
  have := eMu_eq (c := -c) hν hr (by linarith)
  rw [← this]
  unfold eMu xNu
  congr 2 <;> ring_nf

/-- `𝒲` through `tri`. -/
theorem calW_tri (Ra Rb h c : ℝ) :
    calW Ra Rb h c = (Ra + Rb + tri Ra h (-c) + tri Rb h c) / 2 := by
  unfold calW tri
  congr 3 <;> congr 1 <;> ring

theorem calW_smul {t : ℝ} (ht : 0 ≤ t) (Ra Rb h c : ℝ) :
    calW (t * Ra) (t * Rb) (t * h) c = t * calW Ra Rb h c := by
  rw [calW_tri, calW_tri, tri_smul ht, tri_smul ht]
  ring

theorem harm3_smul {t : ℝ} (ht : 0 < t) (α₁ α₂ α₃ : ℝ) :
    harm3 (t * α₁) (t * α₂) (t * α₃) = t * harm3 α₁ α₂ α₃ := by
  unfold harm3
  by_cases h : 0 < α₁ ∧ 0 < α₂ ∧ 0 < α₃
  · have h' : 0 < t * α₁ ∧ 0 < t * α₂ ∧ 0 < t * α₃ :=
      ⟨mul_pos ht h.1, mul_pos ht h.2.1, mul_pos ht h.2.2⟩
    rw [ite_eq_left h, ite_eq_left h']
    have := h.1.ne'; have := h.2.1.ne'; have := h.2.2.ne'; have := ht.ne'
    field_simp
  · have h' : ¬ (0 < t * α₁ ∧ 0 < t * α₂ ∧ 0 < t * α₃) := by
      rintro ⟨a, b, c⟩
      exact h ⟨pos_of_mul_pos_right a ht.le, pos_of_mul_pos_right b ht.le,
        pos_of_mul_pos_right c ht.le⟩
    rw [ite_eq_right h, ite_eq_right h', mul_zero]

theorem Dstar_smul {t : ℝ} (ht : 0 < t) (α₁ α₂ α₃ : ℝ) :
    CompHyp.ConeCert.Dstar (t * α₁) (t * α₂) (t * α₃) = t * CompHyp.ConeCert.Dstar α₁ α₂ α₃ := by
  unfold CompHyp.ConeCert.Dstar
  rw [harm3_smul ht]
  ring

/-! ### Radius forms of the leaf predicates -/

/-- The chart-F `D*`/distance bound at radii `r₁, r₂, r₃`. -/
def DstarBoundR (a b θ₁₂ θ₂₃ θ₁₃ r₁ r₂ r₃ : ℝ) : Prop :=
  r₁ + a * r₂ + b * r₃ ≤
    max (max (CompHyp.ConeCert.Dstar
      ((tri r₁ r₂ (Real.cos θ₁₂) + tri r₁ r₃ (Real.cos θ₁₃) - tri r₂ r₃ (Real.cos θ₂₃)) / 2)
      ((tri r₁ r₂ (Real.cos θ₁₂) + tri r₂ r₃ (Real.cos θ₂₃) - tri r₁ r₃ (Real.cos θ₁₃)) / 2)
      ((tri r₁ r₃ (Real.cos θ₁₃) + tri r₂ r₃ (Real.cos θ₂₃) - tri r₁ r₂ (Real.cos θ₁₂)) / 2))
      (tri r₁ r₂ (Real.cos θ₁₂))) (max (tri r₁ r₃ (Real.cos θ₁₃)) (tri r₂ r₃ (Real.cos θ₂₃)))

theorem dstarBound_F {a b θ₁₂ θ₂₃ θ₁₃ σ ν : ℝ} (h : DstarBound .F a b θ₁₂ θ₂₃ θ₁₃ σ ν) :
    DstarBoundR a b θ₁₂ θ₂₃ θ₁₃ ν (1 - σ) σ := h

theorem dstarBoundR_smul {t : ℝ} (ht : 0 < t) {a b θ₁₂ θ₂₃ θ₁₃ r₁ r₂ r₃ : ℝ}
    (h : DstarBoundR a b θ₁₂ θ₂₃ θ₁₃ r₁ r₂ r₃) :
    DstarBoundR a b θ₁₂ θ₂₃ θ₁₃ (t * r₁) (t * r₂) (t * r₃) := by
  unfold DstarBoundR at *
  simp only [tri_smul ht.le]
  have e : ∀ x y z : ℝ, (t * x + t * y - t * z) / 2 = t * ((x + y - z) / 2) := fun x y z => by ring
  simp only [e, Dstar_smul ht, ← mul_max_of_nonneg _ _ ht.le]
  have : t * r₁ + a * (t * r₂) + b * (t * r₃) = t * (r₁ + a * r₂ + b * r₃) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left h ht.le

/-- `SideF` with the guard `h > 0` in the conclusion (the case `h = 0` is the second clause of
Lemma 5.4). -/
def SideFg (θ θik θjk wi wj wk ri rj rk s FW : ℝ) : Prop :=
  θ < Real.pi ∧
    ∀ ζ ψi ψj : ℝ, ζ ∈ Set.Icc 0 Real.pi → ψi ∈ Set.Icc 0 Real.pi → ψj ∈ Set.Icc 0 Real.pi →
      Adversary θ θik θjk wi wj wk (s * θ) ζ ψi ψj →
        0 < tri (ri * rj * Real.sin θ / (ri * Real.sin (s * θ) + rj * Real.sin (θ - s * θ))) rk
          (Real.cos ζ) →
        FW ≤ max
          (calW (tri (ri * rj * Real.sin θ / (ri * Real.sin (s * θ) + rj * Real.sin (θ - s * θ)))
              ri (Real.cos (s * θ)))
            (tri (ri * rj * Real.sin θ / (ri * Real.sin (s * θ) + rj * Real.sin (θ - s * θ)))
              rj (Real.cos (θ - s * θ)))
            (tri (ri * rj * Real.sin θ / (ri * Real.sin (s * θ) + rj * Real.sin (θ - s * θ)))
              rk (Real.cos ζ))
            ((rj * Real.cos (θ - s * θ) - ri * Real.cos (s * θ)) / tri ri rj (Real.cos θ) *
                ((rk * Real.cos ζ -
                  ri * rj * Real.sin θ / (ri * Real.sin (s * θ) + rj * Real.sin (θ - s * θ))) /
                  tri (ri * rj * Real.sin θ / (ri * Real.sin (s * θ) + rj * Real.sin (θ - s * θ)))
                    rk (Real.cos ζ)) +
              (rj * Real.sin (θ - s * θ) + ri * Real.sin (s * θ)) / tri ri rj (Real.cos θ) *
                (rk * Real.sin ζ /
                  tri (ri * rj * Real.sin θ / (ri * Real.sin (s * θ) + rj * Real.sin (θ - s * θ)))
                    rk (Real.cos ζ)) * Real.cos ψj))
          (calW (tri (ri * rj * Real.sin θ / (ri * Real.sin (s * θ) + rj * Real.sin (θ - s * θ)))
              rj (Real.cos (θ - s * θ)))
            (tri (ri * rj * Real.sin θ / (ri * Real.sin (s * θ) + rj * Real.sin (θ - s * θ)))
              ri (Real.cos (s * θ)))
            (tri (ri * rj * Real.sin θ / (ri * Real.sin (s * θ) + rj * Real.sin (θ - s * θ)))
              rk (Real.cos ζ))
            (-((rj * Real.cos (θ - s * θ) - ri * Real.cos (s * θ)) / tri ri rj (Real.cos θ) *
                ((rk * Real.cos ζ -
                  ri * rj * Real.sin θ / (ri * Real.sin (s * θ) + rj * Real.sin (θ - s * θ))) /
                  tri (ri * rj * Real.sin θ / (ri * Real.sin (s * θ) + rj * Real.sin (θ - s * θ)))
                    rk (Real.cos ζ))) +
              (rj * Real.sin (θ - s * θ) + ri * Real.sin (s * θ)) / tri ri rj (Real.cos θ) *
                (rk * Real.sin ζ /
                  tri (ri * rj * Real.sin θ / (ri * Real.sin (s * θ) + rj * Real.sin (θ - s * θ)))
                    rk (Real.cos ζ)) * Real.cos ψi))

theorem sideFg_of_sideF {θ θik θjk wi wj wk ri rj rk s FW : ℝ}
    (h : SideF θ θik θjk wi wj wk ri rj rk s FW) : SideFg θ θik θjk wi wj wk ri rj rk s FW :=
  ⟨h.1, fun ζ ψi ψj hζ hψi hψj hadv _ => h.2 ζ ψi ψj hζ hψi hψj hadv⟩

theorem sideFg_smul {t : ℝ} (ht : 0 < t) {θ θik θjk wi wj wk ri rj rk s FW : ℝ}
    (h : SideFg θ θik θjk wi wj wk ri rj rk s FW) :
    SideFg θ θik θjk wi wj wk (t * ri) (t * rj) (t * rk) s (t * FW) := by
  have ht0 : t ≠ 0 := ht.ne'
  have hρ : t * ri * (t * rj) * Real.sin θ /
      (t * ri * Real.sin (s * θ) + t * rj * Real.sin (θ - s * θ)) =
      t * (ri * rj * Real.sin θ / (ri * Real.sin (s * θ) + rj * Real.sin (θ - s * θ))) := by
    rw [show t * ri * (t * rj) * Real.sin θ = t * (t * (ri * rj * Real.sin θ)) by ring,
      show t * ri * Real.sin (s * θ) + t * rj * Real.sin (θ - s * θ) =
        t * (ri * Real.sin (s * θ) + rj * Real.sin (θ - s * θ)) by ring,
      mul_div_mul_left _ _ ht0, mul_div_assoc]
  have d1 : ∀ x y z e w : ℝ, (t * x * y - t * z * e) / (t * w) = (x * y - z * e) / w := by
    intro x y z e w
    rw [show t * x * y - t * z * e = t * (x * y - z * e) by ring, mul_div_mul_left _ _ ht0]
  have d2 : ∀ x y z e w : ℝ, (t * x * y + t * z * e) / (t * w) = (x * y + z * e) / w := by
    intro x y z e w
    rw [show t * x * y + t * z * e = t * (x * y + z * e) by ring, mul_div_mul_left _ _ ht0]
  have d3 : ∀ x y z w : ℝ, (t * x * y - t * z) / (t * w) = (x * y - z) / w := by
    intro x y z w
    rw [show t * x * y - t * z = t * (x * y - z) by ring, mul_div_mul_left _ _ ht0]
  have d4 : ∀ x y w : ℝ, t * x * y / (t * w) = x * y / w := by
    intro x y w
    rw [show t * x * y = t * (x * y) by ring, mul_div_mul_left _ _ ht0]
  obtain ⟨hθ, hall⟩ := h
  refine ⟨hθ, fun ζ ψi ψj hζ hψi hψj hadv hh => ?_⟩
  simp only [hρ, tri_smul ht.le, d1, d2, d3, d4, calW_smul ht.le] at hh ⊢
  rw [← mul_max_of_nonneg _ _ ht.le]
  exact mul_le_mul_of_nonneg_left (hall ζ ψi ψj hζ hψi hψj hadv (pos_of_mul_pos_right hh ht.le))
    ht.le

/-! ### Chart B is chart F divided by `r₁ = 1/μ` -/

theorem dstarBound_B {a b θ₁₂ θ₂₃ θ₁₃ σ μ : ℝ} (hμ : 0 < μ) (hσ : σ ∈ Icc (0 : ℝ) 1)
    (h : DstarBound .B a b θ₁₂ θ₂₃ θ₁₃ σ μ) :
    DstarBoundR a b θ₁₂ θ₂₃ θ₁₃ (1 / μ) (1 - σ) σ := by
  have hr₂ : 0 ≤ 1 - σ := by linarith [hσ.2]
  have hr₃ : 0 ≤ σ := hσ.1
  have he₁₂ : eMu μ (1 - σ) (Real.cos θ₁₂) = tri (1 / μ) (1 - σ) (Real.cos θ₁₂) - 1 / μ := by
    rw [eMu_eq hμ hr₂ (Real.cos_le_one _), tri_comm]
  have he₁₃ : eMu μ σ (Real.cos θ₁₃) = tri (1 / μ) σ (Real.cos θ₁₃) - 1 / μ := by
    rw [eMu_eq hμ hr₃ (Real.cos_le_one _), tri_comm]
  simp only [DstarBound] at h
  rw [he₁₂, he₁₃] at h
  unfold DstarBoundR
  set R := 1 / μ with hR
  set d₁₂ := tri R (1 - σ) (Real.cos θ₁₂)
  set d₁₃ := tri R σ (Real.cos θ₁₃)
  set d₂₃ := tri (1 - σ) σ (Real.cos θ₂₃)
  set α₁ := (d₁₂ + d₁₃ - d₂₃) / 2 with hα₁
  set α₂ := (d₁₂ + d₂₃ - d₁₃) / 2 with hα₂
  set α₃ := (d₁₃ + d₂₃ - d₁₂) / 2 with hα₃
  have hμR : μ * R = 1 := by rw [hR, mul_one_div_cancel hμ.ne']
  have e1 : 1 + μ * ((d₁₂ - R + (d₁₃ - R) - d₂₃) / 2) = μ * α₁ := by
    rw [hα₁]; linear_combination -hμR
  have e2 : (d₁₂ - R - (d₁₃ - R) + d₂₃) / 2 = α₂ := by rw [hα₂]; ring
  have e3 : (d₁₃ - R - (d₁₂ - R) + d₂₃) / 2 = α₃ := by rw [hα₃]; ring
  rw [e1, e2, e3] at h
  have hH : (if 0 < μ * α₁ ∧ 0 < α₂ ∧ 0 < α₃ then (μ / (μ * α₁) + α₂⁻¹ + α₃⁻¹)⁻¹ else 0) =
      harm3 α₁ α₂ α₃ := by
    unfold harm3
    have hc : (0 < μ * α₁ ∧ 0 < α₂ ∧ 0 < α₃) ↔ (0 < α₁ ∧ 0 < α₂ ∧ 0 < α₃) := by
      rw [mul_pos_iff_of_pos_left hμ]
    by_cases hp : 0 < α₁ ∧ 0 < α₂ ∧ 0 < α₃
    · rw [ite_eq_left (hc.2 hp), ite_eq_left hp, mul_comm μ α₁, div_mul_cancel_right₀ hμ.ne']
    · rw [ite_eq_right (fun h' => hp (hc.1 h')), ite_eq_right hp]
  rw [hH] at h
  have hD : (d₁₂ - R + (d₁₃ - R) + d₂₃) / 2 - harm3 α₁ α₂ α₃ =
      CompHyp.ConeCert.Dstar α₁ α₂ α₃ - R := by
    unfold CompHyp.ConeCert.Dstar; rw [hα₁, hα₂, hα₃]; ring
  rw [hD] at h
  have hm : max (max (CompHyp.ConeCert.Dstar α₁ α₂ α₃ - R) (d₁₂ - R)) (d₁₃ - R) =
      max (max (CompHyp.ConeCert.Dstar α₁ α₂ α₃) d₁₂) d₁₃ - R := by
    rw [max_sub_sub_right, max_sub_sub_right]
  rw [hm] at h
  have : max (max (CompHyp.ConeCert.Dstar α₁ α₂ α₃) d₁₂) d₁₃ ≤
      max (max (CompHyp.ConeCert.Dstar α₁ α₂ α₃) d₁₂) (max d₁₃ d₂₃) :=
    max_le_max le_rfl (le_max_left _ _)
  linarith

/-! ### Side certificates: auxiliary bounds -/

theorem rho_nonneg {ri rj θ s : ℝ} (hri : 0 ≤ ri) (hrj : 0 ≤ rj) (hθ : θ ∈ Icc 0 Real.pi)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ ri * rj * Real.sin θ / (ri * Real.sin (s * θ) + rj * Real.sin (θ - s * θ)) := by
  have h1 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have h2 : 0 ≤ Real.sin (s * θ) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg hs.1 hθ.1) (by nlinarith [hs.2, hθ.1, hθ.2])
  have h3 : 0 ≤ Real.sin (θ - s * θ) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by nlinarith [hs.2, hθ.1]) (by nlinarith [hs.1, hθ.1, hθ.2])
  positivity

/-- `cos² a + sin² a ≤ 1` for the developed angle at a vertex: with
`d = tri(rᵢ, rⱼ, cos θ)`, `((rⱼ cos(θ-φ) - rᵢ cos φ)/d)² + ((rⱼ sin(θ-φ) + rᵢ sin φ)/d)² ≤ 1`. -/
theorem caj_saj_le {ri rj θ φ : ℝ} (hri : 0 ≤ ri) (hrj : 0 ≤ rj) :
    ((rj * Real.cos (θ - φ) - ri * Real.cos φ) / tri ri rj (Real.cos θ)) ^ 2 +
      ((rj * Real.sin (θ - φ) + ri * Real.sin φ) / tri ri rj (Real.cos θ)) ^ 2 ≤ 1 := by
  set d := tri ri rj (Real.cos θ)
  have hd2 : d ^ 2 = (ri - rj) ^ 2 + 2 * ri * rj * (1 - Real.cos θ) :=
    tri_sq hri hrj (Real.cos_le_one _)
  have hnum : (rj * Real.cos (θ - φ) - ri * Real.cos φ) ^ 2 +
      (rj * Real.sin (θ - φ) + ri * Real.sin φ) ^ 2 = d ^ 2 := by
    rw [hd2]
    have hc : Real.cos θ = Real.cos (θ - φ) * Real.cos φ - Real.sin (θ - φ) * Real.sin φ := by
      rw [← Real.cos_add, sub_add_cancel]
    rw [hc]
    linear_combination rj ^ 2 * Real.sin_sq_add_cos_sq (θ - φ) + ri ^ 2 * Real.sin_sq_add_cos_sq φ
  rcases (tri_nonneg ri rj (Real.cos θ)).eq_or_lt with h0 | hpos
  · have hd0 : d = 0 := h0.symm
    rw [hd0]; simp
  · rw [div_pow, div_pow, ← add_div, hnum, div_self (by positivity)]

/-- `cos² a_k + sin² a_k ≤ 1` for `h = tri(ρ, r_k, cos ζ)`. -/
theorem cak_sak_le {ρ rk ζ : ℝ} (hρ : 0 ≤ ρ) (hrk : 0 ≤ rk) :
    ((rk * Real.cos ζ - ρ) / tri ρ rk (Real.cos ζ)) ^ 2 +
      (rk * Real.sin ζ / tri ρ rk (Real.cos ζ)) ^ 2 ≤ 1 := by
  set h := tri ρ rk (Real.cos ζ)
  have hh2 : h ^ 2 = (ρ - rk) ^ 2 + 2 * ρ * rk * (1 - Real.cos ζ) :=
    tri_sq hρ hrk (Real.cos_le_one _)
  have hnum : (rk * Real.cos ζ - ρ) ^ 2 + (rk * Real.sin ζ) ^ 2 = h ^ 2 := by
    rw [hh2]; linear_combination rk ^ 2 * Real.sin_sq_add_cos_sq ζ
  rcases (tri_nonneg ρ rk (Real.cos ζ)).eq_or_lt with h0 | hpos
  · have hd0 : h = 0 := h0.symm
    rw [hd0]; simp
  · rw [div_pow, div_pow, ← add_div, hnum, div_self (by positivity)]

/-- `|cos a cos b + sin a sin b cos ψ| ≤ 1` from `cos² + sin² ≤ 1`. -/
theorem abs_cos_beta_le {x y u v ψ : ℝ} (hxy : x ^ 2 + y ^ 2 ≤ 1) (huv : u ^ 2 + v ^ 2 ≤ 1) :
    |x * u + y * v * Real.cos ψ| ≤ 1 := by
  have hc := Real.cos_sq_le_one ψ
  have h1 : (x * u + y * v * Real.cos ψ) ^ 2 ≤ 1 := by
    have hcs : (x * u + y * (v * Real.cos ψ)) ^ 2 ≤ (x ^ 2 + y ^ 2) * (u ^ 2 + (v * Real.cos ψ) ^ 2) := by
      nlinarith [sq_nonneg (x * (v * Real.cos ψ) - y * u)]
    have h2 : u ^ 2 + (v * Real.cos ψ) ^ 2 ≤ 1 := by
      have : (v * Real.cos ψ) ^ 2 ≤ v ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg v, Real.cos_sq_le_one ψ]
      linarith
    have h3 : 0 ≤ u ^ 2 + (v * Real.cos ψ) ^ 2 := by positivity
    calc (x * u + y * v * Real.cos ψ) ^ 2 = (x * u + y * (v * Real.cos ψ)) ^ 2 := by ring
      _ ≤ (x ^ 2 + y ^ 2) * (u ^ 2 + (v * Real.cos ψ) ^ 2) := hcs
      _ ≤ 1 * 1 := mul_le_mul hxy h2 h3 zero_le_one
      _ = 1 := one_mul 1
  exact (sq_le_one_iff_abs_le_one _).1 h1

/-! ### Side certificates: chart B to chart F -/

/-- Side `[p₂, p₃]`: the chart-B side certificate at `μ > 0` gives the chart-F one at
`r_k = 1/μ` (where `h > 0`). -/
theorem sideFg_of_sideB23 {θ θik θjk wi wj wk ri rj μ s FW : ℝ} (hμ : 0 < μ) (hri : 0 ≤ ri)
    (hrj : 0 ≤ rj) (hθ : θ ∈ Icc 0 Real.pi) (hs : s ∈ Icc (0 : ℝ) 1)
    (h : SideB23 θ θik θjk wi wj wk ri rj μ s FW) :
    SideFg θ θik θjk wi wj wk ri rj (1 / μ) s (1 / μ + FW) := by
  obtain ⟨hθπ, hall⟩ := h
  refine ⟨hθπ, fun ζ ψi ψj hζ hψi hψj hadv hh => ?_⟩
  have H := hall ζ ψi ψj hζ hψi hψj hadv
  have hρ0 := rho_nonneg hri hrj hθ hs
  set ρ := ri * rj * Real.sin θ / (ri * Real.sin (s * θ) + rj * Real.sin (θ - s * θ)) with hρdef
  set hF := tri ρ (1 / μ) (Real.cos ζ) with hhF
  set caj := (rj * Real.cos (θ - s * θ) - ri * Real.cos (s * θ)) / tri ri rj (Real.cos θ)
  set saj := (rj * Real.sin (θ - s * θ) + ri * Real.sin (s * θ)) / tri ri rj (Real.cos θ)
  set Ri := tri ρ ri (Real.cos (s * θ))
  set Rj := tri ρ rj (Real.cos (θ - s * θ))
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hF0 : hF ≠ 0 := hh.ne'
  have heh : eMu μ ρ (Real.cos ζ) = hF - 1 / μ := eMu_eq hμ hρ0 (Real.cos_le_one _)
  simp only at H
  rw [heh] at H
  have hmuh : 1 + μ * (hF - 1 / μ) = μ * hF := by field_simp; ring
  rw [hmuh] at H
  have hnuh : μ / (μ * hF) = 1 / hF := by field_simp
  have hcak : (Real.cos ζ - μ * ρ) / (μ * hF) = (1 / μ * Real.cos ζ - ρ) / hF := by
    field_simp
  have hsak : Real.sin ζ / (μ * hF) = 1 / μ * Real.sin ζ / hF := by field_simp
  rw [hnuh, hcak, hsak] at H
  set cak := (1 / μ * Real.cos ζ - ρ) / hF
  set sak := 1 / μ * Real.sin ζ / hF
  have hcs1 : caj ^ 2 + saj ^ 2 ≤ 1 := caj_saj_le hri hrj
  have hcs2 : cak ^ 2 + sak ^ 2 ≤ 1 := cak_sak_le hρ0 (by positivity)
  have hbj : |caj * cak + saj * sak * Real.cos ψj| ≤ 1 :=
    abs_cos_beta_le (x := caj) (y := saj) (u := cak) (v := sak) (ψ := ψj) hcs1 hcs2
  have hbi : |-(caj * cak) + saj * sak * Real.cos ψi| ≤ 1 := by
    rw [← neg_mul]
    exact abs_cos_beta_le (x := -caj) (y := saj) (u := cak) (v := sak) (ψ := ψi)
      (by rw [neg_sq]; exact hcs1) hcs2
  have hx : ∀ Ra c : ℝ, 0 ≤ Ra → -1 ≤ c → xNu (1 / hF) Ra c = tri Ra hF (-c) - hF := by
    intro Ra c hRa hc
    rw [xNu_eq (by positivity) hRa hc, one_div_one_div]
  have hRi : 0 ≤ Ri := tri_nonneg _ _ _
  have hRj : 0 ≤ Rj := tri_nonneg _ _ _
  rw [hx Ri (caj * cak + saj * sak * Real.cos ψj) hRi (abs_le.1 hbj).1,
    hx Rj (-(caj * cak + saj * sak * Real.cos ψj)) hRj (by linarith [(abs_le.1 hbj).2]),
    hx Rj (-(caj * cak) + saj * sak * Real.cos ψi) hRj (abs_le.1 hbi).1,
    hx Ri (-(-(caj * cak) + saj * sak * Real.cos ψi)) hRi (by linarith [(abs_le.1 hbi).2])] at H
  rw [calW_tri, calW_tri]
  have e1 : (Ri + Rj + (tri Ri hF (-(caj * cak + saj * sak * Real.cos ψj)) - hF) +
      (tri Rj hF (- -(caj * cak + saj * sak * Real.cos ψj)) - hF)) / 2 + (hF - 1 / μ) =
      (Ri + Rj + tri Ri hF (-(caj * cak + saj * sak * Real.cos ψj)) +
        tri Rj hF (caj * cak + saj * sak * Real.cos ψj)) / 2 - 1 / μ := by
    rw [neg_neg]; ring
  have e2 : (Rj + Ri + (tri Rj hF (-(-(caj * cak) + saj * sak * Real.cos ψi)) - hF) +
      (tri Ri hF (- -(-(caj * cak) + saj * sak * Real.cos ψi)) - hF)) / 2 + (hF - 1 / μ) =
      (Rj + Ri + tri Rj hF (-(-(caj * cak) + saj * sak * Real.cos ψi)) +
        tri Ri hF (-(caj * cak) + saj * sak * Real.cos ψi)) / 2 - 1 / μ := by
    rw [neg_neg]; ring
  rw [e1, e2, max_sub_sub_right] at H
  linarith

/-- Sides `[pᵢ, p₁]`: the chart-B side certificate at `μ > 0` gives the chart-F one at
`r_j = r₁ = 1/μ`. -/
theorem sideFg_of_sideB1 {θ θik θjk wi wj wk ri rk μ s FW : ℝ} (hμ : 0 < μ) (hri : 0 ≤ ri)
    (hrk : 0 ≤ rk) (hθ0 : 0 < θ) (hθ : θ ≤ Real.pi) (hs : s ∈ Icc (0 : ℝ) 1) (hs1 : s < 1)
    (h : SideB1 θ θik θjk wi wj wk ri rk μ s FW) :
    SideFg θ θik θjk wi wj wk ri (1 / μ) rk s (1 / μ + FW) := by
  obtain ⟨hθπ, hall⟩ := h
  refine ⟨hθπ, fun ζ ψi ψj hζ hψi hψj hadv _ => ?_⟩
  have H := hall ζ ψi ψj hζ hψi hψj hadv
  have hμ0 : μ ≠ 0 := hμ.ne'
  set R := 1 / μ with hR
  have hR0 : 0 < R := by rw [hR]; positivity
  have hμR : μ * R = 1 := by rw [hR, mul_one_div_cancel hμ0]
  -- `ρ` agrees in the two charts
  have hρ : ri * R * Real.sin θ / (ri * Real.sin (s * θ) + R * Real.sin (θ - s * θ)) =
      ri * Real.sin θ / (μ * ri * Real.sin (s * θ) + Real.sin (θ - s * θ)) := by
    rw [show ri * Real.sin θ = μ * (ri * R * Real.sin θ) by
        rw [show μ * (ri * R * Real.sin θ) = (μ * R) * (ri * Real.sin θ) by ring, hμR, one_mul],
      show μ * ri * Real.sin (s * θ) + Real.sin (θ - s * θ) =
        μ * (ri * Real.sin (s * θ) + R * Real.sin (θ - s * θ)) by
        rw [show μ * (ri * Real.sin (s * θ) + R * Real.sin (θ - s * θ)) =
          μ * ri * Real.sin (s * θ) + (μ * R) * Real.sin (θ - s * θ) by ring, hμR, one_mul],
      mul_div_mul_left _ _ hμ0]
  have hρ0 := rho_nonneg (rj := R) hri hR0.le ⟨hθ0.le, hθ⟩ hs
  rw [hρ] at hρ0 ⊢
  set ρ := ri * Real.sin θ / (μ * ri * Real.sin (s * θ) + Real.sin (θ - s * θ)) with hρdef
  -- the radii at `p₁`
  set d := tri ri R (Real.cos θ) with hd
  have hm : 1 + μ * eMu μ ri (Real.cos θ) = μ * d := by
    rw [eMu_eq hμ hri (Real.cos_le_one _)]; rw [← hR, ← hd]; linear_combination -hμR
  set Rj := tri ρ R (Real.cos (θ - s * θ)) with hRj
  have hej : eMu μ ρ (Real.cos (θ - s * θ)) = Rj - R := eMu_eq hμ hρ0 (Real.cos_le_one _)
  have hRjpos : 0 < Rj := by
    rcases (tri_nonneg ρ R (Real.cos (θ - s * θ))).eq_or_lt with h0 | hpos
    · exfalso
      have h2 := tri_sq hρ0 hR0.le (Real.cos_le_one (θ - s * θ))
      rw [← h0] at h2
      have hc : Real.cos (θ - s * θ) < 1 := by
        rw [← Real.cos_zero]
        apply Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith [hs.1, hθ0.le])
        nlinarith
      have hpr : 0 ≤ ρ * R * (1 - Real.cos (θ - s * θ)) :=
        mul_nonneg (mul_nonneg hρ0 hR0.le) (by linarith)
      have hρR : ρ = R := by nlinarith [sq_nonneg (ρ - R)]
      rw [hρR] at hpr h2
      nlinarith [mul_pos (mul_pos hR0 hR0) (sub_pos.2 hc)]
    · exact hpos
  simp only at H
  rw [hm, hej] at H
  have hnuj : μ / (1 + μ * (Rj - R)) = 1 / Rj := by
    rw [show 1 + μ * (Rj - R) = μ * Rj by linear_combination -hμR]
    field_simp
  rw [hnuj] at H
  -- `cos aⱼ`, `sin aⱼ` agree
  have hcaj : (Real.cos (θ - s * θ) - μ * ri * Real.cos (s * θ)) / (μ * d) =
      (R * Real.cos (θ - s * θ) - ri * Real.cos (s * θ)) / d := by
    rw [show Real.cos (θ - s * θ) - μ * ri * Real.cos (s * θ) =
        μ * (R * Real.cos (θ - s * θ) - ri * Real.cos (s * θ)) by
        rw [show μ * (R * Real.cos (θ - s * θ) - ri * Real.cos (s * θ)) =
          (μ * R) * Real.cos (θ - s * θ) - μ * ri * Real.cos (s * θ) by ring, hμR, one_mul],
      mul_div_mul_left _ _ hμ0]
  have hsaj : (Real.sin (θ - s * θ) + μ * ri * Real.sin (s * θ)) / (μ * d) =
      (R * Real.sin (θ - s * θ) + ri * Real.sin (s * θ)) / d := by
    rw [show Real.sin (θ - s * θ) + μ * ri * Real.sin (s * θ) =
        μ * (R * Real.sin (θ - s * θ) + ri * Real.sin (s * θ)) by
        rw [show μ * (R * Real.sin (θ - s * θ) + ri * Real.sin (s * θ)) =
          (μ * R) * Real.sin (θ - s * θ) + μ * ri * Real.sin (s * θ) by ring, hμR, one_mul],
      mul_div_mul_left _ _ hμ0]
  rw [hcaj, hsaj] at H
  set caj := (R * Real.cos (θ - s * θ) - ri * Real.cos (s * θ)) / d
  set saj := (R * Real.sin (θ - s * θ) + ri * Real.sin (s * θ)) / d
  set h := tri ρ rk (Real.cos ζ)
  set cak := (rk * Real.cos ζ - ρ) / h
  set sak := rk * Real.sin ζ / h
  set Ri := tri ρ ri (Real.cos (s * θ))
  have hcs1 : caj ^ 2 + saj ^ 2 ≤ 1 := caj_saj_le hri hR0.le
  have hcs2 : cak ^ 2 + sak ^ 2 ≤ 1 := cak_sak_le hρ0 hrk
  have hbj : |caj * cak + saj * sak * Real.cos ψj| ≤ 1 :=
    abs_cos_beta_le (x := caj) (y := saj) (u := cak) (v := sak) (ψ := ψj) hcs1 hcs2
  have hbi : |-(caj * cak) + saj * sak * Real.cos ψi| ≤ 1 := by
    rw [← neg_mul]
    exact abs_cos_beta_le (x := -caj) (y := saj) (u := cak) (v := sak) (ψ := ψi)
      (by rw [neg_sq]; exact hcs1) hcs2
  have hh0 : 0 ≤ h := tri_nonneg _ _ _
  have hx : ∀ c : ℝ, -1 ≤ c → xNu (1 / Rj) h c = tri Rj h (-c) - Rj := by
    intro c hc
    rw [xNu_eq (by positivity) hh0 hc, one_div_one_div, tri_comm]
  rw [hx (-(caj * cak + saj * sak * Real.cos ψj)) (by linarith [(abs_le.1 hbj).2]),
    hx (-(caj * cak) + saj * sak * Real.cos ψi) (abs_le.1 hbi).1, neg_neg] at H
  rw [calW_tri, calW_tri]
  have e1 : (Ri + tri Ri h (-(caj * cak + saj * sak * Real.cos ψj)) +
      (tri Rj h (caj * cak + saj * sak * Real.cos ψj) - Rj)) / 2 + (Rj - R) =
      (Ri + Rj + tri Ri h (-(caj * cak + saj * sak * Real.cos ψj)) +
        tri Rj h (caj * cak + saj * sak * Real.cos ψj)) / 2 - R := by ring
  have e2 : (Ri + (tri Rj h (-(-(caj * cak) + saj * sak * Real.cos ψi)) - Rj) +
      tri Ri h (-(caj * cak) + saj * sak * Real.cos ψi)) / 2 + (Rj - R) =
      (Rj + Ri + tri Rj h (-(-(caj * cak) + saj * sak * Real.cos ψi)) +
        tri Ri h (-(caj * cak) + saj * sak * Real.cos ψi)) / 2 - R := by ring
  rw [e1, e2, max_sub_sub_right] at H
  linarith

/-! ### Side certificates at radii, and the normalization -/

/-- The chart-F side certificate at radii `r₁, r₂, r₃` (with the guard `h > 0`): side
`0 = [p₂, p₃]`, `1 = [p₂, p₁]`, `2 = [p₃, p₁]`, first-named endpoint `pᵢ`, weights `(1, a, b)`. -/
def SideCertR : Fin 3 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop
  | 0, s, a, b, θ₁₂, θ₂₃, θ₁₃, r₁, r₂, r₃ =>
      SideFg θ₂₃ θ₁₂ θ₁₃ a b 1 r₂ r₃ r₁ s (r₁ + a * r₂ + b * r₃)
  | 1, s, a, b, θ₁₂, θ₂₃, θ₁₃, r₁, r₂, r₃ =>
      SideFg θ₁₂ θ₂₃ θ₁₃ a 1 b r₂ r₁ r₃ s (r₁ + a * r₂ + b * r₃)
  | 2, s, a, b, θ₁₂, θ₂₃, θ₁₃, r₁, r₂, r₃ =>
      SideFg θ₁₃ θ₂₃ θ₁₂ b 1 a r₃ r₁ r₂ s (r₁ + a * r₂ + b * r₃)

theorem sideCertR_smul {t : ℝ} (ht : 0 < t) {i : Fin 3} {s a b θ₁₂ θ₂₃ θ₁₃ r₁ r₂ r₃ : ℝ}
    (h : SideCertR i s a b θ₁₂ θ₂₃ θ₁₃ r₁ r₂ r₃) :
    SideCertR i s a b θ₁₂ θ₂₃ θ₁₃ (t * r₁) (t * r₂) (t * r₃) := by
  have e : t * r₁ + a * (t * r₂) + b * (t * r₃) = t * (r₁ + a * r₂ + b * r₃) := by ring
  fin_cases i <;> simp only [SideCertR, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h ⊢ <;>
    rw [e] <;> exact sideFg_smul ht h

theorem sideCertR_of_F {i : Fin 3} {s a b θ₁₂ θ₂₃ θ₁₃ σ ν : ℝ}
    (h : SideCert .F i s a b θ₁₂ θ₂₃ θ₁₃ σ ν) :
    SideCertR i s a b θ₁₂ θ₂₃ θ₁₃ ν (1 - σ) σ := by
  fin_cases i <;> exact sideFg_of_sideF h

theorem sideCertR_of_B {i : Fin 3} {s a b θ₁₂ θ₂₃ θ₁₃ σ μ : ℝ} (hμ : 0 < μ)
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (hs1 : s < 1)
    (h12 : θ₁₂ ∈ Icc 0 Real.pi) (h23 : θ₂₃ ∈ Icc 0 Real.pi) (h13 : θ₁₃ ∈ Icc 0 Real.pi)
    (h12pos : 0 < θ₁₂) (h13pos : 0 < θ₁₃) (h : SideCert .B i s a b θ₁₂ θ₂₃ θ₁₃ σ μ) :
    SideCertR i s a b θ₁₂ θ₂₃ θ₁₃ (1 / μ) (1 - σ) σ := by
  have hr₂ : 0 ≤ 1 - σ := by linarith [hσ.2]
  have e : 1 / μ + (a * (1 - σ) + b * σ) = 1 / μ + a * (1 - σ) + b * σ := by ring
  fin_cases i
  · have := sideFg_of_sideB23 hμ hr₂ hσ.1 h23 hs h
    rw [e] at this; exact this
  · have := sideFg_of_sideB1 hμ hr₂ hσ.1 h12pos h12.2 hs hs1 h
    rw [e] at this; exact this
  · have := sideFg_of_sideB1 hμ hσ.1 hr₂ h13pos h13.2 hs hs1 h
    rw [e] at this; exact this

theorem sideS_mem {s : ℚ} (hs : s ∈ sideS) : 0 ≤ s ∧ s < 1 := by
  have : ∀ s ∈ sideS, 0 ≤ s ∧ s < 1 := by decide +kernel
  exact this s hs

/-- **Normalization** (§6.1): if every point of both chart domains is certified, then every
configuration with radii `r₁, r₂, r₃ > 0` (and these angles) is infeasible or satisfies a leaf
bound at its own radii. -/
theorem certified_radii {a b θ₁₂ θ₂₃ θ₁₃ r₁ r₂ r₃ : ℝ}
    (hcert : ∀ c : Chart, ∀ σ ν : ℝ, σ ∈ Icc (0 : ℝ) 1 → ν ∈ Icc (0 : ℝ) 1 →
      Certified c a b θ₁₂ θ₂₃ θ₁₃ σ ν)
    (h12 : θ₁₂ ∈ Icc 0 Real.pi) (h23 : θ₂₃ ∈ Icc 0 Real.pi) (h13 : θ₁₃ ∈ Icc 0 Real.pi)
    (h12pos : 0 < θ₁₂) (h13pos : 0 < θ₁₃) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) :
    Infeasible a b θ₁₂ θ₂₃ θ₁₃ ∨ DstarBoundR a b θ₁₂ θ₂₃ θ₁₃ r₁ r₂ r₃ ∨
      ∃ i : Fin 3, ∃ s ∈ sideS, SideCertR i (s : ℝ) a b θ₁₂ θ₂₃ θ₁₃ r₁ r₂ r₃ := by
  set t := r₂ + r₃ with htdef
  have ht : 0 < t := by linarith
  set σ := r₃ / t with hσdef
  have hσ : σ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one ht]; linarith⟩
  have e₂ : t * (1 - σ) = r₂ := by rw [hσdef, mul_sub, mul_one, mul_div_cancel₀ _ ht.ne']; ring
  have e₃ : t * σ = r₃ := by rw [hσdef, mul_div_cancel₀ _ ht.ne']
  have hsS : ∀ s ∈ sideS, ((s : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (s : ℝ) < 1) := by
    intro s hs
    obtain ⟨h0, h1⟩ := sideS_mem hs
    exact ⟨⟨by exact_mod_cast h0, by exact_mod_cast h1.le⟩, by exact_mod_cast h1⟩
  rcases le_or_gt r₁ t with h1 | h1
  · -- chart F, `ν = r₁ / t`
    set ν := r₁ / t with hνdef
    have hν : ν ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one ht]; exact h1⟩
    have e₁ : t * ν = r₁ := by rw [hνdef, mul_div_cancel₀ _ ht.ne']
    rcases hcert .F σ ν hσ hν with hi | hd | ⟨i, s, hs, hc⟩
    · exact Or.inl hi
    · right; left
      have := dstarBoundR_smul ht (dstarBound_F hd)
      rwa [e₁, e₂, e₃] at this
    · right; right
      refine ⟨i, s, hs, ?_⟩
      have := sideCertR_smul ht (sideCertR_of_F hc)
      rwa [e₁, e₂, e₃] at this
  · -- chart B, `μ = t / r₁ < 1`
    set μ := t / r₁ with hμdef
    have hμ : 0 < μ := by positivity
    have hμ1 : μ ∈ Icc (0 : ℝ) 1 := ⟨hμ.le, by rw [div_le_one hr₁]; exact h1.le⟩
    have e₁ : t * (1 / μ) = r₁ := by rw [hμdef]; field_simp
    rcases hcert .B σ μ hσ hμ1 with hi | hd | ⟨i, s, hs, hc⟩
    · exact Or.inl hi
    · right; left
      have := dstarBoundR_smul ht (dstarBound_B hμ hσ hd)
      rwa [e₁, e₂, e₃] at this
    · right; right
      refine ⟨i, s, hs, ?_⟩
      have := sideCertR_smul ht (sideCertR_of_B hμ hσ (hsS s hs).1 (hsS s hs).2 h12 h23 h13
        h12pos h13pos hc)
      rwa [e₁, e₂, e₃] at this

theorem th12min_pos {a b : ℝ} (ha : 0 < a) (hb : b < 1 + a) : 0 < th12min a b := by
  unfold th12min
  rw [Real.arccos_pos, div_lt_one ha]
  linarith

theorem th13min_pos {a b : ℝ} (hb : 0 < b) (ha : a < 1 + b) : 0 < th13min a b := by
  unfold th13min
  rw [Real.arccos_pos, div_lt_one hb]
  linarith

end CapsetPaper.PartI.Euclid

end
