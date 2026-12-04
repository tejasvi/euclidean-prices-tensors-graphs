module

public import CapsetPaper.PartI.Statements
public import CapsetPaper.PartI.Euclid.Coverage
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Theorem B: the covering clauses

* `quarterDisk_subset_table1Union`: the quarter disk `a² + b² ≤ 4/5` lies in the union of the
  rectangles of Table 2 (Lemma 6.1).
* `table1Union_points`: the last clause of Theorem B, with the printed precision, at the Table 2
  corners `(0.8356, 0.3897)`, `(0.9, 0.28)`, `(0.9164, 0.2455)`, `(0.9652, 0.1357)`.  The angles use
  `x - x³/3 + x⁵/5 - x⁷/7 ≤ arctan x ≤ x - x³/3 + x⁵/5 - x⁷/7 + x⁹/9` for `x ≥ 0`
  (`arctan_lower`, `arctan_upper`: the differences have derivatives `x⁸/(1+x²)`, `x¹⁰/(1+x²)`)
  and `3.141592 < π < 3.141593`.
-/

@[expose] public section

namespace CapsetPaper.PartI

open Set CapsetPaper.CompHyp.ConeCert

/-! ### Bounds for `arctan` -/

theorem arctan_lower {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 ≤ Real.arctan x := by
  let f : ℝ → ℝ := fun t => Real.arctan t - (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7)
  have hf : ∀ t, HasDerivAt f (t ^ 8 / (1 + t ^ 2)) t := by
    intro t
    have h2 : HasDerivAt (fun t : ℝ => t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7)
        (1 - t ^ 2 + t ^ 4 - t ^ 6) t := by
      have := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
        ((hasDerivAt_pow 5 t).div_const 5)).sub ((hasDerivAt_pow 7 t).div_const 7)
      convert this using 1
      · funext s; simp
      · norm_num
    have h0 : (1 + t ^ 2) ≠ 0 := by positivity
    convert (Real.hasDerivAt_arctan t).sub h2 using 1
    field_simp
    ring
  have hmono : Monotone f :=
    monotone_of_deriv_nonneg (fun t => (hf t).differentiableAt)
      (fun t => by rw [(hf t).deriv]; positivity)
  have h := hmono hx
  simp only [f, Real.arctan_zero] at h
  norm_num at h
  linarith

theorem arctan_upper {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 := by
  let f : ℝ → ℝ := fun t => (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9) - Real.arctan t
  have hf : ∀ t, HasDerivAt f (t ^ 10 / (1 + t ^ 2)) t := by
    intro t
    have h2 : HasDerivAt (fun t : ℝ => t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9)
        (1 - t ^ 2 + t ^ 4 - t ^ 6 + t ^ 8) t := by
      have := ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
        ((hasDerivAt_pow 5 t).div_const 5)).sub ((hasDerivAt_pow 7 t).div_const 7)).add
        ((hasDerivAt_pow 9 t).div_const 9)
      convert this using 1
      · funext s; simp
      · norm_num
    have h0 : (1 + t ^ 2) ≠ 0 := by positivity
    convert h2.sub (Real.hasDerivAt_arctan t) using 1
    field_simp
    ring
  have hmono : Monotone f :=
    monotone_of_deriv_nonneg (fun t => (hf t).differentiableAt)
      (fun t => by rw [(hf t).deriv]; positivity)
  have h := hmono hx
  simp only [f, Real.arctan_zero] at h
  norm_num at h
  linarith

/-- An angle in degrees to within `1/20`, from the `arctan` bracket and `π ∈ (3.141592, 3.141593)`. -/
theorem arctan_deg_close {x A : ℝ} (hx : 0 ≤ x) (hA : 1 / 20 ≤ A)
    (hlo : (A - 1 / 20) * 3.141593 / 180 ≤ x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7)
    (hhi : x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 ≤ (A + 1 / 20) * 3.141592 / 180) :
    |Real.arctan x * 180 / Real.pi - A| ≤ 1 / 20 := by
  have h1 := arctan_lower hx
  have h2 := arctan_upper hx
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hpos := Real.pi_pos
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hpos]
    nlinarith [mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hp2.le)]
  · rw [sub_le_iff_le_add, div_le_iff₀ hpos]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A + 1 / 20) (sub_nonneg.2 hp1.le)]

/-! ### The clauses of Theorem B -/

/-- A corner of a Table 2 rectangle lies in the union. -/
theorem corner_mem_table1Union {p : ℚ × ℚ × ℚ × ℚ} (hp : p ∈ certTable) (h1 : 0 ≤ p.1)
    (h2 : 0 ≤ p.2.1) : (((p.1 : ℝ), (p.2.1 : ℝ)) : ℝ × ℝ) ∈ table1Union :=
  ⟨p, hp, Or.inl ⟨⟨(by exact_mod_cast h1 : (0 : ℝ) ≤ p.1), le_rfl⟩,
    ⟨(by exact_mod_cast h2 : (0 : ℝ) ≤ p.2.1), le_rfl⟩⟩⟩

/-- **Third clause of Theorem B** (Lemma 6.1): the quarter disk lies in the union. -/
theorem quarterDisk_subset_table1Union :
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 4 / 5} ⊆ table1Union := by
  rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
  obtain ⟨p, hp, -, h | h⟩ := Euclid.lemma_6_1 a b ha hb hab
  · exact ⟨p, hp, Or.inl ⟨⟨ha, h.1⟩, ⟨hb, h.2⟩⟩⟩
  · exact ⟨p, hp, Or.inr ⟨⟨ha, h.2⟩, ⟨hb, h.1⟩⟩⟩

/-- **Last clause of Theorem B** (printed precision). -/
theorem table1Union_points :
    ∀ ra ∈ ([(17 / 20, 25), (111 / 125, 173 / 10), (9 / 10, 15), (19 / 20, 8)] : List (ℚ × ℚ)),
      ∃ q ∈ table1Union, |q.1 ^ 2 + q.2 ^ 2 - (ra.1 : ℝ)| ≤ 1 / 2000 ∧
        |Real.arctan (q.2 / q.1) * 180 / Real.pi - (ra.2 : ℝ)| ≤ 1 / 20 := by
  intro ra hra
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hra
  rcases hra with rfl | rfl | rfl | rfl
  · refine ⟨_, corner_mem_table1Union (p := (2089 / 2500, 3897 / 10000,
      7526415697261573 / 9007199254740992, 3510105549572565 / 9007199254740992))
      (by simp [certTable]) (by norm_num) (by norm_num), ?_, ?_⟩
    · push_cast; rw [abs_le]; constructor <;> norm_num
    · push_cast
      refine arctan_deg_close (by norm_num) (by norm_num) ?_ ?_ <;> norm_num
  · refine ⟨_, corner_mem_table1Union (p := (9 / 10, 7 / 25,
      8106479329266893 / 9007199254740992, 1261007895663739 / 4503599627370496))
      (by simp [certTable]) (by norm_num) (by norm_num), ?_, ?_⟩
    · push_cast; rw [abs_le]; constructor <;> norm_num
    · push_cast
      refine arctan_deg_close (by norm_num) (by norm_num) ?_ ?_ <;> norm_num
  · refine ⟨_, corner_mem_table1Union (p := (2291 / 2500, 491 / 2000,
      4127098698522323 / 4503599627370496, 8845069668155655 / 36028797018963968))
      (by simp [certTable]) (by norm_num) (by norm_num), ?_, ?_⟩
    · push_cast; rw [abs_le]; constructor <;> norm_num
    · push_cast
      refine arctan_deg_close (by norm_num) (by norm_num) ?_ ?_ <;> norm_num
  · refine ⟨_, corner_mem_table1Union (p := (2413 / 2500, 1357 / 10000,
      4346874360338003 / 4503599627370496, 4889107755473411 / 36028797018963968))
      (by simp [certTable]) (by norm_num) (by norm_num), ?_, ?_⟩
    · push_cast; rw [abs_le]; constructor <;> norm_num
    · push_cast
      refine arctan_deg_close (by norm_num) (by norm_num) ?_ ?_ <;> norm_num

end CapsetPaper.PartI

end

#print axioms CapsetPaper.PartI.table1Union_points
#print axioms CapsetPaper.PartI.quarterDisk_subset_table1Union
