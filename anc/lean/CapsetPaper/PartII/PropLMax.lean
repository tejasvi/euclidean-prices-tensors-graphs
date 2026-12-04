module

public import CapsetPaper.PartII.PropL
public import CapsetPaper.PartII.PropLStatement

/-!
# Proposition L: the maximizing maps

"The maps `π` that attain `L(C̄_n) = L_m` are exactly those whose three classes are arcs, of `m`,
`m` and `1` vertices, of the cycle of sides `(0, 1, …, n−1)`."

* `IsCycArc S` (in `PartII/PropLStatement.lean`): `S` consists of `ℓ` consecutive vertices
  `s, s+1, …, s+ℓ−1` of `ℤ/n`, `0 < ℓ < n`; here `pos s u = (u − s) mod n`.
* `sides_eq_two_iff`: a nonempty proper set is an arc iff exactly two sides leave it.
* `propL_maximizers`: `ω(π) = L_m` iff the three classes are arcs with sizes `{m, m, 1}`.
  Equality forces the first case of `ω`, equality termwise in `c_k ≤ c̄_k` (so `t_k = 2`: arcs) and
  equality in `(*)` (strict concavity: sizes `{m, m, 1}`); conversely, for three arcs the weights are
  determined by the sizes, and are `(m²−1, m−1, m−1)` up to order.
* The statement `Proposition_L` (Proposition 8.10) is in `PartII/PropLStatement.lean`; its proof
  `proposition_L` (from `propL` and `propL_maximizers`) is in `PartII/PropLProof.lean`.
-/

@[expose] public section

namespace CapsetPaper.PartII.PropL

open Finset

/-! ### Arcs of the cycle of sides -/

section Arcs

variable {n : ℕ}

/-- The **position** of `u` after `s` along the cycle of sides, `(u - s) mod n`. -/
def pos (s u : Fin n) : ℕ := ((u : ℕ) + n - s) % n

theorem mod_of_lt_two {x : ℕ} (h : x < 2 * n) : x % n = if x < n then x else x - n := by
  split_ifs with hx
  · exact Nat.mod_eq_of_lt hx
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem pos_lt (s u : Fin n) : pos s u < n := Nat.mod_lt _ ((Nat.zero_le _).trans_lt s.isLt)

theorem pos_self (s : Fin n) : pos s s = 0 := by
  unfold pos; rw [Nat.add_sub_cancel_left, Nat.mod_self]

theorem pos_csucc (s u : Fin n) : pos s (csucc u) = (pos s u + 1) % n := by
  unfold pos
  rw [csucc_val]
  have hu := u.isLt
  have hs := s.isLt
  rw [mod_of_lt_two (x := (u : ℕ) + 1) (by omega)]
  rw [mod_of_lt_two (x := (u : ℕ) + n - s) (by omega)]
  split_ifs <;> (rw [mod_of_lt_two (by omega), mod_of_lt_two (by omega)]; split_ifs <;> omega)

/-- The vertex at position `c` after `s`. -/
def vtx (s : Fin n) (c : ℕ) : Fin n := ⟨((s : ℕ) + c) % n, Nat.mod_lt _ ((Nat.zero_le _).trans_lt s.isLt)⟩

theorem pos_vtx (s : Fin n) {c : ℕ} (hc : c < n) : pos s (vtx s c) = c := by
  unfold pos vtx
  simp only
  have hs := s.isLt
  rw [mod_of_lt_two (x := (s : ℕ) + c) (by omega)]
  split_ifs <;> (rw [mod_of_lt_two (by omega)]; split_ifs <;> omega)

theorem vtx_pos (s u : Fin n) : vtx s (pos s u) = u := by
  unfold pos vtx
  apply Fin.ext
  simp only
  have hu := u.isLt
  have hs := s.isLt
  rw [mod_of_lt_two (x := (u : ℕ) + n - s) (by omega)]
  split_ifs <;> (rw [mod_of_lt_two (by omega)]; split_ifs <;> omega)

theorem csucc_vtx (s : Fin n) (c : ℕ) : csucc (vtx s c) = vtx s (c + 1) := by
  apply Fin.ext
  rw [csucc_val]
  unfold vtx
  simp only
  rw [Nat.mod_add_mod, add_assoc]

theorem pos_injective (s : Fin n) {u v : Fin n} (h : pos s u = pos s v) : u = v := by
  rw [← vtx_pos s u, ← vtx_pos s v, h]

theorem card_filter_pos (s : Fin n) {c : ℕ} (hc : c < n) :
    (univ.filter fun u : Fin n => pos s u = c).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨vtx s c, ?_⟩
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h; rw [← h, vtx_pos]
  · rintro rfl; exact pos_vtx s hc

/-- An arc has exactly two sides leaving it. -/
theorem sides_of_arc {P : Fin n → Prop} [DecidablePred P] {s : Fin n} {ℓ : ℕ} (hℓ0 : 0 < ℓ)
    (hℓn : ℓ < n) (hP : ∀ u, P u ↔ pos s u < ℓ) : sides P = 2 := by
  unfold sides
  have hexit : (univ.filter fun u => P u ∧ ¬ P (csucc u)) =
      univ.filter fun u : Fin n => pos s u = ℓ - 1 := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP, pos_csucc]
    have hlt := pos_lt s u
    rw [mod_of_lt_two (by omega)]
    split_ifs <;> omega
  have hentry : (univ.filter fun u => ¬ P u ∧ P (csucc u)) =
      univ.filter fun u : Fin n => pos s u = n - 1 := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP, pos_csucc]
    have hlt := pos_lt s u
    rw [mod_of_lt_two (by omega)]
    split_ifs <;> omega
  rw [hexit, hentry, card_filter_pos s (by omega), card_filter_pos s (by omega)]

/-- A set with exactly two sides leaving it, neither empty nor everything, is an arc. -/
theorem arc_of_sides {P : Fin n → Prop} [DecidablePred P] (h2 : sides P = 2) {u₀ v₀ : Fin n}
    (hu : P u₀) (hv : ¬ P v₀) :
    ∃ (s : Fin n) (ℓ : ℕ), 0 < ℓ ∧ ℓ < n ∧ ∀ u, P u ↔ pos s u < ℓ := by
  obtain ⟨e, he1, he2⟩ := exists_exit P hu hv
  obtain ⟨f, hf1, hf2⟩ := exists_exit (fun w => ¬ P w) hv (not_not.2 hu)
  simp only [not_not] at hf2
  -- the exit and the entry are unique
  have ce : 0 < (univ.filter fun u => P u ∧ ¬ P (csucc u)).card :=
    Finset.card_pos.2 ⟨e, by simp [he1, he2]⟩
  have cf : 0 < (univ.filter fun u => ¬ P u ∧ P (csucc u)).card :=
    Finset.card_pos.2 ⟨f, by simp [hf1, hf2]⟩
  have hcard1 : (univ.filter fun u => P u ∧ ¬ P (csucc u)).card = 1 := by
    unfold sides at h2; omega
  have hcard2 : (univ.filter fun u => ¬ P u ∧ P (csucc u)).card = 1 := by
    unfold sides at h2; omega
  have uexit : ∀ u, P u → ¬ P (csucc u) → u = e := by
    intro u h1 h2'
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hcard1
    have hu' : u ∈ univ.filter fun u => P u ∧ ¬ P (csucc u) := by simp [h1, h2']
    have he' : e ∈ univ.filter fun u => P u ∧ ¬ P (csucc u) := by simp [he1, he2]
    rw [hw] at hu' he'
    rw [Finset.mem_singleton.1 hu', Finset.mem_singleton.1 he']
  have uentry : ∀ u, ¬ P u → P (csucc u) → u = f := by
    intro u h1 h2'
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hcard2
    have hu' : u ∈ univ.filter fun u => ¬ P u ∧ P (csucc u) := by simp [h1, h2']
    have hf' : f ∈ univ.filter fun u => ¬ P u ∧ P (csucc u) := by simp [hf1, hf2]
    rw [hw] at hu' hf'
    rw [Finset.mem_singleton.1 hu', Finset.mem_singleton.1 hf']
  set s := csucc f with hs
  set pe := pos s e with hpe
  have hn0 : 0 < n := (Nat.zero_le _).trans_lt s.isLt
  have hpf : pos s f = n - 1 := by
    have h := pos_csucc s f
    rw [← hs] at h
    rw [pos_self] at h
    have hlt := pos_lt s f
    rw [mod_of_lt_two (by omega)] at h
    split_ifs at h
    omega
  -- walking from `s`
  have walk : ∀ c : ℕ, c < n → (P (vtx s c) ↔ c ≤ pe) := by
    intro c
    induction c with
    | zero =>
      intro _
      have : vtx s 0 = s := by
        rw [← pos_self s, vtx_pos]
      rw [this]
      simp only [zero_le, iff_true]
      exact hf2
    | succ c ih =>
      intro hc
      have ih' := ih (by omega)
      have hval : pos s (vtx s c) = c := pos_vtx s (by omega)
      rw [← csucc_vtx]
      rcases lt_trichotomy c pe with hlt | heq | hgt
      · have hPc : P (vtx s c) := ih'.2 hlt.le
        have hne : vtx s c ≠ e := by
          intro h; rw [h] at hval; omega
        constructor
        · intro _; omega
        · intro _
          by_contra hn
          exact hne (uexit _ hPc hn)
      · have hce : vtx s c = e := by
          apply pos_injective s
          rw [hval, ← hpe, heq]
        rw [hce]
        constructor
        · intro h; exact absurd h he2
        · intro h; omega
      · have hPc : ¬ P (vtx s c) := fun h => by have := ih'.1 h; omega
        constructor
        · intro h
          have := uentry _ hPc h
          rw [this, hpf] at hval
          omega
        · intro h; omega
  -- the arc
  have hpe_lt : pe < n - 1 := by
    have hpe_le : pe < n := pos_lt s e
    by_contra hge
    have : pe = n - 1 := by omega
    have hef : e = f := pos_injective s (by rw [← hpe, this, hpf])
    rw [hef] at he1
    exact hf1 he1
  refine ⟨s, pe + 1, by omega, by omega, fun u => ?_⟩
  have hu' : vtx s (pos s u) = u := vtx_pos s u
  have := walk (pos s u) (pos_lt s u)
  rw [hu'] at this
  rw [this]
  omega

/-- A nonempty proper set is an arc iff exactly two sides leave it. -/
theorem sides_eq_two_iff {P : Fin n → Prop} [DecidablePred P] {u₀ v₀ : Fin n} (hu : P u₀)
    (hv : ¬ P v₀) :
    sides P = 2 ↔ ∃ (s : Fin n) (ℓ : ℕ), 0 < ℓ ∧ ℓ < n ∧ ∀ u, P u ↔ pos s u < ℓ :=
  ⟨fun h => arc_of_sides h hu hv, fun ⟨_, _, h0, hn, hP⟩ => sides_of_arc h0 hn hP⟩

end Arcs

/-! ### Equality in `(*)` -/

/-- The chord bound is **strict** inside `(½, M)`. -/
theorem chord_bound_strict {δ M t : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) (hM : 1 / 2 < M)
    (ht1 : 1 / 2 < t) (ht2 : t < M) :
    ((M - t) * √(1 / 4 - δ) + (t - 1 / 2) * √(M ^ 2 - δ)) / (M - 1 / 2) < √(t ^ 2 - δ) := by
  set h₁ := √(1 / 4 - δ) with hh₁
  set h₂ := √(M ^ 2 - δ) with hh₂
  have e1 : h₁ ^ 2 = 1 / 4 - δ := Real.sq_sqrt (by linarith)
  have e2 : h₂ ^ 2 = M ^ 2 - δ := Real.sq_sqrt (by nlinarith)
  have hh₁0 : 0 ≤ h₁ := Real.sqrt_nonneg _
  have hh₂0 : 0 ≤ h₂ := Real.sqrt_nonneg _
  have hprod : h₁ * h₂ < M / 2 - δ := by
    have hsq : (h₁ * h₂) ^ 2 < (M / 2 - δ) ^ 2 := by
      rw [mul_pow, e1, e2]
      nlinarith [mul_pos hδ (pow_pos (by linarith : (0 : ℝ) < M - 1 / 2) 2)]
    exact (pow_lt_pow_iff_left₀ (mul_nonneg hh₁0 hh₂0) (by linarith)
      (by norm_num : (2 : ℕ) ≠ 0)).1 hsq
  have hD : 0 < M - 1 / 2 := by linarith
  have hC0 : 0 ≤ ((M - t) * h₁ + (t - 1 / 2) * h₂) / (M - 1 / 2) := by
    apply div_nonneg _ hD.le
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ M - t) hh₁0
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ t - 1 / 2) hh₂0
    linarith
  rw [Real.lt_sqrt hC0, div_pow, div_lt_iff₀ (by positivity)]
  have hexp : ((M - t) * h₁ + (t - 1 / 2) * h₂) ^ 2 =
      (M - t) ^ 2 * h₁ ^ 2 + (t - 1 / 2) ^ 2 * h₂ ^ 2 + 2 * (M - t) * (t - 1 / 2) * (h₁ * h₂) := by
    ring
  rw [hexp, e1, e2]
  have hpq : 0 < 2 * (M - t) * (t - 1 / 2) := by
    have := mul_pos (sub_pos.2 ht2) (sub_pos.2 ht1)
    linarith
  nlinarith [mul_lt_mul_of_pos_left hprod hpq]

/-- **Equality in `(*)`** forces the sizes `{m, m, 1}`. -/
theorem star_eq_sizes (m : ℕ) (hm : 2 ≤ m) {a₀ a₁ a₂ : ℕ} (h0 : 1 ≤ a₀) (h1 : 1 ≤ a₁)
    (h2 : 1 ≤ a₂) (hsum : a₀ + a₁ + a₂ = 2 * m + 1)
    (heq : √(Lm m - ((a₀ : ℝ) * (2 * m + 1 - a₀) - 2)) +
      √(Lm m - ((a₁ : ℝ) * (2 * m + 1 - a₁) - 2)) +
      √(Lm m - ((a₂ : ℝ) * (2 * m + 1 - a₂) - 2)) = √(Lm m)) :
    (a₀ = m ∧ a₁ = m ∧ a₂ = 1) ∨ (a₀ = m ∧ a₁ = 1 ∧ a₂ = m) ∨ (a₀ = 1 ∧ a₁ = m ∧ a₂ = m) := by
  rw [Lm_sub_cbar, Lm_sub_cbar, Lm_sub_cbar] at heq
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : (a₀ : ℝ) + a₁ + a₂ = 2 * m + 1 := by exact_mod_cast hsum
  have r0 : (1 : ℝ) ≤ a₀ := by exact_mod_cast h0
  have r1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast h1
  have r2 : (1 : ℝ) ≤ a₂ := by exact_mod_cast h2
  -- no part is `≥ m + 1`
  have nb0 : a₀ ≤ m := by
    by_contra h; push Not at h
    have := star_big m hm r1 r2 (by exact_mod_cast h) hs; linarith
  have nb1 : a₁ ≤ m := by
    by_contra h; push Not at h
    have := star_big m hm r0 r2 (a₀ := (a₁ : ℝ)) (by exact_mod_cast h) (by linarith); linarith
  have nb2 : a₂ ≤ m := by
    by_contra h; push Not at h
    have := star_big m hm r0 r1 (a₀ := (a₂ : ℝ)) (by exact_mod_cast h) (by linarith); linarith
  -- every part is `1` or `m`
  set δ := 1 / (2 * ((m : ℝ) + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 / 4 := by rw [hδ, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  set M := (m : ℝ) - 1 / 2 with hM
  have hM1 : 1 / 2 < M := by linarith
  have c : ∀ a : ℝ, 1 ≤ a → a ≤ m →
      ((M - ((2 * m + 1) / 2 - a)) * √(1 / 4 - δ) + ((2 * m + 1) / 2 - a - 1 / 2) * √(M ^ 2 - δ)) /
        (M - 1 / 2) ≤ √((a - (2 * m + 1) / 2) ^ 2 - δ) := by
    intro a ha ha'
    have := chord_bound hδ0 hδ1 hM1 (t := (2 * m + 1) / 2 - a) (by linarith) (by linarith)
    rwa [show ((2 * m + 1) / 2 - a) ^ 2 = (a - (2 * m + 1) / 2) ^ 2 by ring] at this
  have cs : ∀ a : ℝ, 1 < a → a < m →
      ((M - ((2 * m + 1) / 2 - a)) * √(1 / 4 - δ) + ((2 * m + 1) / 2 - a - 1 / 2) * √(M ^ 2 - δ)) /
        (M - 1 / 2) < √((a - (2 * m + 1) / 2) ^ 2 - δ) := by
    intro a ha ha'
    have := chord_bound_strict hδ0 hδ1 hM1 (t := (2 * m + 1) / 2 - a) (by linarith) (by linarith)
    rwa [show ((2 * m + 1) / 2 - a) ^ 2 = (a - (2 * m + 1) / 2) ^ 2 by ring] at this
  have hD : 0 < M - 1 / 2 := by linarith
  set A := √(1 / 4 - δ) with hA
  set B := √(M ^ 2 - δ) with hB
  have hchord_sum : ((M - ((2 * m + 1) / 2 - a₀)) * A + ((2 * m + 1) / 2 - a₀ - 1 / 2) * B) /
        (M - 1 / 2) +
      ((M - ((2 * m + 1) / 2 - a₁)) * A + ((2 * m + 1) / 2 - a₁ - 1 / 2) * B) / (M - 1 / 2) +
      ((M - ((2 * m + 1) / 2 - a₂)) * A + ((2 * m + 1) / 2 - a₂ - 1 / 2) * B) / (M - 1 / 2) =
      2 * A + B := by
    rw [← add_div, ← add_div, div_eq_iff hD.ne']
    linear_combination (A - B) * hM + (A - B) * hs
  have hroot : √(Lm m) = 2 * A + B := sqrt_Lm_eq m hm
  have one_or_m : ∀ a : ℕ, 1 ≤ a → a ≤ m → (1 < a ∧ a < m) ∨ a = 1 ∨ a = m := by
    intro a ha ha'; omega
  have strict_of : ∀ a : ℕ, 1 < a → a < m →
      ((M - ((2 * m + 1) / 2 - (a : ℝ))) * A + ((2 * m + 1) / 2 - a - 1 / 2) * B) / (M - 1 / 2) <
        √(((a : ℝ) - (2 * m + 1) / 2) ^ 2 - δ) := fun a ha ha' =>
    cs a (by exact_mod_cast ha) (by exact_mod_cast ha')
  have c0 := c a₀ r0 (by exact_mod_cast nb0)
  have c1 := c a₁ r1 (by exact_mod_cast nb1)
  have c2 := c a₂ r2 (by exact_mod_cast nb2)
  have e0 : a₀ = 1 ∨ a₀ = m := by
    rcases one_or_m a₀ h0 nb0 with hlt | h | h
    · have := strict_of a₀ hlt.1 hlt.2; linarith
    · exact Or.inl h
    · exact Or.inr h
  have e1 : a₁ = 1 ∨ a₁ = m := by
    rcases one_or_m a₁ h1 nb1 with hlt | h | h
    · have := strict_of a₁ hlt.1 hlt.2; linarith
    · exact Or.inl h
    · exact Or.inr h
  have e2 : a₂ = 1 ∨ a₂ = m := by
    rcases one_or_m a₂ h2 nb2 with hlt | h | h
    · have := strict_of a₂ hlt.1 hlt.2; linarith
    · exact Or.inl h
    · exact Or.inr h
  rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> omega

/-! ### The value at the weights `(m²−1, m−1, m−1)` -/

theorem omega_swap12 (x y z : ℝ) : ω y x z = ω x y z := by
  rw [omega_eq, omega_eq]
  have hg : OmegaGeneric y x z ↔ OmegaGeneric x y z := by
    unfold OmegaGeneric
    rw [max_left_comm y x z, min_left_comm y x z, show y + x + z = x + y + z by ring]
  by_cases h : OmegaGeneric x y z
  · rw [ite_eq_left (hg.2 h), ite_eq_left h]; ring
  · rw [ite_eq_right (fun h' => h (hg.1 h')), ite_eq_right h, min_left_comm y x z]; ring

theorem omega_swap23 (x y z : ℝ) : ω x z y = ω x y z := by
  rw [omega_eq, omega_eq]
  have hg : OmegaGeneric x z y ↔ OmegaGeneric x y z := by
    unfold OmegaGeneric
    rw [max_comm z y, min_comm z y, show x + z + y = x + y + z by ring]
  by_cases h : OmegaGeneric x y z
  · rw [ite_eq_left (hg.2 h), ite_eq_left h]; ring
  · rw [ite_eq_right (fun h' => h (hg.1 h')), ite_eq_right h, min_comm z y]; ring

theorem omega_mm1 (m : ℕ) (hm : 2 ≤ m) :
    ω ((m : ℝ) ^ 2 - 1) ((m : ℝ) - 1) ((m : ℝ) - 1) = Lm m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [omega_eq]
  have hmax : max ((m : ℝ) ^ 2 - 1) (max ((m : ℝ) - 1) ((m : ℝ) - 1)) = (m : ℝ) ^ 2 - 1 := by
    rw [max_self, max_eq_left (by nlinarith)]
  have hmin : min ((m : ℝ) ^ 2 - 1) (min ((m : ℝ) - 1) ((m : ℝ) - 1)) = (m : ℝ) - 1 := by
    rw [min_self, min_eq_right (by nlinarith)]
  have hg : OmegaGeneric ((m : ℝ) ^ 2 - 1) ((m : ℝ) - 1) ((m : ℝ) - 1) := by
    unfold OmegaGeneric
    rw [hmax, hmin]
    nlinarith
  rw [ite_eq_left hg]
  unfold Lm
  have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (m : ℝ) + 1 ≠ 0 := by linarith
  have h3 : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

/-! ### The maximizers -/

/-- In the second case of `ω` the value is at most the largest pair sum. -/
theorem omega_le_of_not_generic {x y z B : ℝ} (hxy : x + y ≤ B) (hxz : x + z ≤ B) (hyz : y + z ≤ B)
    (hg : ¬ OmegaGeneric x y z) : ω x y z ≤ B := by
  rw [omega_eq, ite_eq_right hg]
  rcases min_cases x (min y z) with ⟨hm, -⟩ | ⟨hm, -⟩
  · rw [hm]; linarith
  · rcases min_cases y z with ⟨hm', -⟩ | ⟨hm', -⟩ <;> rw [hm, hm'] <;> linarith

/-- For a nonempty proper class, being an arc means that exactly two sides leave it. -/
theorem class_arc_iff {n : ℕ} (π : Fin n → Fin 3) (k : Fin 3)
    (h0 : 0 < (univ.filter (π · = k)).card) (h1 : (univ.filter (π · = k)).card < n) :
    IsCycArc (univ.filter (π · = k)) ↔ sides (π · = k) = 2 := by
  obtain ⟨u, hu⟩ := Finset.card_pos.1 h0
  have hv : ∃ v, ¬ π v = k := by
    by_contra hall
    push Not at hall
    have : univ.filter (π · = k) = univ := Finset.filter_true_of_mem fun v _ => hall v
    rw [this, Finset.card_univ, Fintype.card_fin] at h1
    exact lt_irrefl _ h1
  obtain ⟨v, hv⟩ := hv
  rw [sides_eq_two_iff (P := (π · = k)) (by simpa using hu) hv]
  unfold IsCycArc pos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- If `c + t = a(n − a)` and `c = a(n − a) − 2` (as reals), then `t = 2`. -/
theorem sides_two_of_eq (m : ℕ) {c a t : ℕ} (h : c + t = a * (2 * m + 1 - a)) (ha : a ≤ 2 * m + 1)
    (hc : (c : ℝ) = a * (2 * m + 1 - a) - 2) : t = 2 := by
  have hcast : ((c + t : ℕ) : ℝ) = (a : ℝ) * (2 * m + 1 - a) := by
    rw [h, Nat.cast_mul, Nat.cast_sub ha]; push_cast; ring
  push_cast at hcast
  have : (t : ℝ) = 2 := by linarith
  exact_mod_cast this

/-- Equality of square roots below `L_m` forces equality of the arguments. -/
theorem eq_of_sqrt_eq (m : ℕ) {c cbar : ℝ} (hc : c < Lm m) (h : √(Lm m - cbar) = √(Lm m - c)) :
    c = cbar := by
  have hpos : 0 < √(Lm m - c) := Real.sqrt_pos.2 (by linarith)
  have hpos' : 0 < Lm m - cbar := by
    by_contra hle; push Not at hle
    rw [Real.sqrt_eq_zero'.2 hle] at h; linarith
  have := (Real.sqrt_inj hpos'.le (by linarith)).1 h
  linarith

/-- `ω(π) = L_m` forces three arcs of sizes `{m, m, 1}`. -/
theorem maximizer_forward (m : ℕ) (hm : 2 ≤ m) (π : Fin (2 * m + 1) → Fin 3)
    (hω : ω (crossWeight (cycleCompl (2 * m + 1)) π 0 1) (crossWeight (cycleCompl (2 * m + 1)) π 0 2)
        (crossWeight (cycleCompl (2 * m + 1)) π 1 2) = Lm m) :
    (IsCycArc (univ.filter (π · = 0)) ∧ IsCycArc (univ.filter (π · = 1)) ∧
        IsCycArc (univ.filter (π · = 2))) ∧
      (((univ.filter (π · = 0)).card = m ∧ (univ.filter (π · = 1)).card = m ∧
          (univ.filter (π · = 2)).card = 1) ∨
        ((univ.filter (π · = 0)).card = m ∧ (univ.filter (π · = 1)).card = 1 ∧
          (univ.filter (π · = 2)).card = m) ∨
        ((univ.filter (π · = 0)).card = 1 ∧ (univ.filter (π · = 1)).card = m ∧
          (univ.filter (π · = 2)).card = m)) := by
  have hn : 3 ≤ 2 * m + 1 := by omega
  obtain ⟨e0, e1, e2⟩ := pairSum_add_sides hn π
  have hsum := classCard_sum π
  set x := crossWeight (cycleCompl (2 * m + 1)) π 0 1 with hx
  set y := crossWeight (cycleCompl (2 * m + 1)) π 0 2 with hy
  set z := crossWeight (cycleCompl (2 * m + 1)) π 1 2 with hz
  set a₀ := (univ.filter (π · = 0)).card with ha₀
  set a₁ := (univ.filter (π · = 1)).card with ha₁
  set a₂ := (univ.filter (π · = 2)).card with ha₂
  have b0 := pairSum_bounds m hm e0 (by omega) (two_le_sides_class π 0)
  have b1 := pairSum_bounds m hm e1 (by omega) (two_le_sides_class π 1)
  have b2 := pairSum_bounds m hm e2 (by omega) (two_le_sides_class π 2)
  have hlt := maxcut_lt_Lm m hm
  push_cast at b0 b1 b2
  have hg : OmegaGeneric (x : ℝ) y z := by
    by_contra hg
    have := omega_le_of_not_generic (B := ((m : ℝ) - 1) * (m + 2)) (by linarith [b0.1])
      (by linarith [b1.1]) (by linarith [b2.1]) hg
    linarith
  obtain ⟨hx0, hy0, hz0, h1, h2, h3⟩ := generic_facts (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hg
  have hxn : 0 < x := by exact_mod_cast hx0
  have hyn : 0 < y := by exact_mod_cast hy0
  have hzn : 0 < z := by exact_mod_cast hz0
  have p0 : 0 < a₀ := by
    rcases Nat.eq_zero_or_pos a₀ with h | h
    · rw [h] at e0; simp at e0; omega
    · exact h
  have p1 : 0 < a₁ := by
    rcases Nat.eq_zero_or_pos a₁ with h | h
    · rw [h] at e1; simp at e1; omega
    · exact h
  have p2 : 0 < a₂ := by
    rcases Nat.eq_zero_or_pos a₂ with h | h
    · rw [h] at e2; simp at e2; omega
    · exact h
  have c0 := b0.2 p0 (by omega)
  have c1 := b1.2 p1 (by omega)
  have c2 := b2.2 p2 (by omega)
  obtain ⟨-, -, -, hid⟩ := generic_identity hx0 hy0 hz0 h1 h2 h3
  have hr : ((x : ℝ) * y + y * z + z * x) ^ 2 / (4 * x * y * z) = Lm m := by
    rw [← hω, omega_eq, ite_eq_left hg]
  rw [hr] at hid
  have hstar := star_ineq m hm a₀ a₁ a₂ p0 p1 p2 hsum
  have m0 : √(Lm m - ((a₀ : ℝ) * (2 * m + 1 - a₀) - 2)) ≤ √(Lm m - ((x : ℝ) + y)) :=
    Real.sqrt_le_sqrt (by linarith)
  have m1 : √(Lm m - ((a₁ : ℝ) * (2 * m + 1 - a₁) - 2)) ≤ √(Lm m - ((x : ℝ) + z)) :=
    Real.sqrt_le_sqrt (by linarith)
  have m2 : √(Lm m - ((a₂ : ℝ) * (2 * m + 1 - a₂) - 2)) ≤ √(Lm m - ((y : ℝ) + z)) :=
    Real.sqrt_le_sqrt (by linarith)
  have q0 : √(Lm m - ((a₀ : ℝ) * (2 * m + 1 - a₀) - 2)) = √(Lm m - ((x : ℝ) + y)) := by linarith
  have q1 : √(Lm m - ((a₁ : ℝ) * (2 * m + 1 - a₁) - 2)) = √(Lm m - ((x : ℝ) + z)) := by linarith
  have q2 : √(Lm m - ((a₂ : ℝ) * (2 * m + 1 - a₂) - 2)) = √(Lm m - ((y : ℝ) + z)) := by linarith
  have t0 := eq_of_sqrt_eq m (by linarith [b0.1]) q0
  have t1 := eq_of_sqrt_eq m (by linarith [b1.1]) q1
  have t2 := eq_of_sqrt_eq m (by linarith [b2.1]) q2
  refine ⟨⟨(class_arc_iff π 0 p0 (by omega)).2
      (sides_two_of_eq m e0 (by omega) (by push_cast; linarith)),
    (class_arc_iff π 1 p1 (by omega)).2 (sides_two_of_eq m e1 (by omega) (by push_cast; linarith)),
    (class_arc_iff π 2 p2 (by omega)).2 (sides_two_of_eq m e2 (by omega) (by push_cast; linarith))⟩,
    star_eq_sizes m hm p0 p1 p2 hsum (by linarith)⟩

theorem cast_sq_sub {m w P : ℕ} (hPm : (P : ℝ) = (m : ℝ) * (m + 1)) (h : w + m + 1 = P) :
    (w : ℝ) = (m : ℝ) ^ 2 - 1 := by
  have : ((w + m + 1 : ℕ) : ℝ) = P := by exact_mod_cast h
  push_cast at this
  nlinarith

theorem cast_pred {m w : ℕ} (h : w + 1 = m) : (w : ℝ) = (m : ℝ) - 1 := by
  have : ((w + 1 : ℕ) : ℝ) = m := by exact_mod_cast h
  push_cast at this
  linarith

/-- Three arcs of sizes `{m, m, 1}` attain `L_m`. -/
theorem maximizer_backward (m : ℕ) (hm : 2 ≤ m) (π : Fin (2 * m + 1) → Fin 3)
    (harc : IsCycArc (univ.filter (π · = 0)) ∧ IsCycArc (univ.filter (π · = 1)) ∧
        IsCycArc (univ.filter (π · = 2)))
    (hsizes : ((univ.filter (π · = 0)).card = m ∧ (univ.filter (π · = 1)).card = m ∧
          (univ.filter (π · = 2)).card = 1) ∨
        ((univ.filter (π · = 0)).card = m ∧ (univ.filter (π · = 1)).card = 1 ∧
          (univ.filter (π · = 2)).card = m) ∨
        ((univ.filter (π · = 0)).card = 1 ∧ (univ.filter (π · = 1)).card = m ∧
          (univ.filter (π · = 2)).card = m)) :
    ω (crossWeight (cycleCompl (2 * m + 1)) π 0 1) (crossWeight (cycleCompl (2 * m + 1)) π 0 2)
      (crossWeight (cycleCompl (2 * m + 1)) π 1 2) = Lm m := by
  have hn : 3 ≤ 2 * m + 1 := by omega
  obtain ⟨e0, e1, e2⟩ := pairSum_add_sides hn π
  obtain ⟨arc0, arc1, arc2⟩ := harc
  set x := crossWeight (cycleCompl (2 * m + 1)) π 0 1 with hx
  set y := crossWeight (cycleCompl (2 * m + 1)) π 0 2 with hy
  set z := crossWeight (cycleCompl (2 * m + 1)) π 1 2 with hz
  have s0 : sides (π · = 0) = 2 :=
    (class_arc_iff π 0 (by omega) (by omega)).1 arc0
  have s1 : sides (π · = 1) = 2 :=
    (class_arc_iff π 1 (by omega) (by omega)).1 arc1
  have s2 : sides (π · = 2) = 2 :=
    (class_arc_iff π 2 (by omega) (by omega)).1 arc2
  rw [s0] at e0
  rw [s1] at e1
  rw [s2] at e2
  obtain ⟨P, hP⟩ : ∃ P, m * (2 * m + 1 - m) = P := ⟨_, rfl⟩
  have hPm : (P : ℝ) = (m : ℝ) * (m + 1) := by
    rw [← hP, show 2 * m + 1 - m = m + 1 by omega]; push_cast; ring
  have hP2 : 2 * m ≤ P := by
    rw [← hP, show 2 * m + 1 - m = m + 1 by omega]; nlinarith
  have hQ : 1 * (2 * m + 1 - 1) = 2 * m := by omega
  rcases hsizes with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · rw [h0, hP] at e0; rw [h1, hP] at e1; rw [h2, hQ] at e2
    rw [cast_sq_sub hPm (by omega : x + m + 1 = P), cast_pred (by omega : y + 1 = m),
      cast_pred (by omega : z + 1 = m)]
    exact omega_mm1 m hm
  · rw [h0, hP] at e0; rw [h1, hQ] at e1; rw [h2, hP] at e2
    rw [cast_pred (by omega : x + 1 = m), cast_sq_sub hPm (by omega : y + m + 1 = P),
      cast_pred (by omega : z + 1 = m), omega_swap12]
    exact omega_mm1 m hm
  · rw [h0, hQ] at e0; rw [h1, hP] at e1; rw [h2, hP] at e2
    rw [cast_pred (by omega : x + 1 = m), cast_pred (by omega : y + 1 = m),
      cast_sq_sub hPm (by omega : z + m + 1 = P), omega_swap23, omega_swap12]
    exact omega_mm1 m hm

end CapsetPaper.PartII.PropL

namespace CapsetPaper.PartII

open Finset PropL

/-- **Proposition L, maximizers**: `ω(π) = L_m` iff the three classes of `π` are arcs of the cycle of
sides, of sizes `m`, `m` and `1` in some order. -/
theorem propL_maximizers (m : ℕ) (hm : 2 ≤ m) (π : Fin (2 * m + 1) → Fin 3) :
    ω (crossWeight (cycleCompl (2 * m + 1)) π 0 1) (crossWeight (cycleCompl (2 * m + 1)) π 0 2)
        (crossWeight (cycleCompl (2 * m + 1)) π 1 2) = Lm m ↔
      (IsCycArc (univ.filter (π · = 0)) ∧ IsCycArc (univ.filter (π · = 1)) ∧
          IsCycArc (univ.filter (π · = 2))) ∧
        (((univ.filter (π · = 0)).card = m ∧ (univ.filter (π · = 1)).card = m ∧
            (univ.filter (π · = 2)).card = 1) ∨
          ((univ.filter (π · = 0)).card = m ∧ (univ.filter (π · = 1)).card = 1 ∧
            (univ.filter (π · = 2)).card = m) ∨
          ((univ.filter (π · = 0)).card = 1 ∧ (univ.filter (π · = 1)).card = m ∧
            (univ.filter (π · = 2)).card = m)) :=
  ⟨maximizer_forward m hm π, fun h => maximizer_backward m hm π h.1 h.2⟩

end CapsetPaper.PartII

end

#print axioms CapsetPaper.PartII.PropL.sides_eq_two_iff
#print axioms CapsetPaper.PartII.propL_maximizers
