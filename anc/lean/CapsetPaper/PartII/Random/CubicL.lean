module

public import CapsetPaper.PartII.Random.SevenLemmas
public import CapsetPaper.PartII.Colour.ResistanceMain
public import CapsetPaper.PartII.Clique.Petersen

/-!
# Universal class-two cubic `L`-bound and search-free proof of `L(Λ(P)) = 64/3`

* `cubic_nonRainbow_ge_two`: by double counting each edge's two endpoints in a cubic graph `X`,
  every `π : E(X) → Fin 3` on a non-`3`-edge-colourable cubic graph leaves at least `2` non-rainbow
  stars, so `2 ≤ edgeResistance X`.
* `omega_star_profile_le`: pure algebraic proof that for every `n ≥ 4` and nonnegative integers
  `r, a, b, c` with `r ≤ n - 2` and `r + a + b + c ≤ n`,
  `ω(r + 2a, r + 2b, r + 2c) ≤ (3n + 2)² / (4(n + 2))`.
* `L_lineGraph_cubic_le_of_not_colorable`: every non-`3`-edge-colourable cubic graph `X` on `n`
  vertices satisfies `L(Λ(X)) ≤ (3n + 2)² / (4(n + 2)) < (9/4) n`.
* `theorem_cubic_L_bound`: proves `2 ≤ r(X)`, `L(Λ(X)) ≤ (3n + 2)² / (4(n + 2))`, the cubic
  converse `L(Λ(X)) = (9/4) n ↔ X.lineGraph.Colorable 3`, and `L(Λ(P)) = 64/3` without exhaustive
  `3¹⁵` search.
-/

@[expose] public section

namespace CapsetPaper.PartII.Random

open Finset CapsetPaper CapsetPaper.PartII CapsetPaper.PartII.Colour CapsetPaper.PartII.Clique

/-! ## Algebraic bound `ω(r + 2a, r + 2b, r + 2c) ≤ (3n + 2)² / (4(n + 2))` -/

theorem omega_symm_xy (x y z : ℝ) : ω x y z = ω y x z := by
  unfold ω; dsimp only
  have hmax : max x (max y z) = max y (max x z) := by rw [← max_assoc, max_comm x y, max_assoc]
  have hmin : min x (min y z) = min y (min x z) := by rw [← min_assoc, min_comm x y, min_assoc]
  rw [hmax, hmin]
  have hsum : x + y + z = y + x + z := by ring
  have h2 : x * y + y * z + z * x = y * x + x * z + z * y := by ring
  have h3 : 4 * x * y * z = 4 * y * x * z := by ring
  rw [hsum, h2, h3]

theorem omega_symm_yz (x y z : ℝ) : ω x y z = ω x z y := by
  unfold ω; dsimp only
  rw [max_comm y z, min_comm y z]
  have hsum : x + y + z = x + z + y := by ring
  have h2 : x * y + y * z + z * x = x * z + z * y + y * x := by ring
  have h3 : 4 * x * y * z = 4 * x * z * y := by ring
  rw [hsum, h2, h3]

theorem g_mono_U {U U' z : ℝ} (hz : 0 < z) (hU : 2 * z ≤ U) (hUU' : U ≤ U') :
    (2 * U - z) ^ 2 / (4 * (U - z)) ≤ (2 * U' - z) ^ 2 / (4 * (U' - z)) := by
  have h1 : 0 < U - z := by linarith
  have h2 : 0 < U' - z := by linarith
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hid : (2 * U' - z) ^ 2 * (4 * (U - z)) - (2 * U - z) ^ 2 * (4 * (U' - z)) =
      4 * (U' - U) * (4 * (U - z) * (U' - z) - z ^ 2) := by ring
  have h3 : z ^ 2 ≤ (U - z) * (U' - z) := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) hz.le h1.le
  have h4 : 0 ≤ 4 * (U - z) * (U' - z) - z ^ 2 := by nlinarith
  have hnn : 0 ≤ 4 * (U' - U) * (4 * (U - z) * (U' - z) - z ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) h4
  linarith

theorem g_mono_z {n z : ℝ} (hn : 4 ≤ n) (hz0 : 0 ≤ z) (hz : z ≤ n - 2) :
    (4 * n - z) ^ 2 / (4 * (2 * n - z)) ≤ (3 * n + 2) ^ 2 / (4 * (n + 2)) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hid : (3 * n + 2) ^ 2 * (4 * (2 * n - z)) - (4 * n - z) ^ 2 * (4 * (n + 2)) =
      4 * (n - 2 - z) * (2 * n * (n - 2) + z * (n + 2)) := by ring
  have h1 : 0 ≤ n - 2 - z := by linarith
  have h2 : 0 ≤ 2 * n * (n - 2) + z * (n + 2) := add_nonneg (by nlinarith) (mul_nonneg hz0 (by linarith))
  have hnn : 0 ≤ 4 * (n - 2 - z) * (2 * n * (n - 2) + z * (n + 2)) :=
    mul_nonneg (mul_nonneg (by norm_num) h1) h2
  linarith

theorem omega_ordered_le {n : ℕ} (hn : 4 ≤ n) {r a b c : ℕ}
    (hr : r ≤ n - 2) (hsum : r + a + b + c ≤ n) (hab : b ≤ a) (hbc : c ≤ b) :
    ω ((r + 2 * a : ℕ) : ℝ) ((r + 2 * b : ℕ) : ℝ) ((r + 2 * c : ℕ) : ℝ) ≤
      (3 * (n : ℝ) + 2) ^ 2 / (4 * ((n : ℝ) + 2)) := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set x : ℝ := ((r + 2 * a : ℕ) : ℝ)
  set y : ℝ := ((r + 2 * b : ℕ) : ℝ)
  set z : ℝ := ((r + 2 * c : ℕ) : ℝ)
  set U : ℝ := 2 * (n : ℝ) - 2 * (c : ℝ)
  have hxy : y ≤ x := by dsimp only [x, y]; exact_mod_cast (by omega : r + 2 * b ≤ r + 2 * a)
  have hyz : z ≤ y := by dsimp only [y, z]; exact_mod_cast (by omega : r + 2 * c ≤ r + 2 * b)
  have hz0 : 0 ≤ z := Nat.cast_nonneg _
  have hxy_le : x + y ≤ U := by
    dsimp only [x, y, U]
    have hnat : (r + 2 * a) + (r + 2 * b) + 2 * c ≤ 2 * n := by omega
    have hR : ((r + 2 * a : ℕ) : ℝ) + ((r + 2 * b : ℕ) : ℝ) + 2 * (c : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast hnat
    linarith
  set x₁ : ℝ := U - y
  have hx_le : x ≤ x₁ := by dsimp only [x₁]; linarith
  have hy_le_x₁ : y ≤ x₁ := le_trans hxy hx_le
  have hmono : ω x y z ≤ ω x₁ y z := omega_mono (by positivity) (by positivity) hz0 hx_le le_rfl le_rfl
  refine le_trans hmono ?_
  have h2n_le : U ≤ (3 * (n : ℝ) + 2) ^ 2 / (4 * ((n : ℝ) + 2)) := by
    rw [le_div_iff₀ (by linarith)]
    have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg _
    dsimp only [U]; nlinarith [sq_nonneg ((n : ℝ) - 2)]
  unfold ω; dsimp only
  have hmax : max x₁ (max y z) = x₁ := by
    rw [max_eq_left hyz, max_eq_left hy_le_x₁]
  have hmin : min x₁ (min y z) = z := by
    rw [min_eq_right hyz, min_eq_right (le_trans hyz hy_le_x₁)]
  rw [hmax, hmin]
  have hmid : x₁ + y + z - x₁ - z = y := by ring
  rw [hmid]
  have hx₁y : x₁ + y = U := by dsimp only [x₁]; ring
  split_ifs with hcond
  · have hzp : 0 < z := by
      by_contra hle; push Not at hle
      have hz0' : z = 0 := le_antisymm hle hz0
      rw [hz0'] at hcond; nlinarith [hyz, hy_le_x₁]
    have hyp : 0 < y := lt_of_lt_of_le hzp hyz
    have hx₁p : 0 < x₁ := lt_of_lt_of_le hyp hy_le_x₁
    have h2z_le_U : 2 * z ≤ U := by linarith
    have hUz_pos : 0 < U - z := by linarith
    set P : ℝ := x₁ * y
    set P₀ : ℝ := z * (U - z)
    have hP_ge : P₀ ≤ P := by
      have : P - P₀ = (x₁ - z) * (y - z) := by dsimp only [P, P₀]; rw [← hx₁y]; ring
      have h1 : 0 ≤ x₁ - z := by linarith
      have h2 : 0 ≤ y - z := by linarith
      linarith [mul_nonneg h1 h2]
    have hPP₀ : P * P₀ < U ^ 2 * z ^ 2 := by
      have h1 : P < U * z := by rw [← hx₁y]; exact hcond
      have h2 : P₀ < U * z := by dsimp only [P₀]; nlinarith
      have hP0_nn : 0 ≤ P₀ := mul_nonneg hzp.le hUz_pos.le
      have hUpos : 0 < U := by linarith
      calc P * P₀ ≤ (U * z) * P₀ := mul_le_mul_of_nonneg_right h1.le hP0_nn
        _ < (U * z) * (U * z) := mul_lt_mul_of_pos_left h2 (mul_pos hUpos hzp)
        _ = U ^ 2 * z ^ 2 := by ring
    have hstep1 : (x₁ * y + y * z + z * x₁) ^ 2 / (4 * x₁ * y * z) ≤
        (2 * U - z) ^ 2 / (4 * (U - z)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hlhs : x₁ * y + y * z + z * x₁ = P + U * z := by dsimp only [P]; rw [← hx₁y]; ring
      rw [hlhs]
      have hdiff : (2 * U - z) ^ 2 * (4 * x₁ * y * z) - (P + U * z) ^ 2 * (4 * (U - z)) =
          4 * (P - P₀) * (U ^ 2 * z ^ 2 - P * P₀) / z := by
        dsimp only [P, P₀]
        field_simp [hzp.ne']
        ring
      have hpos_num : 0 ≤ 4 * (P - P₀) * (U ^ 2 * z ^ 2 - P * P₀) / z :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) hzp.le
      linarith
    refine le_trans hstep1 ?_
    by_cases hz_le : r + 2 * c ≤ n - 2
    · have hzR : z ≤ (n : ℝ) - 2 := by
        dsimp only [z]
        have h1 : r + 2 * c + 2 ≤ n := by omega
        have h2 : ((r + 2 * c : ℕ) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h1
        linarith
      have hU_le : U ≤ 2 * (n : ℝ) := by
        dsimp only [U]; linarith [show (0 : ℝ) ≤ (c : ℝ) from Nat.cast_nonneg c]
      have h2a := g_mono_U hzp h2z_le_U hU_le
      have h2b := g_mono_z hnR hz0 hzR
      have h4n : (2 * (2 * (n : ℝ)) - z) ^ 2 / (4 * (2 * (n : ℝ) - z)) =
          (4 * (n : ℝ) - z) ^ 2 / (4 * (2 * (n : ℝ) - z)) := by ring
      rw [h4n] at h2a
      exact le_trans h2a h2b
    · have hc1 : c = 1 := by omega
      have hzeq : r + 2 * c = n - 1 := by omega
      have hzR : z = (n : ℝ) - 1 := by
        dsimp only [z]
        have h1 : (r + 2 * c) + 1 = n := by omega
        have h2 : ((r + 2 * c : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h1
        linarith
      have hUR : U = 2 * (n : ℝ) - 2 := by dsimp only [U]; rw [hc1]; norm_num
      rw [hzR, hUR, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  · rw [hx₁y]; exact h2n_le

theorem omega_star_profile_le {n : ℕ} (hn : 4 ≤ n) {r a b c : ℕ}
    (hr : r ≤ n - 2) (hsum : r + a + b + c ≤ n) :
    ω ((r + 2 * a : ℕ) : ℝ) ((r + 2 * b : ℕ) : ℝ) ((r + 2 * c : ℕ) : ℝ) ≤
      (3 * (n : ℝ) + 2) ^ 2 / (4 * ((n : ℝ) + 2)) := by
  by_cases hab : b ≤ a
  · by_cases hbc : c ≤ b
    · exact omega_ordered_le hn hr hsum hab hbc
    · by_cases hac : c ≤ a
      · rw [omega_symm_yz]
        exact omega_ordered_le hn hr (by omega) hac (by omega)
      · rw [omega_symm_yz, omega_symm_xy]
        exact omega_ordered_le hn hr (by omega) (by omega) hab
  · by_cases hac : c ≤ a
    · rw [omega_symm_xy]
      exact omega_ordered_le hn hr (by omega) (by omega) hac
    · by_cases hbc : c ≤ b
      · rw [omega_symm_xy, omega_symm_yz]
        exact omega_ordered_le hn hr (by omega) hbc (by omega)
      · rw [omega_symm_xy, omega_symm_yz, omega_symm_xy]
        exact omega_ordered_le hn hr (by omega) (by omega) (by omega)

/-! ## Parity bound `r(X) ≥ 2` and sharp `L(Λ(X))` bound for class-two cubic graphs -/

/-- Every non-`3`-edge-colourable cubic graph `X` has at least `2` non-rainbow stars under every
`π : V(Λ(X)) → Fin 3`. -/
theorem cubic_nonRainbow_ge_two {W : Type} [Fintype W] [DecidableEq W]
    (X : SimpleGraph W) [DecidableRel X.Adj] [DecidableRel X.lineGraph.Adj]
    (hreg : X.IsRegularOfDegree 3) (hnc : ¬ X.lineGraph.Colorable 3) (π : X.edgeSet → Fin 3) :
    2 ≤ nonRainbowCount (vstarDecomp X) π := by
  have hT := isTriangleDecomposition_vstar X hreg
  have h1 : 1 ≤ nonRainbowCount (vstarDecomp X) π :=
    le_trans (one_le_betaTri_of_not_colorable hT hnc)
      (Finset.inf'_le (fun π' : X.edgeSet → Fin 3 => nonRainbowCount (vstarDecomp X) π') (Finset.mem_univ π))
  by_contra hlt
  have heq1 : nonRainbowCount (vstarDecomp X) π = 1 := by omega
  have hn_even : Even (Fintype.card W) := by
    have hhand := X.sum_degrees_eq_twice_card_edges
    have hdeg : ∑ v : W, X.degree v = Fintype.card W * 3 := by simp [hreg.degree_eq]
    have h2E : 2 * X.edgeFinset.card = Fintype.card W * 3 := hhand.symm.trans hdeg
    exact ⟨X.edgeFinset.card - Fintype.card W, by omega⟩
  have hcol_even : ∀ c : Fin 3,
      Even (∑ w : W, ((vstar X w).filter (fun e => π e = c)).card) := by
    intro c
    have hdouble : ∑ w : W, ((vstar X w).filter (fun e => π e = c)).card =
        2 * (Finset.univ.filter (fun e : X.edgeSet => π e = c)).card := by
      have hcard : ∀ w : W, ((vstar X w).filter (fun e => π e = c)).card =
          ∑ e ∈ Finset.univ.filter (fun e : X.edgeSet => π e = c),
            if e ∈ vstar X w then 1 else 0 := fun w => by
        rw [← Finset.card_filter, Finset.filter_filter]
        congr 1; ext e; simp [and_comm]
      simp_rw [hcard]
      rw [Finset.sum_comm]
      have hedge : ∀ e : X.edgeSet, (∑ w : W, if e ∈ vstar X w then 1 else 0) = 2 := by
        rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | h u v =>
          have hadj : X.Adj u v := he
          have huv : u ≠ v := hadj.ne
          have hfilt : Finset.univ.filter (fun w : W => (⟨s(u, v), he⟩ : X.edgeSet) ∈ vstar X w) = {u, v} := by
            ext w; simp [mem_vstar, Sym2.mem_iff]
          rw [← Finset.card_filter, hfilt, Finset.card_pair huv]
      simp_rw [hedge, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hdouble]
    exact even_two_mul _
  have hvstar_inj := vstar_injective hreg
  let NR : Finset W := Finset.univ.filter (fun w : W => ¬ IsRainbow π (vstar X w))
  have hNR_card : NR.card = 1 := by
    have himg : NR.image (vstar X) = (vstarDecomp X).filter (fun Q => ¬ IsRainbow π Q) := by
      ext Q; simp only [NR, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        vstarDecomp]
      constructor
      · rintro ⟨w, hnr, rfl⟩; exact ⟨⟨w, rfl⟩, hnr⟩
      · rintro ⟨⟨w, rfl⟩, hnr⟩; exact ⟨w, hnr, rfl⟩
    have h1 := Finset.card_image_of_injective NR hvstar_inj
    rw [himg] at h1
    exact h1.symm.trans heq1
  obtain ⟨w₀, hNR_eq⟩ := Finset.card_eq_one.mp hNR_card
  have hw₀_nr : ¬ IsRainbow π (vstar X w₀) := by
    have : w₀ ∈ NR := by rw [hNR_eq]; exact Finset.mem_singleton_self w₀
    exact (Finset.mem_filter.mp this).2
  have hother_rb : ∀ w : W, w ≠ w₀ → IsRainbow π (vstar X w) := fun w hw => by
    by_contra hnr
    have : w ∈ NR := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hnr⟩
    rw [hNR_eq, Finset.mem_singleton] at this
    exact hw this
  have hrb_cnt : ∀ (w : W) (c : Fin 3), IsRainbow π (vstar X w) →
      ((vstar X w).filter (fun e => π e = c)).card = 1 := by
    intro w c hrb
    have hcard3 : (vstar X w).card = 3 := by rw [card_vstar, hreg.degree_eq]
    have hinj : Set.InjOn π (vstar X w : Set X.edgeSet) := fun e₁ he₁ e₂ he₂ hπ => by
      by_contra hne; exact hrb e₁ he₁ e₂ he₂ hne hπ
    have himg : (vstar X w).image π = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, hcard3]; decide)
    have hmem : c ∈ (vstar X w).image π := by rw [himg]; exact Finset.mem_univ c
    obtain ⟨e₀, he₀, hπe₀⟩ := Finset.mem_image.mp hmem
    have hfilt : (vstar X w).filter (fun e => π e = c) = {e₀} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hπe⟩; exact hinj he he₀ (hπe.trans hπe₀.symm)
      · rintro rfl; exact ⟨he₀, hπe₀⟩
    rw [hfilt, Finset.card_singleton]
  have hw₀_pos : ∀ c : Fin 3, 1 ≤ ((vstar X w₀).filter (fun e => π e = c)).card := by
    intro c
    have hev := hcol_even c
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₀)] at hev
    have hrest : ∑ w ∈ Finset.univ.erase w₀, ((vstar X w).filter (fun e => π e = c)).card =
        Fintype.card W - 1 := by
      trans ∑ _w ∈ Finset.univ.erase w₀, 1
      · exact Finset.sum_congr rfl fun w hw =>
          hrb_cnt w c (hother_rb w (Finset.mem_erase.mp hw).1)
      · rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ w₀),
          Finset.card_univ]
    rw [hrest] at hev
    obtain ⟨m, hm⟩ := hn_even
    obtain ⟨k, hk⟩ := hev
    have hpos_card : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨w₀⟩
    omega
  apply hw₀_nr
  have hcard3 : (vstar X w₀).card = 3 := by rw [card_vstar, hreg.degree_eq]
  have hsurj : (vstar X w₀).image π = Finset.univ := by
    ext c; simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    obtain ⟨e, he⟩ := Finset.card_pos.mp (hw₀_pos c)
    exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
  intro e₁ he₁ e₂ he₂ hne hπ
  have himg_eq : (vstar X w₀).image π = ((vstar X w₀).erase e₁).image π := by
    refine Finset.Subset.antisymm (fun c hc => ?_) (Finset.image_subset_image (Finset.erase_subset _ _))
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hc
    by_cases hee : e = e₁
    · subst hee; exact Finset.mem_image.mpr ⟨e₂, Finset.mem_erase.mpr ⟨hne.symm, he₂⟩, hπ.symm⟩
    · exact Finset.mem_image.mpr ⟨e, Finset.mem_erase.mpr ⟨hee, he⟩, rfl⟩
  have hle2 : ((vstar X w₀).image π).card ≤ 2 := by
    rw [himg_eq]
    calc (((vstar X w₀).erase e₁).image π).card
        ≤ ((vstar X w₀).erase e₁).card := Finset.card_image_le
      _ = 2 := by rw [Finset.card_erase_of_mem he₁, hcard3]
  rw [hsurj] at hle2
  have hfin3 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  omega

/-- Every `3`-element subset `Q` of vertices contributes `(1, 1, 1)` if rainbow, `(2, 0, 0)` /
`(0, 2, 0)` / `(0, 0, 2)` if `2`-coloured, and `(0, 0, 0)` if monochromatic to the three
cross-weights under `π : V → Fin 3`. -/
theorem triEdges_profile {V : Type} [Fintype V] [DecidableEq V] (π : V → Fin 3)
    {Q : Finset V} (hQ : Q.card = 3) :
    (IsRainbow π Q ∧
      (∑ e ∈ triEdges Q, if e.map π = s(0, 1) then 1 else 0) = 1 ∧
      (∑ e ∈ triEdges Q, if e.map π = s(0, 2) then 1 else 0) = 1 ∧
      (∑ e ∈ triEdges Q, if e.map π = s(1, 2) then 1 else 0) = 1) ∨
    (¬ IsRainbow π Q ∧
      (((∑ e ∈ triEdges Q, if e.map π = s(0, 1) then 1 else 0) = 2 ∧
        (∑ e ∈ triEdges Q, if e.map π = s(0, 2) then 1 else 0) = 0 ∧
        (∑ e ∈ triEdges Q, if e.map π = s(1, 2) then 1 else 0) = 0) ∨
       ((∑ e ∈ triEdges Q, if e.map π = s(0, 1) then 1 else 0) = 0 ∧
        (∑ e ∈ triEdges Q, if e.map π = s(0, 2) then 1 else 0) = 2 ∧
        (∑ e ∈ triEdges Q, if e.map π = s(1, 2) then 1 else 0) = 0) ∨
       ((∑ e ∈ triEdges Q, if e.map π = s(0, 1) then 1 else 0) = 0 ∧
        (∑ e ∈ triEdges Q, if e.map π = s(0, 2) then 1 else 0) = 0 ∧
        (∑ e ∈ triEdges Q, if e.map π = s(1, 2) then 1 else 0) = 2) ∨
       ((∑ e ∈ triEdges Q, if e.map π = s(0, 1) then 1 else 0) = 0 ∧
        (∑ e ∈ triEdges Q, if e.map π = s(0, 2) then 1 else 0) = 0 ∧
        (∑ e ∈ triEdges Q, if e.map π = s(1, 2) then 1 else 0) = 0))) := by
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hQ
  have htri : triEdges ({u, v, w} : Finset V) = {s(u, v), s(u, w), s(v, w)} := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_triEdges]
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      constructor
      · rintro ⟨ha, hb, hab⟩
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact absurd rfl hab
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact absurd rfl hab
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
        · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl), huv⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl, huv.symm⟩
        · exact ⟨Or.inl rfl, Or.inr (Or.inr rfl), huw⟩
        · exact ⟨Or.inr (Or.inr rfl), Or.inl rfl, huw.symm⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hvw⟩
        · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hvw.symm⟩
  have he1 : s(u, v) ≠ s(u, w) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hvw h2; exact huw h1
  have he2 : s(u, v) ≠ s(v, w) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact huv h1; exact huw h1
  have he3 : s(u, w) ≠ s(v, w) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact huv h1; exact huw h1
  have hsum_eq : ∀ p : Sym2 (Fin 3),
      (∑ e ∈ triEdges ({u, v, w} : Finset V), if e.map π = p then 1 else 0) =
        (if s(π u, π v) = p then 1 else 0) + (if s(π u, π w) = p then 1 else 0) +
          (if s(π v, π w) = p then 1 else 0) := fun p => by
    rw [htri, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, he1, he2,
          or_self, not_false_eq_true]),
      Finset.sum_insert (Finset.notMem_singleton.mpr he3), Finset.sum_singleton]
    simp only [Sym2.map_mk]
    rw [← add_assoc]
    congr 1
  rw [hsum_eq, hsum_eq, hsum_eq]
  have hrb_iff : IsRainbow π ({u, v, w} : Finset V) ↔ π u ≠ π v ∧ π u ≠ π w ∧ π v ≠ π w := by
    constructor
    · intro h
      exact ⟨h u (by simp) v (by simp) huv, h u (by simp) w (by simp) huw,
        h v (by simp) w (by simp) hvw⟩
    · rintro ⟨h1, h2, h3⟩ a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact h1
      · exact h2
      · exact h1.symm
      · exact absurd rfl hab
      · exact h3
      · exact h2.symm
      · exact h3.symm
      · exact absurd rfl hab
  rw [hrb_iff]
  have hcu : π u = 0 ∨ π u = 1 ∨ π u = 2 := by omega
  have hcv : π v = 0 ∨ π v = 1 ∨ π v = 2 := by omega
  have hcw : π w = 0 ∨ π w = 1 ∨ π w = 2 := by omega
  rcases hcu with hu' | hu' | hu' <;> rcases hcv with hv' | hv' | hv' <;>
    rcases hcw with hw' | hw' | hw' <;>
    rw [hu', hv', hw'] <;> decide

/-- Sharp universal upper bound on `L(Λ(X))` for every non-`3`-edge-colourable cubic graph `X`. -/
theorem L_lineGraph_cubic_le_of_not_colorable {W : Type} [Fintype W] [DecidableEq W]
    (X : SimpleGraph W) [DecidableRel X.Adj] [DecidableRel X.lineGraph.Adj]
    (hreg : X.IsRegularOfDegree 3) (hnc : ¬ X.lineGraph.Colorable 3) :
    L X.lineGraph ≤ (3 * (Fintype.card W : ℝ) + 2) ^ 2 / (4 * ((Fintype.card W : ℝ) + 2)) := by
  have hn4 : 4 ≤ Fintype.card W := by
    by_contra hlt
    have hE : IsEmpty W := by
      refine ⟨fun w₀ => ?_⟩
      have hdeg := hreg.degree_eq w₀
      have hle : X.degree w₀ + 1 ≤ Fintype.card W := by
        have hsub : insert w₀ (X.neighborFinset w₀) ⊆ Finset.univ := Finset.subset_univ _
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (X.notMem_neighborFinset_self w₀),
          SimpleGraph.card_neighborFinset_eq_degree, Finset.card_univ] at hcard
        exact hcard
      omega
    have hEmptyE : IsEmpty X.edgeSet := ⟨fun ⟨e, _⟩ => by
      induction e using Sym2.ind with | h a _ => exact isEmptyElim a⟩
    exact hnc ⟨fun e => isEmptyElim e, fun {e} => isEmptyElim e⟩
  let T := vstarDecomp X
  have hT := isTriangleDecomposition_vstar X hreg
  have hT_card : T.card = Fintype.card W := card_vstarDecomp hreg
  unfold L
  refine Finset.sup'_le _ _ fun π _ => ?_
  let r := (T.filter (fun Q => IsRainbow π Q)).card
  let a := (T.filter (fun Q => ¬ IsRainbow π Q ∧
    (∑ e ∈ triEdges Q, if e.map π = s(0, 1) then 1 else 0) = 2)).card
  let b := (T.filter (fun Q => ¬ IsRainbow π Q ∧
    (∑ e ∈ triEdges Q, if e.map π = s(0, 2) then 1 else 0) = 2)).card
  let c := (T.filter (fun Q => ¬ IsRainbow π Q ∧
    (∑ e ∈ triEdges Q, if e.map π = s(1, 2) then 1 else 0) = 2)).card
  have hnr_ge2 : 2 ≤ nonRainbowCount T π := cubic_nonRainbow_ge_two X hreg hnc π
  have hr_le : r ≤ Fintype.card W - 2 := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := T) (p := fun Q => IsRainbow π Q)
    rw [hT_card] at hsplit
    dsimp only [r, nonRainbowCount] at *
    omega
  have hdisj_ab : Disjoint
      (T.filter (fun Q => ¬ IsRainbow π Q ∧ (∑ e ∈ triEdges Q, if e.map π = s(0, 1) then 1 else 0) = 2))
      (T.filter (fun Q => ¬ IsRainbow π Q ∧ (∑ e ∈ triEdges Q, if e.map π = s(0, 2) then 1 else 0) = 2)) := by
    rw [Finset.disjoint_left]
    intro Q hQa hQb
    obtain ⟨hQT, _, h01⟩ := Finset.mem_filter.mp hQa
    obtain ⟨_, _, h02⟩ := Finset.mem_filter.mp hQb
    rcases triEdges_profile π (hT.card_eq_three Q hQT) with ⟨_, h1, _, _⟩ | ⟨_, h2⟩
    · omega
    · rcases h2 with ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
  have hdisj_ac : Disjoint
      (T.filter (fun Q => ¬ IsRainbow π Q ∧ (∑ e ∈ triEdges Q, if e.map π = s(0, 1) then 1 else 0) = 2))
      (T.filter (fun Q => ¬ IsRainbow π Q ∧ (∑ e ∈ triEdges Q, if e.map π = s(1, 2) then 1 else 0) = 2)) := by
    rw [Finset.disjoint_left]
    intro Q hQa hQc
    obtain ⟨hQT, _, h01⟩ := Finset.mem_filter.mp hQa
    obtain ⟨_, _, h12⟩ := Finset.mem_filter.mp hQc
    rcases triEdges_profile π (hT.card_eq_three Q hQT) with ⟨_, h1, _, _⟩ | ⟨_, h2⟩
    · omega
    · rcases h2 with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
  have hdisj_bc : Disjoint
      (T.filter (fun Q => ¬ IsRainbow π Q ∧ (∑ e ∈ triEdges Q, if e.map π = s(0, 2) then 1 else 0) = 2))
      (T.filter (fun Q => ¬ IsRainbow π Q ∧ (∑ e ∈ triEdges Q, if e.map π = s(1, 2) then 1 else 0) = 2)) := by
    rw [Finset.disjoint_left]
    intro Q hQb hQc
    obtain ⟨hQT, _, h02⟩ := Finset.mem_filter.mp hQb
    obtain ⟨_, _, h12⟩ := Finset.mem_filter.mp hQc
    rcases triEdges_profile π (hT.card_eq_three Q hQT) with ⟨_, _, h1, _⟩ | ⟨_, h2⟩
    · omega
    · rcases h2 with ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
  have habc_le : a + b + c ≤ nonRainbowCount T π := by
    let Sa := T.filter (fun Q => ¬ IsRainbow π Q ∧ (∑ e ∈ triEdges Q, if e.map π = s(0, 1) then 1 else 0) = 2)
    let Sb := T.filter (fun Q => ¬ IsRainbow π Q ∧ (∑ e ∈ triEdges Q, if e.map π = s(0, 2) then 1 else 0) = 2)
    let Sc := T.filter (fun Q => ¬ IsRainbow π Q ∧ (∑ e ∈ triEdges Q, if e.map π = s(1, 2) then 1 else 0) = 2)
    have hsub : Sa ∪ Sb ∪ Sc ⊆ T.filter (fun Q => ¬ IsRainbow π Q) := by
      intro Q hQ
      simp only [Finset.mem_union, Sa, Sb, Sc, Finset.mem_filter] at hQ ⊢
      rcases hQ with (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) | ⟨h1, h2, _⟩ <;> exact ⟨h1, h2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_ac, hdisj_bc⟩),
      Finset.card_union_of_disjoint hdisj_ab] at hcard
    exact hcard
  have hsum_le : r + a + b + c ≤ Fintype.card W := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := T) (p := fun Q => IsRainbow π Q)
    rw [hT_card] at hsplit
    dsimp only [r, nonRainbowCount] at *
    omega
  have hcw_sum : ∀ i j : Fin 3,
      crossWeight X.lineGraph π i j =
        ∑ Q ∈ T, ∑ e ∈ triEdges Q, if e.map π = s(i, j) then 1 else 0 := fun i j => by
    unfold crossWeight
    rw [Finset.card_filter, CapsetPaper.PartII.Colour.sum_edgeFinset_eq hT]
  have hcw01 : crossWeight X.lineGraph π 0 1 = r + 2 * a := by
    rw [hcw_sum 0 1]
    rw [← Finset.sum_filter_add_sum_filter_not T (fun Q => IsRainbow π Q)]
    congr 1
    · trans ∑ _Q ∈ T.filter (fun Q => IsRainbow π Q), 1
      · refine Finset.sum_congr rfl fun Q hQ => ?_
        obtain ⟨hQT, hrb⟩ := Finset.mem_filter.mp hQ
        rcases triEdges_profile π (hT.card_eq_three Q hQT) with ⟨_, h01, _, _⟩ | ⟨hnr, _⟩
        · exact h01
        · exact absurd hrb hnr
      · simp [r]
    · rw [← Finset.sum_filter_add_sum_filter_not (T.filter (fun Q => ¬ IsRainbow π Q))
        (fun Q => (∑ e ∈ triEdges Q, if e.map π = s(0, 1) then 1 else 0) = 2)]
      have h0 : ∑ Q ∈ (T.filter (fun Q => ¬ IsRainbow π Q)).filter
          (fun Q => ¬ (∑ e ∈ triEdges Q, if e.map π = s(0, 1) then 1 else 0) = 2),
          ∑ e ∈ triEdges Q, (if e.map π = s(0, 1) then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun Q hQ => ?_
        obtain ⟨h1, hne2⟩ := Finset.mem_filter.mp hQ
        obtain ⟨hQT, hnr⟩ := Finset.mem_filter.mp h1
        rcases triEdges_profile π (hT.card_eq_three Q hQT) with ⟨hrb, _⟩ | ⟨_, h2⟩
        · exact absurd hrb hnr
        · rcases h2 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
          · exact absurd h hne2
          · exact h
          · exact h
          · exact h
      rw [h0, add_zero]
      trans ∑ _Q ∈ T.filter (fun Q => ¬ IsRainbow π Q ∧
          (∑ e ∈ triEdges Q, if e.map π = s(0, 1) then 1 else 0) = 2), 2
      · rw [Finset.filter_filter]
        exact Finset.sum_congr rfl fun Q hQ => (Finset.mem_filter.mp hQ).2.2
      · simp [a, mul_comm]
  have hcw02 : crossWeight X.lineGraph π 0 2 = r + 2 * b := by
    rw [hcw_sum 0 2]
    rw [← Finset.sum_filter_add_sum_filter_not T (fun Q => IsRainbow π Q)]
    congr 1
    · trans ∑ _Q ∈ T.filter (fun Q => IsRainbow π Q), 1
      · refine Finset.sum_congr rfl fun Q hQ => ?_
        obtain ⟨hQT, hrb⟩ := Finset.mem_filter.mp hQ
        rcases triEdges_profile π (hT.card_eq_three Q hQT) with ⟨_, _, h02, _⟩ | ⟨hnr, _⟩
        · exact h02
        · exact absurd hrb hnr
      · simp [r]
    · rw [← Finset.sum_filter_add_sum_filter_not (T.filter (fun Q => ¬ IsRainbow π Q))
        (fun Q => (∑ e ∈ triEdges Q, if e.map π = s(0, 2) then 1 else 0) = 2)]
      have h0 : ∑ Q ∈ (T.filter (fun Q => ¬ IsRainbow π Q)).filter
          (fun Q => ¬ (∑ e ∈ triEdges Q, if e.map π = s(0, 2) then 1 else 0) = 2),
          ∑ e ∈ triEdges Q, (if e.map π = s(0, 2) then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun Q hQ => ?_
        obtain ⟨h1, hne2⟩ := Finset.mem_filter.mp hQ
        obtain ⟨hQT, hnr⟩ := Finset.mem_filter.mp h1
        rcases triEdges_profile π (hT.card_eq_three Q hQT) with ⟨hrb, _⟩ | ⟨_, h2⟩
        · exact absurd hrb hnr
        · rcases h2 with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
          · exact h
          · exact absurd h hne2
          · exact h
          · exact h
      rw [h0, add_zero]
      trans ∑ _Q ∈ T.filter (fun Q => ¬ IsRainbow π Q ∧
          (∑ e ∈ triEdges Q, if e.map π = s(0, 2) then 1 else 0) = 2), 2
      · rw [Finset.filter_filter]
        exact Finset.sum_congr rfl fun Q hQ => (Finset.mem_filter.mp hQ).2.2
      · simp [b, mul_comm]
  have hcw12 : crossWeight X.lineGraph π 1 2 = r + 2 * c := by
    rw [hcw_sum 1 2]
    rw [← Finset.sum_filter_add_sum_filter_not T (fun Q => IsRainbow π Q)]
    congr 1
    · trans ∑ _Q ∈ T.filter (fun Q => IsRainbow π Q), 1
      · refine Finset.sum_congr rfl fun Q hQ => ?_
        obtain ⟨hQT, hrb⟩ := Finset.mem_filter.mp hQ
        rcases triEdges_profile π (hT.card_eq_three Q hQT) with ⟨_, _, _, h12⟩ | ⟨hnr, _⟩
        · exact h12
        · exact absurd hrb hnr
      · simp [r]
    · rw [← Finset.sum_filter_add_sum_filter_not (T.filter (fun Q => ¬ IsRainbow π Q))
        (fun Q => (∑ e ∈ triEdges Q, if e.map π = s(1, 2) then 1 else 0) = 2)]
      have h0 : ∑ Q ∈ (T.filter (fun Q => ¬ IsRainbow π Q)).filter
          (fun Q => ¬ (∑ e ∈ triEdges Q, if e.map π = s(1, 2) then 1 else 0) = 2),
          ∑ e ∈ triEdges Q, (if e.map π = s(1, 2) then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun Q hQ => ?_
        obtain ⟨h1, hne2⟩ := Finset.mem_filter.mp hQ
        obtain ⟨hQT, hnr⟩ := Finset.mem_filter.mp h1
        rcases triEdges_profile π (hT.card_eq_three Q hQT) with ⟨hrb, _⟩ | ⟨_, h2⟩
        · exact absurd hrb hnr
        · rcases h2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
          · exact h
          · exact h
          · exact absurd h hne2
          · exact h
      rw [h0, add_zero]
      trans ∑ _Q ∈ T.filter (fun Q => ¬ IsRainbow π Q ∧
          (∑ e ∈ triEdges Q, if e.map π = s(1, 2) then 1 else 0) = 2), 2
      · rw [Finset.filter_filter]
        exact Finset.sum_congr rfl fun Q hQ => (Finset.mem_filter.mp hQ).2.2
      · simp [c, mul_comm]
  rw [hcw01, hcw02, hcw12]
  exact omega_star_profile_le hn4 hr_le hsum_le

end CapsetPaper.PartII.Random

namespace CapsetPaper.PartII

open Random Colour Clique

/-- **Class-two cubic `L`-bound**, cubic converse of Corollary 8.21(c), and exact `L(Λ(P)) = 64/3`. -/
theorem theorem_cubic_L_bound : Theorem_Cubic_L_Bound := by
  refine ⟨fun W _ _ X _ _ hreg hnc => ?_, fun W _ _ X _ _ hreg => ?_, ?_⟩
  · have hres : 2 ≤ edgeResistance X := by
      have hsub : ∀ v : W, X.degree v ≤ 3 := fun v => (hreg.degree_eq v).le
      rw [← fact_subcubic_resistance W X hsub, ← betaTri_vstarDecomp_eq_vertexResistance X hreg]
      unfold betaTri
      rw [Finset.le_inf'_iff]
      intro π _
      exact cubic_nonRainbow_ge_two X hreg hnc π
    exact ⟨hres, L_lineGraph_cubic_le_of_not_colorable X hreg hnc⟩
  · constructor
    · intro hEq
      by_contra hnc
      have hle := L_lineGraph_cubic_le_of_not_colorable X hreg hnc
      have hpos : 0 < (Fintype.card W : ℝ) := by
        by_contra h0
        have hW0 : Fintype.card W = 0 := by
          have : (Fintype.card W : ℝ) ≤ 0 := not_lt.mp h0
          have : (Fintype.card W : ℝ) = 0 := le_antisymm this (Nat.cast_nonneg _)
          exact_mod_cast this
        have : IsEmpty W := Fintype.card_eq_zero_iff.mp hW0
        have hEmptyE : IsEmpty X.edgeSet := ⟨fun ⟨e, _⟩ => by
          induction e using Sym2.ind with | h a _ => exact isEmptyElim a⟩
        exact hnc ⟨fun e => isEmptyElim e, fun {e} => isEmptyElim e⟩
      have hlt : (3 * (Fintype.card W : ℝ) + 2) ^ 2 / (4 * ((Fintype.card W : ℝ) + 2)) <
          (9 : ℝ) / 4 * (Fintype.card W : ℝ) := by
        rw [div_lt_iff₀ (by linarith)]
        have hge1 : (1 : ℝ) ≤ (Fintype.card W : ℝ) := by
          have : 1 ≤ Fintype.card W := by
            by_contra h; have h0 : Fintype.card W = 0 := by omega
            have : (Fintype.card W : ℝ) = 0 := by exact_mod_cast h0
            linarith
          exact_mod_cast this
        nlinarith
      linarith
    · intro hcol
      rcases Nat.eq_zero_or_pos (Fintype.card W) with hW0 | hWpos
      · have : IsEmpty W := Fintype.card_eq_zero_iff.mp hW0
        have hE : IsEmpty X.edgeSet := ⟨fun ⟨e, _⟩ => by
          induction e using Sym2.ind with | h a _ => exact isEmptyElim a⟩
        have hL0 : L X.lineGraph = 0 := by
          unfold L
          have h0 : ∀ π : X.edgeSet → Fin 3,
              ω (crossWeight X.lineGraph π 0 1) (crossWeight X.lineGraph π 0 2)
                (crossWeight X.lineGraph π 1 2) = 0 := fun π => by
            have hcw : ∀ i j, crossWeight X.lineGraph π i j = 0 := fun i j => by
              unfold crossWeight
              have : X.lineGraph.edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
              simp [this]
            simp [hcw, ω]
          simp [h0]
        rw [hL0, hW0]; norm_num
      · have hline := example_line_classOne W X 3 (by omega) hWpos hreg hcol
        have h9 : (Fintype.card W : ℝ) * (3 : ℕ) ^ 2 / 4 = (9 : ℝ) / 4 * (Fintype.card W : ℝ) := by
          push_cast; ring
        linarith [hline.1, hline.2.1, hline.2.2.1, hline.2.2.2.1, hline.2.2.2.2]
  · intro _
    have hge := (proposition_8_22).2.2
    have hle := L_lineGraph_cubic_le_of_not_colorable petersenGraph petersen_cubic
      petersen_not_3edge_colorable
    have hcard : (Fintype.card (Fin 10) : ℝ) = 10 := by norm_num
    rw [hcard] at hle
    norm_num at hle
    exact le_antisymm hle hge

end CapsetPaper.PartII
