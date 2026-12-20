module

public import CapsetPaper.PartIII.Stars.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Lemma 9.12: proof

The construction of the proof of Lemma 9.12 over index types: words of length `t + |J(P)|` are
functions on `J(P) ⊕ Fin t`, and `fillP t P` puts their letters at the stars of `P` and after it,
giving a word on `Fin d ⊕ Fin t`. `α` of a strong power depends only on the number of coordinates
(`indepNum_spow_congr`). Images of maximum independent sets under `fillP` for the members of a
compatible family are pairwise separated, which gives `a_{t+d} ≥ ∑_P a_{t+|J(P)|}`
(`lem912_sum`) and, grouped by the number of stars, the recursion (`lem912_rec`). From the
recursion, `a_m ≥ β r^m` for a positive root `r` and some `β > 0`, hence `Θ ≥ r`
(`theta_ge_of_rec`). `root_exists_unique` is the existence and uniqueness of the positive root.
-/

@[expose] public section

namespace CapsetPaper.Shannon

open SimpleGraph Finset Filter

/-- The strong power of `G` with coordinates indexed by an arbitrary type `ι`. -/
def spow {V : Type*} (ι : Type*) (G : SimpleGraph V) : SimpleGraph (ι → V) where
  Adj x y := x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i)
  symm := ⟨fun _ _ ⟨hne, h⟩ =>
    ⟨hne.symm, fun i => (h i).elim (fun e => Or.inl e.symm) (fun a => Or.inr a.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem strongPow_eq_spow {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    strongPow G d = spow (Fin d) G := rfl

/-! ## Separation in `C̄_q` -/

/-- Letters of `Z_q` are separated if they differ by `±n`, `n = q / 2`. -/
def SepL {q : ℕ} (a b : ZMod q) : Prop :=
  a - b = ((half q : ℕ) : ZMod q) ∨ a - b = -((half q : ℕ) : ZMod q)

theorem half_two_mul_add_one (n : ℕ) : half (2 * n + 1) = n := by
  unfold half
  omega

theorem half_ne_zero {n : ℕ} (hn : 1 ≤ n) : ((half (2 * n + 1) : ℕ) : ZMod (2 * n + 1)) ≠ 0 := by
  rw [half_two_mul_add_one]
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd (by omega) h
  omega

theorem SepL.ne {n : ℕ} (hn : 1 ≤ n) {a b : ZMod (2 * n + 1)} (h : SepL a b) : a ≠ b := by
  intro hab
  subst hab
  rw [SepL, sub_self] at h
  rcases h with h | h
  · exact half_ne_zero hn h.symm
  · exact half_ne_zero hn (neg_eq_zero.mp h.symm)

theorem SepL.symm {q : ℕ} {a b : ZMod q} (h : SepL a b) : SepL b a := by
  unfold SepL at *
  rcases h with h | h
  · right
    rw [← neg_sub, h]
  · left
    rw [← neg_sub, h, neg_neg]

/-- Distinct non-adjacent letters of `C̄_q` are exactly the separated ones. -/
theorem cbar_sep_iff {n : ℕ} (hn : 1 ≤ n) (a b : ZMod (2 * n + 1)) :
    (a ≠ b ∧ ¬ (Cbar (2 * n + 1)).Adj a b) ↔ SepL a b := by
  have key : (Cq (2 * n + 1)).Adj a b ↔ SepL a b := by
    unfold Cq SepL
    rw [circulantGraph_adj]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, h | h⟩
      · exact h
      · rcases h with h | h
        · right
          rw [← neg_sub, h]
        · left
          rw [← neg_sub, h, neg_neg]
    · intro h
      exact ⟨SepL.ne hn h, Or.inl h⟩
  unfold Cbar
  rw [compl_adj]
  constructor
  · rintro ⟨hne, hnot⟩
    exact key.mp (by
      by_contra hc
      exact hnot ⟨hne, hc⟩)
  · intro h
    exact ⟨SepL.ne hn h, fun hc => hc.2 (key.mpr h)⟩

/-- Independent sets of strong powers of `C̄_q` are the pairwise separated sets of words. -/
theorem spow_indep_iff {n : ℕ} (hn : 1 ≤ n) {ι : Type*} (S : Set (ι → ZMod (2 * n + 1))) :
    (spow ι (Cbar (2 * n + 1))).IsIndepSet S ↔
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∃ i, SepL (u i) (v i) := by
  constructor
  · intro h u hu v hv huv
    by_contra hcon
    apply h hu hv huv
    refine ⟨huv, fun i => ?_⟩
    by_cases he : u i = v i
    · exact Or.inl he
    · right
      by_contra hadj
      exact hcon ⟨i, (cbar_sep_iff hn _ _).mp ⟨he, hadj⟩⟩
  · intro h u hu v hv huv hadj
    obtain ⟨i, hi⟩ := h u hu v hv huv
    obtain ⟨hne, hnadj⟩ := (cbar_sep_iff hn _ _).mpr hi
    rcases hadj.2 i with he | ha
    · exact hne he
    · exact hnadj ha

/-! ## `α` depends only on the number of coordinates -/

theorem indepNum_spow_le {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (G : SimpleGraph V) (e : ι ≃ κ) :
    (spow ι G).indepNum ≤ (spow κ G).indepNum := by
  classical
  obtain ⟨s, hs⟩ := (spow ι G).exists_isNIndepSet_indepNum
  let f : (ι → V) → (κ → V) := fun x => x ∘ e.symm
  have hf : Function.Injective f := by
    intro x y hxy
    funext i
    have h := congrFun hxy (e i)
    simpa [f] using h
  have hind : (spow κ G).IsIndepSet ((s.image f : Finset (κ → V)) : Set (κ → V)) := by
    intro u hu v hv huv hadj
    rw [Finset.coe_image] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    have hxy : x ≠ y := fun e' => huv (e' ▸ rfl)
    apply hs.isIndepSet hx hy hxy
    refine ⟨hxy, fun i => ?_⟩
    have h := hadj.2 (e i)
    simpa [f] using h
  calc (spow ι G).indepNum = s.card := hs.card_eq.symm
    _ = (s.image f).card := (Finset.card_image_of_injective s hf).symm
    _ ≤ (spow κ G).indepNum := hind.card_le_indepNum

theorem indepNum_spow_congr {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (G : SimpleGraph V) (e : ι ≃ κ) :
    (spow ι G).indepNum = (spow κ G).indepNum :=
  le_antisymm (indepNum_spow_le G e) (indepNum_spow_le G e.symm)

theorem alphaPow_eq {q : ℕ} [NeZero q] (κ : Type*) [Fintype κ] [DecidableEq κ] {m : ℕ}
    (h : Fintype.card κ = m) : (spow κ (Cbar q)).indepNum = alphaPow q m := by
  unfold alphaPow
  rw [strongPow_eq_spow]
  exact indepNum_spow_congr _ (Fintype.equivFinOfCardEq h)

theorem one_le_alphaPow (q m : ℕ) [NeZero q] : 1 ≤ alphaPow q m := by
  classical
  have h : (strongPow (Cbar q) m).IsIndepSet (({fun _ => 0} : Finset (Fin m → ZMod q)) :
      Set (Fin m → ZMod q)) := by
    rw [Finset.coe_singleton]
    exact Set.pairwise_singleton _ _
  exact h.card_le_indepNum

theorem alphaPow_le_card (q m : ℕ) [NeZero q] : alphaPow q m ≤ q ^ m := by
  classical
  obtain ⟨s, hs⟩ := (strongPow (Cbar q) m).exists_isNIndepSet_indepNum
  unfold alphaPow
  rw [← hs.card_eq]
  calc s.card ≤ Fintype.card (Fin m → ZMod q) := Finset.card_le_univ s
    _ = q ^ m := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-! ## The construction -/

/-- Fill the stars of `P` with the first letters of `w` and append the others. -/
def fillP {q d : ℕ} (t : ℕ) (P : Pattern q d) (w : ↥(stars P) ⊕ Fin t → ZMod q) :
    Fin d ⊕ Fin t → ZMod q
  | Sum.inl i =>
      if h : P i = none then w (Sum.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
      else (P i).getD 0
  | Sum.inr k => w (Sum.inr k)

theorem fillP_inj {q d : ℕ} (t : ℕ) (P : Pattern q d) : Function.Injective (fillP t P) := by
  intro w w' h
  funext x
  rcases x with ⟨i, hi⟩ | k
  · have hPi : P i = none := (Finset.mem_filter.mp hi).2
    have h1 := congrFun h (Sum.inl i)
    simp only [fillP, hPi, ↓reduceDIte] at h1
    exact h1
  · exact congrFun h (Sum.inr k)

theorem fillP_sep {q d : ℕ} (t : ℕ) (P : Pattern q d) {w w' : ↥(stars P) ⊕ Fin t → ZMod q}
    (x : ↥(stars P) ⊕ Fin t) (h : SepL (w x) (w' x)) :
    ∃ y, SepL (fillP t P w y) (fillP t P w' y) := by
  rcases x with ⟨i, hi⟩ | k
  · have hPi : P i = none := (Finset.mem_filter.mp hi).2
    refine ⟨Sum.inl i, ?_⟩
    simp only [fillP, hPi, ↓reduceDIte]
    exact h
  · exact ⟨Sum.inr k, h⟩

theorem fillP_compat {q d : ℕ} (t : ℕ) {P Q : Pattern q d} (hPQ : Compatible P Q)
    (w : ↥(stars P) ⊕ Fin t → ZMod q) (w' : ↥(stars Q) ⊕ Fin t → ZMod q) :
    ∃ y, SepL (fillP t P w y) (fillP t Q w' y) := by
  obtain ⟨i, a, b, ha, hb, hab⟩ := hPQ
  refine ⟨Sum.inl i, ?_⟩
  simp only [fillP, ha, hb, Option.getD_some]
  exact hab

/-- `a_{t+d} ≥ ∑_{P ∈ F} a_{t+|J(P)|}` for a pairwise compatible family `F`. -/
theorem lem912_sum {n : ℕ} (hn : 1 ≤ n) {d : ℕ} (F : Finset (Pattern (2 * n + 1) d))
    (hF : ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Compatible P Q) (t : ℕ) :
    ∑ P ∈ F, alphaPow (2 * n + 1) (t + (stars P).card) ≤ alphaPow (2 * n + 1) (t + d) := by
  classical
  have hS : ∀ P : Pattern (2 * n + 1) d, ∃ S : Finset (↥(stars P) ⊕ Fin t → ZMod (2 * n + 1)),
      (spow (↥(stars P) ⊕ Fin t) (Cbar (2 * n + 1))).IsIndepSet (S : Set _) ∧
        S.card = alphaPow (2 * n + 1) (t + (stars P).card) := by
    intro P
    obtain ⟨S, hS⟩ := (spow (↥(stars P) ⊕ Fin t) (Cbar (2 * n + 1))).exists_isNIndepSet_indepNum
    refine ⟨S, hS.isIndepSet, ?_⟩
    rw [hS.card_eq]
    apply alphaPow_eq
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, Nat.add_comm]
  choose S hSi hSc using hS
  let U : Finset (Fin d ⊕ Fin t → ZMod (2 * n + 1)) := F.biUnion fun P => (S P).image (fillP t P)
  have hdisj : (F : Set (Pattern (2 * n + 1) d)).PairwiseDisjoint
      (fun P => (S P).image (fillP t P)) := by
    intro P hP Q hQ hPQ
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu hu'
    rw [Finset.mem_image] at hu hu'
    obtain ⟨w, -, rfl⟩ := hu
    obtain ⟨w', -, hw'⟩ := hu'
    obtain ⟨y, hy⟩ := fillP_compat t (hF P hP Q hQ hPQ) w w'
    rw [hw'] at hy
    exact SepL.ne hn hy rfl
  have hcard : U.card = ∑ P ∈ F, alphaPow (2 * n + 1) (t + (stars P).card) := by
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.card_image_of_injective _ (fillP_inj t P), hSc P]
  have hind : (spow (Fin d ⊕ Fin t) (Cbar (2 * n + 1))).IsIndepSet (U : Set _) := by
    rw [spow_indep_iff hn]
    intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_biUnion] at hu hv
    obtain ⟨P, hP, hu⟩ := hu
    obtain ⟨Q, hQ, hv⟩ := hv
    rw [Finset.mem_image] at hu hv
    obtain ⟨w, hw, rfl⟩ := hu
    obtain ⟨w', hw', rfl⟩ := hv
    by_cases hPQ : P = Q
    · subst hPQ
      have hww : w ≠ w' := fun e => huv (e ▸ rfl)
      obtain ⟨x, hx⟩ := (spow_indep_iff hn _).mp (hSi P) w hw w' hw' hww
      exact fillP_sep t P x hx
    · exact fillP_compat t (hF P hP Q hQ hPQ) w w'
  rw [← hcard, ← alphaPow_eq (Fin d ⊕ Fin t) (by rw [Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, Nat.add_comm])]
  exact hind.card_le_indepNum

/-- The recursion of Lemma 9.12: `a_{t+d} ≥ ∑_{j<d} c_j a_{t+j}`. -/
theorem lem912_rec {n : ℕ} (hn : 1 ≤ n) {d : ℕ} (F : Finset (Pattern (2 * n + 1) d))
    (hF : ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Compatible P Q) (t : ℕ) :
    ∑ j ∈ Finset.range d, starCount F j * alphaPow (2 * n + 1) (t + j) ≤
      alphaPow (2 * n + 1) (t + d) := by
  classical
  refine le_trans ?_ (lem912_sum hn F hF t)
  have hmaps : ∀ P ∈ F, (stars P).card ∈ Finset.range (d + 1) := by
    intro P _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc (stars P).card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ _
      _ = d := by rw [Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ j ∈ Finset.range d, starCount F j * alphaPow (2 * n + 1) (t + j)
      ≤ ∑ j ∈ Finset.range (d + 1), starCount F j * alphaPow (2 * n + 1) (t + j) :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.le_succ d))
    _ = ∑ j ∈ Finset.range (d + 1), ∑ P ∈ F with (stars P).card = j,
          alphaPow (2 * n + 1) (t + (stars P).card) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_congr rfl (fun P hP => by rw [(Finset.mem_filter.mp hP).2]),
          Finset.sum_const, smul_eq_mul, starCount]

/-! ## From the recursion to the capacity -/

theorem theta_bdd (q : ℕ) [NeZero q] :
    BddAbove (Set.range fun d : ℕ+ =>
      ((strongPow (Cbar q) (d : ℕ)).indepNum : ℝ) ^ ((1 : ℝ) / ((d : ℕ) : ℝ))) := by
  refine ⟨q, ?_⟩
  rintro _ ⟨d, rfl⟩
  have hd : (d : ℕ) ≠ 0 := d.ne_zero
  have h1 : ((strongPow (Cbar q) (d : ℕ)).indepNum : ℝ) ≤ (q : ℝ) ^ (d : ℕ) := by
    exact_mod_cast alphaPow_le_card q d
  calc ((strongPow (Cbar q) (d : ℕ)).indepNum : ℝ) ^ ((1 : ℝ) / ((d : ℕ) : ℝ))
      ≤ ((q : ℝ) ^ (d : ℕ)) ^ ((1 : ℝ) / ((d : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = q := by
        rw [one_div]
        exact Real.pow_rpow_inv_natCast (by positivity) hd

/-- A positive root `r` of `x^d = ∑_{j<d} c_j x^j` for coefficients satisfying the recursion of
Lemma 9.12 gives `Θ(C̄_q) ≥ r`. -/
theorem theta_ge_of_rec {n : ℕ} {d : ℕ} (c : ℕ → ℕ)
    (hrec : ∀ t : ℕ, ∑ j ∈ Finset.range d, c j * alphaPow (2 * n + 1) (t + j) ≤
      alphaPow (2 * n + 1) (t + d))
    (r : ℝ) (hr : 0 < r) (hroot : r ^ d = ∑ j ∈ Finset.range d, (c j : ℝ) * r ^ j) :
    r ≤ shannonCapacity (Cbar (2 * n + 1)) := by
  have hd : d ≠ 0 := by
    rintro rfl
    simp at hroot
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 / (max 1 r) ^ d := ⟨_, rfl⟩
  have hM1 : (1 : ℝ) ≤ max 1 r := le_max_left _ _
  have hMpos : (0 : ℝ) < max 1 r := lt_of_lt_of_le zero_lt_one hM1
  have hβpos : 0 < β := by
    rw [hβ]
    positivity
  have hgrow : ∀ m : ℕ, β * r ^ m ≤ (alphaPow (2 * n + 1) m : ℝ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < d
      · have h1 : (1 : ℝ) ≤ alphaPow (2 * n + 1) m := by exact_mod_cast one_le_alphaPow _ m
        have h2 : r ^ m ≤ (max 1 r) ^ m := pow_le_pow_left₀ hr.le (le_max_right _ _) m
        have h3 : (max 1 r) ^ m ≤ (max 1 r) ^ d := pow_le_pow_right₀ hM1 hm.le
        have h4 : β * r ^ m ≤ 1 := by
          rw [hβ, one_div, inv_mul_le_iff₀ (by positivity), mul_one]
          exact h2.trans h3
        linarith
      · obtain ⟨t, rfl⟩ : ∃ t, m = t + d := ⟨m - d, by omega⟩
        have hrecR : ∑ j ∈ Finset.range d, (c j : ℝ) * (alphaPow (2 * n + 1) (t + j) : ℝ) ≤
            (alphaPow (2 * n + 1) (t + d) : ℝ) := by
          exact_mod_cast hrec t
        have hstep : ∑ j ∈ Finset.range d, (c j : ℝ) * (β * r ^ (t + j)) ≤
            ∑ j ∈ Finset.range d, (c j : ℝ) * (alphaPow (2 * n + 1) (t + j) : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' : t + j < t + d := by
            have := Finset.mem_range.mp hj
            omega
          exact mul_le_mul_of_nonneg_left (ih (t + j) hj') (Nat.cast_nonneg _)
        have hval : ∑ j ∈ Finset.range d, (c j : ℝ) * (β * r ^ (t + j)) = β * r ^ (t + d) := by
          have e1 : ∑ j ∈ Finset.range d, (c j : ℝ) * (β * r ^ (t + j)) =
              β * r ^ t * ∑ j ∈ Finset.range d, (c j : ℝ) * r ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [pow_add]
            ring
          rw [e1, ← hroot, pow_add]
          ring
        linarith
  have hbound : ∀ m : ℕ, 1 ≤ m → β ^ ((1 : ℝ) / (m : ℝ)) * r ≤
      shannonCapacity (Cbar (2 * n + 1)) := by
    intro m hm
    have hm0 : m ≠ 0 := by omega
    have hle := le_ciSup (theta_bdd (2 * n + 1)) ⟨m, by omega⟩
    simp only [PNat.mk_coe] at hle
    refine le_trans ?_ hle
    have h1 : β * r ^ m ≤ ((strongPow (Cbar (2 * n + 1)) m).indepNum : ℝ) := hgrow m
    calc β ^ ((1 : ℝ) / (m : ℝ)) * r = (β * r ^ m) ^ ((1 : ℝ) / (m : ℝ)) := by
          rw [Real.mul_rpow hβpos.le (by positivity), one_div,
            Real.pow_rpow_inv_natCast hr.le hm0]
      _ ≤ ((strongPow (Cbar (2 * n + 1)) m).indepNum : ℝ) ^ ((1 : ℝ) / (m : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hlim : Tendsto (fun m : ℕ => β ^ ((1 : ℝ) / (m : ℝ)) * r) atTop (nhds r) := by
    have h1 : Tendsto (fun m : ℕ => β ^ ((1 : ℝ) / (m : ℝ))) atTop (nhds 1) := by
      have h2 := (Real.continuousAt_const_rpow hβpos.ne').tendsto.comp
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [Real.rpow_zero] at h2
      exact h2
    simpa using h1.mul_const r
  exact le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, fun m hm => hbound m hm⟩)

/-! ## The positive root -/

/-- For nonnegative `c_j` with some `c_{j₀} > 0` (`j₀ < d`), the equation `x^d = ∑_{j<d} c_j x^j`
has exactly one positive root. -/
theorem root_exists_unique (d : ℕ) (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) (j₀ : ℕ) (hj₀ : j₀ < d)
    (hcj : 0 < c j₀) : ∃! r : ℝ, 0 < r ∧ r ^ d = ∑ j ∈ Finset.range d, c j * r ^ j := by
  -- `ψ x = ∑_{j<d} c_j / x^(d-j)` is strictly decreasing on `(0, ∞)`, and a root is `ψ x = 1`.
  have hroot_iff : ∀ x : ℝ, 0 < x → (x ^ d = ∑ j ∈ Finset.range d, c j * x ^ j ↔
      ∑ j ∈ Finset.range d, c j / x ^ (d - j) = 1) := by
    intro x hx
    have hxd : 0 < x ^ d := pow_pos hx d
    have e : ∑ j ∈ Finset.range d, c j / x ^ (d - j) =
        (∑ j ∈ Finset.range d, c j * x ^ j) / x ^ d := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjd : j ≤ d := (Finset.mem_range.mp hj).le
      have hsplit : x ^ d = x ^ j * x ^ (d - j) := by rw [← pow_add, Nat.add_sub_cancel' hjd]
      rw [hsplit]
      field_simp
    rw [e, div_eq_one_iff_eq hxd.ne']
    exact eq_comm
  have hanti : ∀ x y : ℝ, 0 < x → x < y →
      ∑ j ∈ Finset.range d, c j / y ^ (d - j) < ∑ j ∈ Finset.range d, c j / x ^ (d - j) := by
    intro x y hx hxy
    refine Finset.sum_lt_sum (fun j hj => ?_) ⟨j₀, Finset.mem_range.mpr hj₀, ?_⟩
    · have hjd : 0 < d - j := by
        have := Finset.mem_range.mp hj
        omega
      exact div_le_div_of_nonneg_left (hc j) (pow_pos hx _)
        (pow_le_pow_left₀ hx.le hxy.le _)
    · have hjd : d - j₀ ≠ 0 := by omega
      exact div_lt_div_of_pos_left hcj (pow_pos hx _) (pow_lt_pow_left₀ hxy hx.le hjd)
  -- existence by the intermediate value theorem
  let f : ℝ → ℝ := fun x => x ^ d - ∑ j ∈ Finset.range d, c j * x ^ j
  have hfc : Continuous f := by
    refine (continuous_pow d).sub (continuous_finsetSum _ fun j _ => ?_)
    exact continuous_const.mul (continuous_pow j)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = min (1 / 2) (c j₀ / 2) := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact lt_min (by norm_num) (by linarith)
  have ha1 : a < 1 := by
    rw [ha]
    exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hac : a < c j₀ := by
    rw [ha]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hfa : f a < 0 := by
    have hsum : c j₀ * a ^ j₀ ≤ ∑ j ∈ Finset.range d, c j * a ^ j :=
      Finset.single_le_sum (f := fun j => c j * a ^ j)
        (fun j _ => mul_nonneg (hc j) (pow_nonneg ha0.le j)) (Finset.mem_range.mpr hj₀)
    have hpow : a ^ d < c j₀ * a ^ j₀ := by
      have e : a ^ d = a ^ j₀ * a ^ (d - j₀) := by rw [← pow_add, Nat.add_sub_cancel' hj₀.le]
      rw [e, mul_comm (c j₀)]
      apply mul_lt_mul_of_pos_left _ (pow_pos ha0 _)
      calc a ^ (d - j₀) ≤ a ^ 1 := pow_le_pow_of_le_one ha0.le ha1.le (by omega)
        _ = a := pow_one a
        _ < c j₀ := hac
    show a ^ d - ∑ j ∈ Finset.range d, c j * a ^ j < 0
    linarith
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 + ∑ j ∈ Finset.range d, c j := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range d, c j := Finset.sum_nonneg fun j _ => hc j
  have hb1 : 1 ≤ b := by
    rw [hb]
    linarith
  have hfb : 0 < f b := by
    have hd1 : 1 ≤ d := by omega
    have hle : ∑ j ∈ Finset.range d, c j * b ^ j ≤ (∑ j ∈ Finset.range d, c j) * b ^ (d - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j ≤ d - 1 := by
        have := Finset.mem_range.mp hj
        omega
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 hj') (hc j)
    have hbd : b ^ d = b * b ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd1]
    have hpos : 0 < b ^ (d - 1) := pow_pos (by linarith) _
    show 0 < b ^ d - ∑ j ∈ Finset.range d, c j * b ^ j
    have : (∑ j ∈ Finset.range d, c j) * b ^ (d - 1) < b * b ^ (d - 1) := by
      apply mul_lt_mul_of_pos_right _ hpos
      rw [hb]
      linarith
    linarith
  have hab : a ≤ b := by linarith
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Ioo hab hfc.continuousOn ⟨hfa, hfb⟩
  have hr0 : 0 < r := lt_trans ha0 hr.1
  refine ⟨r, ⟨hr0, ?_⟩, ?_⟩
  · have : r ^ d - ∑ j ∈ Finset.range d, c j * r ^ j = 0 := hfr
    linarith
  · rintro s ⟨hs0, hs⟩
    by_contra hsr
    have h1 := (hroot_iff s hs0).mp hs
    have h2 := (hroot_iff r hr0).mp (by
      have : r ^ d - ∑ j ∈ Finset.range d, c j * r ^ j = 0 := hfr
      linarith)
    rcases lt_or_gt_of_ne hsr with h | h
    · have := hanti s r hs0 h
      linarith
    · have := hanti r s hr0 h
      linarith

end CapsetPaper.Shannon
