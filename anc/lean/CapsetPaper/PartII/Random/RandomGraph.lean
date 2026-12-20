module

public import CapsetPaper.PartII.Random.Defs
public import CapsetPaper.PartII.Random.McDiarmid
public import CapsetPaper.PartII.Clique.CoverRainbow
public import CapsetPaper.PartII.NegType.Expander

/-!
# Proposition 8.17: Dense Erdős–Rényi random graphs `G(n, p)`

Unconditional proof of the metric/cut concentration theorem and its `τ` consequence under `H_zhou`:
* `Ycount`: for `e = {u, v}` (`u < v`), the number of `(k - 2)`-subsets `S ⊆ Fin n \ {u, v}`
  forming a `k`-clique with `{u, v}` minus edge `e`.
* `bernExp_Ycount`: `E[Y_e] = C(n - 2, k - 2) * p ^ (C(k, 2) - 1)`.
* `Ycount_bounded_diff` and `sum_sq_diff_le`: coordinate flip bounds giving `∑ c_f² ≤ 3 n^(2k-5)`.
* `kappaM_le_of_clique_counts`: deterministic fractional clique cover via `lemma_8_16` giving
  `κ_m(G) ≤ (1/2 + η) |E|` whenever every edge lies in `[(1-ε)μ, (1+ε)μ]` `k`-cliques.
* `proposition_8_17` and `proposition_8_17_tau_of`: McDiarmid's inequality + union bound over all
  `C(n, 2)` pairs + squeeze to `1`.
-/

@[expose] public section

namespace CapsetPaper.PartII.Random

open Finset Filter Topology CapsetPaper CapsetPaper.PartII CapsetPaper.PartII.Clique
open CapsetPaper.PartII.NegType

universe u

/-! ## Edge pairs and `k`-clique extension counts `Y_e` -/

/-- The `Finset` of `(k - 2)`-subsets of `Fin n \ {e.1.1, e.1.2}`. -/
def extSets (n k : ℕ) (e : EdgePair n) : Finset (Finset (Fin n)) :=
  ((Finset.univ.erase e.1.1).erase e.1.2).powersetCard (k - 2)

/-- The `Finset` of edge pairs in `insert e.1.1 (insert e.1.2 S)` other than `e`. -/
def reqEdges {n : ℕ} (e : EdgePair n) (S : Finset (Fin n)) : Finset (EdgePair n) :=
  Finset.univ.filter fun f : EdgePair n =>
    f ≠ e ∧ f.1.1 ∈ insert e.1.1 (insert e.1.2 S) ∧ f.1.2 ∈ insert e.1.1 (insert e.1.2 S)

/-- Number of `(k - 2)`-sets `S ⊆ Fin n \ {u, v}` such that every pair in `S ∪ {u, v}` other than
`e = {u, v}` is present in `x`. -/
def Ycount (n k : ℕ) (e : EdgePair n) (x : EdgePair n → Bool) : ℝ :=
  ∑ S ∈ extSets n k e, if ∀ f ∈ reqEdges e S, x f = true then (1 : ℝ) else 0

theorem card_extSets (n k : ℕ) (e : EdgePair n) :
    (extSets n k e).card = (n - 2).choose (k - 2) := by
  unfold extSets
  rw [Finset.card_powersetCard]
  have hne : e.1.2 ≠ e.1.1 := ne_of_gt e.2
  have hmem2 : e.1.2 ∈ (Finset.univ : Finset (Fin n)).erase e.1.1 :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  rfl

theorem card_insert_ext {n k : ℕ} (hk : 2 ≤ k) {e : EdgePair n} {S : Finset (Fin n)}
    (hS : S ∈ extSets n k e) :
    (insert e.1.1 (insert e.1.2 S)).card = k := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
  have h1 : e.1.1 ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub h)).2).1 rfl
  have h2 : e.1.2 ∉ S := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
  have h12 : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  rw [Finset.card_insert_of_notMem (by simp [h1, h12]), Finset.card_insert_of_notMem h2, hcard]
  omega

/-- The number of strictly ordered pairs `(a, b)` (`a < b`) in a `Finset` `K ⊆ Fin n` equals
`K.card.choose 2`. -/
theorem card_edgePairs_in {n : ℕ} (K : Finset (Fin n)) :
    (Finset.univ.filter fun f : EdgePair n => f.1.1 ∈ K ∧ f.1.2 ∈ K).card = K.card.choose 2 := by
  have hbij : (Finset.univ.filter fun f : EdgePair n => f.1.1 ∈ K ∧ f.1.2 ∈ K).card =
      (K.powersetCard 2).card := by
    refine Finset.card_bij (fun f _ => ({f.1.1, f.1.2} : Finset (Fin n)))
      (fun f hf => by
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hf
        refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (ne_of_lt f.2)⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption)
      (fun f₁ _ f₂ _ heq => by
        have h1 : f₁.1.1 ∈ ({f₂.1.1, f₂.1.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
        have h2 : f₁.1.2 ∈ ({f₂.1.1, f₂.1.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) (ne_of_lt f₁.2)
        · exact Subtype.ext (Prod.ext h1 h2)
        · exact absurd (lt_trans (h1 ▸ f₁.2) (h2 ▸ f₂.2)) (lt_irrefl _)
        · exact absurd (h1.trans h2.symm) (ne_of_lt f₁.2))
      (fun P hP => by
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hP
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨⟨(a, b), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hsub (by simp), hsub (by simp)⟩, rfl⟩
        · exact ⟨⟨(b, a), hgt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hsub (by simp), hsub (by simp)⟩, by rw [Finset.pair_comm]⟩)
  rw [hbij, Finset.card_powersetCard]

theorem card_reqEdges {n k : ℕ} (hk : 2 ≤ k) {e : EdgePair n} {S : Finset (Fin n)}
    (hS : S ∈ extSets n k e) :
    (reqEdges e S).card = k.choose 2 - 1 := by
  let K := insert e.1.1 (insert e.1.2 S)
  have hK : K.card = k := card_insert_ext hk hS
  have he_mem : e ∈ Finset.univ.filter (fun f : EdgePair n => f.1.1 ∈ K ∧ f.1.2 ∈ K) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [K], by simp [K]⟩
  have hreq : reqEdges e S =
      (Finset.univ.filter (fun f : EdgePair n => f.1.1 ∈ K ∧ f.1.2 ∈ K)).erase e := by
    ext f; simp [reqEdges, K]
  rw [hreq, Finset.card_erase_of_mem he_mem, card_edgePairs_in K, hK]

theorem bernExp_Ycount (n k : ℕ) (hk : 2 ≤ k) (p : ℝ) (e : EdgePair n) :
    bernExp p (Ycount n k e) = ((n - 2).choose (k - 2) : ℝ) * p ^ (k.choose 2 - 1) := by
  unfold Ycount
  rw [bernExp_sum]
  trans ∑ _S ∈ extSets n k e, p ^ (k.choose 2 - 1)
  · refine Finset.sum_congr rfl fun S hS => ?_
    rw [bernExp_prod_indicator, card_reqEdges hk hS]
  · rw [Finset.sum_const, nsmul_eq_mul, card_extSets]

/-! ## Bounded differences for `Ycount` -/

theorem card_powersetCard_mem_le {α : Type*} [DecidableEq α] (A : Finset α) (r : ℕ) (hr : 1 ≤ r)
    (w : α) :
    ((A.powersetCard r).filter (fun S => w ∈ S)).card ≤ A.card ^ (r - 1) := by
  by_cases hw : w ∈ A
  · have hbij : ((A.powersetCard r).filter (fun S => w ∈ S)).card =
        ((A.erase w).powersetCard (r - 1)).card := by
      refine Finset.card_bij (fun S _ => S.erase w)
        (fun S hS => by
          obtain ⟨hSp, hwS⟩ := Finset.mem_filter.mp hS
          obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hSp
          exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase w hsub,
            by rw [Finset.card_erase_of_mem hwS, hcard]⟩)
        (fun S₁ hS₁ S₂ hS₂ heq => by
          have hw1 : w ∈ S₁ := (Finset.mem_filter.mp hS₁).2
          have hw2 : w ∈ S₂ := (Finset.mem_filter.mp hS₂).2
          rw [← Finset.insert_erase hw1, ← Finset.insert_erase hw2, heq])
        (fun T hT => by
          obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
          have hwT : w ∉ T := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
          refine ⟨insert w T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, by simp⟩,
            Finset.erase_insert hwT⟩
          · exact Finset.insert_subset_iff.mpr ⟨hw, Finset.Subset.trans hsub (Finset.erase_subset _ _)⟩
          · rw [Finset.card_insert_of_notMem hwT, hcard]; omega)
    rw [hbij, Finset.card_powersetCard]
    calc (A.erase w).card.choose (r - 1)
        ≤ (A.erase w).card ^ (r - 1) := Nat.choose_le_pow _ _
      _ ≤ A.card ^ (r - 1) := Nat.pow_le_pow_left (Finset.card_le_card (Finset.erase_subset _ _)) _
  · have hemp : (A.powersetCard r).filter (fun S => w ∈ S) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun S hS hwS => hw ((Finset.mem_powersetCard.mp hS).1 hwS)
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

theorem card_powersetCard_mem2_le {α : Type*} [DecidableEq α] (A : Finset α) (r : ℕ) (hr : 2 ≤ r)
    {w₁ w₂ : α} (hne : w₁ ≠ w₂) :
    ((A.powersetCard r).filter (fun S => w₁ ∈ S ∧ w₂ ∈ S)).card ≤ A.card ^ (r - 2) := by
  by_cases hw : w₁ ∈ A ∧ w₂ ∈ A
  · have hbij : ((A.powersetCard r).filter (fun S => w₁ ∈ S ∧ w₂ ∈ S)).card =
        (((A.erase w₁).erase w₂).powersetCard (r - 2)).card := by
      refine Finset.card_bij (fun S _ => (S.erase w₁).erase w₂)
        (fun S hS => by
          obtain ⟨hSp, hw1, hw2⟩ := Finset.mem_filter.mp hS
          obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hSp
          have hw2' : w₂ ∈ S.erase w₁ := Finset.mem_erase.mpr ⟨hne.symm, hw2⟩
          refine Finset.mem_powersetCard.mpr
            ⟨Finset.erase_subset_erase w₂ (Finset.erase_subset_erase w₁ hsub), ?_⟩
          rw [Finset.card_erase_of_mem hw2', Finset.card_erase_of_mem hw1, hcard]
          omega)
        (fun S₁ hS₁ S₂ hS₂ heq => by
          obtain ⟨_, hw1₁, hw2₁⟩ := Finset.mem_filter.mp hS₁
          obtain ⟨_, hw1₂, hw2₂⟩ := Finset.mem_filter.mp hS₂
          have hw2₁' : w₂ ∈ S₁.erase w₁ := Finset.mem_erase.mpr ⟨hne.symm, hw2₁⟩
          have hw2₂' : w₂ ∈ S₂.erase w₁ := Finset.mem_erase.mpr ⟨hne.symm, hw2₂⟩
          have h1 : S₁.erase w₁ = S₂.erase w₁ := by
            rw [← Finset.insert_erase hw2₁', ← Finset.insert_erase hw2₂', heq]
          rw [← Finset.insert_erase hw1₁, ← Finset.insert_erase hw1₂, h1])
        (fun T hT => by
          obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
          have hw2T : w₂ ∉ T := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
          have hw1T : w₁ ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub h)).2).1 rfl
          refine ⟨insert w₁ (insert w₂ T),
            Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, by simp, by simp⟩, ?_⟩
          · refine Finset.insert_subset_iff.mpr ⟨hw.1, Finset.insert_subset_iff.mpr ⟨hw.2, ?_⟩⟩
            exact Finset.Subset.trans hsub
              (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
          · rw [Finset.card_insert_of_notMem (by simp [hw1T, hne]),
              Finset.card_insert_of_notMem hw2T, hcard]; omega
          · rw [Finset.erase_insert (by simp [hw1T, hne]), Finset.erase_insert hw2T])
    rw [hbij, Finset.card_powersetCard]
    calc ((A.erase w₁).erase w₂).card.choose (r - 2)
        ≤ ((A.erase w₁).erase w₂).card ^ (r - 2) := Nat.choose_le_pow _ _
      _ ≤ A.card ^ (r - 2) := Nat.pow_le_pow_left
          (Finset.card_le_card (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))) _
  · have hemp : (A.powersetCard r).filter (fun S => w₁ ∈ S ∧ w₂ ∈ S) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun S hS ⟨h1, h2⟩ =>
        hw ⟨(Finset.mem_powersetCard.mp hS).1 h1, (Finset.mem_powersetCard.mp hS).1 h2⟩
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

/-- Coordinate flip bound `c_f` for `Ycount n k e`. -/
def diffBound (n k : ℕ) (e f : EdgePair n) : ℝ :=
  if f = e then 0
  else if f.1.1 = e.1.1 ∨ f.1.1 = e.1.2 ∨ f.1.2 = e.1.1 ∨ f.1.2 = e.1.2 then
    (n : ℝ) ^ (k - 3)
  else if k = 3 then 0
  else (n : ℝ) ^ (k - 4)

theorem Ycount_bounded_diff (n k : ℕ) (hk : 3 ≤ k) (e : EdgePair n)
    (x : EdgePair n → Bool) (f : EdgePair n) :
    |Ycount n k e (Function.update x f true) - Ycount n k e (Function.update x f false)| ≤
      diffBound n k e f := by
  have hdiff : Ycount n k e (Function.update x f true) - Ycount n k e (Function.update x f false) =
      ∑ S ∈ (extSets n k e).filter (fun S => f ∈ reqEdges e S),
        ((if ∀ g ∈ reqEdges e S, Function.update x f true g = true then (1 : ℝ) else 0) -
         (if ∀ g ∈ reqEdges e S, Function.update x f false g = true then (1 : ℝ) else 0)) := by
    unfold Ycount
    rw [← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not (extSets n k e) (fun S => f ∈ reqEdges e S)]
    have h0 : ∑ S ∈ (extSets n k e).filter (fun S => f ∉ reqEdges e S),
        ((if ∀ g ∈ reqEdges e S, Function.update x f true g = true then (1 : ℝ) else 0) -
         (if ∀ g ∈ reqEdges e S, Function.update x f false g = true then (1 : ℝ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hfnot : f ∉ reqEdges e S := (Finset.mem_filter.mp hS).2
      have heq : (∀ g ∈ reqEdges e S, Function.update x f true g = true) ↔
          (∀ g ∈ reqEdges e S, Function.update x f false g = true) :=
        ⟨fun h g hg => by
          have hne : g ≠ f := fun heq => hfnot (heq ▸ hg)
          have := h g hg; simp [Function.update, hne] at this ⊢; exact this,
         fun h g hg => by
          have hne : g ≠ f := fun heq => hfnot (heq ▸ hg)
          have := h g hg; simp [Function.update, hne] at this ⊢; exact this⟩
      by_cases h : ∀ g ∈ reqEdges e S, Function.update x f true g = true
      · rw [ite_eq_left h, ite_eq_left (heq.mp h), sub_self]
      · rw [ite_eq_right h, ite_eq_right (mt heq.mpr h), sub_self]
    rw [h0, add_zero]
  rw [hdiff]
  have habs_le : |∑ S ∈ (extSets n k e).filter (fun S => f ∈ reqEdges e S),
        ((if ∀ g ∈ reqEdges e S, Function.update x f true g = true then (1 : ℝ) else 0) -
         (if ∀ g ∈ reqEdges e S, Function.update x f false g = true then (1 : ℝ) else 0))| ≤
      (((extSets n k e).filter (fun S => f ∈ reqEdges e S)).card : ℝ) := by
    calc |∑ S ∈ (extSets n k e).filter (fun S => f ∈ reqEdges e S), _|
        ≤ ∑ S ∈ (extSets n k e).filter (fun S => f ∈ reqEdges e S),
            |(if ∀ g ∈ reqEdges e S, Function.update x f true g = true then (1 : ℝ) else 0) -
             (if ∀ g ∈ reqEdges e S, Function.update x f false g = true then (1 : ℝ) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S ∈ (extSets n k e).filter (fun S => f ∈ reqEdges e S), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = (((extSets n k e).filter (fun S => f ∈ reqEdges e S)).card : ℝ) := by simp
  refine le_trans habs_le ?_
  unfold diffBound
  by_cases hfe : f = e
  · rw [ite_eq_left hfe]
    have hemp : (extSets n k e).filter (fun S => f ∈ reqEdges e S) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun S _ hf => (Finset.mem_filter.mp hf).2.1 hfe
    rw [hemp, Finset.card_empty, Nat.cast_zero]
  · rw [ite_eq_right hfe]
    let A : Finset (Fin n) := (Finset.univ.erase e.1.1).erase e.1.2
    have hA_le : A.card ≤ n := le_trans (Finset.card_le_univ A) (by simp)
    by_cases hinc : f.1.1 = e.1.1 ∨ f.1.1 = e.1.2 ∨ f.1.2 = e.1.1 ∨ f.1.2 = e.1.2
    · rw [ite_eq_left hinc]
      -- Pick the endpoint `w` of `f` outside `{e.1.1, e.1.2}`
      have hw_ex : ∃ w : Fin n, (w = f.1.1 ∨ w = f.1.2) ∧ w ≠ e.1.1 ∧ w ≠ e.1.2 := by
        have hfne : f.1.1 ≠ f.1.2 := ne_of_lt f.2
        rcases hinc with h1 | h1 | h1 | h1
        · refine ⟨f.1.2, Or.inr rfl, h1 ▸ hfne.symm, fun h2 => hfe (Subtype.ext (Prod.ext h1 h2))⟩
        · refine ⟨f.1.2, Or.inr rfl, fun h2 => ?_, h1 ▸ hfne.symm⟩
          exact absurd (lt_trans (h1 ▸ f.2) (h2 ▸ e.2)) (lt_irrefl _)
        · refine ⟨f.1.1, Or.inl rfl, h1 ▸ hfne, fun h2 => ?_⟩
          exact absurd (lt_trans (h2 ▸ f.2) (h1 ▸ e.2)) (lt_irrefl _)
        · refine ⟨f.1.1, Or.inl rfl, fun h2 => hfe (Subtype.ext (Prod.ext h2 h1)), h1 ▸ hfne⟩
      obtain ⟨w, hw_end, hw1, hw2⟩ := hw_ex
      have hsub : (extSets n k e).filter (fun S => f ∈ reqEdges e S) ⊆
          (A.powersetCard (k - 2)).filter (fun S => w ∈ S) := by
        intro S hS
        obtain ⟨hSe, hfreq⟩ := Finset.mem_filter.mp hS
        obtain ⟨_, _, h1, h2⟩ := Finset.mem_filter.mp hfreq
        refine Finset.mem_filter.mpr ⟨hSe, ?_⟩
        have hw_ins : w ∈ insert e.1.1 (insert e.1.2 S) := by
          rcases hw_end with rfl | rfl <;> assumption
        simp only [Finset.mem_insert, hw1, hw2, false_or] at hw_ins
        exact hw_ins
      have hnat : ((extSets n k e).filter (fun S => f ∈ reqEdges e S)).card ≤ n ^ (k - 3) :=
        calc ((extSets n k e).filter (fun S => f ∈ reqEdges e S)).card
            ≤ ((A.powersetCard (k - 2)).filter (fun S => w ∈ S)).card := Finset.card_le_card hsub
          _ ≤ A.card ^ ((k - 2) - 1) := card_powersetCard_mem_le A (k - 2) (by omega) w
          _ ≤ n ^ (k - 3) := by
              rw [show k - 2 - 1 = k - 3 by omega]
              exact Nat.pow_le_pow_left hA_le _
      exact_mod_cast hnat
    · rw [ite_eq_right hinc]
      push Not at hinc
      obtain ⟨h11, h12, h21, h22⟩ := hinc
      have hsub : (extSets n k e).filter (fun S => f ∈ reqEdges e S) ⊆
          (A.powersetCard (k - 2)).filter (fun S => f.1.1 ∈ S ∧ f.1.2 ∈ S) := by
        intro S hS
        obtain ⟨hSe, hfreq⟩ := Finset.mem_filter.mp hS
        obtain ⟨_, _, h1, h2⟩ := Finset.mem_filter.mp hfreq
        simp only [Finset.mem_insert, h11, h12, h21, h22, false_or] at h1 h2
        exact Finset.mem_filter.mpr ⟨hSe, h1, h2⟩
      by_cases hk3 : k = 3
      · rw [ite_eq_left hk3]
        have hemp : (A.powersetCard (k - 2)).filter (fun S => f.1.1 ∈ S ∧ f.1.2 ∈ S) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun S hS ⟨h1, h2⟩ => by
            have hcard : S.card = 1 := by rw [(Finset.mem_powersetCard.mp hS).2, hk3]
            have hge2 : 2 ≤ S.card := by
              have hpair : ({f.1.1, f.1.2} : Finset (Fin n)) ⊆ S :=
                Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩
              have := Finset.card_le_card hpair
              rwa [Finset.card_pair (ne_of_lt f.2)] at this
            omega
        have hemp' : (extSets n k e).filter (fun S => f ∈ reqEdges e S) = ∅ :=
          Finset.subset_empty.mp (hemp ▸ hsub)
        rw [hemp', Finset.card_empty, Nat.cast_zero]
      · rw [ite_eq_right hk3]
        have hk4 : 4 ≤ k := by omega
        have hnat : ((extSets n k e).filter (fun S => f ∈ reqEdges e S)).card ≤ n ^ (k - 4) :=
          calc ((extSets n k e).filter (fun S => f ∈ reqEdges e S)).card
              ≤ ((A.powersetCard (k - 2)).filter (fun S => f.1.1 ∈ S ∧ f.1.2 ∈ S)).card :=
                Finset.card_le_card hsub
            _ ≤ A.card ^ ((k - 2) - 2) :=
                card_powersetCard_mem2_le A (k - 2) (by omega) (ne_of_lt f.2)
            _ ≤ n ^ (k - 4) := by
                rw [show k - 2 - 2 = k - 4 by omega]
                exact Nat.pow_le_pow_left hA_le _
        exact_mod_cast hnat

theorem card_edgePair_le (n : ℕ) : Fintype.card (EdgePair n) ≤ n ^ 2 := by
  have hinj : Function.Injective (Subtype.val : EdgePair n → Fin n × Fin n) := Subtype.val_injective
  have hle := Fintype.card_le_of_injective _ hinj
  simpa [sq] using hle

theorem sum_sq_diffBound_le {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) (e : EdgePair n) :
    ∑ f : EdgePair n, (diffBound n k e f) ^ 2 ≤ 3 * (n : ℝ) ^ (2 * k - 5) := by
  let P_inc : EdgePair n → Prop := fun f =>
    f.1.1 = e.1.1 ∨ f.1.1 = e.1.2 ∨ f.1.2 = e.1.1 ∨ f.1.2 = e.1.2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P_inc]
  -- Part 1: incident pairs (`≤ 2 * n`)
  have hcard_inc : (Finset.univ.filter P_inc).card ≤ 2 * n := by
    -- Inject `f` into `Bool × Fin n`: `(false, other)` if `e.1.1 ∈ f`, `(true, other)` if `e.1.2 ∈ f`
    let g : EdgePair n → Bool × Fin n := fun f =>
      if f.1.1 = e.1.1 then (false, f.1.2)
      else if f.1.2 = e.1.1 then (false, f.1.1)
      else if f.1.1 = e.1.2 then (true, f.1.2)
      else (true, f.1.1)
    have hginj : Set.InjOn g (Finset.univ.filter P_inc : Set (EdgePair n)) := by
      intro f₁ hf₁ f₂ hf₂ heq
      have h1 : P_inc f₁ := (Finset.mem_filter.mp hf₁).2
      have h2 : P_inc f₂ := (Finset.mem_filter.mp hf₂).2
      have hpair : ∀ f : EdgePair n, P_inc f →
          ({f.1.1, f.1.2} : Finset (Fin n)) = {cond (g f).1 e.1.2 e.1.1, (g f).2} := by
        intro f hf
        dsimp only [g]
        by_cases ha : f.1.1 = e.1.1
        · rw [ite_eq_left ha]; simp [ha]
        · rw [ite_eq_right ha]
          by_cases hb : f.1.2 = e.1.1
          · rw [ite_eq_left hb]; simp [hb, Finset.pair_comm]
          · rw [ite_eq_right hb]
            by_cases hc : f.1.1 = e.1.2
            · rw [ite_eq_left hc]; simp [hc]
            · rw [ite_eq_right hc]
              have hd : f.1.2 = e.1.2 := by
                rcases hf with h | h | h | h
                · exact absurd h ha
                · exact absurd h hc
                · exact absurd h hb
                · exact h
              simp [hd, Finset.pair_comm]
      have hset : ({f₁.1.1, f₁.1.2} : Finset (Fin n)) = {f₂.1.1, f₂.1.2} := by
        rw [hpair f₁ h1, hpair f₂ h2, heq]
      have hm1 : f₁.1.1 ∈ ({f₂.1.1, f₂.1.2} : Finset (Fin n)) := hset ▸ by simp
      have hm2 : f₁.1.2 ∈ ({f₂.1.1, f₂.1.2} : Finset (Fin n)) := hset ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with a1 | a1 <;> rcases hm2 with a2 | a2
      · exact absurd (a1.trans a2.symm) (ne_of_lt f₁.2)
      · exact Subtype.ext (Prod.ext a1 a2)
      · exact absurd (lt_trans (a1 ▸ f₁.2) (a2 ▸ f₂.2)) (lt_irrefl _)
      · exact absurd (a1.trans a2.symm) (ne_of_lt f₁.2)
    calc (Finset.univ.filter P_inc).card
        = ((Finset.univ.filter P_inc).image g).card := (Finset.card_image_of_injOn hginj).symm
      _ ≤ Fintype.card (Bool × Fin n) := Finset.card_le_univ _
      _ = 2 * n := by simp
  have hpart1 : ∑ f ∈ Finset.univ.filter P_inc, (diffBound n k e f) ^ 2 ≤
      2 * (n : ℝ) ^ (2 * k - 5) := by
    calc ∑ f ∈ Finset.univ.filter P_inc, (diffBound n k e f) ^ 2
        ≤ ∑ _f ∈ Finset.univ.filter P_inc, ((n : ℝ) ^ (k - 3)) ^ 2 :=
          Finset.sum_le_sum fun f hf => by
            unfold diffBound
            have hP : P_inc f := (Finset.mem_filter.mp hf).2
            by_cases hfe : f = e
            · rw [ite_eq_left hfe, zero_pow (by norm_num)]; exact sq_nonneg _
            · rw [ite_eq_right hfe, ite_eq_left hP]
      _ = ((Finset.univ.filter P_inc).card : ℝ) * ((n : ℝ) ^ (k - 3)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (n : ℝ)) * ((n : ℝ) ^ (k - 3)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_inc) (sq_nonneg _)
      _ = 2 * (n : ℝ) ^ (2 * k - 5) := by
          rw [← pow_mul, mul_assoc, ← pow_succ']
          congr 2; omega
  have hpart2 : ∑ f ∈ Finset.univ.filter (fun f => ¬ P_inc f), (diffBound n k e f) ^ 2 ≤
      (n : ℝ) ^ (2 * k - 5) := by
    by_cases hk3 : k = 3
    · have h0 : ∑ f ∈ Finset.univ.filter (fun f => ¬ P_inc f), (diffBound n k e f) ^ 2 = 0 :=
        Finset.sum_eq_zero fun f hf => by
          have hnot : ¬ P_inc f := (Finset.mem_filter.mp hf).2
          unfold diffBound
          by_cases hfe : f = e
          · rw [ite_eq_left hfe]; norm_num
          · rw [ite_eq_right hfe, ite_eq_right hnot, ite_eq_left hk3]; norm_num
      rw [h0]; positivity
    · have hk4 : 4 ≤ k := by omega
      have hcard_all : (Finset.univ.filter (fun f => ¬ P_inc f)).card ≤ n ^ 2 :=
        le_trans (Finset.card_le_univ _) (card_edgePair_le n)
      calc ∑ f ∈ Finset.univ.filter (fun f => ¬ P_inc f), (diffBound n k e f) ^ 2
          ≤ ∑ _f ∈ Finset.univ.filter (fun f => ¬ P_inc f), ((n : ℝ) ^ (k - 4)) ^ 2 :=
            Finset.sum_le_sum fun f hf => by
              have hnot : ¬ P_inc f := (Finset.mem_filter.mp hf).2
              unfold diffBound
              by_cases hfe : f = e
              · rw [ite_eq_left hfe, zero_pow (by norm_num)]; exact sq_nonneg _
              · rw [ite_eq_right hfe, ite_eq_right hnot, ite_eq_right hk3]
        _ = ((Finset.univ.filter (fun f => ¬ P_inc f)).card : ℝ) * ((n : ℝ) ^ (k - 4)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℝ) ^ 2) * ((n : ℝ) ^ (k - 4)) ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_all) (sq_nonneg _)
        _ = (n : ℝ) ^ (2 * k - 6) := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
        _ ≤ (n : ℝ) ^ (2 * k - 5) := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            exact pow_le_pow_right₀ hn1 (by omega)
  linarith

/-! ## Deterministic fractional clique-cover bound on the good event -/

theorem kappaM_le_of_clique_counts {n k : ℕ} (hk : 3 ≤ k) {μ ε η : ℝ}
    (hμ : 0 < μ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hparam : (k : ℝ) / (2 * ((k : ℝ) - 1)) * ((1 + ε) / (1 - ε)) ≤ 1 / 2 + η)
    (x : EdgePair n → Bool)
    (hgood : ∀ e : EdgePair n, (1 - ε) * μ ≤ Ycount n k e x ∧ Ycount n k e x ≤ (1 + ε) * μ) :
    kappaM (graphOfBool x) ≤ (1 / 2 + η) * ((graphOfBool x).edgeFinset.card : ℝ) := by
  classical
  let G := graphOfBool x
  have hden_pos : 0 < (1 - ε) * μ := mul_pos (by linarith) hμ
  -- For any edge `e = ⟨(u, v), huv⟩` with `x e = true`, `Ycount n k e x` equals the number of
  -- `k`-cliques of `G` containing both `u` and `v`
  have hY_eq_cliques : ∀ e : EdgePair n, x e = true →
      Ycount n k e x =
        ((Finset.univ.filter fun K : Finset (Fin n) =>
            G.IsNClique k K ∧ e.1.1 ∈ K ∧ e.1.2 ∈ K).card : ℝ) := by
    intro e hxe
    unfold Ycount
    have hcard_eq : ((extSets n k e).filter (fun S => ∀ f ∈ reqEdges e S, x f = true)).card =
        (Finset.univ.filter fun K : Finset (Fin n) =>
          G.IsNClique k K ∧ e.1.1 ∈ K ∧ e.1.2 ∈ K).card := by
      refine Finset.card_bij (fun S _ => insert e.1.1 (insert e.1.2 S))
        (fun S hS => by
          obtain ⟨hSe, hreq⟩ := Finset.mem_filter.mp hS
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, card_insert_ext (by omega) hSe⟩,
            by simp, by simp⟩
          intro a ha b hb hab
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · have hpair : (⟨(a, b), hlt⟩ : EdgePair n) = e ∨ ⟨(a, b), hlt⟩ ∈ reqEdges e S := by
              by_cases h : (⟨(a, b), hlt⟩ : EdgePair n) = e
              · exact Or.inl h
              · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, ha, hb⟩)
            have hxb : x ⟨(a, b), hlt⟩ = true := by
              rcases hpair with rfl | hmem
              · exact hxe
              · exact hreq _ hmem
            change (if h1 : a < b then x ⟨(a, b), h1⟩ = true else _)
            rw [dite_eq_left hlt]; exact hxb
          · have hpair : (⟨(b, a), hgt⟩ : EdgePair n) = e ∨ ⟨(b, a), hgt⟩ ∈ reqEdges e S := by
              by_cases h : (⟨(b, a), hgt⟩ : EdgePair n) = e
              · exact Or.inl h
              · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hb, ha⟩)
            have hxb : x ⟨(b, a), hgt⟩ = true := by
              rcases hpair with rfl | hmem
              · exact hxe
              · exact hreq _ hmem
            have hnot : ¬ a < b := not_lt_of_gt hgt
            change (if h1 : a < b then _ else if h2 : b < a then x ⟨(b, a), h2⟩ = true else False)
            rw [dite_eq_right hnot, dite_eq_left hgt]; exact hxb)
        (fun S₁ hS₁ S₂ hS₂ heq => by
          have hsub1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁).1).1
          have hsub2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₂).1).1
          have h11 : e.1.1 ∉ S₁ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub1 h)).2).1 rfl
          have h12 : e.1.2 ∉ S₁ := fun h => (Finset.mem_erase.mp (hsub1 h)).1 rfl
          have h21 : e.1.1 ∉ S₂ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub2 h)).2).1 rfl
          have h22 : e.1.2 ∉ S₂ := fun h => (Finset.mem_erase.mp (hsub2 h)).1 rfl
          have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
          have h1 := congrArg (fun T => (T.erase e.1.1).erase e.1.2) heq
          rwa [Finset.erase_insert (by simp [h11, hne]), Finset.erase_insert h12,
            Finset.erase_insert (by simp [h21, hne]), Finset.erase_insert h22] at h1)
        (fun K hK => by
          obtain ⟨_, ⟨hcl, hKcard⟩, huK, hvK⟩ := Finset.mem_filter.mp hK
          let S := (K.erase e.1.1).erase e.1.2
          have hvK' : e.1.2 ∈ K.erase e.1.1 := Finset.mem_erase.mpr ⟨(ne_of_lt e.2).symm, hvK⟩
          have hS_ins : insert e.1.1 (insert e.1.2 S) = K := by
            dsimp only [S]
            rw [Finset.insert_erase hvK', Finset.insert_erase huK]
          have hSe : S ∈ extSets n k e := by
            refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
            · exact Finset.erase_subset_erase e.1.2 (Finset.erase_subset_erase e.1.1 (Finset.subset_univ K))
            · dsimp only [S]; rw [Finset.card_erase_of_mem hvK', Finset.card_erase_of_mem huK, hKcard]; omega
          refine ⟨S, Finset.mem_filter.mpr ⟨hSe, fun f hf => ?_⟩, hS_ins⟩
          obtain ⟨_, _, hf1, hf2⟩ := Finset.mem_filter.mp hf
          rw [hS_ins] at hf1 hf2
          have hadj : G.Adj f.1.1 f.1.2 := hcl hf1 hf2 (ne_of_lt f.2)
          change (if h1 : f.1.1 < f.1.2 then x ⟨(f.1.1, f.1.2), h1⟩ = true else _) at hadj
          rw [dite_eq_left f.2] at hadj
          exact hadj)
    rw [← hcard_eq, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  let w : Finset (Fin n) → ℝ := fun K => if G.IsNClique k K then 1 / ((1 - ε) * μ) else 0
  have hcov : IsFracCliqueCover G w := by
    refine ⟨fun K => by dsimp only [w]; split_ifs; exact div_nonneg zero_le_one hden_pos.le; exact le_rfl,
      fun K hne => by
        dsimp only [w] at hne
        by_cases h : G.IsNClique k K
        · exact h.1
        · exact absurd (ite_eq_right h) hne,
      fun u v huv => ?_⟩
    have hlt_or : u < v ∨ v < u := lt_or_gt_of_ne huv.ne
    let e : EdgePair n := if h : u < v then ⟨(u, v), h⟩ else ⟨(v, u), hlt_or.resolve_left h⟩
    have hxe : x e = true := by
      dsimp only [e]
      split_ifs with h
      · change (if h1 : u < v then x ⟨(u, v), h1⟩ = true else _) at huv
        rwa [dite_eq_left h] at huv
      · have hv : v < u := hlt_or.resolve_left h
        change (if h1 : u < v then _ else if h2 : v < u then x ⟨(v, u), h2⟩ = true else False) at huv
        rwa [dite_eq_right h, dite_eq_left hv] at huv
    have hfilt_eq : Finset.univ.filter (fun K : Finset (Fin n) => G.IsNClique k K ∧ u ∈ K ∧ v ∈ K) =
        Finset.univ.filter (fun K : Finset (Fin n) => G.IsNClique k K ∧ e.1.1 ∈ K ∧ e.1.2 ∈ K) := by
      ext K; dsimp only [e]; split_ifs <;> simp [and_comm]
    have hsum_eq : (∑ K ∈ Finset.univ.filter (fun K : Finset (Fin n) => u ∈ K ∧ v ∈ K), w K) =
        Ycount n k e x / ((1 - ε) * μ) := by
      rw [hY_eq_cliques e hxe, ← hfilt_eq]
      have h1 : (∑ K ∈ Finset.univ.filter (fun K : Finset (Fin n) => u ∈ K ∧ v ∈ K), w K) =
          ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin n) => G.IsNClique k K ∧ u ∈ K ∧ v ∈ K),
            (1 / ((1 - ε) * μ)) := by
        dsimp only [w]
        rw [← Finset.sum_filter, Finset.filter_filter]
        congr 1; ext K; simp [and_comm]
      rw [h1, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsum_eq, one_le_div hden_pos]
    exact (hgood e).1
  -- Double count pairs `(K, e)` with `K` a `k`-clique and `e ∈ G.edgeFinset`, `e ⊆ K`
  let kCliques : Finset (Finset (Fin n)) := Finset.univ.filter (fun K => G.IsNClique k K)
  have hdouble : (k.choose 2 : ℝ) * (kCliques.card : ℝ) ≤ (1 + ε) * μ * (G.edgeFinset.card : ℝ) := by
    have hnat : k.choose 2 * kCliques.card =
        ∑ e ∈ G.edgeFinset,
          (kCliques.filter (fun K => ∀ z ∈ e, z ∈ K)).card := by
      have hL : k.choose 2 * kCliques.card =
          ∑ K ∈ kCliques, (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ K)).card := by
        trans ∑ _K ∈ kCliques, k.choose 2
        · rw [Finset.sum_const, smul_eq_mul, mul_comm]
        · refine Finset.sum_congr rfl fun K hK => ?_
          obtain ⟨hcl, hKcard⟩ := (Finset.mem_filter.mp hK).2
          have hn2 : 2 ≤ n := by
            have hle := Finset.card_le_univ K
            rw [hKcard, Fintype.card_fin] at hle; omega
          let f0 : EdgePair n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
          have hbij : (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ K)).card =
              (Finset.univ.filter (fun f : EdgePair n => f.1.1 ∈ K ∧ f.1.2 ∈ K)).card := by
            refine Finset.card_bij
              (fun e _ =>
                if h : ∃ f : EdgePair n, e = s(f.1.1, f.1.2) then Classical.choose h else f0)
              (fun e he => by
                obtain ⟨heG, hsub⟩ := Finset.mem_filter.mp he
                induction e using Sym2.ind with
                | h a b =>
                  have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
                  have hab : a ≠ b := hadj.ne
                  have hex : ∃ f : EdgePair n, s(a, b) = s(f.1.1, f.1.2) := by
                    rcases lt_or_gt_of_ne hab with hlt | hgt
                    · exact ⟨⟨(a, b), hlt⟩, rfl⟩
                    · exact ⟨⟨(b, a), hgt⟩, Sym2.eq_swap⟩
                  rw [dite_eq_left hex]
                  set f' := Classical.choose hex
                  have hsp : s(a, b) = s(f'.1.1, f'.1.2) := Classical.choose_spec hex
                  have hm1 : f'.1.1 ∈ s(a, b) := by rw [hsp]; simp
                  have hm2 : f'.1.2 ∈ s(a, b) := by rw [hsp]; simp
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub _ hm1, hsub _ hm2⟩)
              (fun e₁ he₁ e₂ he₂ heq => by
                have hex : ∀ e ∈ G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ K),
                    ∃ f : EdgePair n, e = s(f.1.1, f.1.2) := fun e he => by
                  obtain ⟨heG, _⟩ := Finset.mem_filter.mp he
                  induction e using Sym2.ind with
                  | h a b =>
                    have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
                    have hab : a ≠ b := hadj.ne
                    rcases lt_or_gt_of_ne hab with hlt | hgt
                    · exact ⟨⟨(a, b), hlt⟩, rfl⟩
                    · exact ⟨⟨(b, a), hgt⟩, Sym2.eq_swap⟩
                have h1 := hex e₁ he₁
                have h2 := hex e₂ he₂
                rw [dite_eq_left h1, dite_eq_left h2] at heq
                rw [Classical.choose_spec h1, Classical.choose_spec h2, heq])
              (fun f hf => by
                obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hf
                have hadj : G.Adj f.1.1 f.1.2 :=
                  hcl (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) (ne_of_lt f.2)
                refine ⟨s(f.1.1, f.1.2), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj,
                  fun z hz => by simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption⟩, ?_⟩
                have hex : ∃ f' : EdgePair n, s(f.1.1, f.1.2) = s(f'.1.1, f'.1.2) := ⟨f, rfl⟩
                rw [dite_eq_left hex]
                set f' := Classical.choose hex
                have hsp : s(f.1.1, f.1.2) = s(f'.1.1, f'.1.2) := Classical.choose_spec hex
                rw [Sym2.eq_iff] at hsp
                rcases hsp with ⟨a1, a2⟩ | ⟨a1, a2⟩
                · exact Subtype.ext (Prod.ext a1.symm a2.symm)
                · exact absurd (lt_trans (a1 ▸ f.2) (a2 ▸ f'.2)) (lt_irrefl _))
          rw [hbij, card_edgePairs_in K, hKcard]
      rw [hL]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    have hR : (k.choose 2 : ℝ) * (kCliques.card : ℝ) =
        ∑ e ∈ G.edgeFinset, ((kCliques.filter (fun K => ∀ z ∈ e, z ∈ K)).card : ℝ) := by
      exact_mod_cast hnat
    rw [hR]
    calc ∑ e ∈ G.edgeFinset, ((kCliques.filter (fun K => ∀ z ∈ e, z ∈ K)).card : ℝ)
        ≤ ∑ _e ∈ G.edgeFinset, (1 + ε) * μ := by
          refine Finset.sum_le_sum fun e he => ?_
          induction e using Sym2.ind with
          | h u v =>
            have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
            have hlt_or : u < v ∨ v < u := lt_or_gt_of_ne huv.ne
            let ep : EdgePair n := if h : u < v then ⟨(u, v), h⟩ else ⟨(v, u), hlt_or.resolve_left h⟩
            have hxep : x ep = true := by
              dsimp only [ep]
              split_ifs with h
              · change (if h1 : u < v then x ⟨(u, v), h1⟩ = true else _) at huv
                rwa [dite_eq_left h] at huv
              · have hv : v < u := hlt_or.resolve_left h
                change (if h1 : u < v then _ else if h2 : v < u then x ⟨(v, u), h2⟩ = true else False) at huv
                rwa [dite_eq_right h, dite_eq_left hv] at huv
            have hfilt_eq : kCliques.filter (fun K => ∀ z ∈ s(u, v), z ∈ K) =
                Finset.univ.filter (fun K : Finset (Fin n) =>
                  G.IsNClique k K ∧ ep.1.1 ∈ K ∧ ep.1.2 ∈ K) := by
              ext K; dsimp only [kCliques, ep]; split_ifs <;> simp [and_comm, and_assoc]
            rw [hfilt_eq, ← hY_eq_cliques ep hxep]
            exact (hgood ep).2
      _ = (1 + ε) * μ * (G.edgeFinset.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hL16 := (lemma_8_16 (Fin n) G w hcov).2
  have hsum_w : (∑ K : Finset (Fin n), w K * (K.card : ℝ) ^ 2 / 4) =
      (kCliques.card : ℝ) * ((k : ℝ) ^ 2 / (4 * ((1 - ε) * μ))) := by
    dsimp only [w]
    have hterm : ∀ K : Finset (Fin n),
        (if G.IsNClique k K then 1 / ((1 - ε) * μ) else 0) * (K.card : ℝ) ^ 2 / 4 =
          if G.IsNClique k K then (K.card : ℝ) ^ 2 / (4 * ((1 - ε) * μ)) else 0 := fun K => by
      by_cases h : G.IsNClique k K
      · rw [ite_eq_left h, ite_eq_left h]; field_simp [hden_pos.ne']
      · rw [ite_eq_right h, ite_eq_right h]; ring
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    trans ∑ _K ∈ kCliques, (k : ℝ) ^ 2 / (4 * ((1 - ε) * μ))
    · refine Finset.sum_congr rfl fun K hK => ?_
      have hKcard : K.card = k := (Finset.mem_filter.mp hK).2.2
      rw [hKcard]
    · rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_w] at hL16
  have hchoose_pos : (0 : ℝ) < (k.choose 2 : ℝ) := by
    have : 0 < k.choose 2 := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hchoose_eq : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have hnat : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    have hR : 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hk1] at hR; linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hstep : (kCliques.card : ℝ) * ((k : ℝ) ^ 2 / (4 * ((1 - ε) * μ))) ≤
      (k : ℝ) / (2 * ((k : ℝ) - 1)) * ((1 + ε) / (1 - ε)) * (G.edgeFinset.card : ℝ) := by
    have h1 : (kCliques.card : ℝ) ≤ (1 + ε) * μ * (G.edgeFinset.card : ℝ) / (k.choose 2 : ℝ) :=
      (le_div_iff₀' hchoose_pos).mpr hdouble
    calc (kCliques.card : ℝ) * ((k : ℝ) ^ 2 / (4 * ((1 - ε) * μ)))
        ≤ ((1 + ε) * μ * (G.edgeFinset.card : ℝ) / (k.choose 2 : ℝ)) *
            ((k : ℝ) ^ 2 / (4 * ((1 - ε) * μ))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (k : ℝ) / (2 * ((k : ℝ) - 1)) * ((1 + ε) / (1 - ε)) * (G.edgeFinset.card : ℝ) := by
          rw [hchoose_eq]
          field_simp [hμ.ne', (show (1 : ℝ) - ε ≠ 0 by linarith), hk_pos.ne', hk1_pos.ne']
          ring
  exact le_trans hL16 (le_trans hstep (mul_le_mul_of_nonneg_right hparam (Nat.cast_nonneg _)))

/-! ## Asymptotic lower bound on `μ_n` and Proposition 8.17 -/

theorem choose_ge_pow_div {n r : ℕ} (hn : 2 * r + 2 ≤ n) :
    ((n : ℝ) / 2) ^ r / (r.factorial : ℝ) ≤ ((n - 2).choose r : ℝ) := by
  have hdesc : (n - 2).descFactorial r = r.factorial * (n - 2).choose r :=
    Nat.descFactorial_eq_factorial_mul_choose (n - 2) r
  have hprod : ((n : ℝ) / 2) ^ r ≤ ((n - 2).descFactorial r : ℝ) := by
    have haux : ∀ j : ℕ, j ≤ r → ((n : ℝ) / 2) ^ j ≤ ((n - 2).descFactorial j : ℝ) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
        have hfac : (n : ℝ) / 2 ≤ ((n - 2 - j : ℕ) : ℝ) := by
          have hnat : n ≤ 2 * (n - 2 - j) := by omega
          have hR : (n : ℝ) ≤ 2 * ((n - 2 - j : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        have hih := ih (by omega)
        calc ((n : ℝ) / 2) ^ j * ((n : ℝ) / 2)
            ≤ ((n - 2).descFactorial j : ℝ) * ((n - 2 - j : ℕ) : ℝ) :=
              mul_le_mul hih hfac (by positivity) (Nat.cast_nonneg _)
          _ = ((n - 2 - j : ℕ) : ℝ) * ((n - 2).descFactorial j : ℝ) := mul_comm _ _
    exact haux r le_rfl
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  rw [div_le_iff₀' hfac_pos]
  have hdescR : ((n - 2).descFactorial r : ℝ) = (r.factorial : ℝ) * ((n - 2).choose r : ℝ) := by
    exact_mod_cast hdesc
  linarith

theorem exp_neg_mul_le_div {c : ℝ} (hc : 0 < c) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 * Real.exp (-c * (n : ℝ)) ≤ 6 / (c ^ 3 * (n : ℝ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcn : 0 < c * (n : ℝ) := mul_pos hc hnpos
  -- Elementary bound `x^3 / 6 ≤ exp x` for `x ≥ 0` from `Real.sum_le_exp_of_nonneg`
  have hcube : (c * (n : ℝ)) ^ 3 / 6 ≤ Real.exp (c * (n : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg hcn.le 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one] at hsum
    have hfac3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac3] at hsum
    have h1 : 0 ≤ (c * (n : ℝ)) ^ 2 / 2 := by positivity
    linarith
  have hmul : (n : ℝ) ^ 2 * Real.exp (-c * (n : ℝ)) * (c ^ 3 * (n : ℝ)) ≤ 6 := by
    have h1 : Real.exp (-c * (n : ℝ)) * Real.exp (c * (n : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    have h2 : (c * (n : ℝ)) ^ 3 / 6 * Real.exp (-c * (n : ℝ)) ≤ 1 := by
      calc (c * (n : ℝ)) ^ 3 / 6 * Real.exp (-c * (n : ℝ))
          ≤ Real.exp (c * (n : ℝ)) * Real.exp (-c * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcube (Real.exp_pos _).le
        _ = 1 := by rw [mul_comm, h1]
    have h3 : (n : ℝ) ^ 2 * Real.exp (-c * (n : ℝ)) * (c ^ 3 * (n : ℝ)) =
        6 * ((c * (n : ℝ)) ^ 3 / 6 * Real.exp (-c * (n : ℝ))) := by ring
    linarith
  exact (le_div_iff₀ (by positivity)).mpr hmul

theorem erProb_eq_one_sub_compl (n : ℕ) (p : ℝ) (P : SimpleGraph (Fin n) → Prop) :
    erProb n p P = 1 - erProb n p (fun G => ¬ P G) := by
  classical
  have hsum : erProb n p P + erProb n p (fun G => ¬ P G) = 1 := by
    unfold erProb erWeight
    rw [← Finset.sum_add_distrib]
    trans ∑ x : EdgePair n → Bool, bernWeight p x
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : P (graphOfBool x)
      · rw [ite_eq_left h, ite_eq_right (not_not.mpr h), add_zero]; rfl
      · rw [ite_eq_right h, ite_eq_left h, zero_add]; rfl
    · exact sum_bernWeight p
  linarith

theorem erProb_le_one (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : SimpleGraph (Fin n) → Prop) : erProb n p P ≤ 1 := by
  classical
  unfold erProb erWeight
  calc (∑ x : EdgePair n → Bool, if P (graphOfBool x) then bernWeight p x else 0)
      ≤ ∑ x : EdgePair n → Bool, bernWeight p x :=
        Finset.sum_le_sum fun x _ => by split_ifs; exact le_rfl; exact bernWeight_nonneg hp0 hp1 x
    _ = 1 := sum_bernWeight p

theorem erProb_mono (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {P Q : SimpleGraph (Fin n) → Prop} (h : ∀ G, P G → Q G) :
    erProb n p P ≤ erProb n p Q := by
  classical
  unfold erProb erWeight
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hp : P (graphOfBool x)
  · simp [hp, h _ hp]
  · simp only [hp, ↓reduceIte]; split_ifs; exact bernWeight_nonneg hp0 hp1 x; exact le_rfl

end CapsetPaper.PartII.Random

namespace CapsetPaper.PartII

open Random Filter Topology NegType

universe u

/-- **Proposition 8.17** (metric and cut concentration for dense `G(n, p)`). -/
theorem proposition_8_17 : Proposition_8_17 := by
  intro p η hp0 hp1 hη
  -- Choose `k ≥ 3` and `ε ∈ (0, 1/2)` with `(k / (2(k-1))) * ((1+ε)/(1-ε)) ≤ 1/2 + η`
  let k : ℕ := max 3 (Nat.ceil (1 / η) + 2)
  have hk3 : 3 ≤ k := le_max_left _ _
  have hk_step : (k : ℝ) / (2 * ((k : ℝ) - 1)) ≤ 1 / 2 + η / 2 := by
    have hk1_ge : 1 / η ≤ (k : ℝ) - 1 := by
      have hceil : 1 / η ≤ (Nat.ceil (1 / η) : ℝ) := Nat.le_ceil _
      have hnat : Nat.ceil (1 / η) + 2 ≤ k := le_max_right _ _
      have hR : (Nat.ceil (1 / η) : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hnat
      linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := lt_of_lt_of_le (by positivity) hk1_ge
    have hinv : 1 / ((k : ℝ) - 1) ≤ η := by
      rw [div_le_iff₀ hk1_pos]
      have := (div_le_iff₀ hη).mp hk1_ge
      linarith
    have hid : (k : ℝ) / (2 * ((k : ℝ) - 1)) = 1 / 2 + 1 / (2 * ((k : ℝ) - 1)) := by
      field_simp [hk1_pos.ne']; ring
    rw [hid]
    have h2 : 1 / (2 * ((k : ℝ) - 1)) = (1 / ((k : ℝ) - 1)) / 2 := by
      field_simp [hk1_pos.ne']
    linarith
  let ε : ℝ := min (1 / 4) (η / 8)
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_le : ε ≤ 1 / 4 := min_le_left _ _
  have hε1 : ε < 1 := by linarith
  have hparam : (k : ℝ) / (2 * ((k : ℝ) - 1)) * ((1 + ε) / (1 - ε)) ≤ 1 / 2 + η := by
    have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hk_le1 : (k : ℝ) / (2 * ((k : ℝ) - 1)) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have hfrac : (1 + ε) / (1 - ε) ≤ 1 + 4 * ε := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h4ε : 4 * ε ≤ η / 2 := by have := min_le_right (1 / 4 : ℝ) (η / 8); linarith
    have h1 : (k : ℝ) / (2 * ((k : ℝ) - 1)) * ((1 + ε) / (1 - ε)) ≤
        (k : ℝ) / (2 * ((k : ℝ) - 1)) * (1 + 4 * ε) :=
      mul_le_mul_of_nonneg_left hfrac (by positivity)
    nlinarith
  -- Constant `c' > 0` for `μ_n ≥ c' * n^(k - 2)` and `c₀ > 0` for McDiarmid exponent
  let c' : ℝ := p ^ (k.choose 2 - 1) / (2 ^ (k - 2) * ((k - 2).factorial : ℝ))
  have hc'_pos : 0 < c' := by
    have hfac : (0 : ℝ) < ((k - 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k - 2)
    positivity
  let c₀ : ℝ := 2 * (ε * c') ^ 2 / 3
  have hc₀_pos : 0 < c₀ := by positivity
  -- Upper bound on complementary probability for `n ≥ 2 * k`
  let err : ℕ → ℝ := fun n => (1 - p) ^ n + 12 / (c₀ ^ 3 * (n : ℝ))
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 - p) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    have h2 : Tendsto (fun n : ℕ => 12 / (c₀ ^ 3 * (n : ℝ))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hmul := hinv.const_mul (12 / c₀ ^ 3)
      simp only [mul_zero] at hmul
      refine hmul.congr fun n => ?_
      ring
    simpa [err] using h1.add h2
  have h1_sub : Tendsto (fun n : ℕ => 1 - err n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub herr_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1_sub tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 * k)] with n hn
    have hn1 : 1 ≤ n := by omega
    have hn3 : 3 ≤ n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    let μ : ℝ := ((n - 2).choose (k - 2) : ℝ) * p ^ (k.choose 2 - 1)
    have hμ_ge : c' * (n : ℝ) ^ (k - 2) ≤ μ := by
      have hch := choose_ge_pow_div (n := n) (r := k - 2) (by omega)
      have hpow : ((n : ℝ) / 2) ^ (k - 2) / ((k - 2).factorial : ℝ) * p ^ (k.choose 2 - 1) =
          c' * (n : ℝ) ^ (k - 2) := by
        dsimp only [c']; rw [div_pow]; ring
      rw [← hpow]
      exact mul_le_mul_of_nonneg_right hch (by positivity)
    have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ_ge
    -- Show `erProb n p (¬ target) ≤ err n`
    let targetG : SimpleGraph (Fin n) → Prop := fun G =>
      let _ : DecidableRel G.Adj := Classical.decRel _
      0 < G.edgeFinset.card ∧
      (G.edgeFinset.card : ℝ) / 2 ≤ (maxcut G : ℝ) ∧
      kappaM G ≤ (1 / 2 + η) * (G.edgeFinset.card : ℝ)
    change 1 - err n ≤ erProb n p targetG
    rw [erProb_eq_one_sub_compl]
    suffices hbad : erProb n p (fun G => ¬ targetG G) ≤ err n by
      linarith
    classical
    unfold erProb erWeight
    have hpoint : ∀ x : EdgePair n → Bool,
        (if ¬ targetG (graphOfBool x) then bernWeight p x else 0) ≤
        (if (∀ e : EdgePair n, x e = false) then bernWeight p x else 0) +
          ∑ e : EdgePair n, if ε * μ < |Ycount n k e x - μ| then bernWeight p x else 0 := by
      intro x
      have hw := bernWeight_nonneg hp0.le hp1.le x
      by_cases hfail : ¬ targetG (graphOfBool x)
      · rw [ite_eq_left hfail]
        by_cases hempty : ∀ e : EdgePair n, x e = false
        · rw [ite_eq_left hempty]
          have hnn : 0 ≤ ∑ e : EdgePair n, if ε * μ < |Ycount n k e x - μ| then bernWeight p x else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs; exact hw; exact le_rfl
          linarith
        · rw [ite_eq_right hempty, zero_add]
          push Not at hempty
          obtain ⟨e₀, he₀⟩ := hempty
          have he₀t : x e₀ = true := by cases h : x e₀ <;> simp_all
          have hEpos : 0 < (graphOfBool x).edgeFinset.card := by
            refine Finset.card_pos.mpr ⟨s(e₀.1.1, e₀.1.2), SimpleGraph.mem_edgeFinset.mpr ?_⟩
            change (if h1 : e₀.1.1 < e₀.1.2 then x ⟨(e₀.1.1, e₀.1.2), h1⟩ = true else _)
            rw [dite_eq_left e₀.2]; exact he₀t
          have hbad_e : ∃ e : EdgePair n, ε * μ < |Ycount n k e x - μ| := by
            by_contra hall; push Not at hall
            apply hfail
            have hgood : ∀ e : EdgePair n, (1 - ε) * μ ≤ Ycount n k e x ∧ Ycount n k e x ≤ (1 + ε) * μ := by
              intro e
              have hle := abs_le.mp (hall e)
              exact ⟨by linarith, by linarith⟩
            have hkm := kappaM_le_of_clique_counts hk3 hμ_pos hε0 hε1 hparam x hgood
            have hmc := half_edges_le_maxcut (graphOfBool x)
            refine ⟨?_, ?_, ?_⟩
            · convert hEpos
            · convert hmc
            · convert hkm
          obtain ⟨e₁, he₁⟩ := hbad_e
          have hsingle : (if ε * μ < |Ycount n k e₁ x - μ| then bernWeight p x else 0) ≤
              ∑ e : EdgePair n, if ε * μ < |Ycount n k e x - μ| then bernWeight p x else 0 :=
            Finset.single_le_sum
              (f := fun e : EdgePair n => if ε * μ < |Ycount n k e x - μ| then bernWeight p x else 0)
              (fun _ _ => by split_ifs; exact hw; exact le_rfl) (Finset.mem_univ e₁)
          rwa [ite_eq_left he₁] at hsingle
      · rw [ite_eq_right hfail]
        exact add_nonneg (by split_ifs; exact hw; exact le_rfl)
          (Finset.sum_nonneg fun _ _ => by split_ifs; exact hw; exact le_rfl)
    have hsum_le : (∑ x : EdgePair n → Bool, if ¬ targetG (graphOfBool x) then bernWeight p x else 0) ≤
        (∑ x : EdgePair n → Bool, if (∀ e : EdgePair n, x e = false) then bernWeight p x else 0) +
          ∑ e : EdgePair n, ∑ x : EdgePair n → Bool,
            if ε * μ < |Ycount n k e x - μ| then bernWeight p x else 0 := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => hpoint x
    have hL_le : (∑ x : EdgePair n → Bool,
          @ite ℝ (¬ targetG (graphOfBool x)) (Classical.propDecidable _)
            (∏ e : EdgePair n, if x e = true then p else 1 - p) 0) ≤
        ∑ x : EdgePair n → Bool, if ¬ targetG (graphOfBool x) then bernWeight p x else 0 := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases h : ¬ targetG (graphOfBool x)
      · rw [ite_eq_left h, ite_eq_left h]; rfl
      · rw [ite_eq_right h, ite_eq_right h]
    dsimp only
    refine le_trans (le_trans hL_le hsum_le) ?_
    dsimp only [err]
    refine add_le_add ?_ ?_
    · have heq : (∑ x : EdgePair n → Bool,
          if (∀ e : EdgePair n, x e = false) then bernWeight p x else 0) =
          (1 - p) ^ Fintype.card (EdgePair n) := by
        have honly : ∀ x : EdgePair n → Bool,
            (∀ e : EdgePair n, x e = false) ↔ x = fun _ => false :=
          fun _ => ⟨fun h => funext h, fun h e => by rw [h]⟩
        simp_rw [honly]
        rw [Finset.sum_ite_eq']
        simp [bernWeight, Finset.prod_const]
      rw [heq]
      have hcard_ge : n ≤ Fintype.card (EdgePair n) := by
        have hcard := card_edgePairs_in (Finset.univ : Finset (Fin n))
        have hfilt : (Finset.univ.filter fun f : EdgePair n =>
            f.1.1 ∈ (Finset.univ : Finset (Fin n)) ∧ f.1.2 ∈ Finset.univ) = Finset.univ := by
          ext f; simp
        rw [hfilt, Finset.card_univ, Finset.card_univ, Fintype.card_fin] at hcard
        rw [hcard, Nat.choose_two_right]
        have h2 : 2 ≤ n - 1 := by omega
        have : 2 * n ≤ n * (n - 1) := by nlinarith
        omega
      exact pow_le_pow_of_le_one (by linarith) (by linarith) hcard_ge
    · have heach : ∀ e : EdgePair n,
          (∑ x : EdgePair n → Bool, if ε * μ < |Ycount n k e x - μ| then bernWeight p x else 0) ≤
            2 * Real.exp (-c₀ * (n : ℝ)) := by
        intro e
        have hE := bernExp_Ycount n k (by omega) p e
        have hSpos : (0 : ℝ) < 3 * (n : ℝ) ^ (2 * k - 5) := by positivity
        have hSge := sum_sq_diffBound_le hn1 hk3 e
        have hmc := mcdiarmid_two_sided hp0.le hp1.le (Ycount n k e) (diffBound n k e)
          (Ycount_bounded_diff n k hk3 e) hSpos hSge (by positivity : 0 ≤ ε * μ)
        rw [hE] at hmc
        refine le_trans hmc (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
        have hnum : (ε * c') ^ 2 * ((n : ℝ) ^ (k - 2)) ^ 2 ≤ (ε * μ) ^ 2 := by
          have h1 : ε * c' * (n : ℝ) ^ (k - 2) ≤ ε * μ := by nlinarith
          have h2 := pow_le_pow_left₀ (by positivity) h1 2
          calc (ε * c') ^ 2 * ((n : ℝ) ^ (k - 2)) ^ 2
              = (ε * c' * (n : ℝ) ^ (k - 2)) ^ 2 := by ring
            _ ≤ (ε * μ) ^ 2 := h2
        have hpow_eq : ((n : ℝ) ^ (k - 2)) ^ 2 = (n : ℝ) ^ (2 * k - 5) * (n : ℝ) := by
          rw [← pow_mul, ← pow_succ]; congr 1; omega
        rw [hpow_eq] at hnum
        rw [div_le_iff₀ hSpos]
        have hrhs : -c₀ * (n : ℝ) * (3 * (n : ℝ) ^ (2 * k - 5)) =
            -2 * ((ε * c') ^ 2 * ((n : ℝ) ^ (2 * k - 5) * (n : ℝ))) := by
          dsimp only [c₀]; ring
        linarith
      calc (∑ e : EdgePair n, ∑ x : EdgePair n → Bool,
              if ε * μ < |Ycount n k e x - μ| then bernWeight p x else 0)
          ≤ ∑ _e : EdgePair n, 2 * Real.exp (-c₀ * (n : ℝ)) :=
            Finset.sum_le_sum fun e _ => heach e
        _ = (Fintype.card (EdgePair n) : ℝ) * (2 * Real.exp (-c₀ * (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ((n : ℝ) ^ 2) * (2 * Real.exp (-c₀ * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_edgePair_le n) (by positivity)
        _ = 2 * ((n : ℝ) ^ 2 * Real.exp (-c₀ * (n : ℝ))) := by ring
        _ ≤ 2 * (6 / (c₀ ^ 3 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (exp_neg_mul_le_div hc₀_pos n hn1) (by norm_num)
        _ = 12 / (c₀ ^ 3 * (n : ℝ)) := by ring
  · filter_upwards with n
    exact erProb_le_one n hp0.le hp1.le _

/-- **Proposition 8.17 (`τ` consequence)** from package 2.4's `Proposition_8_4`. -/
theorem proposition_8_17_tau_of (h84 : Proposition_8_4.{u}) : Proposition_8_17_tau.{u} := by
  intro K _ hZ p η hp0 hp1 hη
  have hbase := proposition_8_17 p η hp0 hp1 hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbase tendsto_const_nhds ?_ ?_
  · filter_upwards with n
    refine erProb_mono n hp0.le hp1.le fun G hG => ?_
    let _ : DecidableRel G.Adj := Classical.decRel _
    obtain ⟨hEpos, hmc, hkm⟩ := hG
    have hEposR : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by exact_mod_cast hEpos
    have hmc_tau : (maxcut G : ℝ) ≤ tau K G := maxcut_le_tau_direct K G
    have htau_km : tau K G ≤ kappaM G := h84.2 K hZ (Fin n) G
    have hmc_pos : (0 : ℝ) < (maxcut G : ℝ) := by linarith
    have hratio1 : |tau K G / (G.edgeFinset.card : ℝ) - 1 / 2| ≤ η := by
      rw [abs_le]
      have hlo : (1 / 2 : ℝ) ≤ tau K G / (G.edgeFinset.card : ℝ) := by
        rw [le_div_iff₀ hEposR]; linarith
      have hhi : tau K G / (G.edgeFinset.card : ℝ) ≤ 1 / 2 + η := by
        rw [div_le_iff₀ hEposR]; linarith
      exact ⟨by linarith, by linarith⟩
    have hratio2 : |tau K G / (maxcut G : ℝ) - 1| ≤ 2 * η := by
      rw [abs_le]
      have hlo : 1 ≤ tau K G / (maxcut G : ℝ) := (one_le_div hmc_pos).mpr hmc_tau
      have hhi : tau K G / (maxcut G : ℝ) ≤ 1 + 2 * η := by
        rw [div_le_iff₀ hmc_pos]
        have h1 : (1 / 2 + η) * (G.edgeFinset.card : ℝ) =
            (1 + 2 * η) * ((G.edgeFinset.card : ℝ) / 2) := by ring
        have h2 : (1 + 2 * η) * ((G.edgeFinset.card : ℝ) / 2) ≤ (1 + 2 * η) * (maxcut G : ℝ) :=
          mul_le_mul_of_nonneg_left hmc (by linarith)
        linarith
      exact ⟨by linarith, by linarith⟩
    exact ⟨hEpos, hmc, hmc_tau, htau_km, hkm, hratio1, hratio2⟩
  · filter_upwards with n
    exact erProb_le_one n hp0.le hp1.le _

end CapsetPaper.PartII
