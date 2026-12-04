module

public import CapsetPaper.PartIII.Proofs.Encoding
public import CapsetPaper.PartIII.Proofs.Correspondence
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Tactic.IntervalCases

/-!
# Part III proofs: `B(4^5)` is not good, from `B45Unsat` (Theorem 9.3)

Given `μ` with Zhu's conditions for `n = 4`, `k = 5`, normalize as in Section 9.5:
* translate the classes so that class `0` has the lexicographically largest count vector
  `(N_1, N_2, N_3)` (equivalently the lexicographically least sorted vector);
* permute the coordinates so that `μ_0` is sorted and, on blocks of equal entries of `μ_0`, the
  values `μ_{e_i, i}` are sorted.
Then some entry of `b45Params` (case `μ_0`, subcase units satisfied) applies, and
`goodboxCnf_sat` makes its formula satisfiable, contradicting `B45Unsat`.
-/

@[expose] public section

namespace CapsetPaper.Shannon

open Finset

/-- Number of coordinates of `w` with value `v`. -/
def nv (w : Fin 5 → ℕ) (v : ℕ) : ℕ := ∑ i, if w i = v then 1 else 0

/-- The count vector `(N_1, N_2, N_3)` as a number (lexicographic order = numeric order). -/
def keyN (w : Fin 5 → ℕ) : ℕ := 36 * nv w 1 + 6 * nv w 2 + nv w 3

lemma nv_le (w : Fin 5 → ℕ) (v : ℕ) : nv w v ≤ 5 := by
  unfold nv
  calc ∑ i : Fin 5, (if w i = v then 1 else 0) ≤ ∑ _i : Fin 5, 1 :=
        sum_le_sum fun i _ => by split_ifs <;> omega
    _ = 5 := by simp

lemma nv_perm (w : Fin 5 → ℕ) (π : Equiv.Perm (Fin 5)) (v : ℕ) :
    nv (fun i => w (π i)) v = nv w v := by
  unfold nv
  exact Fintype.sum_equiv π _ _ (fun _ => rfl)

/-- The unit vector `e_i ∈ {0,1}^5`. -/
abbrev ev (i : Fin 5) : Fin 5 → Fin 2 := Pi.single i 1

def coverageProp : Prop :=
  ∀ s0 : Fin 5, 1 ≤ s0.val →
    ∀ s1 : Fin 5, s0.val ≤ s1.val →
      ∀ s2 : Fin 5, s1.val ≤ s2.val →
        ∀ s3 : Fin 5, s2.val ≤ s3.val →
          ∀ s4 : Fin 5, s3.val ≤ s4.val →
            s4.val = 4 →
            ((⟨"", [s0.val, s1.val, s2.val, s3.val, s4.val], [], ""⟩ : B45Param).case, ([] : List (ℕ × ℕ × ℕ))) ∈ b45Params.map (fun p => (p.case, p.fix)) ∨
            (
              ∀ w0 : Fin 5, 1 ≤ w0.val → (s0.val + w0.val = 4 ∨ s0.val + w0.val = 5) →
                ∀ w1 : Fin 5, 1 ≤ w1.val → (s1.val + w1.val = 4 ∨ s1.val + w1.val = 5) → (s0 = s1 → w0.val ≤ w1.val) →
                  ∀ w2 : Fin 5, 1 ≤ w2.val → (s2.val + w2.val = 4 ∨ s2.val + w2.val = 5) → (s0 = s2 → w0.val ≤ w2.val) → (s1 = s2 → w1.val ≤ w2.val) →
                    ∀ w3 : Fin 5, 1 ≤ w3.val → (s3.val + w3.val = 4 ∨ s3.val + w3.val = 5) → (s0 = s3 → w0.val ≤ w3.val) → (s1 = s3 → w1.val ≤ w3.val) → (s2 = s3 → w2.val ≤ w3.val) →
                      ∀ w4 : Fin 5, 1 ≤ w4.val → (s4.val + w4.val = 4 ∨ s4.val + w4.val = 5) → (s0 = s4 → w0.val ≤ w4.val) → (s1 = s4 → w1.val ≤ w4.val) → (s2 = s4 → w2.val ≤ w4.val) → (s3 = s4 → w3.val ≤ w4.val) →
                        ∀ v : Fin 5, 1 ≤ v.val →
                        ∃ p ∈ b45Params, p.case = [s0.val, s1.val, s2.val, s3.val, s4.val] ∧ ∀ u ∈ p.fix, u = (1, 0, w0.val) ∨ u = (2, 1, w1.val) ∨ u = (4, 2, w2.val) ∨ u = (8, 3, w3.val) ∨ u = (16, 4, w4.val) ∨ u = (16, 0, v.val))


set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxHeartbeats 0 in
theorem coverage_holds : coverageProp := by
  unfold coverageProp
  decide +kernel

/-! ## Normalization -/

theorem normalize_mu {μ : (Fin 5 → Fin 2) → Fin 5 → ℕ} (h : ZhuMu 4 5 μ) :
    ∃ μ2 : (Fin 5 → Fin 2) → Fin 5 → ℕ, ZhuMu 4 5 μ2 ∧
      Monotone (fun i => 8 * μ2 0 i + μ2 (ev i) i) ∧ ∀ c, keyN (μ2 c) ≤ keyN (μ2 0) := by
  classical
  obtain ⟨hr, hI, hII⟩ := h
  -- translation to the class with the largest key
  obtain ⟨cs, -, hcs⟩ := exists_max_image (univ : Finset (Fin 5 → Fin 2)) (fun c => keyN (μ c))
    ⟨0, mem_univ _⟩
  set μ1 : (Fin 5 → Fin 2) → Fin 5 → ℕ := fun c => μ (c + cs) with hμ1
  have h1 : ZhuMu 4 5 μ1 := by
    refine ⟨fun c i => hr _ i, fun c => hI _, fun c d hcd => ?_⟩
    have : c + cs ≠ d + cs := fun h => hcd (add_right_cancel h)
    obtain ⟨i, hi, hs⟩ := hII _ _ this
    exact ⟨i, fun h => hi (by simp [h]), hs⟩
  have hkey1 : ∀ c, keyN (μ1 c) ≤ keyN (μ1 0) := fun c => by
    simp only [hμ1, zero_add]; exact hcs _ (mem_univ _)
  -- the sorting permutation
  set f : Fin 5 → ℕ := fun j => 8 * μ1 0 j + μ1 (ev j) j with hf
  set π := Tuple.sort f with hπ
  set μ2 : (Fin 5 → Fin 2) → Fin 5 → ℕ := fun c i => μ1 (fun j => c (π.symm j)) (π i) with hμ2
  obtain ⟨hr1, hI1, hII1⟩ := h1
  have hev : ∀ i, (fun j => ev i (π.symm j)) = ev (π i) := by
    intro i; funext j
    simp only [ev, Pi.single_apply, Equiv.symm_apply_eq]
  refine ⟨μ2, ⟨fun c i => hr1 _ _, fun c => ?_, fun c d hcd => ?_⟩, ?_, fun c => ?_⟩
  · obtain ⟨j, hj⟩ := hI1 (fun j => c (π.symm j))
    exact ⟨π.symm j, by simp only [hμ2, Equiv.apply_symm_apply]; exact hj⟩
  · have hne : (fun j => c (π.symm j)) ≠ (fun j => d (π.symm j)) := by
      intro h; apply hcd; funext i
      have := congrFun h (π i); simpa using this
    obtain ⟨j, hj, hs⟩ := hII1 _ _ hne
    refine ⟨π.symm j, hj, ?_⟩
    simp only [hμ2, Equiv.apply_symm_apply]; exact hs
  · have hm := Tuple.monotone_sort f
    intro a b hab
    have := hm hab
    simp only [Function.comp, hf] at this
    simp only [hμ2]
    rw [hev a, hev b]
    have e0 : (fun j => (0 : Fin 5 → Fin 2) (π.symm j)) = 0 := by funext j; rfl
    rw [e0]
    exact this
  · have e0 : (fun j => (0 : Fin 5 → Fin 2) (π.symm j)) = 0 := by funext j; rfl
    have hk : ∀ c', keyN (μ2 c') = keyN (μ1 (fun j => c' (π.symm j))) := fun c' => by
      unfold keyN
      simp only [hμ2]
      rw [nv_perm (μ1 (fun j => c' (π.symm j))) π 1, nv_perm (μ1 (fun j => c' (π.symm j))) π 2,
        nv_perm (μ1 (fun j => c' (π.symm j))) π 3]
    rw [hk, hk, e0]
    exact hkey1 _

/-! ## Integer classes -/

/-- The class `c ∈ {0,1}^5` of an integer `c` (binary digits). -/
def clsOf (c : ℕ) : Fin 5 → Fin 2 := fun i => if c.testBit i then 1 else 0

lemma clsOf_inj : ∀ c < 32, ∀ d < 32, clsOf c = clsOf d → c = d := by
  unfold clsOf; decide

lemma clsOf_zero : clsOf 0 = 0 := by unfold clsOf; decide

lemma clsOf_pow : clsOf 1 = ev 0 ∧ clsOf 2 = ev 1 ∧ clsOf 4 = ev 2 ∧ clsOf 8 = ev 3 ∧
    clsOf 16 = ev 4 := by
  unfold clsOf ev; decide

/-! ## The theorem -/

theorem not_good_4_5 (hB : B45Unsat) : ¬ IsGoodBox (cubeSides 4 5) := by
  intro hg
  obtain ⟨μ0, hμ0⟩ := zhuMu_of_good hg
  obtain ⟨μ, hμ, hmono, hkey⟩ := normalize_mu hμ0
  obtain ⟨hr, hI, hII⟩ := hμ
  -- facts about `μ_0` and the unit values
  have hs_mono : ∀ i j : Fin 5, i ≤ j → μ 0 i ≤ μ 0 j := fun i j hij => by
    have := hmono hij
    have := hr 0 i; have := hr 0 j; have := hr (ev i) i; have := hr (ev j) j
    simp only at *; omega
  have hblock : ∀ i j : Fin 5, i ≤ j → μ 0 i = μ 0 j → μ (ev i) i ≤ μ (ev j) j := fun i j hij he => by
    have := hmono hij
    simp only at this; omega
  have hunit : ∀ i : Fin 5, μ 0 i + μ (ev i) i = 4 ∨ μ 0 i + μ (ev i) i = 4 + 1 := by
    intro i
    have hne : (0 : Fin 5 → Fin 2) ≠ ev i := by
      intro h; have := congrFun h i; simp [ev] at this
    obtain ⟨j, hj, hs⟩ := hII 0 (ev i) hne
    have : j = i := by
      by_contra hji; apply hj; simp [ev, Pi.single_apply, hji]
    subst this; exact hs
  have hs4 : μ 0 4 = 4 := by
    obtain ⟨i, hi⟩ := hI 0
    have := hs_mono i 4 (Fin.le_last i)
    have := hr 0 4
    omega
  -- coverage
  have hb : ∀ c i, μ c i < 5 := fun c i => by have := hr c i; omega
  have cov := coverage_holds ⟨μ 0 0, hb _ _⟩ (hr 0 0).1 ⟨μ 0 1, hb _ _⟩ (hs_mono 0 1 (by decide))
    ⟨μ 0 2, hb _ _⟩ (hs_mono 1 2 (by decide)) ⟨μ 0 3, hb _ _⟩ (hs_mono 2 3 (by decide))
    ⟨μ 0 4, hb _ _⟩ (hs_mono 3 4 (by decide)) hs4
  set s : List ℕ := [μ 0 0, μ 0 1, μ 0 2, μ 0 3, μ 0 4] with hsdef
  obtain ⟨p, hp, hcase, hfix⟩ : ∃ p ∈ b45Params, p.case = s ∧
      ∀ u ∈ p.fix, u = (1, 0, μ (ev 0) 0) ∨ u = (2, 1, μ (ev 1) 1) ∨ u = (4, 2, μ (ev 2) 2) ∨
        u = (8, 3, μ (ev 3) 3) ∨ u = (16, 4, μ (ev 4) 4) ∨ u = (16, 0, μ (ev 4) 0) := by
    rcases cov with hdirect | hsub
    · simp only [List.mem_map] at hdirect
      obtain ⟨p, hp, hpe⟩ := hdirect
      simp only [Prod.mk.injEq] at hpe
      exact ⟨p, hp, hpe.1, fun u hu => by rw [hpe.2] at hu; simp at hu⟩
    · have := hsub ⟨μ (ev 0) 0, hb _ _⟩ (hr _ _).1 (hunit 0)
        ⟨μ (ev 1) 1, hb _ _⟩ (hr _ _).1 (hunit 1)
        (fun h => hblock 0 1 (by decide) (congrArg Fin.val h))
        ⟨μ (ev 2) 2, hb _ _⟩ (hr _ _).1 (hunit 2)
        (fun h => hblock 0 2 (by decide) (congrArg Fin.val h))
        (fun h => hblock 1 2 (by decide) (congrArg Fin.val h))
        ⟨μ (ev 3) 3, hb _ _⟩ (hr _ _).1 (hunit 3)
        (fun h => hblock 0 3 (by decide) (congrArg Fin.val h))
        (fun h => hblock 1 3 (by decide) (congrArg Fin.val h))
        (fun h => hblock 2 3 (by decide) (congrArg Fin.val h))
        ⟨μ (ev 4) 4, hb _ _⟩ (hr _ _).1 (hunit 4)
        (fun h => hblock 0 4 (by decide) (congrArg Fin.val h))
        (fun h => hblock 1 4 (by decide) (congrArg Fin.val h))
        (fun h => hblock 2 4 (by decide) (congrArg Fin.val h))
        (fun h => hblock 3 4 (by decide) (congrArg Fin.val h))
        ⟨μ (ev 4) 0, hb _ _⟩ (hr _ _).1
      obtain ⟨p, hp, hpc, hpf⟩ := this
      exact ⟨p, hp, hpc, hpf⟩
  -- the integer form of `μ`
  set μI : ℕ → ℕ → ℕ := fun c i => if h : i < 5 then μ (clsOf c) ⟨i, h⟩ else 1 with hμI
  have hsat : (b45Formula p).Satisfiable := by
    unfold b45Formula
    rw [hcase]
    apply Goodbox.goodboxCnf_sat (n := 4) (k := 5) (μ := μI) (by norm_num)
    · intro c _ i hi; simp only [hμI, dif_pos hi]; exact hr _ _
    · intro c _
      obtain ⟨i, hi⟩ := hI (clsOf c)
      exact ⟨i.val, i.isLt, by simp only [hμI, dif_pos i.isLt]; exact hi⟩
    · intro c d hcd hd
      have hne : clsOf c ≠ clsOf d := fun h => by
        have := clsOf_inj c (by omega) d (by omega) h; omega
      obtain ⟨i, hi, hs⟩ := hII _ _ hne
      refine ⟨i.val, i.isLt, fun h => hi ?_, by simp only [hμI, dif_pos i.isLt]; exact hs⟩
      simp only [clsOf, h]
    · intro i hi
      simp only [hμI, dif_pos hi, clsOf_zero]
      interval_cases i <;> rfl
    · intro v
      calc s.count v ≤ s.length := List.count_le_length
        _ = 5 := rfl
    · intro u hu
      have hbnd : ∀ c i, μ c i ≤ 4 := fun c i => (hr c i).2
      obtain ⟨e1, e2, e4, e8, e16⟩ := clsOf_pow
      rcases hfix u hu with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨by norm_num, by norm_num, hbnd _ _, ?_⟩
        show μ (clsOf 1) ⟨0, by norm_num⟩ = μ (ev 0) 0
        rw [e1]; rfl
      · refine ⟨by norm_num, by norm_num, hbnd _ _, ?_⟩
        show μ (clsOf 2) ⟨1, by norm_num⟩ = μ (ev 1) 1
        rw [e2]; rfl
      · refine ⟨by norm_num, by norm_num, hbnd _ _, ?_⟩
        show μ (clsOf 4) ⟨2, by norm_num⟩ = μ (ev 2) 2
        rw [e4]; rfl
      · refine ⟨by norm_num, by norm_num, hbnd _ _, ?_⟩
        show μ (clsOf 8) ⟨3, by norm_num⟩ = μ (ev 3) 3
        rw [e8]; rfl
      · refine ⟨by norm_num, by norm_num, hbnd _ _, ?_⟩
        show μ (clsOf 16) ⟨4, by norm_num⟩ = μ (ev 4) 4
        rw [e16]; rfl
      · refine ⟨by norm_num, by norm_num, hbnd _ _, ?_⟩
        show μ (clsOf 16) ⟨0, by norm_num⟩ = μ (ev 4) 0
        rw [e16]; rfl
    · intro c hc1 hc v hv hpre
      have hk := hkey (clsOf c)
      have hcnt : ∀ w, Goodbox.cntVal 5 μI c w = nv (μ (clsOf c)) w := by
        intro w
        have e : Goodbox.cntVal 5 μI c w = (if μ (clsOf c) 0 = w then 1 else 0) +
            ((if μ (clsOf c) 1 = w then 1 else 0) + ((if μ (clsOf c) 2 = w then 1 else 0) +
            ((if μ (clsOf c) 3 = w then 1 else 0) + ((if μ (clsOf c) 4 = w then 1 else 0) + 0)))) :=
          rfl
        rw [e, nv, Fin.sum_univ_five]; ring
      have hscnt : ∀ w, s.count w = nv (μ 0) w := by
        intro w
        simp only [hsdef, List.count_cons, List.count_nil, nv, Fin.sum_univ_five, beq_iff_eq]
        split_ifs <;> omega
      rw [hcnt, hscnt]
      simp only [hcnt, hscnt] at hpre
      unfold keyN at hk
      have b1 := nv_le (μ (clsOf c)) 1; have b2 := nv_le (μ (clsOf c)) 2
      have b3 := nv_le (μ (clsOf c)) 3; have b4 := nv_le (μ 0) 1; have b5 := nv_le (μ 0) 2
      have b6 := nv_le (μ 0) 3
      interval_cases v
      · simp only [Nat.reduceAdd, zero_add] at hk ⊢; omega
      · have h0 := hpre 0 (by norm_num)
        simp only [Nat.reduceAdd, zero_add] at h0 hk ⊢; omega
      · have h0 := hpre 0 (by norm_num)
        have h1 := hpre 1 (by norm_num)
        simp only [Nat.reduceAdd, zero_add] at h0 h1 hk ⊢; omega
  exact hB p hp hsat

end CapsetPaper.Shannon
