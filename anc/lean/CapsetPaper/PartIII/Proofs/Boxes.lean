module

public import CapsetPaper.PartIII.Proofs.Basic

/-!
# Part III proofs: Zhu's boxes (Lemma 9.10, the good box `B(4^6)`, Corollary 9.4 "if")

* Lemma 9.10, directly on skeletons: from a skeleton `S` of `B(n^k)` the points `(s, 2n)` and
  `(s, 2n - 1)`, `s ∈ S`, form a skeleton of `B(n^{k+1})` (in the `μ`-language of the paper:
  `μ'_{(c,0)} = (μ_c, n)`, `μ'_{(c,1)} = (μ_c, 1)`).
* `B(4^6)` is good: an explicit skeleton (64 points of `{1,…,8}^6`, found by a SAT search,
  `tools/gen/partIII/find_b46.py`), checked by `decide +kernel` through a list criterion.
-/

@[expose] public section

namespace CapsetPaper.Shannon

open Finset

/-! ## Lemma 9.10 -/

/-- Append a last coordinate. -/
def extPt {k : ℕ} (a : ℤ) (s : Fin k → ℤ) : Fin (k + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) s a

lemma extPt_castSucc {k : ℕ} (a : ℤ) (s : Fin k → ℤ) (i : Fin k) :
    extPt a s i.castSucc = s i := by simp [extPt]

lemma extPt_last {k : ℕ} (a : ℤ) (s : Fin k → ℤ) : extPt a s (Fin.last k) = a := by simp [extPt]

lemma extPt_inj {k : ℕ} {a b : ℤ} {s t : Fin k → ℤ} (h : extPt a s = extPt b t) :
    s = t ∧ a = b := by
  refine ⟨funext fun i => ?_, ?_⟩
  · have := congrFun h i.castSucc
    rwa [extPt_castSucc, extPt_castSucc] at this
  · have := congrFun h (Fin.last k)
    rwa [extPt_last, extPt_last] at this

/-- If `B(n^k)` is good then so is `B(n^{k+1})` (any `n ≥ 1`). -/
theorem goodBox_succ {n k : ℕ} (hn : 1 ≤ n) (h : IsGoodBox (cubeSides n k)) :
    IsGoodBox (cubeSides n (k + 1)) := by
  obtain ⟨S, hcard, hbd, hadj⟩ := h
  have hinj : ∀ a : ℤ, Function.Injective (extPt (k := k) a) := fun a s t hst =>
    (extPt_inj hst).1
  refine ⟨S.image (extPt (2 * n)) ∪ S.image (extPt (2 * n - 1)), ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint, card_image_of_injective _ (hinj _),
      card_image_of_injective _ (hinj _), hcard, pow_succ]
    · ring
    · rw [disjoint_left]
      intro x hx hx'
      obtain ⟨s, -, rfl⟩ := mem_image.1 hx
      obtain ⟨t, -, ht⟩ := mem_image.1 hx'
      have := (extPt_inj ht).2
      omega
  · intro x hx
    rcases mem_union.1 hx with hx | hx <;> obtain ⟨s, hs, rfl⟩ := mem_image.1 hx <;>
      obtain ⟨⟨hbox, i, hi⟩⟩ := (⟨hbd s hs⟩ : Nonempty _)
    · refine ⟨fun j => ?_, Fin.last k, Or.inr ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [extPt_last]; simp only [cubeSides]; constructor <;> omega
        · rw [extPt_castSucc]; exact hbox j
      · simp [extPt_last, cubeSides]
    · refine ⟨fun j => ?_, i.castSucc, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [extPt_last]; simp only [cubeSides]; constructor <;> omega
        · rw [extPt_castSucc]; exact hbox j
      · rw [extPt_castSucc]; simpa [cubeSides] using hi
  · intro x hx y hy hxy
    have key : ∀ (a b : ℤ) (s t : Fin k → ℤ), s ∈ S → t ∈ S → |a - b| = 1 ∨ a = b →
        extPt a s ≠ extPt b t → ∃ i, |extPt a s i - extPt b t i| = 1 := by
      intro a b s t hs ht hab hne
      by_cases hst : s = t
      · subst hst
        rcases hab with hab | hab
        · exact ⟨Fin.last k, by rw [extPt_last, extPt_last]; exact hab⟩
        · exact absurd (by rw [hab]) hne
      · obtain ⟨i, hi⟩ := hadj s hs t ht hst
        exact ⟨i.castSucc, by rw [extPt_castSucc, extPt_castSucc]; exact hi⟩
    rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy <;>
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hx <;> obtain ⟨t, ht, rfl⟩ := mem_image.1 hy
    · exact key _ _ s t hs ht (Or.inr rfl) hxy
    · exact key _ _ s t hs ht (Or.inl (by rw [abs_eq (by norm_num)]; left; ring)) hxy
    · exact key _ _ s t hs ht (Or.inl (by rw [abs_eq (by norm_num)]; right; ring)) hxy
    · exact key _ _ s t hs ht (Or.inr rfl) hxy

theorem lemma_9_10 : Lemma_9_10 := fun n k hn h => goodBox_succ (by omega) h

/-! ## A list criterion for skeletons -/

/-- The point of `ℤ^k` given by a list of naturals. -/
def listPt {k : ℕ} (r : List ℕ) : Fin k → ℤ := fun i => ((r.getD i 0 : ℕ) : ℤ)

/-- Two lists are "adjacent": some coordinate `i < k` differs by exactly one. -/
def ListAdj (k : ℕ) (r r' : List ℕ) : Prop :=
  ∃ i < k, r.getD i 0 = r'.getD i 0 + 1 ∨ r'.getD i 0 = r.getD i 0 + 1

instance (k : ℕ) (r r' : List ℕ) : Decidable (ListAdj k r r') := by
  unfold ListAdj; infer_instance

instance (k : ℕ) : Std.Symm (ListAdj k) := ⟨fun _ _ ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩

/-- A list of rows describing a skeleton of `B(n^k)`. -/
def SkeletonRows (n k : ℕ) (rows : List (List ℕ)) : Prop :=
  rows.length = 2 ^ k ∧
  (∀ r ∈ rows, r.length = k ∧ (∀ x ∈ r, 1 ≤ x ∧ x ≤ 2 * n) ∧ ∃ x ∈ r, x = 1 ∨ x = 2 * n) ∧
  rows.Pairwise (ListAdj k)

instance (n k : ℕ) (rows : List (List ℕ)) : Decidable (SkeletonRows n k rows) := by
  unfold SkeletonRows; infer_instance

lemma getD_eq_getElem' {r : List ℕ} {i : ℕ} (hi : i < r.length) : r.getD i 0 = r[i] :=
  (List.getElem_eq_getD (h := hi) 0).symm

lemma getD_mem_of_lt {r : List ℕ} {i : ℕ} (hi : i < r.length) : r.getD i 0 ∈ r := by
  rw [getD_eq_getElem' hi]; exact List.getElem_mem hi

theorem goodBox_of_rows {n k : ℕ} (rows : List (List ℕ)) (h : SkeletonRows n k rows) :
    IsGoodBox (cubeSides n k) := by
  obtain ⟨hlen, hrow, hpair⟩ := h
  have hadj_ne : ∀ r r', ListAdj k r r' → listPt (k := k) r ≠ listPt r' := by
    rintro r r' ⟨i, hi, h⟩ heq
    have := congrFun heq ⟨i, hi⟩
    simp only [listPt, Nat.cast_inj] at this
    omega
  have hnodup : (rows.map (listPt (k := k))).Nodup :=
    List.pairwise_map.2 (hpair.imp fun {r r'} h => hadj_ne r r' h)
  refine ⟨(rows.map (listPt (k := k))).toFinset, ?_, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnodup, List.length_map, hlen]
  · intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    obtain ⟨hrl, hrb, x, hx, hxb⟩ := hrow r hr
    refine ⟨fun i => ?_, ?_⟩
    · have := hrb _ (getD_mem_of_lt (by rw [hrl]; exact i.isLt))
      simp only [listPt, cubeSides]
      constructor <;> omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      refine ⟨⟨i, by rw [← hrl]; exact hi⟩, ?_⟩
      simp only [listPt, cubeSides, getD_eq_getElem' hi]
      rcases hxb with h | h <;> [left; right] <;> omega
  · intro x hx y hy hxy
    rw [List.mem_toFinset, List.mem_map] at hx hy
    obtain ⟨r, hr, rfl⟩ := hx
    obtain ⟨r', hr', rfl⟩ := hy
    have hne : r ≠ r' := fun h => hxy (by rw [h])
    obtain ⟨i, hi, h⟩ := hpair.forall hr hr' hne
    refine ⟨⟨i, hi⟩, ?_⟩
    simp only [listPt]
    rcases h with h | h <;> rw [h] <;> push_cast <;> simp

/-! ## `B(4^6)` is good -/

/-- A skeleton of `B(4^6)`: 64 points of `{1, …, 8}^6` (the skeleton that
`tools/gen/partIII/find_b46.py` writes, from the `μ` it finds: `s_{c,i} = 2 μ_{c,i}` if `c_i = 0`,
`9 - 2 μ_{c,i}` if `c_i = 1`). -/
def b46Rows : List (List ℕ) :=
  [[6, 6, 6, 6, 4, 8],
   [5, 6, 8, 6, 6, 6],
   [8, 7, 6, 4, 4, 6],
   [7, 5, 6, 2, 6, 8],
   [6, 8, 5, 6, 4, 6],
   [5, 8, 7, 6, 6, 6],
   [2, 7, 5, 2, 2, 8],
   [3, 7, 5, 6, 2, 8],
   [6, 8, 6, 5, 4, 4],
   [5, 6, 8, 5, 6, 4],
   [8, 7, 6, 5, 4, 4],
   [7, 5, 6, 1, 6, 6],
   [2, 8, 7, 5, 2, 4],
   [1, 4, 7, 7, 6, 2],
   [2, 7, 5, 1, 2, 6],
   [3, 3, 7, 7, 8, 2],
   [8, 2, 4, 6, 5, 4],
   [7, 2, 6, 8, 7, 2],
   [6, 1, 2, 6, 3, 6],
   [7, 3, 6, 2, 5, 8],
   [6, 4, 3, 8, 3, 2],
   [5, 8, 5, 6, 7, 2],
   [6, 3, 1, 6, 3, 4],
   [5, 7, 5, 8, 3, 6],
   [4, 4, 8, 7, 3, 2],
   [3, 2, 8, 7, 5, 2],
   [6, 3, 8, 5, 3, 4],
   [5, 1, 6, 3, 5, 4],
   [2, 4, 7, 7, 1, 2],
   [1, 2, 7, 7, 7, 2],
   [4, 3, 7, 5, 1, 4],
   [3, 1, 7, 7, 7, 2],
   [8, 4, 2, 6, 6, 7],
   [7, 4, 4, 6, 8, 5],
   [4, 3, 2, 4, 8, 7],
   [5, 3, 6, 4, 8, 7],
   [6, 4, 1, 6, 4, 7],
   [5, 2, 3, 6, 8, 7],
   [4, 3, 1, 4, 4, 7],
   [5, 3, 5, 6, 8, 7],
   [6, 6, 2, 5, 8, 3],
   [7, 4, 4, 5, 8, 3],
   [4, 5, 2, 3, 8, 5],
   [5, 3, 6, 3, 8, 5],
   [6, 6, 1, 5, 4, 3],
   [5, 6, 5, 5, 8, 3],
   [4, 5, 1, 3, 6, 5],
   [3, 7, 5, 7, 2, 1],
   [8, 2, 4, 4, 5, 3],
   [7, 2, 6, 2, 7, 1],
   [6, 1, 2, 6, 7, 7],
   [5, 1, 6, 4, 7, 7],
   [6, 2, 3, 4, 3, 1],
   [5, 6, 5, 4, 7, 1],
   [6, 1, 3, 2, 3, 3],
   [5, 7, 5, 8, 7, 7],
   [8, 6, 2, 5, 7, 3],
   [7, 2, 4, 1, 7, 3],
   [8, 5, 4, 5, 7, 3],
   [7, 1, 4, 3, 7, 3],
   [4, 4, 3, 3, 3, 1],
   [5, 8, 3, 3, 7, 3],
   [4, 3, 3, 1, 5, 5],
   [5, 7, 5, 7, 1, 3]]

lemma b46Rows_ok : SkeletonRows 4 6 b46Rows := by decide +kernel

theorem goodBox_4_6 : IsGoodBox (cubeSides 4 6) := goodBox_of_rows b46Rows b46Rows_ok

theorem cor_9_4_if : Cor_9_4_if := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact goodBox_4_6
  | succ k _ ih => exact goodBox_succ (by norm_num) ih

end CapsetPaper.Shannon
