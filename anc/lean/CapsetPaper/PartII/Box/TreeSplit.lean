module

public import CapsetPaper.PartII.Box.Defs

/-!
# Splitting the tree check of a box certificate file

One `decide +kernel` of `Ctx.treeOK` over a large guillotine tree keeps the kernel's cache for the
whole tree, and every leaf looks its stored box up by walking the list from the head (for `C̄₁₅`,
2504 leaves: about 32 GB).  `Ctx.treeOK_of_parts_getD` reduces the check to the parts of a cut of
the tree along a `Shape` (checked one per declaration), and `lookFrom` looks the boxes up from a
given index on (`List.drop` once per part instead of a walk from the head for every leaf).
-/

@[expose] public section

namespace CapsetPaper.PartII.Box

/-- Where to cut a guillotine tree: stop here, or descend into both children. -/
inductive Shape where
  | stop
  | split (l r : Shape)

namespace Ctx

/-- The parts of `t` with their boxes, cutting along `s`. -/
def parts : Shape → List (ℕ × ℚ × ℚ) → BTree → List (List (ℕ × ℚ × ℚ) × BTree)
  | .stop, B, t => [(B, t)]
  | .split _ _, B, .leaf i => [(B, .leaf i)]
  | .split sl sr, B, .node k c l r =>
      parts sl (setBox B k (boxLo B k) (qv c)) l ++ parts sr (setBox B k (qv c) (boxHi B k)) r

theorem treeOK_of_parts (nl : ℕ) (f : ℕ → List (ℕ × QQ × QQ)) :
    ∀ (s : Shape) (B : List (ℕ × ℚ × ℚ)) (t : BTree),
      (∀ p ∈ parts s B t, treeOK nl f p.1 p.2 = true) → treeOK nl f B t = true
  | .stop, B, t, h => h (B, t) (by simp [parts])
  | .split _ _, B, .leaf i, h => h (B, .leaf i) (by simp [parts])
  | .split sl sr, B, .node k c l r, h => by
      simp only [treeOK, Bool.and_eq_true]
      exact ⟨treeOK_of_parts nl f sl _ l (fun p hp => h p (by simp [parts, hp])),
        treeOK_of_parts nl f sr _ r (fun p hp => h p (by simp [parts, hp]))⟩

/-- `treeOK_of_parts`, indexed. -/
theorem treeOK_of_parts_getD (nl : ℕ) (f : ℕ → List (ℕ × QQ × QQ)) (s : Shape)
    (B : List (ℕ × ℚ × ℚ)) (t : BTree)
    (h : ∀ j < (parts s B t).length, treeOK nl f ((parts s B t).getD j ([], .leaf 0)).1
      ((parts s B t).getD j ([], .leaf 0)).2 = true) :
    treeOK nl f B t = true := by
  refine treeOK_of_parts nl f s B t fun p hp => ?_
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  have := h j hj
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this

end Ctx

/-- The stored box `i`, looked up from index `a` on when `a ≤ i`. -/
def lookFrom (boxes : List (List (ℕ × QQ × QQ))) (a i : ℕ) : List (ℕ × QQ × QQ) :=
  if i < a then boxes.getD i [] else (boxes.drop a).getD (i - a) []

theorem lookFrom_eq (boxes : List (List (ℕ × QQ × QQ))) (a : ℕ) :
    lookFrom boxes a = fun i => boxes.getD i [] := by
  funext i
  unfold lookFrom
  split_ifs with h
  · rfl
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [show a + (i - a) = i by omega]

end CapsetPaper.PartII.Box

end
