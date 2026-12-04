module

public import CapsetPaper.PartII.Census

/-!
# Classification of graphs on at most six vertices (Corollary 8.7)

For every mask `m` on `Fin k` a code certifies one of:
* tag `0`: an isolated vertex `v`;
* tag `1`: connectivity (checked by the kernel: `k` rounds of breadth-first search from `0`);
* tag `2`: a `2`-colouring (a vertex mask);
* tag `3`: an isomorphism (a permutation `σ`, base-`8` digits) onto one of the type masks `tm`
  (`K₃ ⊔ K₂` on five vertices; `K₃ ⊔ K₃`, `K₃ ⊔ P₃`, `paw ⊔ K₂`, `diamond ⊔ K₂`, `K₄ ⊔ K₂` on six).
-/

@[expose] public section

namespace CapsetPaper.PartII.Census87

open Census

/-- One round of breadth-first search: add the neighbours of `S`. -/
def reachStep (k m S : ℕ) : ℕ :=
  S ||| bitsToNat ((List.range k).map fun v => (List.range k).any fun u => S.testBit u && adjM k m u v)

/-- `k` rounds from `{0}`. -/
def reach (k m : ℕ) : ℕ := (reachStep k m)^[k] 1

/-- The permutation digit `σ(u)` (base `8`). -/
def sig8 (code u : ℕ) : ℕ := (code >>> (3 * u)) % 8

/-- The checker for one mask. -/
def entryOK (k : ℕ) (tm : List ℕ) (m code : ℕ) : Bool :=
  if code % 4 = 0 then
    decide (code >>> 2 < k) && (List.range k).all (fun w => !adjM k m (code >>> 2) w)
  else if code % 4 = 1 then
    (List.range k).all fun v => (reach k m).testBit v
  else if code % 4 = 2 then
    (List.range k).all fun u => (List.range k).all fun v =>
      !adjM k m u v || ((code >>> 2).testBit u != (code >>> 2).testBit v)
  else
    let t := (code >>> 2) % 8
    let s := code >>> 5
    decide (t < tm.length) &&
    (List.range k).all (fun u => decide (sig8 s u < k)) &&
    (List.range k).all (fun u => (List.range k).all fun v =>
      decide (u = v) || decide (sig8 s u ≠ sig8 s v)) &&
    (List.range k).all (fun u => (List.range k).all fun v =>
      adjM k m u v == adjM k (tm.getD t 0) (sig8 s u) (sig8 s v))

theorem testBit_reachStep {k m S v : ℕ} (hv : v < k) :
    (reachStep k m S).testBit v =
      (S.testBit v || (List.range k).any fun u => S.testBit u && adjM k m u v) := by
  unfold reachStep
  rw [Nat.testBit_or, testBit_bitsToNat, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hv]
  rfl

/-- Every vertex found by the search is reachable from `0`. -/
theorem reach_reachable {k m : ℕ} (hk : 0 < k) :
    ∀ n v (hv : v < k), ((reachStep k m)^[n] 1).testBit v = true →
      (maskGraph k m).Reachable ⟨0, hk⟩ ⟨v, hv⟩ := by
  intro n
  induction n with
  | zero =>
    intro v hv h
    simp only [Function.iterate_zero, id] at h
    have : v = 0 := by
      by_contra hne
      rw [Nat.testBit_lt_two_pow (show 1 < 2 ^ v from Nat.one_lt_two_pow hne)] at h
      exact absurd h (by simp)
    subst this; rfl
  | succ n ih =>
    intro v hv h
    rw [Function.iterate_succ_apply', testBit_reachStep hv] at h
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
    rcases h with h | ⟨u, hu, hSu, hadj⟩
    · exact ih v hv h
    · exact (ih u hu hSu).trans (SimpleGraph.Adj.reachable (show adjM k m u v = true from hadj))

/-- **Soundness**: each code certifies its property. -/
theorem entryOK_sound {k : ℕ} {tm : List ℕ} {m code : ℕ} (h : entryOK k tm m code = true) :
    (∃ v : Fin k, ∀ w, ¬ (maskGraph k m).Adj v w) ∨ (maskGraph k m).Connected ∨
      (maskGraph k m).Colorable 2 ∨
      ∃ t < tm.length, Nonempty (maskGraph k m ≃g maskGraph k (tm.getD t 0)) := by
  unfold entryOK at h
  split_ifs at h with h0 h1 h2
  · left
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.not_eq_true'] at h
    obtain ⟨hv, hw⟩ := h
    refine ⟨⟨code >>> 2, hv⟩, fun w hadj => ?_⟩
    have := hw w w.2
    simp only [maskGraph] at hadj
    rw [hadj] at this
    exact absurd this (by simp)
  · simp only [List.all_eq_true, List.mem_range] at h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      right; right; left
      exact ⟨SimpleGraph.Coloring.mk (fun v => v.elim0) (fun {v} => v.elim0)⟩
    right; left
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    exact ⟨fun u v =>
      (reach_reachable hk k u u.2 (h u u.2)).symm.trans (reach_reachable hk k v v.2 (h v v.2))⟩
  · right; right; left
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      bne_iff_ne, ne_eq] at h
    refine ⟨SimpleGraph.Coloring.mk (fun v => if (code >>> 2).testBit v then 1 else 0) ?_⟩
    intro u v hadj
    have huv := h u u.2 v v.2
    simp only [maskGraph] at hadj
    rcases huv with h' | h'
    · rw [hadj] at h'; exact absurd h' (by simp)
    · intro hc
      apply h'
      by_cases a : (code >>> 2).testBit u <;> by_cases b : (code >>> 2).testBit v <;> simp_all
  · right; right; right
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨ht, hlt⟩, hinj⟩, hadj⟩ := h
    let σ : Fin k → Fin k := fun u => ⟨sig8 (code >>> 5) u, hlt u u.2⟩
    have hσinj : Function.Injective σ := by
      intro u v huv
      by_contra hne
      rcases hinj u u.2 v v.2 with h1 | h1
      · exact hne (Fin.ext h1)
      · exact h1 (congrArg Fin.val huv)
    have hσbij : Function.Bijective σ := (Finite.injective_iff_bijective).1 hσinj
    refine ⟨_, ht, ⟨{ toEquiv := Equiv.ofBijective σ hσbij, map_rel_iff' := ?_ }⟩⟩
    intro u v
    simp only [Equiv.ofBijective_apply, maskGraph]
    rw [hadj u u.2 v v.2]

end CapsetPaper.PartII.Census87

end
