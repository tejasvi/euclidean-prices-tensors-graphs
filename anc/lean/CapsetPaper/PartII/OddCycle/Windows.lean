module

public import CapsetPaper.PartII.OddCycle.Frame

/-!
# The window placements of Theorem 8.31

Each lemma places one kind of window on an odd cycle `C` and reduces the bound to the sign
constraints of a certified region:

* `interior_win`: six consecutive positions `y − 2, …, y + 3` (Cases I and IIa, R39 §2.3);
* `left_win`, `right_win`: the end windows of Case I (`2, …, 6, n − 1` and `2, n − 5, …, n − 1`);
* `IIa_left_win`: the left window of Case IIa (`2, …, 6, n`, both coordinate edges to `A₁`);
* `full_win`: all positions `2, …, L − 1` (cycles of length `3, 5, 7`), coordinate edges at both ends;
* `consec_win`: consecutive positions in either direction without coordinate edges (Case IIi);
* `closed_win`: a whole cycle of length `3` or `5` without coordinate edges (Case IIi).
-/

@[expose] public section

namespace CapsetPaper.PartII.OddCycle

open Finset CapsetPaper CapsetPaper.PartII

variable {V : Type} {G : SimpleGraph V}

/-- Signs of `η` from the first sign change, as needed by `window_signs`. -/
abbrev EtaFacts (C : OddCyc G) (d : V → V → ℝ) (A₀ A₁ : V) (y sub : ℤ) : Prop :=
  ∀ p : ℤ, (epAt y sub p = 1 → 0 < etaOf (dlt C d A₀ A₁) p) ∧
    (epAt y sub p = -1 → etaOf (dlt C d A₀ A₁) p ≤ 0)

theorem path_succ {L : List (ℕ × ℕ)} (h : ∀ e ∈ L, e.2 = e.1 + 1) {spec : WinSpec}
    (hin : spec.inner = L) : ∀ e ∈ spec.inner, e.2 = e.1 + 1 := by
  rw [hin]; exact h

section

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {d : V → V → ℝ} {A₀ A₁ : V}

/-- **Interior window** `y − 2, …, y + 3`. -/
theorem interior_win (F : Frame G d A₀ A₁) (C : OddCyc G) {spec : WinSpec} (R : RegionCert spec)
    (hnw : spec.nw = 6) (hin : spec.inner = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)])
    (hco : spec.coord = []) (hk : spec.k1Den + 2 ≤ G.edgeFinset.card) (hfree : R.free = true)
    (hn : 6 < C.n) (y sub b : ℤ) (hy : 3 ≤ y) (hb : y % 2 = b)
    (hav : ∀ i : ℕ, i < 6 → C.f (y - 2 + i) ≠ A₀ ∧ C.f (y - 2 + i) ≠ A₁)
    (H : EtaFacts C d A₀ A₁ y sub)
    (hsv : ∀ i < 6, getZ R.sv i ≠ 0 → getZ R.sv i =
      (if i ≤ 2 then 1 else if i = 3 then -1 else if i = 4 then sub else 0) *
        (if (b + i) % 2 = 1 then 1 else -1)) :
    edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  have hs := path_succ (by decide) hin
  refine win_bound F C R (fun i => y - 2 + i) ?_ ?_ ?_ ?_ ?_ (Or.inr ⟨hfree, hk⟩)
  · intro i j hi hj hij
    rw [hnw] at hi hj
    refine ⟨by omega, by omega, by omega⟩
  · intro i hi; rw [hnw] at hi; exact hav i hi
  · refine hin_path (spec := spec) C (fun i => y - 2 + i) (fun e he => Or.inl ?_)
    show y - 2 + ((e.2 : ℕ) : ℤ) = y - 2 + ((e.1 : ℕ) : ℤ) + 1
    rw [hs e he]; push_cast; ring
  · intro c hc; rw [hco] at hc; exact absurd hc (List.not_mem_nil)
  · intro i hi
    rw [hnw] at hi
    exact window_signs _ y sub H (fun i => y - 2 + i) 6 R.sv
      (fun i => if i ≤ 2 then 1 else if i = 3 then -1 else if i = 4 then sub else 0)
      (fun i => (b + i) % 2)
      (fun i hi => by unfold epAt; split_ifs <;> omega) (fun i hi => by omega) hsv i hi

/-- **Left window of Case I** `2, 3, 4, 5, 6, n − 1` (`C.f 0 = A₀`, `C.f 1 = A₁`). -/
theorem left_win (F : Frame G d A₀ A₁) (C : OddCyc G) (h0 : C.f 0 = A₀) (h1 : C.f 1 = A₁)
    (hn : 9 ≤ C.n) {spec : WinSpec} (R : RegionCert spec)
    (hnw : spec.nw = 6) (hin : spec.inner = [(0, 1), (1, 2), (2, 3), (3, 4)])
    (hco : spec.coord = [(0, 1), (5, 0)]) (hk : spec.k1Den + 2 ≤ G.edgeFinset.card)
    (hfree : R.free = true) (y sub : ℤ) (hy : y ≤ 3) (H : EtaFacts C d A₀ A₁ y sub)
    (hsv : ∀ i < 6, getZ R.sv i ≠ 0 → getZ R.sv i =
      (if i < 5 then epAt y sub (2 + i) else 0) *
        (if (if i < 5 then (i : ℤ) % 2 else 0) = 1 then 1 else -1)) :
    edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  have hs : ∀ e ∈ spec.inner, e.2 = e.1 + 1 ∧ e.2 < 5 := by rw [hin]; decide
  refine win_bound F C R (fun i => if i < 5 then 2 + i else (C.n : ℤ) - 1) ?_ ?_ ?_ ?_ ?_
    (Or.inr ⟨hfree, hk⟩)
  · intro i j hi hj hij
    rw [hnw] at hi hj
    split_ifs <;> refine ⟨by omega, by omega, by omega⟩
  · intro i hi
    rw [hnw] at hi
    rw [← h0, ← h1]
    split_ifs
    · exact ⟨C.ne' (by omega) (by omega) (by omega), C.ne' (by omega) (by omega) (by omega)⟩
    · exact ⟨C.ne' (by omega) (by omega) (by omega), C.ne' (by omega) (by omega) (by omega)⟩
  · refine hin_path (spec := spec) C (fun i => if i < 5 then 2 + i else (C.n : ℤ) - 1)
      (fun e he => Or.inl ?_)
    obtain ⟨e1, e2⟩ := hs e he
    rw [ite_eq_left e2, ite_eq_left (by omega : e.1 < 5), e1]
    push_cast; ring
  · intro c hc _
    rw [hco] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · show G.Adj (C.f (if (0 : ℕ) < 5 then 2 + ((0 : ℕ) : ℤ) else (C.n : ℤ) - 1))
        (if (1 : ℕ) = 0 then A₀ else A₁)
      rw [ite_eq_left (by decide : (0 : ℕ) < 5), ite_eq_right (by decide : (1 : ℕ) ≠ 0), ← h1]
      have := C.adj' 1
      rwa [show (1 : ℤ) + 1 = 2 + ((0 : ℕ) : ℤ) by norm_num] at this
    · show G.Adj (C.f (if (5 : ℕ) < 5 then 2 + ((5 : ℕ) : ℤ) else (C.n : ℤ) - 1))
        (if (0 : ℕ) = 0 then A₀ else A₁)
      rw [ite_eq_right (by decide : ¬ (5 : ℕ) < 5), ite_eq_left rfl, ← h0]
      have := C.adj ((C.n : ℤ) - 1)
      rwa [show (C.n : ℤ) - 1 + 1 = 0 + C.n by ring, C.per] at this
  · intro i hi
    rw [hnw] at hi
    exact window_signs _ y sub H (fun i => if i < 5 then 2 + i else (C.n : ℤ) - 1) 6 R.sv
      (fun i => if i < 5 then epAt y sub (2 + i) else 0)
      (fun i => if i < 5 then (i : ℤ) % 2 else 0)
      (fun i hi => by
        split_ifs
        · rfl
        · unfold epAt; split_ifs <;> omega)
      (fun i hi => by
        have := C.odd
        split_ifs <;> omega) hsv i hi

/-- **Right window of Case I** `2, n − 5, …, n − 1` with `y = n − k`, `k ∈ {1, 2, 3}`. -/
theorem right_win (F : Frame G d A₀ A₁) (C : OddCyc G) (h0 : C.f 0 = A₀) (h1 : C.f 1 = A₁)
    (hn : 9 ≤ C.n) {spec : WinSpec} (R : RegionCert spec)
    (hnw : spec.nw = 6) (hin : spec.inner = [(1, 2), (2, 3), (3, 4), (4, 5)])
    (hco : spec.coord = [(0, 1), (5, 0)]) (hk : spec.k1Den + 2 ≤ G.edgeFinset.card)
    (hfree : R.free = true) (k sub : ℤ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (H : EtaFacts C d A₀ A₁ ((C.n : ℤ) - k) sub)
    (hsv : ∀ i < 6, getZ R.sv i ≠ 0 → getZ R.sv i =
      (if i = 0 then 1 else
        if (i : ℤ) + k - 6 ≤ 0 then 1 else if (i : ℤ) + k - 6 = 1 then -1 else
          if (i : ℤ) + k - 6 = 2 then sub else 0) *
        (if (if i = 0 then 0 else ((i : ℤ) + 1) % 2) = 1 then 1 else -1)) :
    edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  have hs : ∀ e ∈ spec.inner, e.2 = e.1 + 1 ∧ 1 ≤ e.1 := by rw [hin]; decide
  refine win_bound F C R (fun i => if i = 0 then 2 else (C.n : ℤ) - 6 + i) ?_ ?_ ?_ ?_ ?_
    (Or.inr ⟨hfree, hk⟩)
  · intro i j hi hj hij
    rw [hnw] at hi hj
    split_ifs <;> refine ⟨by omega, by omega, by omega⟩
  · intro i hi
    rw [hnw] at hi
    rw [← h0, ← h1]
    split_ifs
    · exact ⟨C.ne' (by omega) (by omega) (by omega), C.ne' (by omega) (by omega) (by omega)⟩
    · exact ⟨C.ne' (by omega) (by omega) (by omega), C.ne' (by omega) (by omega) (by omega)⟩
  · refine hin_path (spec := spec) C (fun i => if i = 0 then 2 else (C.n : ℤ) - 6 + i)
      (fun e he => Or.inl ?_)
    obtain ⟨e1, e2⟩ := hs e he
    rw [ite_eq_right (by omega : e.2 ≠ 0), ite_eq_right (by omega : e.1 ≠ 0), e1]
    push_cast; ring
  · intro c hc _
    rw [hco] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · show G.Adj (C.f (if (0 : ℕ) = 0 then 2 else (C.n : ℤ) - 6 + ((0 : ℕ) : ℤ)))
        (if (1 : ℕ) = 0 then A₀ else A₁)
      rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : ℕ) ≠ 0), ← h1]
      have := C.adj' 1
      rwa [show (1 : ℤ) + 1 = 2 by norm_num] at this
    · show G.Adj (C.f (if (5 : ℕ) = 0 then 2 else (C.n : ℤ) - 6 + ((5 : ℕ) : ℤ)))
        (if (0 : ℕ) = 0 then A₀ else A₁)
      rw [ite_eq_right (by decide : (5 : ℕ) ≠ 0), ite_eq_left rfl, ← h0]
      have := C.adj ((C.n : ℤ) - 1)
      rw [show (C.n : ℤ) - 1 + 1 = 0 + C.n by ring, C.per] at this
      rw [show (C.n : ℤ) - 6 + ((5 : ℕ) : ℤ) = (C.n : ℤ) - 1 by push_cast; ring]
      exact this
  · intro i hi
    rw [hnw] at hi
    exact window_signs _ _ sub H (fun i => if i = 0 then 2 else (C.n : ℤ) - 6 + i) 6 R.sv
      (fun i => if i = 0 then 1 else
        if (i : ℤ) + k - 6 ≤ 0 then 1 else if (i : ℤ) + k - 6 = 1 then -1 else
          if (i : ℤ) + k - 6 = 2 then sub else 0)
      (fun i => if i = 0 then 0 else ((i : ℤ) + 1) % 2)
      (fun i hi => by
        unfold epAt
        split_ifs <;> omega)
      (fun i hi => by
        have := C.odd
        split_ifs <;> omega) hsv i hi

/-- **Left window of Case IIa** `2, 3, 4, 5, 6, n` (`C.f 1 = A₁`, `A₀` off the cycle). -/
theorem IIa_left_win (F : Frame G d A₀ A₁) (C : OddCyc G) (h1 : C.f 1 = A₁) (hA : ¬ C.Mem A₀)
    (hn : 9 ≤ C.n) {spec : WinSpec} (R : RegionCert spec)
    (hnw : spec.nw = 6) (hin : spec.inner = [(0, 1), (1, 2), (2, 3), (3, 4)])
    (hco : spec.coord = [(0, 1), (5, 1)]) (hk : spec.k1Den + 2 ≤ G.edgeFinset.card)
    (hfree : R.free = true) (y sub : ℤ) (hy : y ≤ 3) (H : EtaFacts C d A₀ A₁ y sub)
    (hsv : ∀ i < 6, getZ R.sv i ≠ 0 → getZ R.sv i =
      (if i < 5 then epAt y sub (2 + i) else 0) *
        (if (if i < 5 then (i : ℤ) % 2 else 1) = 1 then 1 else -1)) :
    edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  have hs : ∀ e ∈ spec.inner, e.2 = e.1 + 1 ∧ e.2 < 5 := by rw [hin]; decide
  refine win_bound F C R (fun i => if i < 5 then 2 + i else (C.n : ℤ)) ?_ ?_ ?_ ?_ ?_
    (Or.inr ⟨hfree, hk⟩)
  · intro i j hi hj hij
    rw [hnw] at hi hj
    split_ifs <;> refine ⟨by omega, by omega, by omega⟩
  · intro i hi
    rw [hnw] at hi
    refine ⟨fun h => hA ⟨_, h⟩, ?_⟩
    rw [← h1]
    split_ifs
    · exact C.ne' (by omega) (by omega) (by omega)
    · exact C.ne' (by omega) (by omega) (by omega)
  · refine hin_path (spec := spec) C (fun i => if i < 5 then 2 + i else (C.n : ℤ))
      (fun e he => Or.inl ?_)
    obtain ⟨e1, e2⟩ := hs e he
    rw [ite_eq_left e2, ite_eq_left (by omega : e.1 < 5), e1]
    push_cast; ring
  · intro c hc _
    rw [hco] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · show G.Adj (C.f (if (0 : ℕ) < 5 then 2 + ((0 : ℕ) : ℤ) else (C.n : ℤ)))
        (if (1 : ℕ) = 0 then A₀ else A₁)
      rw [ite_eq_left (by decide : (0 : ℕ) < 5), ite_eq_right (by decide : (1 : ℕ) ≠ 0), ← h1]
      have := C.adj' 1
      rwa [show (1 : ℤ) + 1 = 2 + ((0 : ℕ) : ℤ) by norm_num] at this
    · show G.Adj (C.f (if (5 : ℕ) < 5 then 2 + ((5 : ℕ) : ℤ) else (C.n : ℤ)))
        (if (1 : ℕ) = 0 then A₀ else A₁)
      rw [ite_eq_right (by decide : ¬ (5 : ℕ) < 5), ite_eq_right (by decide : (1 : ℕ) ≠ 0), ← h1]
      have := C.adj (C.n : ℤ)
      rwa [show (C.n : ℤ) + 1 = 1 + C.n by ring, C.per] at this
  · intro i hi
    rw [hnw] at hi
    exact window_signs _ y sub H (fun i => if i < 5 then 2 + i else (C.n : ℤ)) 6 R.sv
      (fun i => if i < 5 then epAt y sub (2 + i) else 0)
      (fun i => if i < 5 then (i : ℤ) % 2 else 1)
      (fun i hi => by
        split_ifs
        · rfl
        · unfold epAt; split_ifs <;> omega)
      (fun i hi => by
        have := C.odd
        split_ifs <;> omega) hsv i hi

/-- **Full window** `2, …, L − 1` with coordinate edges `2 ~ A₁ = C.f 1` and
`L − 1 ~ C.f L ∈ {A₀, A₁}` (`L = n` with `C.f 0 = A₀` in Case I; `L = n + 1` in Case IIa). -/
theorem full_win (F : Frame G d A₀ A₁) (C : OddCyc G) (h1 : C.f 1 = A₁) {spec : WinSpec}
    (R : RegionCert spec) (L : ℕ) (hL : spec.nw + 2 = L) (hLn : L ≤ C.n + 1)
    (hin : ∀ e ∈ spec.inner, e.2 = e.1 + 1)
    (k0 : ℕ) (hco : spec.coord = [(0, 1), (spec.nw - 1, k0)])
    (hend : C.f L = if k0 = 0 then A₀ else A₁)
    (hav : ∀ p : ℤ, 2 ≤ p → p ≤ (L : ℤ) - 1 → C.f p ≠ A₀ ∧ C.f p ≠ A₁)
    (y sub : ℤ) (H : EtaFacts C d A₀ A₁ y sub)
    (hsv : ∀ i < spec.nw, getZ R.sv i ≠ 0 → getZ R.sv i =
      epAt y sub (2 + i) * (if (i : ℤ) % 2 = 1 then 1 else -1))
    (hN : spec.k1Den + 2 = G.edgeFinset.card ∨
      (R.free = true ∧ spec.k1Den + 2 ≤ G.edgeFinset.card)) :
    edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  refine win_bound F C R (fun i => 2 + i) ?_ ?_ ?_ ?_ ?_ hN
  · intro i j hi hj hij
    refine ⟨by omega, by omega, by omega⟩
  · intro i hi
    exact hav _ (by omega) (by omega)
  · refine hin_path (spec := spec) C (fun i => 2 + i) (fun e he => Or.inl ?_)
    show 2 + ((e.2 : ℕ) : ℤ) = 2 + ((e.1 : ℕ) : ℤ) + 1
    rw [hin e he]; push_cast; ring
  · intro c hc _
    rw [hco] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · show G.Adj (C.f (2 + ((0 : ℕ) : ℤ))) (if (1 : ℕ) = 0 then A₀ else A₁)
      rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0), ← h1]
      have := C.adj' 1
      rwa [show (1 : ℤ) + 1 = 2 + ((0 : ℕ) : ℤ) by norm_num] at this
    · show G.Adj (C.f (2 + ((spec.nw - 1 : ℕ) : ℤ))) (if k0 = 0 then A₀ else A₁)
      have e : 2 + ((spec.nw - 1 : ℕ) : ℤ) + 1 = (L : ℤ) := by omega
      have := C.adj (2 + ((spec.nw - 1 : ℕ) : ℤ))
      rw [e, hend] at this
      exact this
  · intro i hi
    exact window_signs _ y sub H (fun i => 2 + i) spec.nw R.sv
      (fun i => epAt y sub (2 + i)) (fun i => (i : ℤ) % 2)
      (fun i hi => rfl) (fun i hi => by omega) hsv i hi

/-- **Consecutive window** `y₀, y₀ + s, …` (`s = ±1`) without coordinate edges. -/
theorem consec_win (F : Frame G d A₀ A₁) (C : OddCyc G) {spec : WinSpec} (R : RegionCert spec)
    (hin : ∀ e ∈ spec.inner, e.2 = e.1 + 1) (hco : spec.coord = []) (hnw : spec.nw ≤ C.n)
    (y₀ s : ℤ) (hs : s = 1 ∨ s = -1)
    (hav : ∀ i : ℕ, i < spec.nw → C.f (y₀ + s * i) ≠ A₀ ∧ C.f (y₀ + s * i) ≠ A₁)
    (hsg : ∀ i < spec.nw, (getZ R.sv i = 1 → 0 ≤ dlt C d A₀ A₁ (y₀ + s * i)) ∧
      (getZ R.sv i = -1 → dlt C d A₀ A₁ (y₀ + s * i) ≤ 0))
    (hN : spec.k1Den + 2 = G.edgeFinset.card ∨
      (R.free = true ∧ spec.k1Den + 2 ≤ G.edgeFinset.card)) :
    edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  refine win_bound F C R (fun i => y₀ + s * i) ?_ hav ?_ ?_ hsg hN
  · intro i j hi hj hij
    rcases hs with rfl | rfl <;> refine ⟨by omega, by omega, by omega⟩
  · refine hin_path (spec := spec) C (fun i => y₀ + s * i) (fun e he => ?_)
    show y₀ + s * ((e.2 : ℕ) : ℤ) = y₀ + s * ((e.1 : ℕ) : ℤ) + 1 ∨
      y₀ + s * ((e.1 : ℕ) : ℤ) = y₀ + s * ((e.2 : ℕ) : ℤ) + 1
    rw [hin e he]
    rcases hs with rfl | rfl
    · left; push_cast; ring
    · right; push_cast; ring
  · intro c hc; rw [hco] at hc; exact absurd hc (List.not_mem_nil)

/-- **Closed window**: the whole cycle `y₀, y₀ + s, …` of length `nw = n`, inner edges the path
edges and `(0, nw − 1)`, no coordinate edges. -/
theorem closed_win (F : Frame G d A₀ A₁) (C : OddCyc G) {spec : WinSpec} (R : RegionCert spec)
    (hnw : spec.nw = C.n)
    (hin : ∀ e ∈ spec.inner, e.2 = e.1 + 1 ∨ (e.1 = 0 ∧ e.2 + 1 = spec.nw))
    (hco : spec.coord = []) (y₀ s : ℤ) (hs : s = 1 ∨ s = -1)
    (hav : ∀ i : ℕ, i < spec.nw → C.f (y₀ + s * i) ≠ A₀ ∧ C.f (y₀ + s * i) ≠ A₁)
    (hsg : ∀ i < spec.nw, (getZ R.sv i = 1 → 0 ≤ dlt C d A₀ A₁ (y₀ + s * i)) ∧
      (getZ R.sv i = -1 → dlt C d A₀ A₁ (y₀ + s * i) ≤ 0))
    (hN : spec.k1Den + 2 = G.edgeFinset.card ∨
      (R.free = true ∧ spec.k1Den + 2 ≤ G.edgeFinset.card)) :
    edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  refine win_bound F C R (fun i => y₀ + s * i) ?_ hav ?_ ?_ hsg hN
  · intro i j hi hj hij
    rw [hnw] at hi hj
    rcases hs with rfl | rfl <;> refine ⟨by omega, by omega, by omega⟩
  · intro e he _ _
    rcases hin e he with h | ⟨h0, h2⟩
    · show G.Adj (C.f (y₀ + s * ((e.1 : ℕ) : ℤ))) (C.f (y₀ + s * ((e.2 : ℕ) : ℤ)))
      rw [h]
      rcases hs with rfl | rfl
      · rw [show y₀ + 1 * (((e.1 + 1 : ℕ)) : ℤ) = y₀ + 1 * ((e.1 : ℕ) : ℤ) + 1 by push_cast; ring]
        exact C.adj _
      · rw [show y₀ + -1 * (((e.1 + 1 : ℕ)) : ℤ) = y₀ + -1 * ((e.1 : ℕ) : ℤ) - 1 by push_cast; ring]
        exact C.adj_sub _
    · show G.Adj (C.f (y₀ + s * ((e.1 : ℕ) : ℤ))) (C.f (y₀ + s * ((e.2 : ℕ) : ℤ)))
      rw [h0]
      have he2 : ((e.2 : ℕ) : ℤ) = (C.n : ℤ) - 1 := by omega
      rw [he2]
      rcases hs with rfl | rfl
      · rw [show y₀ + 1 * ((0 : ℕ) : ℤ) = y₀ + 1 * ((C.n : ℤ) - 1) + 1 - C.n by push_cast; ring,
          C.per_sub]
        exact (C.adj _).symm
      · rw [show y₀ + -1 * ((0 : ℕ) : ℤ) = y₀ + -1 * ((C.n : ℤ) - 1) - 1 + C.n by push_cast; ring,
          C.per]
        exact (C.adj_sub _).symm
  · intro c hc; rw [hco] at hc; exact absurd hc (List.not_mem_nil)

end

end CapsetPaper.PartII.OddCycle
