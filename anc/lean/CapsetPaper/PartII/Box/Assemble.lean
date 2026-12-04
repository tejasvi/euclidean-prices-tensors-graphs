module

public import CapsetPaper.PartII.Box.Sound
public import CapsetPaper.PartII.Iso
public import Mathlib.Basic.Real.Pointwise

/-!
# From certificate files to the inequality for a graph

* `path_bound` — a path of length `m` in `G` gives `d(u,v) ≤ m` when every edge has `d ≤ 1`.
* `Ctx.file_bound` — the file theorem with the root box and the bound `D ≤ 10⁶` discharged by paths.
* `bound_of_normalized` — scaling: if `∑_E d ≤ L C(d)` holds whenever some edge `e₀` is a longest
  edge with `d(e₀) = 1`, it holds for every `d` of a class closed under positive scaling.
* `isoOfPerm` — an automorphism from a permutation list.
-/

@[expose] public section

namespace CapsetPaper.PartII.Box

open Census Finset Pointwise

/-! ### Scaling -/

theorem edgeSum_smul {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℝ) (d : V → V → ℝ) : edgeSum G (fun u v => c * d u v) = c * edgeSum G d := by
  unfold edgeSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | h a b => simp only [Sym2.lift_mk]; ring

theorem Cq_smul {V : Type} [Fintype V] (c : ℝ) (hc : 0 ≤ c) (d : V → V → ℝ) :
    Cq (fun u v => c * d u v) = c * Cq d := by
  unfold Cq
  have : ((fun w : V → ℝ => ∑ u, ∑ v, w u * w v * (c * d u v)) '' probVec V) =
      c • ((fun w : V → ℝ => ∑ u, ∑ v, w u * w v * d u v) '' probVec V) := by
    ext t
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨_, ⟨w, hw, rfl⟩, ?_⟩
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      ring
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨w, hw, ?_⟩
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      ring
  rw [this, Real.sSup_smul_of_nonneg hc, smul_eq_mul]
  ring

/-- **Normalization**: if the inequality holds whenever a given edge is a longest edge of length
`1`, it holds for every pseudometric of a class closed under positive scaling. -/
theorem bound_of_normalized {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : ℝ) (hL : 0 ≤ L) (P : (V → V → ℝ) → Prop)
    (hPscale : ∀ d c, P d → 0 < c → P (fun u v => c * d u v))
    (hPpm : ∀ d, P d → IsPseudometric d)
    (hcase : ∀ u v : V, G.Adj u v → ∀ d, P d → d u v = 1 → (∀ a b, G.Adj a b → d a b ≤ 1) →
      edgeSum G d ≤ L * Cq d) :
    ∀ d, P d → edgeSum G d ≤ L * Cq d := by
  intro d hd
  have hpm := hPpm d hd
  by_cases h0 : ∀ a b, G.Adj a b → d a b = 0
  · have : edgeSum G d = 0 := by
      unfold edgeSum
      refine Finset.sum_eq_zero fun e he => ?_
      induction e using Sym2.ind with
      | h a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        simp only [Sym2.lift_mk, h0 a b he, h0 b a he.symm]; ring
    rw [this]
    exact mul_nonneg hL (Cq_nonneg hpm.nonneg)
  · push Not at h0
    obtain ⟨a0, b0, hab0, hne⟩ := h0
    have hnemp : (G.edgeFinset).Nonempty := ⟨s(a0, b0), by simpa using hab0⟩
    obtain ⟨e0, he0, hmax⟩ := Finset.exists_max_image G.edgeFinset
      (Sym2.lift ⟨fun a b => d a b, fun a b => hpm.symm a b⟩) hnemp
    induction e0 using Sym2.ind with
    | h u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he0
      simp only [Sym2.lift_mk] at hmax
      have hM : 0 < d u v := by
        have h1 := hmax s(a0, b0) (by simpa using hab0)
        simp only [Sym2.lift_mk] at h1
        exact lt_of_lt_of_le (lt_of_le_of_ne (hpm.nonneg a0 b0) (Ne.symm hne)) h1
      have hd1 := hPscale d (1 / d u v) hd (by positivity)
      have key := hcase u v he0 _ hd1 (by
        show 1 / d u v * d u v = 1
        rw [one_div, inv_mul_cancel₀ hM.ne']) (by
        intro a b hab
        have := hmax s(a, b) (by simpa using hab)
        simp only [Sym2.lift_mk] at this
        show 1 / d u v * d a b ≤ 1
        rw [div_mul_eq_mul_div, one_mul, div_le_one hM]
        exact this)
      rw [edgeSum_smul, Cq_smul _ (by positivity)] at key
      have := mul_le_mul_of_nonneg_left key hM.le
      have h1 : d u v * (1 / d u v * edgeSum G d) = edgeSum G d := by
        field_simp
      have h2 : d u v * (L * (1 / d u v * Cq d)) = L * Cq d := by
        field_simp
      rw [h1, h2] at this
      exact this

/-! ### Automorphisms from permutation lists -/

/-- `σ` (a list) is a permutation of `{0, …, n−1}` preserving adjacency. -/
def autOK (n : ℕ) (adj : ℕ → ℕ → Bool) (σ : List ℕ) : Bool :=
  decide (σ.length = n) && (σ.all fun x => decide (x < n)) && σ.Nodup &&
    (List.range n).all fun u => (List.range n).all fun v =>
      adj u v == adj (σ.getD u 0) (σ.getD v 0)

theorem autOK_lt {n : ℕ} {adj : ℕ → ℕ → Bool} {σ : List ℕ} (h : autOK n adj σ = true) (u : Fin n) :
    σ.getD u 0 < n := by
  unfold autOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, hlt⟩, -⟩, -⟩ := h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact hlt _ (List.getElem_mem _)

/-- The automorphism of a permutation list. -/
noncomputable def isoOfPerm {n : ℕ} (G : SimpleGraph (Fin n)) (adj : ℕ → ℕ → Bool)
    (hG : ∀ u v : Fin n, G.Adj u v ↔ adj u v = true) (σ : List ℕ) (h : autOK n adj σ = true) :
    G ≃g G :=
  let f : Fin n → Fin n := fun u => ⟨σ.getD u 0, autOK_lt h u⟩
  have hf : Function.Injective f := by
    intro u v huv
    have h' := h
    unfold autOK at h'
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h'
    obtain ⟨⟨⟨hlen, -⟩, hnd⟩, -⟩ := h'
    have e : σ.getD u 0 = σ.getD v 0 := congrArg Fin.val huv
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at e
    exact Fin.ext ((List.Nodup.getElem_inj_iff (by simpa using hnd)).1 e)
  { toEquiv := Equiv.ofBijective f ((Finite.injective_iff_bijective).1 hf)
    map_rel_iff' := by
      intro u v
      simp only [Equiv.ofBijective_apply, hG, f]
      have h' := h
      unfold autOK at h'
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
        List.mem_range] at h'
      rw [← h'.2 u u.2 v v.2] }

theorem isoOfPerm_apply {n : ℕ} (G : SimpleGraph (Fin n)) (adj : ℕ → ℕ → Bool)
    (hG : ∀ u v : Fin n, G.Adj u v ↔ adj u v = true) (σ : List ℕ) (h : autOK n adj σ = true)
    (u : Fin n) : ((isoOfPerm G adj hG σ h u : Fin n) : ℕ) = σ.getD u 0 := rfl

/-! ### Paths -/

/-- `p` is a path from `u` to `v` in the graph `adj` (vertices below `n`). -/
def pathOK (n : ℕ) (adj : ℕ → ℕ → Bool) (u v : ℕ) : List ℕ → Bool
  | [] => false
  | [x] => decide (x = u) && decide (x = v) && decide (x < n)
  | x :: y :: p => decide (x = u) && decide (x < n) && adj x y && pathOK n adj y v (y :: p)

theorem pathOK_lt {n : ℕ} {adj : ℕ → ℕ → Bool} :
    ∀ (p : List ℕ) (u v : ℕ), pathOK n adj u v p = true → u < n ∧ v < n
  | [], u, v, h => by simp [pathOK] at h
  | [x], u, v, h => by
    simp only [pathOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact ⟨h, h⟩
  | x :: y :: p, u, v, h => by
    simp only [pathOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, hx⟩, -⟩, hr⟩ := h
    exact ⟨hx, (pathOK_lt (y :: p) y v hr).2⟩

theorem pathOK_ne_nil {n : ℕ} {adj : ℕ → ℕ → Bool} {u v : ℕ} {p : List ℕ}
    (h : pathOK n adj u v p = true) : 1 ≤ p.length := by
  cases p with
  | nil => simp [pathOK] at h
  | cons x l => simp

theorem path_bound {n : ℕ} (G : SimpleGraph (Fin n)) (adj : ℕ → ℕ → Bool)
    (hG : ∀ u v : Fin n, G.Adj u v ↔ adj u v = true) {d : Fin n → Fin n → ℝ}
    (hd : IsPseudometric d) (hcap : ∀ a b, G.Adj a b → d a b ≤ 1) :
    ∀ (p : List ℕ) (u v : ℕ) (hu : u < n) (hv : v < n), pathOK n adj u v p = true →
      d ⟨u, hu⟩ ⟨v, hv⟩ ≤ (p.length : ℝ) - 1
  | [], u, v, hu, hv, h => by simp [pathOK] at h
  | [x], u, v, hu, hv, h => by
    simp only [pathOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hxu, hxv⟩, -⟩ := h
    subst hxu; subst hxv
    simp [hd.self_eq_zero]
  | x :: y :: p, u, v, hu, hv, h => by
    have h' := h
    simp only [pathOK, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨⟨hxu, -⟩, hxy⟩, hr⟩ := h'
    subst hxu
    have hy : y < n := (pathOK_lt (y :: p) y v hr).1
    have ih := path_bound G adj hG hd hcap (y :: p) y v hy hv hr
    have hedge : d ⟨x, hu⟩ ⟨y, hy⟩ ≤ 1 := hcap _ _ ((hG _ _).2 hxy)
    have tri := hd.triangle ⟨x, hu⟩ ⟨y, hy⟩ ⟨v, hv⟩
    simp only [List.length_cons] at ih ⊢
    push_cast at ih ⊢
    linarith

/-! ### The file theorem with paths -/

/-- A certificate file, with shortest paths for all pairs discharging the root box and the
bound `D ≤ 10⁶`. -/
theorem Ctx.file_bound (C : Ctx) (hP : PairsOK C.n) (hN : C.N = (pairsList C.n).length)
    (hN4 : C.N < 4096) (G : SimpleGraph (Fin C.n)) [DecidableRel G.Adj]
    (hG : ∀ u v : Fin C.n, G.Adj u v ↔ C.adj u v = true) (nl : ℕ)
    (boxes : List (List (ℕ × QQ × QQ))) (root : List (ℕ × ℚ × ℚ)) (tree : BTree)
    (htree : Ctx.treeOK nl (fun i => boxes.getD i []) root tree = true) (leaves : ℕ → Leaf)
    (hleaves : ∀ i < nl, C.leafOK (boxes.getD i []) (leaves i) = true)
    (paths : List (List ℕ))
    (hpaths : (List.range C.N).all (fun k => pathOK C.n C.adj (pairOf C.n k).1 (pairOf C.n k).2
      (paths.getD k []) && decide ((paths.getD k []).length ≤ 1000001)) = true)
    (hroot : root.all (fun s => decide (s.2.1 ≤ 0) && decide (s.1 < C.N) &&
      decide ((((paths.getD s.1 []).length - 1 : ℕ) : ℚ) ≤ s.2.2)) = true)
    {d : Fin C.n → Fin C.n → ℝ} (hd : IsPseudometric d) (hpt : IsPtolemaic d)
    {a b : Fin C.n} (hab : a ≠ b) (hke : C.ke = pix C.n a b) (hab1 : d a b = 1)
    (hcap : ∀ u v, G.Adj u v → d u v ≤ 1) :
    edgeSum G d ≤ (C.L : ℝ) * Cq d := by
  have hDk : ∀ k < C.N, Dv C.n d k ≤ ((paths.getD k []).length - 1 : ℕ) := by
    intro k hk
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hpaths
    obtain ⟨hp, -⟩ := hpaths k hk
    have hpair := pathOK_lt _ _ _ hp
    have := path_bound G C.adj hG hd hcap (paths.getD k []) _ _ hpair.1 hpair.2 hp
    unfold Dv dpair
    rw [dif_pos hpair]
    push_cast [Nat.cast_sub (pathOK_ne_nil hp)]
    exact this
  refine C.file_sound hP hN hN4 G hG nl boxes root tree htree leaves hleaves hd hpt ?_ ?_ ?_ ?_
  · rw [hke, Dv_pix hP hd a.2 b.2 (fun h => hab (Fin.ext h)), hab1]
  · intro k hk
    by_cases hkN : k < C.N
    · unfold Ctx.isEdge at hk
      have hk' : k < (pairsList C.n).length := hN ▸ hkN
      obtain ⟨hpk, -⟩ := List.getElem?_eq_some_iff.1 (show (pairsList C.n)[k]? = some (pairOf C.n k) by
        unfold pairOf; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']; rfl)
      by_cases hpair : (pairOf C.n k).1 < C.n ∧ (pairOf C.n k).2 < C.n
      · unfold Dv dpair
        rw [dif_pos hpair]
        exact hcap _ _ ((hG _ _).2 hk)
      · unfold Dv dpair
        rw [dif_neg hpair]; norm_num
    · rw [Dv_out hd (by rw [← hN]; omega)]; norm_num
  · intro k
    by_cases hkN : k < C.N
    · have h1 := hDk k hkN
      simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hpaths
      have h2 := (hpaths k hkN).2
      have : (((paths.getD k []).length - 1 : ℕ) : ℝ) ≤ 1000000 := by
        have : (paths.getD k []).length - 1 ≤ 1000000 := by omega
        exact_mod_cast this
      linarith
    · rw [Dv_out hd (by rw [← hN]; omega)]; norm_num
  · intro s hs
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hroot
    obtain ⟨⟨h0, hsN⟩, hhi⟩ := hroot s hs
    constructor
    · exact le_trans (by exact_mod_cast h0) (Dv_nonneg hd _)
    · exact le_trans (hDk s.1 hsN) (by exact_mod_cast hhi)

/-! ### Combining the files of a graph -/

/-- The edge-orbit data are valid: for every edge `{u,v}`, the entry `(j, σ)` of its pair index
gives a file `j` and an automorphism `σ` mapping `{u,v}` onto the normalized pair of file `j`. -/
def orbitOK (n : ℕ) (adj : ℕ → ℕ → Bool) (reps : List (ℕ × ℕ)) (orbit : ℕ → ℕ × List ℕ) : Bool :=
  (List.range n).all fun u => (List.range n).all fun v =>
    !(decide (u < v) && adj u v) ||
      (let e := orbit (pix n u v)
       let r := reps.getD e.1 (0, 0)
       decide (e.1 < reps.length) && autOK n adj e.2 &&
         ((decide (e.2.getD u 0 = r.1) && decide (e.2.getD v 0 = r.2)) ||
          (decide (e.2.getD u 0 = r.2) && decide (e.2.getD v 0 = r.1))))

theorem graph_bound_of_files {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : ℕ → ℕ → Bool) (hG : ∀ u v : Fin n, G.Adj u v ↔ adj u v = true) (L : ℝ) (hL : 0 ≤ L)
    (reps : List (ℕ × ℕ))
    (hfiles : ∀ j < reps.length, ∀ d : Fin n → Fin n → ℝ, IsPseudometric d → IsPtolemaic d →
      ∀ a b : Fin n, (a : ℕ) = (reps.getD j (0, 0)).1 → (b : ℕ) = (reps.getD j (0, 0)).2 →
        d a b = 1 → (∀ u v, G.Adj u v → d u v ≤ 1) → edgeSum G d ≤ L * Cq d)
    (orbit : ℕ → ℕ × List ℕ) (horbit : orbitOK n adj reps orbit = true) :
    ∀ d : Fin n → Fin n → ℝ, IsPseudometric d → IsPtolemaic d → edgeSum G d ≤ L * Cq d := by
  intro d hd hpt
  refine bound_of_normalized G L hL (fun d => IsPseudometric d ∧ IsPtolemaic d)
    (fun d c h hc => ⟨?_, ?_⟩) (fun d h => h.1) ?_ d ⟨hd, hpt⟩
  · obtain ⟨h1, -⟩ := h
    exact ⟨fun x => by simp [h1.self_eq_zero], fun x y => by rw [h1.symm],
      fun x y z => by nlinarith [h1.triangle x y z]⟩
  · obtain ⟨-, h2⟩ := h
    intro a b c' e
    have := h2 a b c' e
    nlinarith [mul_pos hc hc]
  · -- the normalized case at an edge `{u, v}`, `u ≠ v`
    have main : ∀ u v : Fin n, (u : ℕ) < v → G.Adj u v → ∀ d, (IsPseudometric d ∧ IsPtolemaic d) →
        d u v = 1 → (∀ a b, G.Adj a b → d a b ≤ 1) → edgeSum G d ≤ L * Cq d := by
      intro u v huv hadj d ⟨hd, hpt⟩ h1 hcap
      have hcheck := horbit
      unfold orbitOK at hcheck
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      rcases hcheck u u.2 v v.2 with (h | h) | ⟨⟨hj, hσ⟩, hmap⟩
      · exact absurd huv h
      · exact absurd ((hG u v).1 hadj) (by simpa using h)
      set j := (orbit (pix n u v)).1
      set σl := (orbit (pix n u v)).2
      let φ := isoOfPerm G adj hG σl hσ
      let d' : Fin n → Fin n → ℝ := fun x y => d (φ.symm x) (φ.symm y)
      have hd' : IsPseudometric d' := hd.comp _
      have hpt' : IsPtolemaic d' := hpt.comp _
      have hcap' : ∀ a b, G.Adj a b → d' a b ≤ 1 := fun a b hab =>
        hcap _ _ (φ.symm.map_adj_iff.2 hab)
      have hval : ∀ x y : Fin n, d' (φ x) (φ y) = d x y := fun x y => by simp [d']
      have hfin : edgeSum G d' ≤ L * Cq d' := by
        rcases hmap with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · refine hfiles j hj d' hd' hpt' (φ u) (φ v) ?_ ?_ ?_ hcap'
          · rw [isoOfPerm_apply]; exact ha
          · rw [isoOfPerm_apply]; exact hb
          · rw [hval]; exact h1
        · refine hfiles j hj d' hd' hpt' (φ v) (φ u) ?_ ?_ ?_ hcap'
          · rw [isoOfPerm_apply]; exact hb
          · rw [isoOfPerm_apply]; exact ha
          · rw [hval, hd.symm]; exact h1
      have e1 : edgeSum G d' = edgeSum G d := edgeSum_iso φ.symm d
      have e2 : Cq d' = Cq d := by
        have := Cq_equiv φ.symm.toEquiv d
        simpa [d'] using this
      rw [e1, e2] at hfin
      exact hfin
    intro u v hadj d hP h1 hcap
    rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with h | h
    · exact main u v h hadj d hP h1 hcap
    · exact main v u h hadj.symm d hP (by rw [hP.1.symm]; exact h1) hcap

end CapsetPaper.PartII.Box

end
