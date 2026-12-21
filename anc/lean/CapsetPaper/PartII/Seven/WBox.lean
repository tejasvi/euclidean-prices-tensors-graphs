module

public import CapsetPaper.PartII.Box.Assemble

/-!
# Weighted box certificates (Theorem 8.34 (ii), weighted false-twin quotients)

The package's box checker `Box.Ctx.leafOK` certifies `∑_E d − L C(d) ≤ 0` on a box.  For a graph with
edge weights `w` the objective is `∑_E w_e d(e) − L C(d)`.  `wleafOK C wp` is `leafOK` with this weighted
objective (`wobjective`; the weight of the pair with index `k` is `wp (pairOf n k)`); all other parts of
the check — the trace replay, the rows and their validity, the interval bounds — are the package's, and
so is their soundness.  `wleafOK_sound`, `wfile_sound`, `wfile_bound` are the weighted versions of
`Ctx.leafOK_sound`, `Ctx.file_sound`, `Ctx.file_bound`, with the same proofs.
-/

@[expose] public section

namespace CapsetPaper.PartII.Seven.WBox

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Box.Ctx CapsetPaper.PartII.Census

/-- The weighted objective `∑_E w_k d_k − L z − 1000 s`. -/
def wobjective (C : Ctx) (wp : ℕ × ℕ → ℚ) : List (ℕ × ℚ) :=
  (zc, -C.L) :: (sc, -1000) :: ((List.range C.N).filterMap fun k =>
    if C.isEdge k then some (dc k, wp (pairOf C.n k)) else none)

/-- The weak-duality bound of a leaf, for the weighted objective. -/
def wbound (C : Ctx) (wp : ℕ × ℕ → ℚ) (lo hi : List ℚ)
    (rs : List ((List (ℕ × ℚ) × ℚ × Bool) × ℚ)) : ℚ :=
  (rs.map fun r => r.2 * r.1.2.1).sum +
    ((agg (wobjective C wp ++ rs.flatMap fun r => (fullTerms r.1).map fun t => (t.1, -(r.2 * t.2)))).map
      fun t => maxTerm t.2 (vlo lo hi t.1) (vhi lo hi t.1)).sum

/-- The check of one leaf with (stored) box `boxq`, for the weighted objective. -/
def wleafOK (C : Ctx) (wp : ℕ × ℕ → ℚ) (boxq : List (ℕ × QQ × QQ)) (lf : Leaf) : Bool :=
  C.traceOK lf.trace &&
  let p := C.replay (boxv boxq) lf.trace
  if lf.empty then (List.range C.N).any fun k => decide (get p.2 k < get p.1 k)
  else
    let lo := lf.lo.map qv
    let hi := lf.hi.map qv
    lo.length = C.N && hi.length = C.N &&
    (List.range C.N).all (fun k => decide (0 ≤ get lo k) && decide (get lo k ≤ get p.1 k) &&
      decide (get p.2 k ≤ get hi k)) &&
    match C.rowsOf lo hi lf.rows with
    | none => false
    | some rs => (rs.all fun r => decide (0 ≤ r.2)) && decide (wbound C wp lo hi rs ≤ 0)

/-- The weighted edge sum `∑_k w_k d_k` over the edges of `C`. -/
noncomputable def wsum (C : Ctx) (wp : ℕ × ℕ → ℚ) (d : Fin C.n → Fin C.n → ℝ) : ℝ :=
  ∑ k ∈ Finset.range C.N, if C.isEdge k then (wp (pairOf C.n k) : ℝ) * Dv C.n d k else 0

theorem evalL_wobjective (C : Ctx) (wp : ℕ × ℕ → ℚ) (d : Fin C.n → Fin C.n → ℝ) :
    evalL (xval C.n d) (wobjective C wp) = wsum C wp d - (C.L : ℝ) * Cq d := by
  unfold wobjective
  rw [evalL_cons, evalL_cons, xval_zc, xval_sc]
  have hE : evalL (xval C.n d) ((List.range C.N).filterMap fun k =>
      if C.isEdge k then some (dc k, wp (pairOf C.n k)) else none) = wsum C wp d := by
    unfold evalL wsum
    rw [List.map_filterMap]
    have : ∀ k, Option.map (fun t : ℕ × ℚ => (t.2 : ℝ) * xval C.n d t.1)
        (if C.isEdge k then some (dc k, wp (pairOf C.n k)) else none) =
        if C.isEdge k = true then some ((wp (pairOf C.n k) : ℝ) * Dv C.n d k) else none := by
      intro k; split_ifs <;> simp [xval_dc]
    simp only [this]
    rw [sum_filterMap_ite, sum_map_range_list]
  rw [hE]
  push_cast
  ring

/-- **Soundness of a weighted leaf certificate.** -/
theorem wleafOK_sound (C : Ctx) (wp : ℕ × ℕ → ℚ) (hP : PairsOK C.n)
    (hN : C.N = (pairsList C.n).length) (hN4 : C.N < 4096)
    {d : Fin C.n → Fin C.n → ℝ} (hd : IsPseudometric d) (hpt : IsPtolemaic d)
    (hke : Dv C.n d C.ke = 1) (hcap : ∀ k, C.isEdge k = true → Dv C.n d k ≤ 1)
    (hbig : ∀ k, Dv C.n d k ≤ 1000000) (boxq : List (ℕ × QQ × QQ)) (lf : Leaf)
    (hleaf : wleafOK C wp boxq lf = true)
    (hbox : ∀ t ∈ boxv boxq, (t.2.1 : ℝ) ≤ Dv C.n d t.1 ∧ Dv C.n d t.1 ≤ t.2.2) :
    wsum C wp d ≤ (C.L : ℝ) * Cq d := by
  unfold wleafOK at hleaf
  simp only [Bool.and_eq_true] at hleaf
  obtain ⟨htr, hrest⟩ := hleaf
  have hval := C.replay_valid hP hN hd (boxv boxq) lf.trace htr hke hbox hcap hbig
  split_ifs at hrest with hemp
  · exfalso
    obtain ⟨k, -, hk⟩ := List.any_eq_true.1 hrest
    have h1 := hval k
    have : ((get (C.replay (boxv boxq) lf.trace).2 k : ℚ) : ℝ) <
        ((get (C.replay (boxv boxq) lf.trace).1 k : ℚ) : ℝ) := by
      exact_mod_cast (decide_eq_true_iff.1 hk)
    linarith [h1.1, h1.2]
  · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at hrest
    obtain ⟨⟨⟨hlen1, hlen2⟩, hbounds⟩, hlp⟩ := hrest
    set lo := lf.lo.map qv
    set hi := lf.hi.map qv
    have hv : Valid (Dv C.n d) lo hi := by
      intro k
      by_cases hk : k < C.N
      · obtain ⟨⟨_, h1⟩, h2⟩ := hbounds k hk
        have := hval k
        constructor
        · exact le_trans (by exact_mod_cast h1) this.1
        · exact le_trans this.2 (by exact_mod_cast h2)
      · have h0 : Dv C.n d k = 0 := Dv_out hd (by rw [← hN]; omega)
        rw [get_length_le (by rw [hlen1]; omega), get_length_le (by rw [hlen2]; omega), h0]
        simp
    have hlo : ∀ k, 0 ≤ get lo k := by
      intro k
      by_cases hk : k < C.N
      · exact (hbounds k hk).1.1
      · rw [get_length_le (by rw [hlen1]; omega)]
    cases hrs : C.rowsOf lo hi lf.rows with
    | none => simp [hrs] at hlp
    | some rs =>
      simp only [hrs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hlp
      obtain ⟨hy, hb⟩ := hlp
      set x := xval C.n d
      have hrow : ∀ p ∈ rs, evalL x (fullTerms p.1) ≤ (p.1.2.1 : ℝ) := by
        intro p hp
        obtain ⟨lab, hl⟩ := C.rowsOf_spec lf.rows rs hrs p hp
        exact C.row_valid hP hN hN4 hd hpt hke hv lab hl
      have hT := evalL_le_sum_maxTerm x (vlo lo hi) (vhi lo hi)
        (agg (wobjective C wp ++ rs.flatMap fun r => (fullTerms r.1).map fun t => (t.1, -(r.2 * t.2))))
        (C.vbounds hP hd hv hlo)
      rw [evalL_agg, evalL_append, evalL_flatMap] at hT
      have hsum : ((rs.map fun r => (r.2 : ℝ) * evalL x (fullTerms r.1))).sum ≤
          (((rs.map fun r => r.2 * r.1.2.1).sum : ℚ) : ℝ) := by
        rw [Rat.cast_list_sum, List.map_map]
        apply List.sum_le_sum
        intro p hp
        simp only [Function.comp]
        push_cast
        exact mul_le_mul_of_nonneg_left (hrow p hp) (by exact_mod_cast hy p hp)
      have hneg : ((rs.map fun r => -(r.2 : ℝ) * evalL x (fullTerms r.1))).sum =
          -((rs.map fun r => (r.2 : ℝ) * evalL x (fullTerms r.1))).sum := by
        rw [← sum_map_neg']; congr 1; refine List.map_congr_left fun r _ => ?_; ring
      have hbnd : ((wbound C wp lo hi rs : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hb
      unfold wbound at hbnd
      push_cast at hbnd hT
      rw [evalL_wobjective C wp d] at hT
      rw [hneg] at hT
      rw [Rat.cast_list_sum] at hsum
      linarith

/-- **Soundness of a weighted certificate file.** -/
theorem wfile_sound (C : Ctx) (wp : ℕ × ℕ → ℚ) (hP : PairsOK C.n)
    (hN : C.N = (pairsList C.n).length) (hN4 : C.N < 4096) (nl : ℕ)
    (boxes : List (List (ℕ × QQ × QQ))) (root : List (ℕ × ℚ × ℚ)) (tree : BTree)
    (htree : Ctx.treeOK nl (fun i => boxes.getD i []) root tree = true) (leaves : ℕ → Leaf)
    (hleaves : ∀ i < nl, wleafOK C wp (boxes.getD i []) (leaves i) = true)
    {d : Fin C.n → Fin C.n → ℝ} (hd : IsPseudometric d) (hpt : IsPtolemaic d)
    (hke : Dv C.n d C.ke = 1) (hcap : ∀ k, C.isEdge k = true → Dv C.n d k ≤ 1)
    (hbig : ∀ k, Dv C.n d k ≤ 1000000)
    (hroot : ∀ s ∈ root, (s.2.1 : ℝ) ≤ Dv C.n d s.1 ∧ Dv C.n d s.1 ≤ s.2.2) :
    wsum C wp d ≤ (C.L : ℝ) * Cq d := by
  obtain ⟨i, hi, hbox⟩ := treeOK_cover nl (fun i => boxes.getD i []) tree root htree (Dv C.n d) hroot
  exact wleafOK_sound C wp hP hN hN4 hd hpt hke hcap hbig _ (leaves i) (hleaves i hi) hbox

/-- A weighted certificate file, with shortest paths for all pairs discharging the root box. -/
theorem wfile_bound (C : Ctx) (wp : ℕ × ℕ → ℚ) (hP : PairsOK C.n)
    (hN : C.N = (pairsList C.n).length) (hN4 : C.N < 4096) (G : SimpleGraph (Fin C.n))
    [DecidableRel G.Adj] (hG : ∀ u v : Fin C.n, G.Adj u v ↔ C.adj u v = true) (nl : ℕ)
    (boxes : List (List (ℕ × QQ × QQ))) (root : List (ℕ × ℚ × ℚ)) (tree : BTree)
    (htree : Ctx.treeOK nl (fun i => boxes.getD i []) root tree = true) (leaves : ℕ → Leaf)
    (hleaves : ∀ i < nl, wleafOK C wp (boxes.getD i []) (leaves i) = true)
    (paths : List (List ℕ))
    (hpaths : (List.range C.N).all (fun k => pathOK C.n C.adj (pairOf C.n k).1 (pairOf C.n k).2
      (paths.getD k []) && decide ((paths.getD k []).length ≤ 1000001)) = true)
    (hroot : root.all (fun s => decide (s.2.1 ≤ 0) && decide (s.1 < C.N) &&
      decide ((((paths.getD s.1 []).length - 1 : ℕ) : ℚ) ≤ s.2.2)) = true)
    {d : Fin C.n → Fin C.n → ℝ} (hd : IsPseudometric d) (hpt : IsPtolemaic d)
    {a b : Fin C.n} (hab : a ≠ b) (hke : C.ke = pix C.n a b) (hab1 : d a b = 1)
    (hcap : ∀ u v, G.Adj u v → d u v ≤ 1) :
    wsum C wp d ≤ (C.L : ℝ) * Cq d := by
  have hDk : ∀ k < C.N, Dv C.n d k ≤ ((paths.getD k []).length - 1 : ℕ) := by
    intro k hk
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hpaths
    obtain ⟨hp, -⟩ := hpaths k hk
    have hpair := pathOK_lt _ _ _ hp
    have := path_bound G C.adj hG hd hcap (paths.getD k []) _ _ hpair.1 hpair.2 hp
    unfold Dv dpair
    rw [dite_eq_left hpair]
    push_cast [Nat.cast_sub (pathOK_ne_nil hp)]
    exact this
  refine wfile_sound C wp hP hN hN4 nl boxes root tree htree leaves hleaves hd hpt ?_ ?_ ?_ ?_
  · rw [hke, Dv_pix hP hd a.2 b.2 (fun h => hab (Fin.ext h)), hab1]
  · intro k hk
    by_cases hkN : k < C.N
    · unfold Ctx.isEdge at hk
      by_cases hpair : (pairOf C.n k).1 < C.n ∧ (pairOf C.n k).2 < C.n
      · unfold Dv dpair
        rw [dite_eq_left hpair]
        exact hcap _ _ ((hG _ _).2 hk)
      · unfold Dv dpair
        rw [dite_eq_right hpair]; norm_num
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

/-- The weighted sum as a sum over the pairs `u < v`. -/
theorem wsum_eq (C : Ctx) (wp : ℕ × ℕ → ℚ) (hN : C.N = (pairsList C.n).length)
    (d : Fin C.n → Fin C.n → ℝ) :
    wsum C wp d = ∑ u : Fin C.n, ∑ v : Fin C.n,
      if u < v then (if C.adj u v = true then (wp (u, v) : ℝ) * d u v else 0) else 0 := by
  unfold wsum
  rw [hN]
  have hs := sum_range_pairOf C.n (fun p => if C.adj p.1 p.2 = true then (wp p : ℝ) * dpair C.n d p else 0)
  rw [show (∑ k ∈ Finset.range (pairsList C.n).length,
      if C.isEdge k = true then (wp (pairOf C.n k) : ℝ) * Dv C.n d k else 0) =
      ∑ k ∈ Finset.range (pairsList C.n).length,
        (if C.adj (pairOf C.n k).1 (pairOf C.n k).2 = true then
          (wp (pairOf C.n k) : ℝ) * dpair C.n d (pairOf C.n k) else 0) from rfl, hs]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : u < v
  · rw [ite_eq_left huv, ite_eq_left huv]
    by_cases ha : C.adj u v = true
    · rw [ite_eq_left ha, ite_eq_left ha]
      simp [dpair]
    · rw [ite_eq_right ha, ite_eq_right ha]
  · rw [ite_eq_right huv, ite_eq_right huv]

end CapsetPaper.PartII.Seven.WBox

end
