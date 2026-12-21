module

public import CapsetPaper.PartII.Box.CAssemble
public import CapsetPaper.PartII.Seven.WAssemble

/-!
# Weighted box certificates with CAT(0) rows (Theorem 8.34 (ii), four weighted quotients)

`wleafOKC C wp chains` is the package's `Ctx.leafOKC` with the weighted objective of `WBox`; its
soundness (`wleafOKC_sound`, `wfileC_bound`) has the proofs of `Ctx.leafOKC_sound` and
`Ctx.fileC_bound`, and `wgraphC_bound_of_files` combines the files of a weighted graph as
`Box.graphC_bound_of_files`.  `cat_twin_lift` transfers the bound from the quotient to `G` for
configurations in CAT(0) spaces.
-/

@[expose] public section

namespace CapsetPaper.PartII.Seven.WBox

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Box.Ctx CapsetPaper.PartII.Census

/-- The check of one leaf with CAT(0) labels, for the weighted objective. -/
def wleafOKC (C : Ctx) (wp : ℕ × ℕ → ℚ) (chains : List (ℕ × ℕ × ℕ)) (boxq : List (ℕ × QQ × QQ))
    (lf : LeafC) : Bool :=
  C.traceOK lf.trace &&
  let p := C.replay (boxv boxq) lf.trace
  if lf.empty then (List.range C.N).any fun k => decide (get p.2 k < get p.1 k)
  else
    let lo := lf.lo.map qv
    let hi := lf.hi.map qv
    lo.length = C.N && hi.length = C.N &&
    (List.range C.N).all (fun k => decide (0 ≤ get lo k) && decide (get lo k ≤ get p.1 k) &&
      decide (get p.2 k ≤ get hi k)) &&
    match C.rowsOfC chains lo hi lf.rows with
    | none => false
    | some rs => (rs.all fun r => decide (0 ≤ r.2)) && decide (wbound C wp lo hi rs ≤ 0)

/-- **Soundness of a weighted leaf certificate with CAT(0) rows.** -/
theorem wleafOKC_sound (C : Ctx) (wp : ℕ × ℕ → ℚ) (hP : PairsOK C.n)
    (hN : C.N = (pairsList C.n).length) (hN4 : C.N < 4096)
    (chains : List (ℕ × ℕ × ℕ))
    {d : Fin C.n → Fin C.n → ℝ} (hC : CatRows d) (hch : ChainsHold chains d)
    (hke : Dv C.n d C.ke = 1) (hcap : ∀ k, C.isEdge k = true → Dv C.n d k ≤ 1)
    (hbig : ∀ k, Dv C.n d k ≤ 1000000) (boxq : List (ℕ × QQ × QQ)) (lf : LeafC)
    (hleaf : wleafOKC C wp chains boxq lf = true)
    (hbox : ∀ t ∈ boxv boxq, (t.2.1 : ℝ) ≤ Dv C.n d t.1 ∧ Dv C.n d t.1 ≤ t.2.2) :
    wsum C wp d ≤ (C.L : ℝ) * Cq d := by
  have hd := hC.pm
  unfold wleafOKC at hleaf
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
    cases hrs : C.rowsOfC chains lo hi lf.rows with
    | none => simp [hrs] at hlp
    | some rs =>
      simp only [hrs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hlp
      obtain ⟨hy, hb⟩ := hlp
      set x := xval C.n d
      have hrow : ∀ p ∈ rs, evalL x (fullTerms p.1) ≤ (p.1.2.1 : ℝ) := by
        intro p hp
        obtain ⟨lab, hl⟩ := C.rowsOfC_spec chains lf.rows rs hrs p hp
        exact C.rowC_valid hP hN hN4 chains hC hch hke hv lab hl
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

/-- A weighted certificate file with CAT(0) rows, with shortest paths discharging the root box. -/
theorem wfileC_bound (C : Ctx) (wp : ℕ × ℕ → ℚ) (hP : PairsOK C.n)
    (hN : C.N = (pairsList C.n).length) (hN4 : C.N < 4096) (G : SimpleGraph (Fin C.n))
    [DecidableRel G.Adj] (hG : ∀ u v : Fin C.n, G.Adj u v ↔ C.adj u v = true)
    (chains : List (ℕ × ℕ × ℕ)) (nl : ℕ)
    (boxes : List (List (ℕ × QQ × QQ))) (root : List (ℕ × ℚ × ℚ)) (tree : BTree)
    (htree : Ctx.treeOK nl (fun i => boxes.getD i []) root tree = true) (leaves : ℕ → LeafC)
    (hleaves : ∀ i < nl, wleafOKC C wp chains (boxes.getD i []) (leaves i) = true)
    (paths : List (List ℕ))
    (hpaths : (List.range C.N).all (fun k => pathOK C.n C.adj (pairOf C.n k).1 (pairOf C.n k).2
      (paths.getD k []) && decide ((paths.getD k []).length ≤ 1000001)) = true)
    (hroot : root.all (fun s => decide (s.2.1 ≤ 0) && decide (s.1 < C.N) &&
      decide ((((paths.getD s.1 []).length - 1 : ℕ) : ℚ) ≤ s.2.2)) = true)
    {d : Fin C.n → Fin C.n → ℝ} (hC : CatRows d) (hch : ChainsHold chains d)
    {a b : Fin C.n} (hab : a ≠ b) (hke : C.ke = pix C.n a b) (hab1 : d a b = 1)
    (hcap : ∀ u v, G.Adj u v → d u v ≤ 1) :
    wsum C wp d ≤ (C.L : ℝ) * Cq d := by
  have hd := hC.pm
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
  obtain ⟨i, hi, hbox⟩ := treeOK_cover nl (fun i => boxes.getD i []) tree root htree (Dv C.n d) (by
    intro s hs
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hroot
    obtain ⟨⟨h0, hsN⟩, hhi⟩ := hroot s hs
    constructor
    · exact le_trans (by exact_mod_cast h0) (Dv_nonneg hd _)
    · exact le_trans (hDk s.1 hsN) (by exact_mod_cast hhi))
  refine wleafOKC_sound C wp hP hN hN4 chains hC hch ?_ ?_ ?_ _ (leaves i) (hleaves i hi) hbox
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


theorem wgraphC_bound_of_files {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (adj : ℕ → ℕ → Bool) (hG : ∀ u v : Fin m, G.Adj u v ↔ adj u v = true)
    (wp : ℕ × ℕ → ℚ) (L : ℝ) (hL : 0 ≤ L)
    (reps : List (ℕ × ℕ))
    (hfiles : ∀ j < reps.length, ∀ d : Fin m → Fin m → ℝ, CatRows d →
      ∀ a b : Fin m, (a : ℕ) = (reps.getD j (0, 0)).1 → (b : ℕ) = (reps.getD j (0, 0)).2 →
        d a b = 1 → (∀ u v, G.Adj u v → d u v ≤ 1) → wedge m adj wp d ≤ L * Cq d)
    (orbit : ℕ → ℕ × List ℕ) (horbit : orbitOK m adj reps orbit = true)
    (hwt : ∀ u v : Fin m, u < v → adj u v = true → wtOK m adj wp (orbit (pix m u v)).2 = true) :
    ∀ d : Fin m → Fin m → ℝ, CatRows d → wedge m adj wp d ≤ L * Cq d := by
  intro d hdC
  refine wbound_of_normalized G adj hG wp L hL CatRows (fun d c h hc => h.scale hc) (fun d h => h.pm)
    ?_ d hdC
  · have main : ∀ u v : Fin m, (u : ℕ) < v → G.Adj u v → ∀ d, CatRows d →
        d u v = 1 → (∀ a b, G.Adj a b → d a b ≤ 1) → wedge m adj wp d ≤ L * Cq d := by
      intro u v huv hadj d hC h1 hcap
      have hd := hC.pm
      have hcheck := horbit
      unfold orbitOK at hcheck
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      rcases hcheck u u.2 v v.2 with (h | h) | ⟨⟨hj, hσ⟩, hmap⟩
      · exact absurd huv h
      · exact absurd ((hG u v).1 hadj) (by simpa using h)
      have hwσ := hwt u v (Fin.lt_def.mpr huv) ((hG u v).1 hadj)
      set j := (orbit (pix m u v)).1
      set σl := (orbit (pix m u v)).2
      let φ := isoOfPerm G adj hG σl hσ
      let d' : Fin m → Fin m → ℝ := fun x y => d (φ.symm x) (φ.symm y)
      have hC' : CatRows d' := hC.comp _
      have hcap' : ∀ a b, G.Adj a b → d' a b ≤ 1 := fun a b hab =>
        hcap _ _ (φ.symm.map_adj_iff.2 hab)
      have hval : ∀ x y : Fin m, d' (φ x) (φ y) = d x y := fun x y => by simp [d']
      have hfin : wedge m adj wp d' ≤ L * Cq d' := by
        rcases hmap with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · refine hfiles j hj d' hC' (φ u) (φ v) ?_ ?_ ?_ hcap'
          · rw [isoOfPerm_apply]; exact ha
          · rw [isoOfPerm_apply]; exact hb
          · rw [hval]; exact h1
        · refine hfiles j hj d' hC' (φ v) (φ u) ?_ ?_ ?_ hcap'
          · rw [isoOfPerm_apply]; exact hb
          · rw [isoOfPerm_apply]; exact ha
          · rw [hval, hd.symm]; exact h1
      have e1 : wedge m adj wp d' = wedge m adj wp d := wedge_aut G adj hG wp σl hσ hwσ hd
      have e2 : Cq d' = Cq d := by
        have := Cq_equiv φ.symm.toEquiv d
        simpa [d'] using this
      rw [e1, e2] at hfin
      exact hfin
    intro u v hadj d hP h1 hcap
    rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with h | h
    · exact main u v h hadj d hP h1 hcap
    · exact main v u h hadj.symm d hP (by rw [hP.pm.symm]; exact h1) hcap

theorem isPseudometric_of_config {V : Type} {d : V → V → ℝ} (h : IsCAT0Config d) :
    IsPseudometric d := by
  obtain ⟨Y, _, _, x, hx⟩ := h
  refine ⟨fun a => by rw [hx, dist_self], fun a b => by rw [hx, hx, dist_comm],
    fun a b c => by rw [hx, hx, hx]; exact dist_triangle _ _ _⟩

theorem catRows_of_config_comp {n m : ℕ} {d : Fin n → Fin n → ℝ} (h : IsCAT0Config d)
    (f : Fin m → Fin n) : CatRows (fun a b => d (f a) (f b)) := by
  obtain ⟨Y, _, hY, x, hx⟩ := h
  have e : (fun a b => d (f a) (f b)) = fun a b => dist ((x ∘ f) a) ((x ∘ f) b) := by
    funext a b; rw [hx]; rfl
  rw [e]
  exact catRows_of_cat0 hY (x ∘ f)

/-- **False-twin lift for configurations in CAT(0) spaces.** -/
theorem cat_twin_lift {n m : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : ℕ → ℕ → Bool) (wp : ℕ × ℕ → ℚ) (S : List (List ℕ)) (hS : 0 < S.length)
    (hlift : liftOK n m hn G adj wp S = true) (L : ℝ)
    (hQ : ∀ d' : Fin m → Fin m → ℝ, CatRows d' → wedge m adj wp d' ≤ L * Cq d') (hL : 0 ≤ L) :
    ∀ d : Fin n → Fin n → ℝ, IsCAT0Config d → edgeSum G d ≤ L * Cq d :=
  twin_lift hn G adj wp S hS hlift L IsCAT0Config CatRows (fun _ h => isPseudometric_of_config h)
    (fun _ h f => catRows_of_config_comp h f) hQ hL

end CapsetPaper.PartII.Seven.WBox

end
