module

public import CapsetPaper.PartII.Box.CDefs
public import CapsetPaper.PartII.Box.Assemble

/-!
# Soundness of the CAT(0) certificate checker

`CatRows d`: a Ptolemaic pseudometric satisfying all Berg–Nikolaev inequalities and all book rows
(24).  Configurations in CAT(0) spaces induce such pseudometrics ( `cat0_Ptolemaic`,
`cat0_bergNikolaev`, `cat0_book_row`), and the class is closed under positive scaling and
relabelling.  `Ctx.fileC_bound`: a CAT(0) certificate file proves `∑_E d ≤ L C(d)` for every `d`
of the class that is normalized at the file's pair and satisfies the file's chain triples.
-/

@[expose] public section

namespace CapsetPaper.PartII.Box

open Census

variable {n : ℕ}

/-- Ptolemaic pseudometrics with the Berg–Nikolaev inequalities and the book rows. -/
structure CatRows (d : Fin n → Fin n → ℝ) : Prop where
  pm : IsPseudometric d
  pt : IsPtolemaic d
  bn : ∀ x y z w : Fin n, d x z ^ 2 + d y w ^ 2 ≤ d x y ^ 2 + d y z ^ 2 + d z w ^ 2 + d w x ^ 2
  book : ∀ (a b c c' : Fin n) (t m1 m2 : ℝ), 0 < t → t < 1 → 0 < m1 → 0 < m2 →
    d c c' ≤ ((1 - t) * d c a ^ 2 + t * d c b ^ 2 - t * (1 - t) * d a b ^ 2 + m1 ^ 2) / (2 * m1) +
      ((1 - t) * d c' a ^ 2 + t * d c' b ^ 2 - t * (1 - t) * d a b ^ 2 + m2 ^ 2) / (2 * m2)

/-- The chain triples `(a, x₁, x₂)` hold: `d(a, x₁) ≤ d(a, x₂)`. -/
def ChainsHold (chains : List (ℕ × ℕ × ℕ)) (d : Fin n → Fin n → ℝ) : Prop :=
  ∀ t ∈ chains, dpair n d (t.1, t.2.1) ≤ dpair n d (t.1, t.2.2)

theorem xval_qc (d : Fin n → Fin n → ℝ) (k : ℕ) : xval n d (qc k) = Dv n d k ^ 2 := by
  unfold xval qc
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show (4 * k + 1) / 4 = k by omega]

theorem book_row_alg {D X1 Y1 Z X2 Y2 t m1 m2 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2)
    (h : D ≤ ((1 - t) * X1 + t * Y1 - t * (1 - t) * Z + m1 ^ 2) / (2 * m1) +
      ((1 - t) * X2 + t * Y2 - t * (1 - t) * Z + m2 ^ 2) / (2 * m2)) :
    1 * D + (-((1 - t) / (2 * m1)) * X1 + (-(t / (2 * m1)) * Y1 + (t * (1 - t) / (2 * m1) * Z +
      (-((1 - t) / (2 * m2)) * X2 + (-(t / (2 * m2)) * Y2 + (t * (1 - t) / (2 * m2) * Z + 0))))))
      ≤ m1 / 2 + m2 / 2 := by
  have e1 : ((1 - t) * X1 + t * Y1 - t * (1 - t) * Z + m1 ^ 2) / (2 * m1) =
      (1 - t) / (2 * m1) * X1 + t / (2 * m1) * Y1 - t * (1 - t) / (2 * m1) * Z + m1 / 2 := by
    field_simp
  have e2 : ((1 - t) * X2 + t * Y2 - t * (1 - t) * Z + m2 ^ 2) / (2 * m2) =
      (1 - t) / (2 * m2) * X2 + t / (2 * m2) * Y2 - t * (1 - t) / (2 * m2) * Z + m2 / 2 := by
    field_simp
  rw [e1, e2] at h
  linarith

namespace Ctx

variable (C : Ctx)

/-- **Row validity** for the CAT(0) labels. -/
theorem rowC_valid (hP : PairsOK C.n) (hN : C.N = (pairsList C.n).length) (hN4 : C.N < 4096)
    (chains : List (ℕ × ℕ × ℕ)) {d : Fin C.n → Fin C.n → ℝ} (hC : CatRows d)
    (hch : ChainsHold chains d) (hke : Dv C.n d C.ke = 1) {lo hi : List ℚ}
    (hv : Valid (Dv C.n d) lo hi) (lab : LabelC) {r : List (ℕ × ℚ) × ℚ × Bool}
    (hr : C.rowC chains lo hi lab = some r) :
    evalL (xval C.n d) (fullTerms r) ≤ r.2.1 := by
  cases lab with
  | old l => exact C.row_valid hP hN hN4 hC.pm hC.pt hke hv l hr
  | sqs k =>
    simp only [rowC, Option.some.injEq] at hr
    subst hr
    rw [evalL_fullTerms]
    simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xval_qc, xval_dc]
    have := hv k
    push_cast
    nlinarith [this.1, this.2]
  | sqt k t =>
    simp only [rowC, Option.some.injEq] at hr
    subst hr
    rw [evalL_fullTerms]
    simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xval_qc, xval_dc]
    push_cast
    nlinarith [sq_nonneg (Dv C.n d k - ((qv t : ℚ) : ℝ))]
  | bn x y z w =>
    simp only [rowC] at hr
    split_ifs at hr with h
    obtain ⟨hx, hy, hz, hw, hxy, hxz, hxw, hyz, hyw, hzw⟩ := h
    obtain rfl := (Option.some.inj hr).symm
    rw [evalL_fullTerms]
    simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xval_qc]
    rw [Dv_pix hP hC.pm hx hz hxz, Dv_pix hP hC.pm hy hw hyw, Dv_pix hP hC.pm hx hy hxy,
      Dv_pix hP hC.pm hy hz hyz, Dv_pix hP hC.pm hz hw hzw, Dv_pix hP hC.pm hw hx (Ne.symm hxw)]
    have := hC.bn ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨w, hw⟩
    push_cast
    linarith
  | book a b c c' tq m1q m2q =>
    simp only [rowC] at hr
    split_ifs at hr with h
    obtain ⟨ha, hb, hc, hc', hab, hac, hac', hbc, hbc', hcc', ht0, ht1, hm1, hm2⟩ := h
    obtain rfl := (Option.some.inj hr).symm
    rw [evalL_fullTerms]
    simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xval_qc,
      xval_dc]
    rw [Dv_pix hP hC.pm hc hc' hcc', Dv_pix hP hC.pm hc ha (Ne.symm hac),
      Dv_pix hP hC.pm hc hb (Ne.symm hbc), Dv_pix hP hC.pm ha hb hab,
      Dv_pix hP hC.pm hc' ha (Ne.symm hac'), Dv_pix hP hC.pm hc' hb (Ne.symm hbc')]
    have hbk := hC.book ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨c', hc'⟩ ((qv tq : ℚ) : ℝ) ((qv m1q : ℚ) : ℝ)
      ((qv m2q : ℚ) : ℝ) (by exact_mod_cast ht0) (by exact_mod_cast ht1) (by exact_mod_cast hm1)
      (by exact_mod_cast hm2)
    have := book_row_alg (by exact_mod_cast hm1) (by exact_mod_cast hm2) hbk
    push_cast
    exact this
  | sym a x1 x2 =>
    simp only [rowC] at hr
    split_ifs at hr with h
    obtain ⟨ha, hx1, hx2, hax1, hax2, hmem⟩ := h
    obtain rfl := (Option.some.inj hr).symm
    rw [evalL_fullTerms]
    simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xval_dc]
    have := hch _ hmem
    simp only [dpair, ha, hx1, hx2, and_self, dite_true] at this
    rw [Dv_pix hP hC.pm ha hx1 hax1, Dv_pix hP hC.pm ha hx2 hax2]
    push_cast
    linarith

theorem rowsOfC_spec (chains : List (ℕ × ℕ × ℕ)) {lo hi : List ℚ} :
    ∀ (ls : List (LabelC × QQ)) (rs : List ((List (ℕ × ℚ) × ℚ × Bool) × ℚ)),
      C.rowsOfC chains lo hi ls = some rs → ∀ p ∈ rs, ∃ lab, C.rowC chains lo hi lab = some p.1
  | [], rs, h => by
    simp only [rowsOfC, Option.some.injEq] at h
    subst h; simp
  | (lab, y) :: ls, rs, h => by
    simp only [rowsOfC] at h
    cases hr : C.rowC chains lo hi lab with
    | none => simp [hr] at h
    | some r =>
      cases hrs : C.rowsOfC chains lo hi ls with
      | none => simp [hr, hrs] at h
      | some rs' =>
        simp only [hr, hrs, Option.some.injEq] at h
        subst h
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨lab, hr⟩
        · exact rowsOfC_spec chains ls rs' hrs p hp

/-- **Soundness of a CAT(0) leaf certificate.** -/
theorem leafOKC_sound (hP : PairsOK C.n) (hN : C.N = (pairsList C.n).length) (hN4 : C.N < 4096)
    (G : SimpleGraph (Fin C.n)) [DecidableRel G.Adj]
    (hG : ∀ u v : Fin C.n, G.Adj u v ↔ C.adj u v = true) (chains : List (ℕ × ℕ × ℕ))
    {d : Fin C.n → Fin C.n → ℝ} (hC : CatRows d) (hch : ChainsHold chains d)
    (hke : Dv C.n d C.ke = 1) (hcap : ∀ k, C.isEdge k = true → Dv C.n d k ≤ 1)
    (hbig : ∀ k, Dv C.n d k ≤ 1000000) (boxq : List (ℕ × QQ × QQ)) (lf : LeafC)
    (hleaf : C.leafOKC chains boxq lf = true)
    (hbox : ∀ t ∈ boxv boxq, (t.2.1 : ℝ) ≤ Dv C.n d t.1 ∧ Dv C.n d t.1 ≤ t.2.2) :
    edgeSum G d ≤ (C.L : ℝ) * Cq d := by
  have hd := hC.pm
  unfold leafOKC at hleaf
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
  · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hrest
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
        (Ctx.agg (C.objective ++ rs.flatMap fun r => (fullTerms r.1).map fun t => (t.1, -(r.2 * t.2))))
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
      have hbnd : ((C.bound lo hi rs : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hb
      unfold bound at hbnd
      push_cast at hbnd hT
      rw [C.evalL_objective hN G hG hd] at hT
      rw [hneg] at hT
      rw [Rat.cast_list_sum] at hsum
      linarith

end Ctx

/-- **Soundness of a CAT(0) certificate file** (root box and `D ≤ 10⁶` discharged by paths). -/
theorem Ctx.fileC_bound (C : Ctx) (hP : PairsOK C.n) (hN : C.N = (pairsList C.n).length)
    (hN4 : C.N < 4096) (G : SimpleGraph (Fin C.n)) [DecidableRel G.Adj]
    (hG : ∀ u v : Fin C.n, G.Adj u v ↔ C.adj u v = true) (chains : List (ℕ × ℕ × ℕ)) (nl : ℕ)
    (boxes : List (List (ℕ × QQ × QQ))) (root : List (ℕ × ℚ × ℚ)) (tree : BTree)
    (htree : Ctx.treeOK nl (fun i => boxes.getD i []) root tree = true) (leaves : ℕ → LeafC)
    (hleaves : ∀ i < nl, C.leafOKC chains (boxes.getD i []) (leaves i) = true)
    (paths : List (List ℕ))
    (hpaths : (List.range C.N).all (fun k => pathOK C.n C.adj (pairOf C.n k).1 (pairOf C.n k).2
      (paths.getD k []) && decide ((paths.getD k []).length ≤ 1000001)) = true)
    (hroot : root.all (fun s => decide (s.2.1 ≤ 0) && decide (s.1 < C.N) &&
      decide ((((paths.getD s.1 []).length - 1 : ℕ) : ℚ) ≤ s.2.2)) = true)
    {d : Fin C.n → Fin C.n → ℝ} (hC : CatRows d) (hch : ChainsHold chains d)
    {a b : Fin C.n} (hab : a ≠ b) (hke : C.ke = pix C.n a b) (hab1 : d a b = 1)
    (hcap : ∀ u v, G.Adj u v → d u v ≤ 1) :
    edgeSum G d ≤ (C.L : ℝ) * Cq d := by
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
  refine C.leafOKC_sound hP hN hN4 G hG chains hC hch ?_ ?_ ?_ _ (leaves i) (hleaves i hi) hbox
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

/-- **A part of a CAT(0) certificate file**: a guillotine tree over a sub-box `B` with its leaves. -/
theorem Ctx.partC_bound (C : Ctx) (hP : PairsOK C.n) (hN : C.N = (pairsList C.n).length)
    (hN4 : C.N < 4096) (G : SimpleGraph (Fin C.n)) [DecidableRel G.Adj]
    (hG : ∀ u v : Fin C.n, G.Adj u v ↔ C.adj u v = true) (chains : List (ℕ × ℕ × ℕ)) (nl : ℕ)
    (boxes : List (List (ℕ × QQ × QQ))) (B : List (ℕ × QQ × QQ)) (tree : BTree)
    (htree : Ctx.treeOK nl (fun i => boxes.getD i []) (boxv B) tree = true) (leaves : ℕ → LeafC)
    (hleaves : ∀ i < nl, C.leafOKC chains (boxes.getD i []) (leaves i) = true)
    {d : Fin C.n → Fin C.n → ℝ} (hC : CatRows d) (hch : ChainsHold chains d)
    (hke : Dv C.n d C.ke = 1) (hcap : ∀ k, C.isEdge k = true → Dv C.n d k ≤ 1)
    (hbig : ∀ k, Dv C.n d k ≤ 1000000)
    (hB : ∀ s ∈ boxv B, (s.2.1 : ℝ) ≤ Dv C.n d s.1 ∧ Dv C.n d s.1 ≤ s.2.2) :
    edgeSum G d ≤ (C.L : ℝ) * Cq d := by
  obtain ⟨i, hi, hbox⟩ := treeOK_cover nl (fun i => boxes.getD i []) tree (boxv B) htree
    (Dv C.n d) hB
  exact C.leafOKC_sound hP hN hN4 G hG chains hC hch hke hcap hbig _ (leaves i) (hleaves i hi) hbox

/-- **Soundness of a CAT(0) certificate file split into parts** (a top guillotine tree whose
leaves are the root boxes of the parts; root box and `D ≤ 10⁶` discharged by paths). -/
theorem Ctx.fileC_parts (C : Ctx) (hP : PairsOK C.n) (hN : C.N = (pairsList C.n).length)
    (G : SimpleGraph (Fin C.n)) [DecidableRel G.Adj]
    (hG : ∀ u v : Fin C.n, G.Adj u v ↔ C.adj u v = true) (chains : List (ℕ × ℕ × ℕ)) (np : ℕ)
    (pboxes : List (List (ℕ × QQ × QQ))) (root : List (ℕ × ℚ × ℚ)) (tree0 : BTree)
    (htree0 : Ctx.treeOK np (fun p => pboxes.getD p []) root tree0 = true)
    (hparts : ∀ p < np, ∀ d : Fin C.n → Fin C.n → ℝ, CatRows d → ChainsHold chains d →
      Dv C.n d C.ke = 1 → (∀ k, C.isEdge k = true → Dv C.n d k ≤ 1) →
      (∀ k, Dv C.n d k ≤ 1000000) →
      (∀ s ∈ boxv (pboxes.getD p []), (s.2.1 : ℝ) ≤ Dv C.n d s.1 ∧ Dv C.n d s.1 ≤ s.2.2) →
      edgeSum G d ≤ (C.L : ℝ) * Cq d)
    (paths : List (List ℕ))
    (hpaths : (List.range C.N).all (fun k => pathOK C.n C.adj (pairOf C.n k).1 (pairOf C.n k).2
      (paths.getD k []) && decide ((paths.getD k []).length ≤ 1000001)) = true)
    (hroot : root.all (fun s => decide (s.2.1 ≤ 0) && decide (s.1 < C.N) &&
      decide ((((paths.getD s.1 []).length - 1 : ℕ) : ℚ) ≤ s.2.2)) = true)
    {d : Fin C.n → Fin C.n → ℝ} (hC : CatRows d) (hch : ChainsHold chains d)
    {a b : Fin C.n} (hab : a ≠ b) (hke : C.ke = pix C.n a b) (hab1 : d a b = 1)
    (hcap : ∀ u v, G.Adj u v → d u v ≤ 1) :
    edgeSum G d ≤ (C.L : ℝ) * Cq d := by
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
  obtain ⟨p, hp, hbox⟩ := treeOK_cover np (fun p => pboxes.getD p []) tree0 root htree0 (Dv C.n d) (by
    intro s hs
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hroot
    obtain ⟨⟨h0, hsN⟩, hhi⟩ := hroot s hs
    constructor
    · exact le_trans (by exact_mod_cast h0) (Dv_nonneg hd _)
    · exact le_trans (hDk s.1 hsN) (by exact_mod_cast hhi))
  refine hparts p hp d hC hch ?_ ?_ ?_ hbox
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

end CapsetPaper.PartII.Box

end
