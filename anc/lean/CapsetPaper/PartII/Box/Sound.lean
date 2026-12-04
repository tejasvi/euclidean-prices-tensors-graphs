module

public import CapsetPaper.PartII.Box.Defs
public import CapsetPaper.PartII.Identity

/-!
# Soundness of the box-certificate checker

For a pseudometric `d` on `Fin n` write `D k = d(i, j)` for the pair `(i, j)` with index `k`.

* `replay_valid` — interval propagation along a trace of triangle inferences keeps
  `lo_k ≤ D k ≤ hi_k`.
* `row_valid` — every row rebuilt from a valid label holds at the point
  `x* = (D, D², D D, C(d), 0)` (Ptolemaic pseudometrics).
* `leafOK_sound` — a valid leaf certificate gives `∑_E d ≤ L C(d)` for every admissible `d` in the
  leaf box (weak duality); an empty leaf contains no admissible `d`.
* `treeOK_cover` — the leaves of a valid tree cover the root box.
-/

@[expose] public section

namespace CapsetPaper.PartII.Box

open Census Finset

/-! ### List lemmas -/

theorem get_set (l : List ℚ) (a k : ℕ) (v : ℚ) :
    get (l.set a v) k = if k = a ∧ a < l.length then v else get l k := by
  unfold get
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : a = k
  · subst h1
    by_cases h2 : a < l.length
    · simp [h2]
    · simp [h2, List.getElem?_eq_none (Nat.le_of_not_lt h2)]
  · simp [h1, Ne.symm h1]

theorem get_map_range (f : ℕ → ℚ) (N k : ℕ) :
    get ((List.range N).map f) k = if k < N then f k else 0 := by
  unfold get
  by_cases h : k < N
  · simp [h, List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    simp [h]

theorem get_length_le {l : List ℚ} {k : ℕ} (h : l.length ≤ k) : get l k = 0 := by
  unfold get
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem sum_map_range_list (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-! ### Pair values -/

variable {n : ℕ}

/-- `d` at a pair of naturals (`0` out of range). -/
noncomputable def dpair (n : ℕ) (d : Fin n → Fin n → ℝ) (p : ℕ × ℕ) : ℝ :=
  if h : p.1 < n ∧ p.2 < n then d ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else 0

/-- The value `D k = d(i, j)` of the pair `(i, j)` with index `k` (`0` out of range). -/
noncomputable def Dv (n : ℕ) (d : Fin n → Fin n → ℝ) (k : ℕ) : ℝ := dpair n d (pairOf n k)

theorem pairOf_pix (hP : PairsOK n) {x y : ℕ} (hx : x < n) (hy : y < n) (hxy : x < y) :
    pairOf n (pix n x y) = (x, y) := by
  unfold pairOf pix
  rw [min_eq_left hxy.le, max_eq_right hxy.le, List.getD_eq_getElem?_getD, hP x hx y hy hxy]
  rfl

theorem Dv_pix (hP : PairsOK n) {d : Fin n → Fin n → ℝ} (hd : IsPseudometric d) {x y : ℕ}
    (hx : x < n) (hy : y < n) (hxy : x ≠ y) : Dv n d (pix n x y) = d ⟨x, hx⟩ ⟨y, hy⟩ := by
  rcases lt_or_gt_of_ne hxy with h | h
  · unfold Dv; rw [pairOf_pix hP hx hy h]; simp [dpair, hx, hy]
  · have e : pix n x y = pix n y x := by unfold pix; rw [min_comm, max_comm]
    rw [e]
    unfold Dv; rw [pairOf_pix hP hy hx h]; simp [dpair, hx, hy, hd.symm ⟨y, hy⟩ ⟨x, hx⟩]

theorem Dv_nonneg {d : Fin n → Fin n → ℝ} (hd : IsPseudometric d) (k : ℕ) : 0 ≤ Dv n d k := by
  unfold Dv dpair; split_ifs <;> simp [hd.nonneg]

theorem Dv_out {d : Fin n → Fin n → ℝ} (hd : IsPseudometric d) {k : ℕ}
    (hk : (pairsList n).length ≤ k) : Dv n d k = 0 := by
  have hp : pairOf n k = (0, 0) := by
    unfold pairOf
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]
    rfl
  unfold Dv
  rw [hp]
  unfold dpair
  split_ifs with h
  · exact hd.self_eq_zero _
  · rfl

/-! ### Triangles and propagation -/

/-- Interval validity for the pair values. -/
def Valid (D : ℕ → ℝ) (lo hi : List ℚ) : Prop :=
  ∀ k, ((get lo k : ℚ) : ℝ) ≤ D k ∧ D k ≤ ((get hi k : ℚ) : ℝ)

namespace Ctx

variable (C : Ctx)

theorem triOK_tri (hP : PairsOK C.n) {d : Fin C.n → Fin C.n → ℝ} (hd : IsPseudometric d)
    {a b c : ℕ} (h : C.triOK a b c = true) :
    Dv C.n d a ≤ Dv C.n d b + Dv C.n d c := by
  unfold triOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hij, hjn⟩, hkn⟩, hki⟩, hkj⟩, ha⟩, hbc⟩ := h
  set i := (pairOf C.n a).1
  set j := (pairOf C.n a).2
  set k := if (pairOf C.n b).1 = i ∨ (pairOf C.n b).1 = j then (pairOf C.n b).2 else (pairOf C.n b).1
  have hin : i < C.n := lt_trans hij hjn
  have tri := hd.triangle ⟨i, hin⟩ ⟨k, hkn⟩ ⟨j, hjn⟩
  have e1 : Dv C.n d a = d ⟨i, hin⟩ ⟨j, hjn⟩ := by rw [ha]; exact Dv_pix hP hd hin hjn hij.ne
  have e2 : Dv C.n d (pix C.n i k) = d ⟨i, hin⟩ ⟨k, hkn⟩ := Dv_pix hP hd hin hkn (Ne.symm hki)
  have e3 : Dv C.n d (pix C.n j k) = d ⟨k, hkn⟩ ⟨j, hjn⟩ := by
    rw [Dv_pix hP hd hjn hkn (Ne.symm hkj), hd.symm]
  rcases hbc with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · rw [e1, hb, hc, e2, e3]; exact tri
  · rw [e1, hb, hc, e2, e3]; linarith

theorem initLo_le {D : ℕ → ℝ} (box : List (ℕ × ℚ × ℚ)) (hke : D C.ke = 1)
    (hbox : ∀ t ∈ box, (t.2.1 : ℝ) ≤ D t.1 ∧ D t.1 ≤ t.2.2) (hnn : ∀ k, 0 ≤ D k) (k : ℕ) :
    ((C.initLo box k : ℚ) : ℝ) ≤ D k := by
  unfold initLo
  split_ifs with h
  · subst h; rw [hke]; simp
  · cases hf : box.find? (fun t => t.1 = k) with
    | none => simp [hnn k]
    | some t =>
      have hmem := List.mem_of_find?_eq_some hf
      have hk : t.1 = k := by simpa using List.find?_some hf
      simp only [Option.map_some, Option.getD_some, Rat.cast_max, Rat.cast_zero]
      exact max_le (hnn k) (hk ▸ (hbox t hmem).1)

theorem le_initHi {D : ℕ → ℝ} (box : List (ℕ × ℚ × ℚ)) (hke : D C.ke = 1)
    (hbox : ∀ t ∈ box, (t.2.1 : ℝ) ≤ D t.1 ∧ D t.1 ≤ t.2.2)
    (hcap : ∀ k, C.isEdge k = true → D k ≤ 1) (hbig : ∀ k, D k ≤ 1000000) (k : ℕ) :
    D k ≤ ((C.initHi box k : ℚ) : ℝ) := by
  have h0 : D k ≤ (((if k = C.ke ∨ C.isEdge k then 1 else 1000000 : ℚ)) : ℝ) := by
    split_ifs with h
    · rcases h with h | h
      · subst h; rw [hke]; simp
      · simpa using hcap k h
    · simpa using hbig k
  unfold initHi
  cases hf : box.find? (fun t => t.1 = k) with
  | none => simpa using h0
  | some t =>
    have hmem := List.mem_of_find?_eq_some hf
    have hk : t.1 = k := by simpa using List.find?_some hf
    simp only [hf, Option.map_some, Option.getD_some, Rat.cast_min]
    exact le_min h0 (hk ▸ (hbox t hmem).2)

theorem step_valid (hP : PairsOK C.n) {d : Fin C.n → Fin C.n → ℝ} (hd : IsPseudometric d)
    {lo hi : List ℚ} (hv : Valid (Dv C.n d) lo hi) (u : ℕ × ℕ × ℕ × ℕ)
    (hu : C.triOK u.2.1 u.2.2.1 u.2.2.2 = true) :
    Valid (Dv C.n d) (step (lo, hi) u).1 (step (lo, hi) u).2 := by
  obtain ⟨t, a, b, c⟩ := u
  have htri := C.triOK_tri hP hd hu
  intro k
  rcases t with _ | _ | t
  · refine ⟨(hv k).1, ?_⟩
    show Dv C.n d k ≤ ((get (hi.set a (min (get hi a) (get hi b + get hi c))) k : ℚ) : ℝ)
    rw [get_set]
    split_ifs with h
    · obtain ⟨rfl, -⟩ := h
      push_cast
      exact le_min (hv k).2 (htri.trans (add_le_add (hv b).2 (hv c).2))
    · exact (hv k).2
  · refine ⟨?_, (hv k).2⟩
    show ((get (lo.set b (max (get lo b) (get lo a - get hi c))) k : ℚ) : ℝ) ≤ Dv C.n d k
    rw [get_set]
    split_ifs with h
    · obtain ⟨rfl, -⟩ := h
      push_cast
      exact max_le (hv k).1 (by linarith [(hv a).1, (hv c).2])
    · exact (hv k).1
  · refine ⟨?_, (hv k).2⟩
    show ((get (lo.set c (max (get lo c) (get lo a - get hi b))) k : ℚ) : ℝ) ≤ Dv C.n d k
    rw [get_set]
    split_ifs with h
    · obtain ⟨rfl, -⟩ := h
      push_cast
      exact max_le (hv k).1 (by linarith [(hv a).1, (hv b).2])
    · exact (hv k).1

theorem foldl_step_valid (hP : PairsOK C.n) {d : Fin C.n → Fin C.n → ℝ} (hd : IsPseudometric d)
    (tr : List (ℕ × ℕ × ℕ × ℕ)) (htr : tr.all (fun u => C.triOK u.2.1 u.2.2.1 u.2.2.2) = true)
    (p : List ℚ × List ℚ) (hv : Valid (Dv C.n d) p.1 p.2) :
    Valid (Dv C.n d) (tr.foldl step p).1 (tr.foldl step p).2 := by
  induction tr generalizing p with
  | nil => exact hv
  | cons u tr ih =>
    simp only [List.all_cons, Bool.and_eq_true] at htr
    exact ih htr.2 _ (C.step_valid hP hd hv u htr.1)

/-- **Propagation is sound**: the replayed intervals contain the pair values. -/
theorem replay_valid (hP : PairsOK C.n) (hN : C.N = (pairsList C.n).length)
    {d : Fin C.n → Fin C.n → ℝ} (hd : IsPseudometric d)
    (box : List (ℕ × ℚ × ℚ)) (tr : List (ℕ × ℕ × ℕ × ℕ)) (htr : C.traceOK tr = true)
    (hke : Dv C.n d C.ke = 1)
    (hbox : ∀ t ∈ box, (t.2.1 : ℝ) ≤ Dv C.n d t.1 ∧ Dv C.n d t.1 ≤ t.2.2)
    (hcap : ∀ k, C.isEdge k = true → Dv C.n d k ≤ 1) (hbig : ∀ k, Dv C.n d k ≤ 1000000) :
    Valid (Dv C.n d) (C.replay box tr).1 (C.replay box tr).2 := by
  unfold replay
  refine C.foldl_step_valid hP hd tr htr _ ?_
  intro k
  simp only [get_map_range]
  split_ifs with hk
  · exact ⟨C.initLo_le box hke hbox (Dv_nonneg hd) k, C.le_initHi box hke hbox hcap hbig k⟩
  · have h0 : Dv C.n d k = 0 := Dv_out hd (by rw [← hN]; omega)
    simp [h0]

end Ctx

/-! ### Reindexing pairs -/

theorem map_getD_range {α : Type*} (l : List α) (x : α) :
    (List.range l.length).map (fun k => l.getD k x) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.getD_cons_zero, Function.comp_def, Nat.succ_eq_add_one, List.getD_cons_succ]
    rw [ih]

theorem sum_filterMap_ite {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] (f : α → ℝ) :
    (l.filterMap fun a => if P a then some (f a) else none).sum =
      (l.map fun a => if P a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : P a
    · simp [List.filterMap_cons, h, ih]
    · simp [List.filterMap_cons, h, ih]

theorem sum_flatMap' {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem sum_fin_fin (n : ℕ) (h : ℕ → ℕ → ℝ) :
    (∑ u : Fin n, ∑ v : Fin n, h u v) = ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n, h u v := by
  rw [Fin.sum_univ_eq_sum_range (fun u => ∑ v : Fin n, h u v) n]
  exact Finset.sum_congr rfl fun u _ => Fin.sum_univ_eq_sum_range (h u) n

theorem sum_pairsList (n : ℕ) (g : ℕ × ℕ → ℝ) :
    ((pairsList n).map g).sum =
      ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n, if u < v then g (u, v) else 0 := by
  unfold pairsList
  rw [sum_flatMap', ← sum_map_range_list]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  rw [List.map_filterMap, ← sum_map_range_list]
  have : ∀ v, Option.map g (if u < v then some (u, v) else none) =
      if u < v then some (g (u, v)) else none := by
    intro v; split_ifs <;> rfl
  simp only [this]
  exact sum_filterMap_ite _ _ _

/-- `∑_{k<N} g(pair k) = ∑_{u<v} g(u,v)` over `Fin n`. -/
theorem sum_range_pairOf (n : ℕ) (g : ℕ × ℕ → ℝ) :
    ∑ k ∈ Finset.range (pairsList n).length, g (pairOf n k) =
      ∑ u : Fin n, ∑ v : Fin n, if u < v then g (u, v) else 0 := by
  rw [← sum_map_range_list]
  have : (List.range (pairsList n).length).map (fun k => g (pairOf n k)) =
      ((List.range (pairsList n).length).map fun k => (pairsList n).getD k (0, 0)).map g := by
    rw [List.map_map]; rfl
  rw [this, map_getD_range, sum_pairsList]
  simp_rw [Fin.lt_def]
  exact (sum_fin_fin n (fun u v => if u < v then g (u, v) else 0)).symm

/-! ### The point `x*` and row validity -/

/-- The value of an LP variable at the point given by `d`. -/
noncomputable def xval (n : ℕ) (d : Fin n → Fin n → ℝ) (v : ℕ) : ℝ :=
  if v % 4 = 0 then Dv n d (v / 4)
  else if v % 4 = 1 then Dv n d (v / 4) ^ 2
  else if v % 4 = 2 then Dv n d (v / 4 / 4096) * Dv n d (v / 4 % 4096)
  else if v = 3 then Cq d else 0

/-- The value of a list of terms. -/
noncomputable def evalL (x : ℕ → ℝ) (ts : List (ℕ × ℚ)) : ℝ := (ts.map fun t => (t.2 : ℝ) * x t.1).sum

theorem xval_dc (d : Fin n → Fin n → ℝ) (k : ℕ) : xval n d (dc k) = Dv n d k := by
  unfold xval dc; simp

theorem xval_pc (d : Fin n → Fin n → ℝ) {k l : ℕ} (hl : l < 4096) :
    xval n d (pc k l) = Dv n d k * Dv n d l := by
  unfold xval pc
  have h1 : (4 * (k * 4096 + l) + 2) % 4 = 2 := by omega
  have h2 : (4 * (k * 4096 + l) + 2) / 4 = k * 4096 + l := by omega
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h1, h2]
  congr 2 <;> omega

theorem xval_zc (d : Fin n → Fin n → ℝ) : xval n d zc = Cq d := by
  unfold xval zc; simp

theorem xval_sc (d : Fin n → Fin n → ℝ) : xval n d sc = 0 := by
  unfold xval sc; simp

theorem evalL_cons (x : ℕ → ℝ) (t : ℕ × ℚ) (ts : List (ℕ × ℚ)) :
    evalL x (t :: ts) = (t.2 : ℝ) * x t.1 + evalL x ts := by
  simp [evalL]

theorem evalL_append (x : ℕ → ℝ) (ts us : List (ℕ × ℚ)) :
    evalL x (ts ++ us) = evalL x ts + evalL x us := by
  simp [evalL]

namespace Ctx

variable (C : Ctx)

theorem prodvar_val (hP : PairsOK C.n) {d : Fin C.n → Fin C.n → ℝ}
    (hke : Dv C.n d C.ke = 1) {k1 k2 : ℕ} (h1 : k1 < 4096) (h2 : k2 < 4096) :
    xval C.n d (C.prodvar k1 k2) = Dv C.n d k1 * Dv C.n d k2 := by
  unfold prodvar
  split_ifs with ha hb
  · subst ha; rw [xval_dc, hke, one_mul]
  · subst hb; rw [xval_dc, hke, mul_one]
  · rw [xval_pc d (max_lt h1 h2)]
    rcases le_total k1 k2 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]

theorem pix_lt (hP : PairsOK C.n) (hN : C.N = (pairsList C.n).length) {x y : ℕ} (hx : x < C.n)
    (hy : y < C.n) (hxy : x ≠ y) : pix C.n x y < C.N := by
  have key : ∀ a b, a < C.n → b < C.n → a < b → pidx C.n a b < C.N := by
    intro a b ha hb hab
    have := hP a ha b hb hab
    rw [hN]
    exact (List.getElem?_eq_some_iff.1 this).1
  unfold pix
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]; exact key x y hx hy h
  · rw [min_eq_right h.le, max_eq_left h.le]; exact key y x hy hx h

end Ctx

theorem evalL_fullTerms (d : Fin n → Fin n → ℝ) (r : List (ℕ × ℚ) × ℚ × Bool) :
    evalL (xval n d) (Ctx.fullTerms r) = evalL (xval n d) r.1 := by
  unfold Ctx.fullTerms
  split_ifs
  · rw [evalL_cons, xval_sc]; simp
  · rfl

theorem sum_fin_get (l : List ℚ) (hl : l.length = n) :
    ∑ u : Fin n, ((get l u : ℚ) : ℝ) = ((l.sum : ℚ) : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun u => ((get l u : ℚ) : ℝ)) n, ← sum_map_range_list]
  have : (List.range n).map (fun u => ((get l u : ℚ) : ℝ)) =
      ((List.range l.length).map fun k => l.getD k 0).map (fun q : ℚ => (q : ℝ)) := by
    rw [hl, List.map_map]; rfl
  rw [this, map_getD_range, Rat.cast_list_sum]

theorem get_nonneg_of_all {l : List ℚ} (h : (l.all fun x => decide (0 ≤ x)) = true) (k : ℕ) :
    0 ≤ get l k := by
  unfold get
  rw [List.getD_eq_getElem?_getD]
  cases hk : l[k]? with
  | none => simp
  | some x =>
    simp only [Option.getD_some]
    have hx := List.mem_of_getElem? hk
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    exact h x hx

namespace Ctx

variable (C : Ctx)

/-- **Row validity**: every row rebuilt from a valid label holds at `x*`. -/
theorem row_valid (hP : PairsOK C.n) (hN : C.N = (pairsList C.n).length) (hN4 : C.N < 4096)
    {d : Fin C.n → Fin C.n → ℝ} (hd : IsPseudometric d) (hpt : IsPtolemaic d)
    (hke : Dv C.n d C.ke = 1) {lo hi : List ℚ} (hv : Valid (Dv C.n d) lo hi)
    (lab : Label) {r : List (ℕ × ℚ) × ℚ × Bool} (hr : C.row lo hi lab = some r) :
    evalL (xval C.n d) (fullTerms r) ≤ r.2.1 := by
  rw [evalL_fullTerms]
  cases lab with
  | tri a b c =>
    simp only [row] at hr
    split_ifs at hr with h
    obtain rfl := (Option.some.inj hr).symm
    have := C.triOK_tri hP hd h
    simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xval_dc]
    push_cast
    linarith
  | mc k1 k2 j =>
    simp only [row] at hr
    split_ifs at hr with h
    push_neg at h
    obtain ⟨hk1, hk2, hN1, hN2⟩ := h
    have hv1 := hv k1
    have hv2 := hv k2
    have hpv : xval C.n d (pc (min k1 k2) (max k1 k2)) = Dv C.n d k1 * Dv C.n d k2 := by
      rw [xval_pc d (by rw [max_lt_iff]; omega)]
      rcases le_total k1 k2 with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, mul_comm]
    rcases j with _ | _ | _ | _ | j
    · obtain rfl := (Option.some.inj hr).symm
      simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xval_dc, hpv]
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hv1.1) (sub_nonneg.2 hv2.1)]
    · obtain rfl := (Option.some.inj hr).symm
      simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xval_dc, hpv]
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hv1.2) (sub_nonneg.2 hv2.2)]
    · obtain rfl := (Option.some.inj hr).symm
      simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xval_dc, hpv]
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hv1.1) (sub_nonneg.2 hv2.2)]
    · obtain rfl := (Option.some.inj hr).symm
      simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xval_dc, hpv]
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hv1.2) (sub_nonneg.2 hv2.1)]
    · exact absurd hr (by simp)
  | pt a1 b1 a2 b2 a3 b3 =>
    unfold row at hr
    simp only at hr
    split_ifs at hr with hok
    obtain rfl := (Option.some.inj hr).symm
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, he⟩, hab⟩, hac⟩, hae⟩, hbc⟩, hbe⟩, hce⟩, h1⟩, h2⟩, hrest⟩ := hok
    set a := (pairOf C.n a1).1
    set b := (pairOf C.n a1).2
    set c := (pairOf C.n b1).1
    set e := (pairOf C.n b1).2
    have pAB := Dv_pix hP hd ha hb hab
    have pCE := Dv_pix hP hd hc he hce
    have pAC := Dv_pix hP hd ha hc hac
    have pBE := Dv_pix hP hd hb he hbe
    have pAE := Dv_pix hP hd ha he hae
    have pBC := Dv_pix hP hd hb hc hbc
    have lAB := C.pix_lt hP hN ha hb hab
    have lCE := C.pix_lt hP hN hc he hce
    have lAC := C.pix_lt hP hN ha hc hac
    have lBE := C.pix_lt hP hN hb he hbe
    have lAE := C.pix_lt hP hN ha he hae
    have lBC := C.pix_lt hP hN hb hc hbc
    have hptol := hpt ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨e, he⟩
    simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have v1 : xval C.n d (C.prodvar a1 b1) = d ⟨a, ha⟩ ⟨b, hb⟩ * d ⟨c, hc⟩ ⟨e, he⟩ := by
      rw [C.prodvar_val hP hke (by rw [h1]; omega) (by rw [h2]; omega), h1, h2, pAB, pCE]
    have key : ∀ x1 y1 x2 y2 : ℕ,
        ((x1 = pix C.n a c ∧ y1 = pix C.n b e) ∨ (x1 = pix C.n b e ∧ y1 = pix C.n a c)) →
        ((x2 = pix C.n a e ∧ y2 = pix C.n b c) ∨ (x2 = pix C.n b c ∧ y2 = pix C.n a e)) →
        xval C.n d (C.prodvar x1 y1) = d ⟨a, ha⟩ ⟨c, hc⟩ * d ⟨b, hb⟩ ⟨e, he⟩ ∧
        xval C.n d (C.prodvar x2 y2) = d ⟨a, ha⟩ ⟨e, he⟩ * d ⟨b, hb⟩ ⟨c, hc⟩ := by
      intro x1 y1 x2 y2 hx hy
      constructor
      · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [C.prodvar_val hP hke (by omega) (by omega), pAC, pBE]
        · rw [C.prodvar_val hP hke (by omega) (by omega), pAC, pBE, mul_comm]
      · rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [C.prodvar_val hP hke (by omega) (by omega), pAE, pBC]
        · rw [C.prodvar_val hP hke (by omega) (by omega), pAE, pBC, mul_comm]
    rcases hrest with ⟨h2', h3'⟩ | ⟨h2', h3'⟩
    · obtain ⟨k1, k2⟩ := key a2 b2 a3 b3 h2' h3'
      rw [v1, k1, k2]
      push_cast
      linarith
    · obtain ⟨k1, k2⟩ := key a3 b3 a2 b2 h3' h2'
      rw [v1, k1, k2]
      push_cast
      linarith
  | pd a b c e =>
    simp only [row] at hr
    split_ifs at hr with h
    obtain rfl := (Option.some.inj hr).symm
    obtain ⟨ha, hb, hc, he, hab, hac, hae, hbc, hbe, hce⟩ := h
    have pAC := Dv_pix hP hd ha hc hac
    have pBE := Dv_pix hP hd hb he hbe
    have pBC := Dv_pix hP hd hb hc hbc
    have pAE := Dv_pix hP hd ha he hae
    have pAB := Dv_pix hP hd ha hb hab
    have pCE := Dv_pix hP hd hc he hce
    have hvac := hv (pix C.n a c)
    have hvbc := hv (pix C.n b c)
    have hvab := hv (pix C.n a b)
    rw [pAC] at hvac
    rw [pBC] at hvbc
    rw [pAB] at hvab
    have L := lemma_8_13 (Fin C.n) d hd hpt ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨e, he⟩
      ((((get lo (pix C.n a c) + get hi (pix C.n a c)) / 2 : ℚ)) : ℝ)
      ((((get hi (pix C.n a c) - get lo (pix C.n a c)) / 2 : ℚ)) : ℝ)
      ((((get lo (pix C.n b c) + get hi (pix C.n b c)) / 2 : ℚ)) : ℝ)
      ((((get hi (pix C.n b c) - get lo (pix C.n b c)) / 2 : ℚ)) : ℝ)
      ((get hi (pix C.n a b) : ℚ) : ℝ)
      ⟨by push_cast; linarith [hvac.1], by push_cast; linarith [hvac.2]⟩
      ⟨by push_cast; linarith [hvbc.1], by push_cast; linarith [hvbc.2]⟩ hvab.2
    simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xval_dc]
    rw [pBE, pBC, pAE, pAC, pCE]
    push_cast at L ⊢
    linarith
  | epi lamq =>
    unfold row at hr
    simp only at hr
    split_ifs at hr with h
    obtain rfl := (Option.some.inj hr).symm
    obtain ⟨hlen, hnn, hsum⟩ := h
    set lam := lamq.map qv
    let w : Fin C.n → ℝ := fun u => ((get lam u : ℚ) : ℝ)
    have hw : w ∈ probVec (Fin C.n) := by
      refine ⟨fun u => ?_, ?_⟩
      · show (0 : ℝ) ≤ ((get lam u : ℚ) : ℝ)
        exact_mod_cast get_nonneg_of_all hnn u
      · show ∑ u : Fin C.n, ((get lam u : ℚ) : ℝ) = 1
        rw [sum_fin_get lam hlen, hsum]; simp
    have hmass := le_Cq d hw
    rw [sum_mass_eq hd] at hmass
    simp only [evalL, List.map_cons, List.sum_cons, xval_zc, List.map_map, Function.comp_def,
      xval_dc]
    have hsum2 : ((List.range C.N).map fun k =>
        (((4 * get lam (pairOf C.n k).1 * get lam (pairOf C.n k).2 : ℚ)) : ℝ) * Dv C.n d k).sum =
        4 * pairForm (fun u v => w u * w v) d := by
      rw [sum_map_range_list, hN]
      have := sum_range_pairOf C.n (fun p => (((4 * get lam p.1 * get lam p.2 : ℚ)) : ℝ) *
        dpair C.n d p)
      simp only at this
      rw [show (∑ k ∈ Finset.range (pairsList C.n).length,
          (((4 * get lam (pairOf C.n k).1 * get lam (pairOf C.n k).2 : ℚ)) : ℝ) * Dv C.n d k) =
          ∑ k ∈ Finset.range (pairsList C.n).length, (((4 * get lam (pairOf C.n k).1 *
            get lam (pairOf C.n k).2 : ℚ)) : ℝ) * dpair C.n d (pairOf C.n k) from rfl, this]
      unfold pairForm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with huv
      · simp only [dpair, u.isLt, v.isLt, and_self, dite_true, w]
        push_cast
        ring
      · ring
    rw [hsum2]
    push_cast
    linarith

end Ctx

/-! ### Weak duality -/

theorem evalL_ins (x : ℕ → ℝ) (t : ℕ × ℚ) (acc : List (ℕ × ℚ)) :
    evalL x (Ctx.ins t acc) = (t.2 : ℝ) * x t.1 + evalL x acc := by
  induction acc with
  | nil => simp [Ctx.ins, evalL]
  | cons h l ih =>
    unfold Ctx.ins
    split_ifs with h1 h2
    · rw [evalL_cons, evalL_cons, h1]; push_cast; ring
    · rw [evalL_cons, evalL_cons]
    · rw [evalL_cons, ih, evalL_cons]; ring

theorem evalL_agg (x : ℕ → ℝ) (ts : List (ℕ × ℚ)) : evalL x (Ctx.agg ts) = evalL x ts := by
  induction ts with
  | nil => simp [Ctx.agg, evalL]
  | cons t ts ih =>
    rw [show Ctx.agg (t :: ts) = Ctx.ins t (Ctx.agg ts) from rfl, evalL_ins, ih, evalL_cons]

theorem le_maxTerm (r : ℚ) (l h : ℚ) (x : ℝ) (hl : (l : ℝ) ≤ x) (hh : x ≤ h) :
    (r : ℝ) * x ≤ ((Ctx.maxTerm r l h : ℚ) : ℝ) := by
  unfold Ctx.maxTerm
  split_ifs with hr
  · push_cast; exact mul_le_mul_of_nonneg_left hh (by exact_mod_cast hr)
  · push_cast
    have : (r : ℝ) < 0 := by exact_mod_cast (not_le.1 hr)
    nlinarith

theorem evalL_le_sum_maxTerm (x : ℕ → ℝ) (vl vh : ℕ → ℚ) (ts : List (ℕ × ℚ))
    (hb : ∀ v, (vl v : ℝ) ≤ x v ∧ x v ≤ vh v) :
    evalL x ts ≤ (((ts.map fun t => Ctx.maxTerm t.2 (vl t.1) (vh t.1)).sum : ℚ) : ℝ) := by
  induction ts with
  | nil => simp [evalL]
  | cons t ts ih =>
    rw [evalL_cons, List.map_cons, List.sum_cons]
    push_cast
    have := le_maxTerm t.2 (vl t.1) (vh t.1) (x t.1) (hb t.1).1 (hb t.1).2
    push_cast at ih this
    linarith

theorem get_le_foldr_max (l : List ℚ) (k : ℕ) : get l k ≤ l.foldr max 0 := by
  induction l generalizing k with
  | nil => simp [get]
  | cons a l ih =>
    cases k with
    | zero => simp [get]
    | succ k =>
      have := ih k
      simp only [get, List.getD_cons_succ, List.foldr_cons] at this ⊢
      exact this.trans (le_max_right _ _)

theorem foldr_max_nonneg (l : List ℚ) : 0 ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons]; exact ih.trans (le_max_right _ _)

namespace Ctx

variable (C : Ctx)

theorem Cq_le_max (hP : PairsOK C.n) {d : Fin C.n → Fin C.n → ℝ} (hd : IsPseudometric d)
    {lo hi : List ℚ} (hv : Valid (Dv C.n d) lo hi) :
    Cq d ≤ 2 * ((hi.foldr max 0 : ℚ) : ℝ) := by
  have hM0 : (0 : ℝ) ≤ ((hi.foldr max 0 : ℚ) : ℝ) := by exact_mod_cast foldr_max_nonneg hi
  have hdM : ∀ u v : Fin C.n, d u v ≤ ((hi.foldr max 0 : ℚ) : ℝ) := by
    intro u v
    by_cases huv : u = v
    · subst huv; rw [hd.self_eq_zero]; exact hM0
    · have hne : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
      have e := Dv_pix hP hd u.isLt v.isLt hne
      have h1 := (hv (pix C.n u v)).2
      rw [e] at h1
      have h2 : ((get hi (pix C.n u v) : ℚ) : ℝ) ≤ ((hi.foldr max 0 : ℚ) : ℝ) := by
        exact_mod_cast get_le_foldr_max hi _
      exact h1.trans h2
  unfold Cq
  have hS : sSup ((fun w : Fin C.n → ℝ => ∑ u, ∑ v, w u * w v * d u v) '' probVec (Fin C.n)) ≤
      ((hi.foldr max 0 : ℚ) : ℝ) := by
    rcases (((fun w : Fin C.n → ℝ => ∑ u, ∑ v, w u * w v * d u v) '' probVec (Fin C.n))).eq_empty_or_nonempty
      with he | hne
    · rw [he, Real.sSup_empty]; exact hM0
    · refine csSup_le hne ?_
      rintro _ ⟨w, ⟨hw0, hw1⟩, rfl⟩
      calc ∑ u, ∑ v, w u * w v * d u v ≤ ∑ u, ∑ v, w u * w v * ((hi.foldr max 0 : ℚ) : ℝ) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_left (hdM u v) (mul_nonneg (hw0 u) (hw0 v))
        _ = ((hi.foldr max 0 : ℚ) : ℝ) := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, hw1]; ring
  linarith

/-- Variable bounds are valid at `x*`. -/
theorem vbounds (hP : PairsOK C.n) {d : Fin C.n → Fin C.n → ℝ} (hd : IsPseudometric d)
    {lo hi : List ℚ} (hv : Valid (Dv C.n d) lo hi) (hlo : ∀ k, 0 ≤ get lo k) (v : ℕ) :
    ((vlo lo hi v : ℚ) : ℝ) ≤ xval C.n d v ∧ xval C.n d v ≤ ((vhi lo hi v : ℚ) : ℝ) := by
  have hlo' : ∀ k, (0 : ℝ) ≤ ((get lo k : ℚ) : ℝ) := fun k => by exact_mod_cast hlo k
  by_cases h0 : v % 4 = 0
  · simp only [vlo, vhi, xval, h0, ite_true]
    exact hv (v / 4)
  by_cases h1 : v % 4 = 1
  · simp only [vlo, vhi, xval, h0, h1, ite_true, ite_false]
    push_cast
    have := hv (v / 4)
    constructor <;> nlinarith [hlo' (v / 4), this.1, this.2]
  by_cases h2 : v % 4 = 2
  · simp only [vlo, vhi, xval, h0, h1, h2, ite_true, ite_false]
    push_cast
    have a := hv (v / 4 / 4096)
    have b := hv (v / 4 % 4096)
    have la := hlo' (v / 4 / 4096)
    have lb := hlo' (v / 4 % 4096)
    constructor
    · exact mul_le_mul a.1 b.1 lb (la.trans a.1)
    · exact mul_le_mul a.2 b.2 (lb.trans b.1) ((la.trans a.1).trans a.2)
  by_cases h3 : v = 3
  · subst h3
    simp only [vlo, vhi, xval, zc]
    norm_num
    exact ⟨Cq_nonneg hd.nonneg, by have := C.Cq_le_max hP hd hv; push_cast at this; linarith⟩
  by_cases h7 : v = 7
  · subst h7
    simp only [vlo, vhi, xval, zc, sc]
    norm_num
  · simp only [vlo, vhi, xval, zc, sc, h0, h1, h2, h3, h7, ite_false]
    simp

end Ctx

namespace Ctx

variable (C : Ctx)

/-- The objective at `x*` is `∑_E d − L C(d)`. -/
theorem evalL_objective (hN : C.N = (pairsList C.n).length) (G : SimpleGraph (Fin C.n))
    [DecidableRel G.Adj] (hG : ∀ u v : Fin C.n, G.Adj u v ↔ C.adj u v = true)
    {d : Fin C.n → Fin C.n → ℝ} (hd : IsPseudometric d) :
    evalL (xval C.n d) C.objective = edgeSum G d - (C.L : ℝ) * Cq d := by
  unfold objective
  rw [evalL_cons, evalL_cons, xval_zc, xval_sc]
  have hE : evalL (xval C.n d) ((List.range C.N).filterMap fun k =>
      if C.isEdge k then some (dc k, (1 : ℚ)) else none) = edgeSum G d := by
    unfold evalL
    rw [List.map_filterMap]
    have : ∀ k, Option.map (fun t : ℕ × ℚ => (t.2 : ℝ) * xval C.n d t.1)
        (if C.isEdge k then some (dc k, (1 : ℚ)) else none) =
        if C.isEdge k = true then some (Dv C.n d k) else none := by
      intro k; split_ifs <;> simp [xval_dc]
    simp only [this]
    rw [sum_filterMap_ite, sum_map_range_list, hN]
    have hs := sum_range_pairOf C.n (fun p => if C.adj p.1 p.2 = true then dpair C.n d p else 0)
    simp only at hs
    rw [show (∑ k ∈ Finset.range (pairsList C.n).length,
        if C.isEdge k = true then Dv C.n d k else 0) =
        ∑ k ∈ Finset.range (pairsList C.n).length,
          (if C.adj (pairOf C.n k).1 (pairOf C.n k).2 = true then dpair C.n d (pairOf C.n k) else 0)
        from rfl, hs, edgeSum_eq_pairForm G hd]
    unfold pairForm
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : u < v
    · rw [ite_eq_left huv, ite_eq_left huv]
      by_cases ha : C.adj u v = true
      · rw [ite_eq_left ha]
        have hG' := (hG u v).2 ha
        simp [dpair, hG']
      · rw [ite_eq_right ha]
        have hG' : ¬ G.Adj u v := fun h => ha ((hG u v).1 h)
        simp [hG']
    · rw [ite_eq_right huv, ite_eq_right huv]
  rw [hE]
  push_cast
  ring

theorem rowsOf_spec {lo hi : List ℚ} :
    ∀ (ls : List (Label × QQ)) (rs : List ((List (ℕ × ℚ) × ℚ × Bool) × ℚ)),
      C.rowsOf lo hi ls = some rs → ∀ p ∈ rs, ∃ lab, C.row lo hi lab = some p.1
  | [], rs, h => by
    simp only [rowsOf, Option.some.injEq] at h
    subst h; simp
  | (lab, y) :: ls, rs, h => by
    simp only [rowsOf] at h
    cases hr : C.row lo hi lab with
    | none => simp [hr] at h
    | some r =>
      cases hrs : C.rowsOf lo hi ls with
      | none => simp [hr, hrs] at h
      | some rs' =>
        simp only [hr, hrs, Option.some.injEq] at h
        subst h
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨lab, hr⟩
        · exact rowsOf_spec ls rs' hrs p hp

theorem evalL_flatMap (x : ℕ → ℝ) (rs : List ((List (ℕ × ℚ) × ℚ × Bool) × ℚ)) :
    evalL x (rs.flatMap fun r => (fullTerms r.1).map fun t => (t.1, -(r.2 * t.2))) =
      ((rs.map fun r => -(r.2 : ℝ) * evalL x (fullTerms r.1))).sum := by
  induction rs with
  | nil => simp [evalL]
  | cons r rs ih =>
    rw [List.flatMap_cons, evalL_append, ih, List.map_cons, List.sum_cons]
    congr 1
    unfold evalL
    rw [List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp]
    push_cast
    ring

theorem sum_map_neg' {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map fun a => -f a).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- **Soundness of a leaf certificate.** -/
theorem leafOK_sound (hP : PairsOK C.n) (hN : C.N = (pairsList C.n).length) (hN4 : C.N < 4096)
    (G : SimpleGraph (Fin C.n)) [DecidableRel G.Adj]
    (hG : ∀ u v : Fin C.n, G.Adj u v ↔ C.adj u v = true)
    {d : Fin C.n → Fin C.n → ℝ} (hd : IsPseudometric d) (hpt : IsPtolemaic d)
    (hke : Dv C.n d C.ke = 1) (hcap : ∀ k, C.isEdge k = true → Dv C.n d k ≤ 1)
    (hbig : ∀ k, Dv C.n d k ≤ 1000000) (boxq : List (ℕ × QQ × QQ)) (lf : Leaf)
    (hleaf : C.leafOK boxq lf = true)
    (hbox : ∀ t ∈ boxv boxq, (t.2.1 : ℝ) ≤ Dv C.n d t.1 ∧ Dv C.n d t.1 ≤ t.2.2) :
    edgeSum G d ≤ (C.L : ℝ) * Cq d := by
  unfold leafOK at hleaf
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
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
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
      -- weak duality
      set x := xval C.n d
      have hrow : ∀ p ∈ rs, evalL x (fullTerms p.1) ≤ (p.1.2.1 : ℝ) := by
        intro p hp
        obtain ⟨lab, hl⟩ := C.rowsOf_spec lf.rows rs hrs p hp
        exact C.row_valid hP hN hN4 hd hpt hke hv lab hl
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

/-! ### Tiling -/

theorem mem_setBox {B : List (ℕ × ℚ × ℚ)} {k : ℕ} {l h : ℚ} {s : ℕ × ℚ × ℚ}
    (hs : s ∈ Ctx.setBox B k l h) : (s.1 = k ∧ s.2 = (l, h)) ∨ (s ∈ B ∧ s.1 ≠ k) := by
  unfold Ctx.setBox at hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  split_ifs with h1
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨ht, h1⟩

theorem boxLo_le {B : List (ℕ × ℚ × ℚ)} {x : ℕ → ℝ}
    (hx : ∀ s ∈ B, (s.2.1 : ℝ) ≤ x s.1 ∧ x s.1 ≤ s.2.2) {k : ℕ} (hk : ∃ s ∈ B, s.1 = k) :
    ((Ctx.boxLo B k : ℚ) : ℝ) ≤ x k ∧ x k ≤ ((Ctx.boxHi B k : ℚ) : ℝ) := by
  unfold Ctx.boxLo Ctx.boxHi
  cases hf : B.find? (fun t => t.1 = k) with
  | none =>
    exfalso
    obtain ⟨s, hs, hsk⟩ := hk
    have := List.find?_eq_none.1 hf s hs
    simp [hsk] at this
  | some t =>
    have hmem := List.mem_of_find?_eq_some hf
    have htk : t.1 = k := by simpa using List.find?_some hf
    simp only [Option.map_some, Option.getD_some]
    rw [← htk]
    exact hx t hmem

/-- **Tiling**: the leaves of a valid tree cover its root box. -/
theorem treeOK_cover (nl : ℕ) (boxes : ℕ → List (ℕ × QQ × QQ)) :
    ∀ (t : BTree) (B : List (ℕ × ℚ × ℚ)), Ctx.treeOK nl boxes B t = true →
      ∀ x : ℕ → ℝ, (∀ s ∈ B, (s.2.1 : ℝ) ≤ x s.1 ∧ x s.1 ≤ s.2.2) →
        ∃ i < nl, ∀ s ∈ boxv (boxes i), (s.2.1 : ℝ) ≤ x s.1 ∧ x s.1 ≤ s.2.2
  | .leaf i, B, h, x, hx => by
    simp only [Ctx.treeOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨i, h.1, by rw [h.2]; exact hx⟩
  | .node k c l r, B, h, x, hx => by
    simp only [Ctx.treeOK, Bool.and_eq_true] at h
    by_cases hkB : ∃ s ∈ B, s.1 = k
    · have hb := boxLo_le hx hkB
      rcases le_total (x k) ((qv c : ℚ) : ℝ) with hc | hc
      · refine treeOK_cover nl boxes l _ h.1 x fun s hs => ?_
        rcases mem_setBox hs with ⟨h1, h2⟩ | ⟨h1, -⟩
        · rw [h1, h2]; exact ⟨hb.1, hc⟩
        · exact hx s h1
      · refine treeOK_cover nl boxes r _ h.2 x fun s hs => ?_
        rcases mem_setBox hs with ⟨h1, h2⟩ | ⟨h1, -⟩
        · rw [h1, h2]; exact ⟨hc, hb.2⟩
        · exact hx s h1
    · refine treeOK_cover nl boxes l _ h.1 x fun s hs => ?_
      rcases mem_setBox hs with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact absurd ⟨s, by
          unfold Ctx.setBox at hs
          obtain ⟨t, ht, ht'⟩ := List.mem_map.1 hs
          split_ifs at ht' with htk
          · exact (hkB ⟨t, ht, htk⟩).elim
          · rw [← ht']; exact ht, h1⟩ hkB
      · exact hx s h1

/-- **Soundness of a certificate file**: every Ptolemaic pseudometric normalized by `d(e*) = 1`,
`d(e) ≤ 1` on edges, whose frame coordinates lie in the root box, satisfies `∑_E d ≤ L C(d)`. -/
theorem Ctx.file_sound (C : Ctx) (hP : PairsOK C.n) (hN : C.N = (pairsList C.n).length)
    (hN4 : C.N < 4096) (G : SimpleGraph (Fin C.n)) [DecidableRel G.Adj]
    (hG : ∀ u v : Fin C.n, G.Adj u v ↔ C.adj u v = true) (nl : ℕ)
    (boxes : List (List (ℕ × QQ × QQ))) (root : List (ℕ × ℚ × ℚ)) (tree : BTree)
    (htree : Ctx.treeOK nl (fun i => boxes.getD i []) root tree = true) (leaves : ℕ → Leaf)
    (hleaves : ∀ i < nl, C.leafOK (boxes.getD i []) (leaves i) = true)
    {d : Fin C.n → Fin C.n → ℝ} (hd : IsPseudometric d) (hpt : IsPtolemaic d)
    (hke : Dv C.n d C.ke = 1) (hcap : ∀ k, C.isEdge k = true → Dv C.n d k ≤ 1)
    (hbig : ∀ k, Dv C.n d k ≤ 1000000)
    (hroot : ∀ s ∈ root, (s.2.1 : ℝ) ≤ Dv C.n d s.1 ∧ Dv C.n d s.1 ≤ s.2.2) :
    edgeSum G d ≤ (C.L : ℝ) * Cq d := by
  obtain ⟨i, hi, hbox⟩ := treeOK_cover nl (fun i => boxes.getD i []) tree root htree (Dv C.n d) hroot
  exact C.leafOK_sound hP hN hN4 G hG hd hpt hke hcap hbig _ (leaves i) (hleaves i hi) hbox

end CapsetPaper.PartII.Box

end
