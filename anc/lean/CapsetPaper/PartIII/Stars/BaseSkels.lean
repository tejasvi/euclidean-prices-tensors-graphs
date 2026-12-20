module

public import CapsetPaper.PartIII.Stars.Chain

/-!
# Base skeletons for Theorems 9.16 and 9.17 (Tables 8 and 9)

* `b3335Rows` (Table 8): 16 points of `B(3, 3, 3, 5)`, with mergeable line `{x_8, x_9}` in
  coordinate `0` (coordinate 1 in 1-based numbering).
* `b33458Rows` (Table 9): 32 points of `B(3, 3, 4, 5, 8)`, with mergeable line `{x_{12}, x_{28}}`
  in coordinate `4` (coordinate 5 in 1-based numbering).

Both skeletons and their mergeable lines are checked by kernel evaluation (`decide`; no native
code), and turned into `IsSkelOn` and `IsCompatFamily` by soundness lemmas.
-/

@[expose] public section

namespace CapsetPaper.Shannon

open Finset

/-- A row as a vector in `ℤ^k`. -/
def toVec (k : ℕ) (l : List ℤ) : Fin k → ℤ := fun i => l.getD i 0

theorem toVec_injOn {k : ℕ} {l m : List ℤ} (hl : l.length = k) (hm : m.length = k)
    (h : toVec k l = toVec k m) : l = m := by
  apply List.ext_getElem (hl.trans hm.symm)
  intro i hi1 hi2
  have h1 := congrFun h ⟨i, hl ▸ hi1⟩
  simp only [toVec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
    List.getElem?_eq_getElem hi2, Option.getD_some] at h1
  exact h1

/-! ## Boolean checkers -/

def inBoxB (k : ℕ) (ns : Fin k → ℕ) (l : List ℤ) : Bool :=
  (List.finRange k).all fun i => decide (1 ≤ l.getD i 0) && decide (l.getD i 0 ≤ 2 * (ns i : ℤ))

def onBdryB (k : ℕ) (ns : Fin k → ℕ) (l : List ℤ) : Bool :=
  (List.finRange k).any fun i => decide (l.getD i 0 = 1) || decide (l.getD i 0 = 2 * (ns i : ℤ))

def diff1At (a b : ℤ) : Bool := decide (a - b = 1) || decide (b - a = 1)

def diff1B (k : ℕ) (l m : List ℤ) : Bool :=
  (List.finRange k).any fun i => diff1At (l.getD i 0) (m.getD i 0)

def skelOK (k : ℕ) (ns : Fin k → ℕ) (T : List (List ℤ)) : Bool :=
  decide (T.length = 2 ^ k) && decide T.Nodup && T.all (fun l => decide (l.length = k)) &&
    T.all (fun l => inBoxB k ns l && onBdryB k ns l) &&
    T.all (fun l => T.all (fun m => l == m || diff1B k l m))

def lineOK (k : ℕ) (ns : Fin k → ℕ) (T : List (List ℤ)) (x y : List ℤ) (s : Fin k) : Bool :=
  decide (x ∈ T) && decide (y ∈ T) && decide (x ≠ y) &&
    (List.finRange k).all (fun i => i == s || decide (x.getD i 0 = y.getD i 0)) &&
    (List.finRange k).any (fun i =>
      i != s && (decide (x.getD i 0 = 1) || decide (x.getD i 0 = 2 * (ns i : ℤ)))) &&
    T.all (fun z => z == x || z == y ||
      (List.finRange k).any (fun i => i != s && diff1At (z.getD i 0) (x.getD i 0)))

/-! ## Soundness -/

theorem diff1At_sound {a b : ℤ} (h : diff1At a b = true) : |a - b| = 1 := by
  unfold diff1At at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rw [int_abs_eq_one]
  rcases h with h | h <;> omega

theorem inBoxB_sound {k : ℕ} {ns : Fin k → ℕ} {l : List ℤ} (h : inBoxB k ns l = true) :
    InBoxOn ns (toVec k l) := by
  intro i
  have hi := (List.all_eq_true.mp h) i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  exact hi

theorem onBdryB_sound {k : ℕ} {ns : Fin k → ℕ} {l : List ℤ} (h : onBdryB k ns l = true) :
    ∃ i, OnBdryAt ns (toVec k l) i := by
  obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hi
  exact ⟨i, hi⟩

theorem diff1B_sound {k : ℕ} {l m : List ℤ} (h : diff1B k l m = true) :
    ∃ i, |toVec k l i - toVec k m i| = 1 := by
  obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
  exact ⟨i, diff1At_sound hi⟩

theorem skelOK_sound {k : ℕ} {ns : Fin k → ℕ} {T : List (List ℤ)} (h : skelOK k ns T = true) :
    IsSkelOn ns (T.map (toVec k)).toFinset := by
  unfold skelOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hlen, hnodup⟩, hrowlen⟩, hbox⟩, hadj⟩ := h
  have hrl : ∀ l ∈ T, l.length = k := fun l hl =>
    decide_eq_true_eq.mp ((List.all_eq_true.mp hrowlen) l hl)
  have hnodup_map : (T.map (toVec k)).Nodup := by
    rw [List.nodup_map_iff_inj_on hnodup]
    intro l hl m hm heq
    exact toVec_injOn (hrl l hl) (hrl m hm) heq
  refine ⟨?_, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnodup_map, List.length_map, hlen, Fintype.card_fin]
  · intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    have hbl := (List.all_eq_true.mp hbox) l hl
    simp only [Bool.and_eq_true] at hbl
    exact ⟨inBoxB_sound hbl.1, onBdryB_sound hbl.2⟩
  · intro x hx y hy hxy
    rw [List.mem_toFinset, List.mem_map] at hx hy
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨m, hm, rfl⟩ := hy
    have hlm : l ≠ m := fun e => hxy (e ▸ rfl)
    have h1 := (List.all_eq_true.mp hadj) l hl
    have h2 := (List.all_eq_true.mp h1) m hm
    have hne : (l == m) = false := by simpa using hlm
    rw [hne, Bool.false_or] at h2
    exact diff1B_sound h2

theorem lineOK_sound {k : ℕ} {ns : Fin k → ℕ} {T : List (List ℤ)} {x y : List ℤ} {s : Fin k}
    (hs : skelOK k ns T = true) (hl : lineOK k ns T x y s = true) :
    IsCompatFamily ns (T.map (toVec k)).toFinset (fun _ : Unit => {toVec k x, toVec k y})
      (fun _ : Unit => {s}) := by
  unfold skelOK at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  have hrl : ∀ l ∈ T, l.length = k := fun l hl' =>
    decide_eq_true_eq.mp ((List.all_eq_true.mp hs.1.1.2) l hl')
  unfold lineOK at hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨⟨hxT, hyT⟩, hxy⟩, hagree⟩, hbd⟩, hsep⟩ := hl
  have hxyv : toVec k x ≠ toVec k y := fun e => hxy (toVec_injOn (hrl x hxT) (hrl y hyT) e)
  refine ⟨fun _ => ?_, fun _ _ h => absurd rfl h, fun _ _ h => absurd rfl h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [List.mem_toFinset, List.mem_map]
    rcases hz with rfl | rfl
    · exact ⟨x, hxT, rfl⟩
    · exact ⟨y, hyT, rfl⟩
  · rw [Finset.card_insert_of_notMem (by simpa using hxyv), Finset.card_singleton,
      Finset.card_singleton]
    norm_num
  · intro u hu v hv i hi
    have his : i ≠ s := fun e => hi (by rw [e]; exact Finset.mem_singleton_self s)
    have ha := (List.all_eq_true.mp hagree) i (List.mem_finRange i)
    have hne : (i == s) = false := by simpa using his
    rw [hne, Bool.false_or, decide_eq_true_eq] at ha
    rw [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · exact ha
    · exact ha.symm
    · rfl
  · obtain ⟨i, -, hi⟩ := List.any_eq_true.mp hbd
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, decide_eq_true_eq] at hi
    exact ⟨toVec k x, Finset.mem_insert_self _ _, i, by simpa using hi.1, hi.2⟩
  · intro w hw hwP u hu
    rw [List.mem_toFinset, List.mem_map] at hw
    obtain ⟨z, hzT, rfl⟩ := hw
    have hzx : z ≠ x := fun e => hwP (by rw [e]; exact Finset.mem_insert_self _ _)
    have hzy : z ≠ y := fun e => hwP (by
      rw [e]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have h1 := (List.all_eq_true.mp hsep) z hzT
    have hne1 : (z == x) = false := by simpa using hzx
    have hne2 : (z == y) = false := by simpa using hzy
    rw [hne1, hne2, Bool.false_or, Bool.false_or] at h1
    obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h1
    simp only [Bool.and_eq_true, bne_iff_ne] at hi
    have hiJ : i ∉ ({s} : Finset (Fin k)) := by simpa using hi.1
    have hdiff := diff1At_sound hi.2
    have ha := (List.all_eq_true.mp hagree) i (List.mem_finRange i)
    have hne : (i == s) = false := by simpa using hi.1
    rw [hne, Bool.false_or, decide_eq_true_eq] at ha
    rw [Finset.mem_insert, Finset.mem_singleton] at hu
    refine ⟨i, hiJ, ?_⟩
    rcases hu with rfl | rfl
    · exact hdiff
    · rw [show toVec k y i = toVec k x i from ha.symm]
      exact hdiff

/-! ## Table 8: `B(3, 3, 3, 5)` -/

def b3335Sides : Fin 4 → ℕ := ![3, 3, 3, 5]

/-- The 16 points of Table 8. -/
def b3335Rows : List (List ℤ) := [
  [6,2,4,6], [5,4,6,6], [4,1,4,8], [3,3,2,10],
  [2,6,5,2], [1,4,5,2], [6,5,3,4], [5,5,1,6],
  [6,2,6,5], [5,2,6,5], [2,1,4,7], [1,3,2,9],
  [6,2,5,3], [5,4,5,1], [4,1,3,3], [3,3,1,5]]

theorem b3335_skelOK : skelOK 4 b3335Sides b3335Rows = true := by decide

theorem b3335_lineOK : lineOK 4 b3335Sides b3335Rows [6,2,6,5] [5,2,6,5] 0 = true := by decide

theorem b3335_isSkel : IsSkelOn b3335Sides (b3335Rows.map (toVec 4)).toFinset :=
  skelOK_sound b3335_skelOK

theorem b3335_line :
    IsCompatFamily b3335Sides (b3335Rows.map (toVec 4)).toFinset
      (fun _ : Unit => {toVec 4 [6,2,6,5], toVec 4 [5,2,6,5]}) (fun _ : Unit => {(0 : Fin 4)}) :=
  lineOK_sound b3335_skelOK b3335_lineOK

/-! ## Table 9: `B(3, 3, 4, 5, 8)` -/

def b33458Sides : Fin 5 → ℕ := ![3, 3, 4, 5, 8]

/-- The 32 points of Table 9. -/
def b33458Rows : List (List ℤ) := [
  [2,4,8,4,8], [1,2,4,2,4], [6,3,6,2,4], [5,3,8,6,12],
  [2,6,7,4,8], [3,2,3,8,16], [4,5,5,8,16], [3,1,7,6,12],
  [4,6,2,3,6], [3,2,4,1,2], [4,5,6,1,2], [5,1,2,5,10],
  [2,4,1,5,6], [1,4,3,7,14], [6,5,5,7,14], [5,3,1,5,10],
  [2,4,8,6,7], [1,2,4,4,3], [6,3,6,4,3], [5,3,8,8,11],
  [2,6,7,6,7], [3,2,3,10,15], [4,5,5,10,15], [3,1,7,8,11],
  [4,6,2,5,5], [3,2,4,3,1], [4,5,6,3,1], [5,1,2,7,9],
  [2,4,1,5,5], [1,4,3,9,13], [6,5,5,9,13], [5,3,1,7,9]]

theorem b33458_skelOK : skelOK 5 b33458Sides b33458Rows = true := by decide

theorem b33458_lineOK :
    lineOK 5 b33458Sides b33458Rows [2,4,1,5,6] [2,4,1,5,5] 4 = true := by decide

theorem b33458_isSkel : IsSkelOn b33458Sides (b33458Rows.map (toVec 5)).toFinset :=
  skelOK_sound b33458_skelOK

theorem b33458_line :
    IsCompatFamily b33458Sides (b33458Rows.map (toVec 5)).toFinset
      (fun _ : Unit => {toVec 5 [2,4,1,5,6], toVec 5 [2,4,1,5,5]})
      (fun _ : Unit => {(4 : Fin 5)}) :=
  lineOK_sound b33458_skelOK b33458_lineOK

end CapsetPaper.Shannon
