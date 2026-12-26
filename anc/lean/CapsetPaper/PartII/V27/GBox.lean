module

public import CapsetPaper.PartII.Seven.WAssemble
public import CapsetPaper.PartII.Random.SevenLemmas

/-!
# A generic box-certificate checker (Theorem 8.34 (ii), version 8 of Paper II)

The leaf check of the package (`Box.Ctx.leafOK`), generalized in three ways. Everything else is the package's
and is reused: the trace replay and its soundness, the interval checks, the rows of the package's labels and their
validity (`Box.Ctx.row_valid`), and the weak-duality bound.

* **Objective and rows.** `gleafOK C R obj` takes any objective `obj` and any row function `R`, and
  `gleafOK_sound` holds for every row function whose rows are valid at the true point. The objective is
  `Box.Ctx.objective` (`∑_E d − L z − 1000 s`) or the weighted `Seven.WBox.wobjective`.
* **Three-point rows (R5).** `XLabel` is the package's `Label` plus `tri3 a b c x y z`. Its row is
  `x d(a,b) + y d(a,c) + z d(b,c) − ω(x,y,z) z − s ≤ 0` for distinct vertices `a, b, c` and weights `x, y, z ≥ 0`,
  as in version 6 of the census verifier `r53_verify.py` (slack term included, right-hand side `0`). It is valid
  by Lemma 8.36 applied to `d` restricted to `{a, b, c}`, since `C` of a restriction is at most `C(d)`
  (`xrow_valid`).
* **Covered boxes.** `Covered C obj B` says `obj ≤ 0` at every normalized Ptolemaic pseudometric
  (`d(e*) = 1`, edges `≤ 1`, all pairs `≤ 10⁶`) whose pair values lie in the box `B`.
  - A box is covered if both halves of a guillotine cut are covered (`covered_split`, `ctreeOK`).
  - A box is covered if a leaf certificate passes the check on it (`covered_of_gleafOK`).
  - A box (a delegated leaf) is covered if it lies in the covered root box of a local file
    (`covered_of_delegOK`). Coordinates that are not in the leaf box are bounded by the graph distance.
  - `covered_bound` turns a covered root box `[≤ 0, ≥ graph distance]` into the normalized bound of
    `Box.Ctx.file_bound`.

Leaf certificates are stored packed in one natural number each (`decodeLeaf`). Soundness never depends on the
decoding: whatever the decoder returns is checked.
-/

@[expose] public section

namespace CapsetPaper.PartII.V27

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Box.Ctx CapsetPaper.PartII.Census

/-! ### The generic leaf check -/

/-- A row function: the row (terms, right-hand side, slack flag) of a label from the leaf intervals `lo`, `hi`;
`none` if the label is invalid. -/
abbrev RowFn (α : Type) := List ℚ → List ℚ → α → Option (List (ℕ × ℚ) × ℚ × Bool)

/-- A leaf certificate with labels of type `α` (the fields of `Box.Leaf`). -/
structure GLeaf (α : Type) where
  /-- the propagation trace `(type, a, b, c)` -/
  trace : List (ℕ × ℕ × ℕ × ℕ)
  /-- the stored lower ends (all pairs) -/
  lo : List QQ
  /-- the stored upper ends (all pairs) -/
  hi : List QQ
  /-- `true` for an empty leaf -/
  empty : Bool
  /-- the rows with their multipliers -/
  rows : List (α × QQ)

/-- The rows of a leaf with their multipliers (`none` if a label is invalid). -/
def growsOf {α : Type} (R : RowFn α) (lo hi : List ℚ) :
    List (α × QQ) → Option (List ((List (ℕ × ℚ) × ℚ × Bool) × ℚ))
  | [] => some []
  | (lab, y) :: l => match R lo hi lab, growsOf R lo hi l with
    | some r, some rs => some ((r, qv y) :: rs)
    | _, _ => none

/-- The weak-duality bound of a leaf for the objective `obj` (`Box.Ctx.bound` with `obj` for the objective). -/
def gbound (obj : List (ℕ × ℚ)) (lo hi : List ℚ) (rs : List ((List (ℕ × ℚ) × ℚ × Bool) × ℚ)) : ℚ :=
  (rs.map fun r => r.2 * r.1.2.1).sum +
    ((agg (obj ++ rs.flatMap fun r => (fullTerms r.1).map fun t => (t.1, -(r.2 * t.2)))).map
      fun t => maxTerm t.2 (vlo lo hi t.1) (vhi lo hi t.1)).sum

theorem qv_nonneg (p : QQ) : 0 ≤ qv p := by
  unfold qv
  positivity

theorem get_map_qv (l : List QQ) (k : ℕ) : get (l.map qv) k = qv (l.getD k (0, 1)) := by
  induction l generalizing k with
  | nil => simp [Box.get, qv]
  | cons a l ih =>
    cases k with
    | zero => simp [Box.get]
    | succ k => simpa [Box.get] using ih k

/-! ### Evaluating the bound with unnormalized fractions

The kernel evaluates an operation on natural-number literals in one step, but an operation on `ℚ` (normalized by a
gcd, with proof fields) in hundreds. `fcheck` evaluates the bound `gbound` in signed fractions `(p − q) / d` over `ℕ`,
without normalization, and with Boolean comparisons of codes in the aggregation. `fcheck_sound`: it implies
`gbound ≤ 0`. -/

/-- A signed fraction `(p − q) / d` over `ℕ` (not normalized). -/
structure SF where
  /-- positive part of the numerator -/
  p : ℕ
  /-- negative part of the numerator -/
  q : ℕ
  /-- denominator -/
  d : ℕ

namespace SF

/-- The value `(p − q) / d`. -/
def val (x : SF) : ℚ := ((x.p : ℚ) - x.q) / x.d

/-- A rational number as a signed fraction. -/
def ofRat (r : ℚ) : SF := ⟨r.num.toNat, (-r.num).toNat, r.den⟩

def add (x y : SF) : SF := ⟨x.p * y.d + y.p * x.d, x.q * y.d + y.q * x.d, x.d * y.d⟩

def mul (x y : SF) : SF := ⟨x.p * y.p + x.q * y.q, x.p * y.q + x.q * y.p, x.d * y.d⟩

def neg (x : SF) : SF := ⟨x.q, x.p, x.d⟩

def zero : SF := ⟨0, 0, 1⟩

/-- `0 ≤ x` (for `x.d ≠ 0`). -/
def nonneg (x : SF) : Bool := Nat.ble x.q x.p

theorem val_ofRat (r : ℚ) : (ofRat r).val = r := by
  have h : ((r.num.toNat : ℤ) - ((-r.num).toNat : ℤ)) = r.num := Int.toNat_sub_toNat_neg r.num
  have h' : ((r.num.toNat : ℚ) - ((-r.num).toNat : ℚ)) = (r.num : ℚ) := by exact_mod_cast h
  simp only [val, ofRat]
  rw [h']
  exact Rat.num_div_den r

theorem d_ofRat (r : ℚ) : (ofRat r).d ≠ 0 := r.den_nz

theorem val_add {x y : SF} (hx : x.d ≠ 0) (hy : y.d ≠ 0) : (add x y).val = x.val + y.val := by
  have hx' : (x.d : ℚ) ≠ 0 := by exact_mod_cast hx
  have hy' : (y.d : ℚ) ≠ 0 := by exact_mod_cast hy
  simp only [val, add]
  push_cast
  field_simp
  ring

theorem val_mul {x y : SF} (hx : x.d ≠ 0) (hy : y.d ≠ 0) : (mul x y).val = x.val * y.val := by
  have hx' : (x.d : ℚ) ≠ 0 := by exact_mod_cast hx
  have hy' : (y.d : ℚ) ≠ 0 := by exact_mod_cast hy
  simp only [val, mul]
  push_cast
  field_simp
  ring

theorem val_neg (x : SF) : (neg x).val = -x.val := by
  simp only [val, neg]
  ring

theorem val_zero : zero.val = 0 := by simp [val, zero]

theorem d_add {x y : SF} (hx : x.d ≠ 0) (hy : y.d ≠ 0) : (add x y).d ≠ 0 := Nat.mul_ne_zero hx hy

theorem d_mul {x y : SF} (hx : x.d ≠ 0) (hy : y.d ≠ 0) : (mul x y).d ≠ 0 := Nat.mul_ne_zero hx hy

theorem nonneg_iff {x : SF} (hx : x.d ≠ 0) : nonneg x = true ↔ 0 ≤ x.val := by
  have hd : (0 : ℚ) < x.d := by exact_mod_cast Nat.pos_of_ne_zero hx
  unfold nonneg val
  rw [Nat.ble_eq, le_div_iff₀ hd, zero_mul, sub_nonneg]
  exact Nat.cast_le.symm

/-- A stored rational `(a, b)` (value `a / b`, and `0` if `b = 0`) as a signed fraction. -/
def ofQQ (x : QQ) : SF := bif Nat.beq x.2 0 then zero else ⟨x.1, 0, x.2⟩

/-- `x ≤ y` (for nonzero denominators), by cross-multiplication. -/
def le (x y : SF) : Bool := Nat.ble (x.p * y.d + y.q * x.d) (y.p * x.d + x.q * y.d)

theorem val_ofQQ (x : QQ) : (ofQQ x).val = qv x := by
  unfold ofQQ
  cases h : Nat.beq x.2 0 with
  | true =>
    have h0 : x.2 = 0 := Nat.eq_of_beq_eq_true h
    simp [val_zero, qv, h0]
  | false =>
    simp [val, qv]

theorem d_ofQQ (x : QQ) : (ofQQ x).d ≠ 0 := by
  unfold ofQQ
  cases h : Nat.beq x.2 0 with
  | true => simp [zero]
  | false => simpa using Nat.ne_of_beq_eq_false h

theorem le_iff {x y : SF} (hx : x.d ≠ 0) (hy : y.d ≠ 0) : le x y = true ↔ x.val ≤ y.val := by
  have hx' : (0 : ℚ) < x.d := by exact_mod_cast Nat.pos_of_ne_zero hx
  have hy' : (0 : ℚ) < y.d := by exact_mod_cast Nat.pos_of_ne_zero hy
  unfold le val
  rw [Nat.ble_eq, div_le_div_iff₀ hx' hy']
  constructor
  · intro h
    have h' : ((x.p * y.d + y.q * x.d : ℕ) : ℚ) ≤ ((y.p * x.d + x.q * y.d : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at h'
    nlinarith
  · intro h
    have h' : ((x.p * y.d + y.q * x.d : ℕ) : ℚ) ≤ ((y.p * x.d + x.q * y.d : ℕ) : ℚ) := by
      push_cast
      nlinarith
    exact_mod_cast h'

theorem val_nonpos {x : SF} (h : Nat.ble x.p x.q = true) : x.val ≤ 0 := by
  unfold val
  rw [Nat.ble_eq] at h
  apply div_nonpos_of_nonpos_of_nonneg
  · have : (x.p : ℚ) ≤ x.q := by exact_mod_cast h
    linarith
  · exact Nat.cast_nonneg _

end SF

/-- A term with its value in `ℚ`. -/
def sv (t : ℕ × SF) : ℕ × ℚ := (t.1, t.2.val)

/-- `Box.Ctx.ins` for signed fractions, with Boolean comparisons of the codes. -/
def fins (t : ℕ × SF) : List (ℕ × SF) → List (ℕ × SF)
  | [] => [t]
  | h :: l => bif Nat.beq t.1 h.1 then (h.1, SF.add h.2 t.2) :: l
    else bif Nat.blt t.1 h.1 then t :: h :: l else h :: fins t l

/-- `Box.Ctx.agg` for signed fractions. -/
def fagg (ts : List (ℕ × SF)) : List (ℕ × SF) := ts.foldr fins []

/-- `Box.Ctx.maxTerm` for signed fractions. -/
def fmaxTerm (r a b : SF) : SF := bif SF.nonneg r then SF.mul r b else SF.mul r a

/-- The sum of a list of signed fractions. -/
def fsum : List SF → SF
  | [] => SF.zero
  | x :: l => SF.add x (fsum l)

/-- The terms of the bound: the objective and the rows times minus their multipliers. -/
def fterms (obj : List (ℕ × ℚ)) (rs : List ((List (ℕ × ℚ) × ℚ × Bool) × ℚ)) : List (ℕ × SF) :=
  obj.map (fun t => (t.1, SF.ofRat t.2)) ++
    rs.flatMap fun r => (fullTerms r.1).map fun t => (t.1, SF.neg (SF.mul (SF.ofRat r.2) (SF.ofRat t.2)))

/-- `gbound` in signed fractions. -/
def fbound (obj : List (ℕ × ℚ)) (lo hi : List ℚ) (rs : List ((List (ℕ × ℚ) × ℚ × Bool) × ℚ)) : SF :=
  SF.add (fsum (rs.map fun r => SF.mul (SF.ofRat r.2) (SF.ofRat r.1.2.1)))
    (fsum ((fagg (fterms obj rs)).map fun t =>
      fmaxTerm t.2 (SF.ofRat (vlo lo hi t.1)) (SF.ofRat (vhi lo hi t.1))))

/-- The bound check: `fbound ≤ 0`. -/
def fcheck (obj : List (ℕ × ℚ)) (lo hi : List ℚ) (rs : List ((List (ℕ × ℚ) × ℚ × Bool) × ℚ)) : Bool :=
  Nat.ble (fbound obj lo hi rs).p (fbound obj lo hi rs).q

theorem ins_cons (t h : ℕ × ℚ) (l : List (ℕ × ℚ)) : ins t (h :: l) =
    if t.1 = h.1 then (h.1, h.2 + t.2) :: l else if t.1 < h.1 then t :: h :: l else h :: ins t l := rfl

theorem fins_cons (t h : ℕ × SF) (l : List (ℕ × SF)) : fins t (h :: l) =
    bif Nat.beq t.1 h.1 then (h.1, SF.add h.2 t.2) :: l
    else bif Nat.blt t.1 h.1 then t :: h :: l else h :: fins t l := rfl

theorem fins_spec (t : ℕ × SF) (ht : t.2.d ≠ 0) :
    ∀ acc : List (ℕ × SF), (∀ s ∈ acc, s.2.d ≠ 0) →
      (∀ s ∈ fins t acc, s.2.d ≠ 0) ∧ (fins t acc).map sv = ins (sv t) (acc.map sv)
  | [], _ => by
    refine ⟨?_, rfl⟩
    intro s hs
    rw [show fins t [] = [t] from rfl, List.mem_singleton] at hs
    rw [hs]; exact ht
  | h :: l, hacc => by
    have hh : h.2.d ≠ 0 := hacc h List.mem_cons_self
    have hl : ∀ s ∈ l, s.2.d ≠ 0 := fun s hs => hacc s (List.mem_cons_of_mem _ hs)
    rw [fins_cons, List.map_cons, ins_cons]
    cases hb : Nat.beq t.1 h.1 with
    | true =>
      have e : (sv t).1 = (sv h).1 := Nat.eq_of_beq_eq_true hb
      rw [Bool.cond_true, ite_eq_left e]
      refine ⟨?_, ?_⟩
      · intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact SF.d_add hh ht
        · exact hl s hs
      · rw [List.map_cons]
        simp only [sv]
        rw [SF.val_add hh ht]
    | false =>
      have e : ¬ (sv t).1 = (sv h).1 := Nat.ne_of_beq_eq_false hb
      rw [Bool.cond_false, ite_eq_right e]
      cases hc : Nat.blt t.1 h.1 with
      | true =>
        have c : (sv t).1 < (sv h).1 := by
          have h' := hc
          rw [Nat.blt_eq] at h'
          exact h'
        rw [Bool.cond_true, ite_eq_left c]
        refine ⟨?_, rfl⟩
        intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact ht
        rcases List.mem_cons.1 hs with rfl | hs
        · exact hh
        · exact hl s hs
      | false =>
        have c : ¬ (sv t).1 < (sv h).1 := by
          intro hlt
          have h' : Nat.blt t.1 h.1 = true := by rw [Nat.blt_eq]; exact hlt
          rw [h'] at hc
          exact Bool.noConfusion hc
        rw [Bool.cond_false, ite_eq_right c]
        obtain ⟨ih1, ih2⟩ := fins_spec t ht l hl
        refine ⟨?_, ?_⟩
        · intro s hs
          rcases List.mem_cons.1 hs with rfl | hs
          · exact hh
          · exact ih1 s hs
        · rw [List.map_cons, ih2]

theorem fagg_spec : ∀ ts : List (ℕ × SF), (∀ s ∈ ts, s.2.d ≠ 0) →
    (∀ s ∈ fagg ts, s.2.d ≠ 0) ∧ (fagg ts).map sv = agg (ts.map sv)
  | [], _ => ⟨by simp [fagg], rfl⟩
  | t :: ts, h => by
    have ht := h t List.mem_cons_self
    have hts : ∀ s ∈ ts, s.2.d ≠ 0 := fun s hs => h s (List.mem_cons_of_mem _ hs)
    obtain ⟨h1, h2⟩ := fagg_spec ts hts
    have key := fins_spec t ht (fagg ts) h1
    refine ⟨key.1, ?_⟩
    rw [show fagg (t :: ts) = fins t (fagg ts) from rfl, key.2, h2]
    rfl

theorem fsum_spec : ∀ l : List SF, (∀ x ∈ l, x.d ≠ 0) → (fsum l).d ≠ 0 ∧ (fsum l).val = (l.map SF.val).sum
  | [], _ => ⟨by simp [fsum, SF.zero], by simp [fsum, SF.val_zero]⟩
  | x :: l, h => by
    have hx := h x List.mem_cons_self
    obtain ⟨h1, h2⟩ := fsum_spec l fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨SF.d_add hx h1, by simp only [fsum, List.map_cons, List.sum_cons]; rw [SF.val_add hx h1, h2]⟩

theorem fmaxTerm_spec {r a b : SF} (hr : r.d ≠ 0) (ha : a.d ≠ 0) (hb : b.d ≠ 0) :
    (fmaxTerm r a b).d ≠ 0 ∧ (fmaxTerm r a b).val = maxTerm r.val a.val b.val := by
  unfold fmaxTerm maxTerm
  cases hn : SF.nonneg r with
  | true =>
    have h0 : 0 ≤ r.val := (SF.nonneg_iff hr).1 hn
    rw [Bool.cond_true, ite_eq_left h0]
    exact ⟨SF.d_mul hr hb, SF.val_mul hr hb⟩
  | false =>
    have h0 : ¬ 0 ≤ r.val := fun h => by rw [(SF.nonneg_iff hr).2 h] at hn; exact Bool.noConfusion hn
    rw [Bool.cond_false, ite_eq_right h0]
    exact ⟨SF.d_mul hr ha, SF.val_mul hr ha⟩

theorem fterms_spec (obj : List (ℕ × ℚ)) (rs : List ((List (ℕ × ℚ) × ℚ × Bool) × ℚ)) :
    (∀ s ∈ fterms obj rs, s.2.d ≠ 0) ∧
      (fterms obj rs).map sv = obj ++ rs.flatMap fun r => (fullTerms r.1).map fun t => (t.1, -(r.2 * t.2)) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [fterms, List.mem_append, List.mem_map, List.mem_flatMap] at hs
    rcases hs with ⟨t, -, rfl⟩ | ⟨r, -, t, -, rfl⟩
    · exact SF.d_ofRat _
    · exact SF.d_mul (SF.d_ofRat _) (SF.d_ofRat _)
  · simp only [fterms, List.map_append, List.map_map, List.map_flatMap]
    congr 1
    · conv_rhs => rw [← List.map_id obj]
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp, sv, SF.val_ofRat, id]
    · congr 1
      funext r
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp, sv]
      rw [SF.val_neg, SF.val_mul (SF.d_ofRat _) (SF.d_ofRat _), SF.val_ofRat, SF.val_ofRat]

/-- **The fast bound check is sound**: it implies `gbound ≤ 0`. -/
theorem fcheck_sound (obj : List (ℕ × ℚ)) (lo hi : List ℚ) (rs : List ((List (ℕ × ℚ) × ℚ × Bool) × ℚ))
    (h : fcheck obj lo hi rs = true) : gbound obj lo hi rs ≤ 0 := by
  have hv := SF.val_nonpos h
  obtain ⟨ht1, ht2⟩ := fterms_spec obj rs
  obtain ⟨ha1, ha2⟩ := fagg_spec _ ht1
  have hm : ∀ x ∈ (fagg (fterms obj rs)).map (fun t =>
      fmaxTerm t.2 (SF.ofRat (vlo lo hi t.1)) (SF.ofRat (vhi lo hi t.1))), x.d ≠ 0 := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    exact (fmaxTerm_spec (ha1 t ht) (SF.d_ofRat _) (SF.d_ofRat _)).1
  have hy : ∀ x ∈ rs.map (fun r => SF.mul (SF.ofRat r.2) (SF.ofRat r.1.2.1)), x.d ≠ 0 := by
    intro x hx
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
    exact SF.d_mul (SF.d_ofRat _) (SF.d_ofRat _)
  obtain ⟨hs1, hs2⟩ := fsum_spec _ hm
  obtain ⟨hy1, hy2⟩ := fsum_spec _ hy
  unfold fbound at hv
  rw [SF.val_add hy1 hs1, hs2, hy2] at hv
  have e1 : (rs.map fun r => SF.mul (SF.ofRat r.2) (SF.ofRat r.1.2.1)).map SF.val =
      rs.map fun r => r.2 * r.1.2.1 := by
    simp only [List.map_map]
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp]
    rw [SF.val_mul (SF.d_ofRat _) (SF.d_ofRat _), SF.val_ofRat, SF.val_ofRat]
  have e2 : ((fagg (fterms obj rs)).map fun t =>
      fmaxTerm t.2 (SF.ofRat (vlo lo hi t.1)) (SF.ofRat (vhi lo hi t.1))).map SF.val =
      (agg (obj ++ rs.flatMap fun r => (fullTerms r.1).map fun t => (t.1, -(r.2 * t.2)))).map
        fun t => maxTerm t.2 (vlo lo hi t.1) (vhi lo hi t.1) := by
    rw [← ht2, ← ha2, List.map_map, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    simp only [Function.comp, sv]
    rw [(fmaxTerm_spec (ha1 t ht) (SF.d_ofRat _) (SF.d_ofRat _)).2, SF.val_ofRat, SF.val_ofRat]
  rw [e1, e2] at hv
  exact hv

/-- The check of one leaf on the box `box` (`Box.Ctx.leafOK` with the row function `R` and the objective `obj`;
the interval checks and the bound are evaluated in signed fractions, and the signs `0 ≤ lo`, `0 ≤ y`, which hold for
every stored rational, are not checked). -/
def gleafOK {α : Type} (C : Ctx) (R : RowFn α) (obj : List (ℕ × ℚ)) (box : List (ℕ × ℚ × ℚ))
    (lf : GLeaf α) : Bool :=
  C.traceOK lf.trace &&
  let p := C.replay box lf.trace
  if lf.empty then (List.range C.N).any fun k => decide (get p.2 k < get p.1 k)
  else
    let lo := lf.lo.map qv
    let hi := lf.hi.map qv
    lo.length = C.N && hi.length = C.N &&
    (List.range C.N).all (fun k => SF.le (SF.ofQQ (lf.lo.getD k (0, 1))) (SF.ofRat (get p.1 k)) &&
      SF.le (SF.ofRat (get p.2 k)) (SF.ofQQ (lf.hi.getD k (0, 1)))) &&
    match growsOf R lo hi lf.rows with
    | none => false
    | some rs => fcheck obj lo hi rs

theorem growsOf_spec {α : Type} (R : RowFn α) {lo hi : List ℚ} :
    ∀ (ls : List (α × QQ)) (rs : List ((List (ℕ × ℚ) × ℚ × Bool) × ℚ)),
      growsOf R lo hi ls = some rs → ∀ p ∈ rs, ∃ lab, R lo hi lab = some p.1
  | [], rs, h => by
    simp only [growsOf, Option.some.injEq] at h
    subst h; simp
  | (lab, y) :: ls, rs, h => by
    simp only [growsOf] at h
    cases hr : R lo hi lab with
    | none => simp [hr] at h
    | some r =>
      cases hrs : growsOf R lo hi ls with
      | none => simp [hr, hrs] at h
      | some rs' =>
        simp only [hr, hrs, Option.some.injEq] at h
        subst h
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨lab, hr⟩
        · exact growsOf_spec R ls rs' hrs p hp

theorem growsOf_nonneg {α : Type} (R : RowFn α) {lo hi : List ℚ} :
    ∀ (ls : List (α × QQ)) (rs : List ((List (ℕ × ℚ) × ℚ × Bool) × ℚ)),
      growsOf R lo hi ls = some rs → ∀ p ∈ rs, 0 ≤ p.2
  | [], rs, h => by
    simp only [growsOf, Option.some.injEq] at h
    subst h; simp
  | (lab, y) :: ls, rs, h => by
    simp only [growsOf] at h
    cases hr : R lo hi lab with
    | none => simp [hr] at h
    | some r =>
      cases hrs : growsOf R lo hi ls with
      | none => simp [hr, hrs] at h
      | some rs' =>
        simp only [hr, hrs, Option.some.injEq] at h
        subst h
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact qv_nonneg y
        · exact growsOf_nonneg R ls rs' hrs p hp

/-- **Soundness of the generic leaf check**: if the rows of `R` are valid at the true point, a passing leaf gives
`obj ≤ 0` there. -/
theorem gleafOK_sound {α : Type} (C : Ctx) (R : RowFn α) (obj : List (ℕ × ℚ)) (hP : PairsOK C.n)
    (hN : C.N = (pairsList C.n).length) {d : Fin C.n → Fin C.n → ℝ} (hd : IsPseudometric d)
    (hR : ∀ lo hi : List ℚ, Valid (Dv C.n d) lo hi → ∀ (lab : α) (r : List (ℕ × ℚ) × ℚ × Bool),
      R lo hi lab = some r → evalL (xval C.n d) (fullTerms r) ≤ r.2.1)
    (hke : Dv C.n d C.ke = 1) (hcap : ∀ k, C.isEdge k = true → Dv C.n d k ≤ 1)
    (hbig : ∀ k, Dv C.n d k ≤ 1000000) (box : List (ℕ × ℚ × ℚ)) (lf : GLeaf α)
    (hleaf : gleafOK C R obj box lf = true)
    (hbox : ∀ t ∈ box, (t.2.1 : ℝ) ≤ Dv C.n d t.1 ∧ Dv C.n d t.1 ≤ t.2.2) :
    evalL (xval C.n d) obj ≤ 0 := by
  unfold gleafOK at hleaf
  simp only [Bool.and_eq_true] at hleaf
  obtain ⟨htr, hrest⟩ := hleaf
  have hval := C.replay_valid hP hN hd box lf.trace htr hke hbox hcap hbig
  split_ifs at hrest with hemp
  · exfalso
    obtain ⟨k, -, hk⟩ := List.any_eq_true.1 hrest
    have h1 := hval k
    have : ((get (C.replay box lf.trace).2 k : ℚ) : ℝ) < ((get (C.replay box lf.trace).1 k : ℚ) : ℝ) := by
      exact_mod_cast (decide_eq_true_iff.1 hk)
    linarith [h1.1, h1.2]
  · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hrest
    obtain ⟨⟨⟨hlen1, hlen2⟩, hsf⟩, hlp⟩ := hrest
    set lo := lf.lo.map qv
    set hi := lf.hi.map qv
    have elo : ∀ k, get lo k = qv (lf.lo.getD k (0, 1)) := fun k => get_map_qv lf.lo k
    have ehi : ∀ k, get hi k = qv (lf.hi.getD k (0, 1)) := fun k => get_map_qv lf.hi k
    have hbounds : ∀ k < C.N, (0 ≤ get lo k ∧ get lo k ≤ get (C.replay box lf.trace).1 k) ∧
        get (C.replay box lf.trace).2 k ≤ get hi k := by
      intro k hk
      obtain ⟨h1, h2⟩ := hsf k hk
      rw [SF.le_iff (SF.d_ofQQ _) (SF.d_ofRat _), SF.val_ofQQ, SF.val_ofRat] at h1
      rw [SF.le_iff (SF.d_ofRat _) (SF.d_ofQQ _), SF.val_ofRat, SF.val_ofQQ] at h2
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [elo]; exact qv_nonneg _
      · rw [elo]; exact h1
      · rw [ehi]; exact h2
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
    cases hrs : growsOf R lo hi lf.rows with
    | none => simp [hrs] at hlp
    | some rs =>
      simp only [hrs] at hlp
      have hy : ∀ p ∈ rs, 0 ≤ p.2 := growsOf_nonneg R lf.rows rs hrs
      have hb := fcheck_sound obj lo hi rs hlp
      set x := xval C.n d
      have hrow : ∀ p ∈ rs, evalL x (fullTerms p.1) ≤ (p.1.2.1 : ℝ) := by
        intro p hp
        obtain ⟨lab, hl⟩ := growsOf_spec R lf.rows rs hrs p hp
        exact hR lo hi hv lab p.1 hl
      have hT := evalL_le_sum_maxTerm x (vlo lo hi) (vhi lo hi)
        (agg (obj ++ rs.flatMap fun r => (fullTerms r.1).map fun t => (t.1, -(r.2 * t.2))))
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
      have hbnd : ((gbound obj lo hi rs : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hb
      unfold gbound at hbnd
      push_cast at hbnd hT
      rw [hneg] at hT
      rw [Rat.cast_list_sum] at hsum
      linarith

/-! ### Three-point rows (R5) -/

/-- Row labels: the package's labels, and the three-point rows (R5) of the census verifier (version 6). -/
inductive XLabel where
  /-- a label of the package (`Box.Label`: triangle, McCormick, Ptolemy, Ptolemy difference, mass) -/
  | base (l : Label)
  /-- three-point row `x d(a,b) + y d(a,c) + z d(b,c) − ω(x,y,z) z ≤ 0` (Lemma 8.36) -/
  | tri3 (a b c : ℕ) (x y z : QQ)

/-- The row of an extended label. -/
def xrow (C : Ctx) (lo hi : List ℚ) : XLabel → Option (List (ℕ × ℚ) × ℚ × Bool)
  | .base l => C.row lo hi l
  | .tri3 a b c x y z =>
    if a < C.n ∧ b < C.n ∧ c < C.n ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c then
      some ([(dc (pix C.n a b), qv x), (dc (pix C.n a c), qv y), (dc (pix C.n b c), qv z),
        (zc, -ωQ (qv x) (qv y) (qv z))], 0, true)
    else none

/-- `ω(x, y, z) ≥ 0` for `x, y, z ≥ 0`. -/
theorem ω_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ ω x y z := by
  simp only [ω]
  split_ifs
  · exact div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx) hy) hz)
  · have h1 : min x (min y z) ≤ z := (min_le_right _ _).trans (min_le_right _ _)
    linarith

/-- **Three points in a configuration** (Lemma 8.36 for the restriction to `{a, b, c}`). -/
theorem three_points_le (C : Ctx) (hP : PairsOK C.n) {d : Fin C.n → Fin C.n → ℝ} (hd : IsPseudometric d)
    {a b c : ℕ} (ha : a < C.n) (hb : b < C.n) (hc : c < C.n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * Dv C.n d (pix C.n a b) + y * Dv C.n d (pix C.n a c) + z * Dv C.n d (pix C.n b c) ≤
      ω x y z * Cq d := by
  let σ : Fin 3 → Fin C.n := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩]
  have h3 := lemma_8_36 x y z hx hy hz (fun i j => d (σ i) (σ j)) (hd.comp σ)
  have hC := Seven.WBox.Cq_comp_le σ hd
  have e0 : σ 0 = ⟨a, ha⟩ := rfl
  have e1 : σ 1 = ⟨b, hb⟩ := rfl
  have e2 : σ 2 = ⟨c, hc⟩ := rfl
  beta_reduce at h3
  rw [e0, e1, e2] at h3
  rw [Dv_pix hP hd ha hb hab, Dv_pix hP hd ha hc hac, Dv_pix hP hd hb hc hbc]
  exact h3.trans (mul_le_mul_of_nonneg_left hC (ω_nonneg hx hy hz))

/-- **Row validity** for the extended labels. -/
theorem xrow_valid (C : Ctx) (hP : PairsOK C.n) (hN : C.N = (pairsList C.n).length) (hN4 : C.N < 4096)
    {d : Fin C.n → Fin C.n → ℝ} (hd : IsPseudometric d) (hpt : IsPtolemaic d)
    (hke : Dv C.n d C.ke = 1) {lo hi : List ℚ} (hv : Valid (Dv C.n d) lo hi)
    (lab : XLabel) {r : List (ℕ × ℚ) × ℚ × Bool} (hr : xrow C lo hi lab = some r) :
    evalL (xval C.n d) (fullTerms r) ≤ r.2.1 := by
  cases lab with
  | base l => exact C.row_valid hP hN hN4 hd hpt hke hv l hr
  | tri3 a b c x y z =>
    simp only [xrow] at hr
    split_ifs at hr with h
    obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := h
    obtain rfl := (Option.some.inj hr).symm
    rw [evalL_fullTerms]
    simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xval_dc, xval_zc]
    have hx : (0 : ℝ) ≤ ((qv x : ℚ) : ℝ) := by exact_mod_cast qv_nonneg x
    have hy : (0 : ℝ) ≤ ((qv y : ℚ) : ℝ) := by exact_mod_cast qv_nonneg y
    have hz : (0 : ℝ) ≤ ((qv z : ℚ) : ℝ) := by exact_mod_cast qv_nonneg z
    have key := three_points_le C hP hd ha hb hc hab hac hbc hx hy hz
    rw [ω_ratCast] at key
    push_cast
    linarith

/-! ### Covered boxes -/

/-- `obj ≤ 0` at every Ptolemaic pseudometric with `d(e*) = 1`, edges `≤ 1` and all pairs `≤ 10⁶` whose pair values
lie in the box `B`. -/
def Covered (C : Ctx) (obj : List (ℕ × ℚ)) (B : List (ℕ × ℚ × ℚ)) : Prop :=
  ∀ d : Fin C.n → Fin C.n → ℝ, IsPseudometric d → IsPtolemaic d → Dv C.n d C.ke = 1 →
    (∀ k, C.isEdge k = true → Dv C.n d k ≤ 1) → (∀ k, Dv C.n d k ≤ 1000000) →
    (∀ s ∈ B, (s.2.1 : ℝ) ≤ Dv C.n d s.1 ∧ Dv C.n d s.1 ≤ s.2.2) → evalL (xval C.n d) obj ≤ 0

/-- A box on which a leaf certificate with extended labels passes is covered. -/
theorem covered_of_gleafOK (C : Ctx) (obj : List (ℕ × ℚ)) (hP : PairsOK C.n)
    (hN : C.N = (pairsList C.n).length) (hN4 : C.N < 4096) (B : List (ℕ × ℚ × ℚ)) (lf : GLeaf XLabel)
    (h : gleafOK C (xrow C) obj B lf = true) : Covered C obj B :=
  fun _ hd hpt hke hcap hbig hB => gleafOK_sound C (xrow C) obj hP hN hd
    (fun _ _ hv lab _ hr => xrow_valid C hP hN hN4 hd hpt hke hv lab hr) hke hcap hbig B lf h hB

/-- **Guillotine cut**: a box is covered if both halves of a cut `x_k ≤ c`, `x_k ≥ c` are. -/
theorem covered_split (C : Ctx) (obj : List (ℕ × ℚ)) (B : List (ℕ × ℚ × ℚ)) (k : ℕ) (c : ℚ)
    (h1 : Covered C obj (setBox B k (boxLo B k) c)) (h2 : Covered C obj (setBox B k c (boxHi B k))) :
    Covered C obj B := by
  intro d hd hpt hke hcap hbig hB
  by_cases hkB : ∃ s ∈ B, s.1 = k
  · have hb := boxLo_le hB hkB
    rcases le_total (Dv C.n d k) (c : ℝ) with hc | hc
    · refine h1 d hd hpt hke hcap hbig fun s hs => ?_
      rcases mem_setBox hs with ⟨e1, e2⟩ | ⟨e1, -⟩
      · rw [e1, e2]; exact ⟨hb.1, hc⟩
      · exact hB s e1
    · refine h2 d hd hpt hke hcap hbig fun s hs => ?_
      rcases mem_setBox hs with ⟨e1, e2⟩ | ⟨e1, -⟩
      · rw [e1, e2]; exact ⟨hc, hb.2⟩
      · exact hB s e1
  · refine h1 d hd hpt hke hcap hbig fun s hs => ?_
    rcases mem_setBox hs with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact absurd ⟨s, by
        unfold Ctx.setBox at hs
        obtain ⟨t, ht, ht'⟩ := List.mem_map.1 hs
        split_ifs at ht' with htk
        · exact (hkB ⟨t, ht, htk⟩).elim
        · rw [← ht']; exact ht, e1⟩ hkB
    · exact hB s e1

/-- `covered_split` with the two halves given as boxes `B1`, `B2` (checked equal to the halves). -/
theorem covered_split_eq (C : Ctx) (obj : List (ℕ × ℚ)) (B : List (ℕ × ℚ × ℚ)) (k : ℕ) (c : QQ)
    (B1 B2 : List (ℕ × ℚ × ℚ)) (e1 : setBox B k (boxLo B k) (qv c) = B1)
    (e2 : setBox B k (qv c) (boxHi B k) = B2) (h1 : Covered C obj B1) (h2 : Covered C obj B2) :
    Covered C obj B :=
  covered_split C obj B k (qv c) (e1 ▸ h1) (e2 ▸ h2)

/-- `setBox` on stored boxes (rationals as pairs). -/
def setBoxQ (box : List (ℕ × QQ × QQ)) (k : ℕ) (lo hi : QQ) : List (ℕ × QQ × QQ) :=
  box.map fun t => if t.1 = k then (k, lo, hi) else t

/-- `boxLo` on stored boxes. -/
def boxLoQ (box : List (ℕ × QQ × QQ)) (k : ℕ) : QQ :=
  ((box.find? fun t => t.1 = k).map fun t => t.2.1).getD (0, 1)

/-- `boxHi` on stored boxes. -/
def boxHiQ (box : List (ℕ × QQ × QQ)) (k : ℕ) : QQ :=
  ((box.find? fun t => t.1 = k).map fun t => t.2.2).getD (0, 1)

theorem boxv_setBoxQ (box : List (ℕ × QQ × QQ)) (k : ℕ) (lo hi : QQ) :
    boxv (setBoxQ box k lo hi) = setBox (boxv box) k (qv lo) (qv hi) := by
  unfold boxv setBoxQ Ctx.setBox
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun t _ => ?_
  by_cases h : t.1 = k <;> simp [h]

theorem boxLo_boxv (box : List (ℕ × QQ × QQ)) (k : ℕ) : boxLo (boxv box) k = qv (boxLoQ box k) := by
  induction box with
  | nil => simp [Ctx.boxLo, boxLoQ, boxv, qv]
  | cons t box ih =>
    unfold Ctx.boxLo boxLoQ boxv at *
    by_cases h : t.1 = k
    · rw [List.map_cons, List.find?_cons_of_pos (by simpa using h), List.find?_cons_of_pos (by simpa using h)]
      rfl
    · rw [List.map_cons, List.find?_cons_of_neg (by simpa using h), List.find?_cons_of_neg (by simpa using h)]
      exact ih

theorem boxHi_boxv (box : List (ℕ × QQ × QQ)) (k : ℕ) : boxHi (boxv box) k = qv (boxHiQ box k) := by
  induction box with
  | nil => simp [Ctx.boxHi, boxHiQ, boxv, qv]
  | cons t box ih =>
    unfold Ctx.boxHi boxHiQ boxv at *
    by_cases h : t.1 = k
    · rw [List.map_cons, List.find?_cons_of_pos (by simpa using h), List.find?_cons_of_pos (by simpa using h)]
      rfl
    · rw [List.map_cons, List.find?_cons_of_neg (by simpa using h), List.find?_cons_of_neg (by simpa using h)]
      exact ih

/-- `covered_split_eq` on stored boxes: the halves are checked on the pairs, not on rationals. -/
theorem covered_splitQ (C : Ctx) (obj : List (ℕ × ℚ)) (B : List (ℕ × QQ × QQ)) (k : ℕ) (c : QQ)
    (B1 B2 : List (ℕ × QQ × QQ)) (e1 : setBoxQ B k (boxLoQ B k) c = B1)
    (e2 : setBoxQ B k c (boxHiQ B k) = B2) (h1 : Covered C obj (boxv B1)) (h2 : Covered C obj (boxv B2)) :
    Covered C obj (boxv B) := by
  apply covered_split C obj (boxv B) k (qv c)
  · rw [boxLo_boxv, ← boxv_setBoxQ, e1]; exact h1
  · rw [boxHi_boxv, ← boxv_setBoxQ, e2]; exact h2

/-- A guillotine subdivision with a payload at each leaf (a cut `x_k ≤ c` / `x_k ≥ c` at each node). -/
inductive CTree (β : Type) where
  | leaf (x : β)
  | node (k : ℕ) (c : QQ) (l r : CTree β)

/-- The check of a subdivision of the box `B`: every leaf payload passes `chk` on the leaf's box. -/
def ctreeOK {β : Type} (chk : List (ℕ × ℚ × ℚ) → β → Bool) : List (ℕ × ℚ × ℚ) → CTree β → Bool
  | B, .leaf x => chk B x
  | B, .node k c l r => ctreeOK chk (setBox B k (boxLo B k) (qv c)) l &&
      ctreeOK chk (setBox B k (qv c) (boxHi B k)) r

theorem covered_of_ctreeOK {β : Type} (C : Ctx) (obj : List (ℕ × ℚ)) (chk : List (ℕ × ℚ × ℚ) → β → Bool)
    (hchk : ∀ B x, chk B x = true → Covered C obj B) :
    ∀ (t : CTree β) (B : List (ℕ × ℚ × ℚ)), ctreeOK chk B t = true → Covered C obj B
  | .leaf x, B, h => hchk B x h
  | .node k c l r, B, h => by
    simp only [ctreeOK, Bool.and_eq_true] at h
    exact covered_split C obj B k (qv c) (covered_of_ctreeOK C obj chk hchk l _ h.1)
      (covered_of_ctreeOK C obj chk hchk r _ h.2)

/-! ### Paths, delegation and the file bound -/

/-- The path data of a file: for every pair, a path of the graph between its two vertices (length `≤ 10⁶ + 1`). -/
def pathsOK (C : Ctx) (paths : List (List ℕ)) : Bool :=
  (List.range C.N).all fun k => pathOK C.n C.adj (pairOf C.n k).1 (pairOf C.n k).2 (paths.getD k []) &&
    decide ((paths.getD k []).length ≤ 1000001)

/-- Every pair value is at most the length of its path (edges `≤ 1`). -/
theorem Dv_le_path (C : Ctx) (G : SimpleGraph (Fin C.n)) (hG : ∀ u v : Fin C.n, G.Adj u v ↔ C.adj u v = true)
    (paths : List (List ℕ)) (hpaths : pathsOK C paths = true) {d : Fin C.n → Fin C.n → ℝ}
    (hd : IsPseudometric d) (hcap : ∀ u v, G.Adj u v → d u v ≤ 1) :
    ∀ k < C.N, Dv C.n d k ≤ ((paths.getD k []).length - 1 : ℕ) := by
  intro k hk
  unfold pathsOK at hpaths
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hpaths
  obtain ⟨hp, -⟩ := hpaths k hk
  have hpair := pathOK_lt _ _ _ hp
  have := path_bound G C.adj hG hd hcap (paths.getD k []) _ _ hpair.1 hpair.2 hp
  unfold Dv dpair
  rw [dite_eq_left hpair]
  push_cast [Nat.cast_sub (pathOK_ne_nil hp)]
  exact this

/-- The caps on edges, from the caps on the edge coordinates. -/
theorem capG_of_cap (C : Ctx) (hP : PairsOK C.n) (G : SimpleGraph (Fin C.n))
    (hG : ∀ u v : Fin C.n, G.Adj u v ↔ C.adj u v = true) {d : Fin C.n → Fin C.n → ℝ} (hd : IsPseudometric d)
    (hcap : ∀ k, C.isEdge k = true → Dv C.n d k ≤ 1) : ∀ u v, G.Adj u v → d u v ≤ 1 := by
  intro u v huv
  have hne : (u : ℕ) ≠ v := fun h => G.ne_of_adj huv (Fin.ext h)
  have e := Dv_pix hP hd u.isLt v.isLt hne
  simp only [Fin.eta] at e
  rw [← e]
  apply hcap
  unfold Ctx.isEdge
  rcases lt_or_gt_of_ne hne with h | h
  · rw [pairOf_pix hP u.isLt v.isLt h]
    exact (hG u v).1 huv
  · have e : pix C.n u v = pix C.n v u := by unfold pix; rw [min_comm, max_comm]
    rw [e, pairOf_pix hP v.isLt u.isLt h]
    exact (hG v u).1 huv.symm

/-- The delegation check: every entry `s` of the local root `Rl` contains the interval of an entry of the leaf box
`B` with the same coordinate, or is `[≤ 0, ≥ path length]`. -/
def delegOK (C : Ctx) (paths : List (List ℕ)) (B Rl : List (ℕ × ℚ × ℚ)) : Bool :=
  Rl.all fun s => B.any (fun t => decide (t.1 = s.1) && decide (s.2.1 ≤ t.2.1) && decide (t.2.2 ≤ s.2.2)) ||
    (decide (s.2.1 ≤ 0) && decide (s.1 < C.N) && decide ((((paths.getD s.1 []).length - 1 : ℕ) : ℚ) ≤ s.2.2))

/-- **Delegation**: a box `B` that passes `delegOK` against a covered box `Rl` (the root of a local file) is
covered. -/
theorem covered_of_delegOK (C : Ctx) (obj : List (ℕ × ℚ)) (hP : PairsOK C.n) (G : SimpleGraph (Fin C.n))
    (hG : ∀ u v : Fin C.n, G.Adj u v ↔ C.adj u v = true) (paths : List (List ℕ))
    (hpaths : pathsOK C paths = true) (B Rl : List (ℕ × ℚ × ℚ)) (hdel : delegOK C paths B Rl = true)
    (hloc : Covered C obj Rl) : Covered C obj B := by
  intro d hd hpt hke hcap hbig hB
  refine hloc d hd hpt hke hcap hbig fun s hs => ?_
  unfold delegOK at hdel
  simp only [List.all_eq_true, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hdel
  rcases hdel s hs with ⟨t, ht, ⟨htk, hl⟩, hh⟩ | ⟨⟨h0, hsN⟩, hhi⟩
  · have := hB t ht
    rw [htk] at this
    exact ⟨le_trans (by exact_mod_cast hl) this.1, le_trans this.2 (by exact_mod_cast hh)⟩
  · constructor
    · exact le_trans (by exact_mod_cast h0) (Dv_nonneg hd _)
    · exact le_trans (Dv_le_path C G hG paths hpaths hd (capG_of_cap C hP G hG hd hcap) s.1 hsN)
        (by exact_mod_cast hhi)

/-- **File bound**: a covered root box `[≤ 0, ≥ path length]` gives `obj ≤ 0` at every Ptolemaic pseudometric
normalized by `d(a, b) = 1` at the pair `e*` with `d(e) ≤ 1` on the edges (as `Box.Ctx.file_bound`). -/
theorem covered_bound (C : Ctx) (obj : List (ℕ × ℚ)) (hP : PairsOK C.n) (G : SimpleGraph (Fin C.n))
    (hG : ∀ u v : Fin C.n, G.Adj u v ↔ C.adj u v = true) (hN : C.N = (pairsList C.n).length)
    (root : List (ℕ × ℚ × ℚ)) (hcov : Covered C obj root) (paths : List (List ℕ))
    (hpaths : pathsOK C paths = true)
    (hroot : root.all (fun s => decide (s.2.1 ≤ 0) && decide (s.1 < C.N) &&
      decide ((((paths.getD s.1 []).length - 1 : ℕ) : ℚ) ≤ s.2.2)) = true)
    {d : Fin C.n → Fin C.n → ℝ} (hd : IsPseudometric d) (hpt : IsPtolemaic d)
    {a b : Fin C.n} (hab : a ≠ b) (hke : C.ke = pix C.n a b) (hab1 : d a b = 1)
    (hcap : ∀ u v, G.Adj u v → d u v ≤ 1) :
    evalL (xval C.n d) obj ≤ 0 := by
  have hDk := Dv_le_path C G hG paths hpaths hd hcap
  refine hcov d hd hpt ?_ ?_ ?_ ?_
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
      unfold pathsOK at hpaths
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

/-- `covered_bound` for the objective `∑_E d − L z − 1000 s` of the package: `∑_E d ≤ L C(d)`. -/
theorem covered_bound_edgeSum (C : Ctx) (hP : PairsOK C.n) (G : SimpleGraph (Fin C.n)) [DecidableRel G.Adj]
    (hG : ∀ u v : Fin C.n, G.Adj u v ↔ C.adj u v = true) (hN : C.N = (pairsList C.n).length)
    (root : List (ℕ × ℚ × ℚ)) (hcov : Covered C C.objective root) (paths : List (List ℕ))
    (hpaths : pathsOK C paths = true)
    (hroot : root.all (fun s => decide (s.2.1 ≤ 0) && decide (s.1 < C.N) &&
      decide ((((paths.getD s.1 []).length - 1 : ℕ) : ℚ) ≤ s.2.2)) = true)
    {d : Fin C.n → Fin C.n → ℝ} (hd : IsPseudometric d) (hpt : IsPtolemaic d)
    {a b : Fin C.n} (hab : a ≠ b) (hke : C.ke = pix C.n a b) (hab1 : d a b = 1)
    (hcap : ∀ u v, G.Adj u v → d u v ≤ 1) :
    edgeSum G d ≤ (C.L : ℝ) * Cq d := by
  have h := covered_bound C C.objective hP G hG hN root hcov paths hpaths hroot hd hpt hab hke hab1 hcap
  rw [C.evalL_objective hN G hG hd] at h
  linarith

/-- `covered_bound` for the weighted objective `Seven.WBox.wobjective` (weighted false-twin quotients): the weighted
edge sum `Seven.WBox.wedge` is at most `L C(d)`. -/
theorem covered_bound_wedge (C : Ctx) (wp : ℕ × ℕ → ℚ) (hP : PairsOK C.n) (G : SimpleGraph (Fin C.n))
    (hG : ∀ u v : Fin C.n, G.Adj u v ↔ C.adj u v = true) (hN : C.N = (pairsList C.n).length)
    (root : List (ℕ × ℚ × ℚ)) (hcov : Covered C (Seven.WBox.wobjective C wp) root) (paths : List (List ℕ))
    (hpaths : pathsOK C paths = true)
    (hroot : root.all (fun s => decide (s.2.1 ≤ 0) && decide (s.1 < C.N) &&
      decide ((((paths.getD s.1 []).length - 1 : ℕ) : ℚ) ≤ s.2.2)) = true)
    {d : Fin C.n → Fin C.n → ℝ} (hd : IsPseudometric d) (hpt : IsPtolemaic d)
    {a b : Fin C.n} (hab : a ≠ b) (hke : C.ke = pix C.n a b) (hab1 : d a b = 1)
    (hcap : ∀ u v, G.Adj u v → d u v ≤ 1) :
    Seven.WBox.wedge C.n C.adj wp d ≤ (C.L : ℝ) * Cq d := by
  have h := covered_bound C (Seven.WBox.wobjective C wp) hP G hG hN root hcov paths hpaths hroot hd hpt hab hke
    hab1 hcap
  rw [Seven.WBox.evalL_wobjective C wp d, Seven.WBox.wsum_eq_wedge C wp hN d] at h
  linarith

/-! ### Packed leaf certificates -/

/-- Read one natural number written as 16-bit digits (least significant first), each in a 17-bit field whose top
bit says that more digits follow; at most `fuel` digits. Returns the number and the rest of the stream. -/
def readNat : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, n, acc, _ => (acc, n)
  | fuel + 1, n, acc, mul =>
    let f := n % 131072
    let acc' := acc + f % 65536 * mul
    if f < 65536 then (acc', n / 131072) else readNat fuel (n / 131072) acc' (mul * 65536)

/-- Read `m` natural numbers. -/
def readNats : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, n => match readNat 128 n 0 1 with
    | (v, n') => v :: readNats m n'

/-- The list of natural numbers packed in `n` (a count, then the numbers). -/
def unpack (n : ℕ) : List ℕ :=
  match readNat 128 n 0 1 with
  | (m, n') => readNats m n'

/-- The head of a list (`0` for the empty list) and the rest. -/
def takeNat : List ℕ → ℕ × List ℕ
  | a :: l => (a, l)
  | [] => (0, [])

/-- A pair of natural numbers (a rational `p.1 / p.2`). -/
def takeQQ : List ℕ → QQ × List ℕ
  | a :: b :: l => ((a, b), l)
  | l => ((0, 1), l)

def takeQQs : ℕ → List ℕ → List QQ × List ℕ
  | 0, l => ([], l)
  | m + 1, l => match takeQQ l with
    | (q, l') => match takeQQs m l' with
      | (qs, l'') => (q :: qs, l'')

def take4s : ℕ → List ℕ → List (ℕ × ℕ × ℕ × ℕ) × List ℕ
  | 0, l => ([], l)
  | m + 1, a :: b :: c :: e :: l => match take4s m l with
    | (ts, l') => ((a, b, c, e) :: ts, l')
  | _ + 1, l => ([], l)

/-- A label: tag `0` triangle, `1` McCormick, `2` Ptolemy, `3` Ptolemy difference, `4` mass, `5` three points. An
unreadable label gives an invalid McCormick label (its row is `none`, so the leaf fails). -/
def takeLabel : List ℕ → XLabel × List ℕ
  | 0 :: a :: b :: c :: l => (.base (.tri a b c), l)
  | 1 :: k1 :: k2 :: j :: l => (.base (.mc k1 k2 j), l)
  | 2 :: a1 :: b1 :: a2 :: b2 :: a3 :: b3 :: l => (.base (.pt a1 b1 a2 b2 a3 b3), l)
  | 3 :: a :: b :: c :: e :: l => (.base (.pd a b c e), l)
  | 4 :: m :: l => match takeQQs m l with
    | (lam, l') => (.base (.epi lam), l')
  | 5 :: a :: b :: c :: xn :: xd :: yn :: yd :: zn :: zd :: l => (.tri3 a b c (xn, xd) (yn, yd) (zn, zd), l)
  | l => (.base (.mc 0 0 4), l)

def takeRows : ℕ → List ℕ → List (XLabel × QQ) × List ℕ
  | 0, l => ([], l)
  | m + 1, l => match takeLabel l with
    | (lab, l1) => match takeQQ l1 with
      | (y, l2) => match takeRows m l2 with
        | (rs, l3) => ((lab, y) :: rs, l3)

/-- Decode a packed leaf: empty flag, trace (count, then 4 numbers each), `lo` and `hi` (count, then pairs), rows
(count, then label and multiplier each). -/
def decodeLeaf (n : ℕ) : GLeaf XLabel :=
  match takeNat (unpack n) with
  | (e, l1) => match takeNat l1 with
    | (nt, l2) => match take4s nt l2 with
      | (tr, l3) => match takeNat l3 with
        | (nl, l4) => match takeQQs nl l4 with
          | (lo, l5) => match takeNat l5 with
            | (nh, l6) => match takeQQs nh l6 with
              | (hi, l7) => match takeNat l7 with
                | (nr, l8) => match takeRows nr l8 with
                  | (rows, _) => ⟨tr, lo, hi, e == 1, rows⟩

/-- The check of a packed leaf on the box `B`. -/
def pleafOK (C : Ctx) (obj : List (ℕ × ℚ)) (B : List (ℕ × ℚ × ℚ)) (n : ℕ) : Bool :=
  gleafOK C (xrow C) obj B (decodeLeaf n)

/-- **A checked subdivision with packed leaves covers its box.** -/
theorem covered_of_ptreeOK (C : Ctx) (obj : List (ℕ × ℚ)) (hP : PairsOK C.n) (hN : C.N = (pairsList C.n).length)
    (hN4 : C.N < 4096) (t : CTree ℕ) (B : List (ℕ × ℚ × ℚ)) (h : ctreeOK (pleafOK C obj) B t = true) :
    Covered C obj B :=
  covered_of_ctreeOK C obj (pleafOK C obj)
    (fun B' n hn => covered_of_gleafOK C obj hP hN hN4 B' (decodeLeaf n) hn) t B h

end CapsetPaper.PartII.V27

end
