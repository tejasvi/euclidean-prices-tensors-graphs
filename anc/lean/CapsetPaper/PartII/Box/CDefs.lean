module

public import CapsetPaper.PartII.Box.Defs

/-!
# Box certificates with CAT(0) rows (the certificates of `K₁ ∨ (K₃ ⊔ K₂)`)

The certificate files of `graphs/cbar/certs/K1K3K2_*` use, besides the Ptolemaic labels of
`Box.Defs`, the rows (R3) of Definition 8.13 and symmetry-chain rows:

* `sqs k` — secant bound `q_k ≤ (lo_k + hi_k) d_k − lo_k hi_k` for `q_k = d_k²`;
* `sqt k t` — tangent bound `2 t d_k − q_k ≤ t²`;
* `bn x y z w` — Berg–Nikolaev `q_xz + q_yw ≤ q_xy + q_yz + q_zw + q_wx` (the verifier's labels
  `BN D S` list the diagonal and side pairs; the converter stores the quadrilateral);
* `book a b c c' t m₁ m₂` — the book row (24), the verifier's `CNG` (and `CN`, the special case
  with `a, b` in the frame);
* `sym a x₁ x₂` — `d(a, x₁) ≤ d(a, x₂)` for consecutive `x₁, x₂` of a symmetry chain with anchor
  `a` (the chains of the file are a list of triples `(a, x₁, x₂)`; their validity is a hypothesis of
  the file theorem, discharged by relabelling with automorphisms).

The rows are rebuilt exactly as in `graphs/cbar/r53_verify.py`.
-/

@[expose] public section

namespace CapsetPaper.PartII.Box

open Census

/-- Labels of the CAT(0) certificates. -/
inductive LabelC where
  /-- a Ptolemaic label (triangle, McCormick, Ptolemy, difference form, mass) -/
  | old (l : Label)
  /-- secant bound for `q_k = d_k²` -/
  | sqs (k : ℕ)
  /-- tangent bound for `q_k = d_k²` at `t` -/
  | sqt (k : ℕ) (t : QQ)
  /-- Berg–Nikolaev row of the quadrilateral `x y z w` (diagonals `xz`, `yw`) -/
  | bn (x y z w : ℕ)
  /-- book row (24) for the points `a, b, c, c'` and `t, m_c, m_{c'}` -/
  | book (a b c c' : ℕ) (t m1 m2 : QQ)
  /-- symmetry-chain row `d(a, x₁) ≤ d(a, x₂)` -/
  | sym (a x1 x2 : ℕ)

/-- A leaf certificate with CAT(0) labels. -/
structure LeafC where
  /-- the propagation trace `(type, a, b, c)` -/
  trace : List (ℕ × ℕ × ℕ × ℕ)
  /-- the stored lower ends (all pairs) -/
  lo : List QQ
  /-- the stored upper ends (all pairs) -/
  hi : List QQ
  /-- `true` for an empty leaf -/
  empty : Bool
  /-- the rows with their multipliers -/
  rows : List (LabelC × QQ)

namespace Ctx

variable (C : Ctx)

/-- The row of a label (`none` if invalid); `chains` lists the chain triples `(a, x₁, x₂)`. -/
def rowC (chains : List (ℕ × ℕ × ℕ)) (lo hi : List ℚ) :
    LabelC → Option (List (ℕ × ℚ) × ℚ × Bool)
  | .old l => C.row lo hi l
  | .sqs k => some ([(qc k, 1), (dc k, -(get lo k + get hi k))], -(get lo k * get hi k), true)
  | .sqt k t => some ([(dc k, 2 * qv t), (qc k, -1)], qv t * qv t, true)
  | .bn x y z w =>
    if x < C.n ∧ y < C.n ∧ z < C.n ∧ w < C.n ∧ x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w then
      some ([(qc (pix C.n x z), 1), (qc (pix C.n y w), 1), (qc (pix C.n x y), -1),
        (qc (pix C.n y z), -1), (qc (pix C.n z w), -1), (qc (pix C.n w x), -1)], 0, true)
    else none
  | .book a b c c' tq m1q m2q =>
    let t := qv tq
    let m1 := qv m1q
    let m2 := qv m2q
    if a < C.n ∧ b < C.n ∧ c < C.n ∧ c' < C.n ∧ a ≠ b ∧ a ≠ c ∧ a ≠ c' ∧ b ≠ c ∧ b ≠ c' ∧
        c ≠ c' ∧ 0 < t ∧ t < 1 ∧ 0 < m1 ∧ 0 < m2 then
      some ([(dc (pix C.n c c'), 1),
        (qc (pix C.n c a), -((1 - t) / (2 * m1))), (qc (pix C.n c b), -(t / (2 * m1))),
        (qc (pix C.n a b), t * (1 - t) / (2 * m1)),
        (qc (pix C.n c' a), -((1 - t) / (2 * m2))), (qc (pix C.n c' b), -(t / (2 * m2))),
        (qc (pix C.n a b), t * (1 - t) / (2 * m2))], m1 / 2 + m2 / 2, true)
    else none
  | .sym a x1 x2 =>
    if a < C.n ∧ x1 < C.n ∧ x2 < C.n ∧ a ≠ x1 ∧ a ≠ x2 ∧ (a, x1, x2) ∈ chains then
      some ([(dc (pix C.n a x1), 1), (dc (pix C.n a x2), -1)], 0, true)
    else none

/-- The rows of a leaf with multipliers (`none` if a label is invalid). -/
def rowsOfC (chains : List (ℕ × ℕ × ℕ)) (lo hi : List ℚ) :
    List (LabelC × QQ) → Option (List ((List (ℕ × ℚ) × ℚ × Bool) × ℚ))
  | [] => some []
  | (lab, y) :: l => match C.rowC chains lo hi lab, rowsOfC chains lo hi l with
    | some r, some rs => some ((r, qv y) :: rs)
    | _, _ => none

/-- The check of one leaf with (stored) box `boxq`. -/
def leafOKC (chains : List (ℕ × ℕ × ℕ)) (boxq : List (ℕ × QQ × QQ)) (lf : LeafC) : Bool :=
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
    | some rs => (rs.all fun r => decide (0 ≤ r.2)) && decide (C.bound lo hi rs ≤ 0)

end Ctx

end CapsetPaper.PartII.Box

end
