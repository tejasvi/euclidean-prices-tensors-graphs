module

public import CapsetPaper.PartII.Lemmas
public import Mathlib.Order.Sym2
public import Mathlib.Data.Rat.BigOperators

/-!
# Identity certificates (the paper's (22), Theorem 8.6(i) for the census graphs)

A certificate for a graph `G = ofEdges n E` on `Fin n` is an identity of linear forms in the
variables `Δ` and `d_uv` (`u < v`):

`L Δ − ∑_{e∈E} d_e = ∑_i β_i [Δ − 4 ∑_{u<v} λ^{(i)}_u λ^{(i)}_v d_uv] + ∑_t μ_t [d_xz + d_zy − d_xy]_t
  + ∑ ρ_uv d_uv`

with `β, μ, ρ ≥ 0` and probability vectors `λ^{(i)}` (format of `graphs/census6/r13_certificates.json`:
`cuts = [(β, λ)]`, `tris = [(μ, (x, y, z))]` for `d_xz + d_zy − d_xy`, `rho = [(ρ, (u, v))]`), together
with a map `π : V → {0,1,2}` attaining `L`.

* `IdCert.check` — a Boolean checker (exact rational arithmetic, for `decide +kernel`).
* `IdCert.sound` — if `check = true` then `∑_E d ≤ L(G) C(d)` for every pseudometric `d`.
* `sum_edgeFinset_eq` — sums over the edges of a graph on `Fin n` as sums over pairs `u < v`.
-/

@[expose] public section

namespace CapsetPaper.PartII

open Finset

/-! ### Sums over edges as sums over pairs `u < v` -/

theorem sum_edgeFinset_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {β : Type*}
    [AddCommMonoid β] (f : Sym2 (Fin n) → β) :
    ∑ e ∈ G.edgeFinset, f e =
      ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj u v then f s(u, v) else 0 := by
  rw [← Fintype.sum_prod_type' (fun u v => if u < v ∧ G.Adj u v then f s(u, v) else 0),
    ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun e => (e.inf, e.sup)) (fun p => s(p.1, p.2)) ?_ ?_ ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have hab : a ≠ b := G.ne_of_adj he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.inf_mk, Sym2.sup_mk]
      rcases lt_or_gt_of_ne hab with h | h
      · rw [inf_eq_left.2 h.le, sup_eq_right.2 h.le]; exact ⟨h, he⟩
      · rw [inf_eq_right.2 h.le, sup_eq_left.2 h.le]; exact ⟨h, he.symm⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hp.2
  · intro e _
    induction e using Sym2.ind with
    | h a b =>
      simp only [Sym2.inf_mk, Sym2.sup_mk]
      rcases le_total a b with h | h
      · rw [inf_eq_left.2 h, sup_eq_right.2 h]
      · rw [inf_eq_right.2 h, sup_eq_left.2 h, Sym2.eq_swap]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Sym2.inf_mk, Sym2.sup_mk, inf_eq_left.2 hp.1.le, sup_eq_right.2 hp.1.le]
  · intro e _
    induction e using Sym2.ind with
    | h a b =>
      simp only [Sym2.inf_mk, Sym2.sup_mk]
      rcases le_total a b with h | h
      · rw [inf_eq_left.2 h, sup_eq_right.2 h]
      · rw [inf_eq_right.2 h, sup_eq_left.2 h, Sym2.eq_swap]

/-! ### Pair forms -/

variable {n : ℕ}

/-- The linear form `∑_{u<v} t_uv d_uv`. -/
noncomputable def pairForm (t d : Fin n → Fin n → ℝ) : ℝ :=
  ∑ u, ∑ v, if u < v then t u v * d u v else 0

theorem pairForm_add (t t' d : Fin n → Fin n → ℝ) :
    pairForm (fun u v => t u v + t' u v) d = pairForm t d + pairForm t' d := by
  simp only [pairForm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

theorem pairForm_smul (a : ℝ) (t d : Fin n → Fin n → ℝ) :
    pairForm (fun u v => a * t u v) d = a * pairForm t d := by
  simp only [pairForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

theorem pairForm_list_sum {α : Type*} (l : List α) (f : α → Fin n → Fin n → ℝ)
    (d : Fin n → Fin n → ℝ) :
    pairForm (fun u v => (l.map fun a => f a u v).sum) d = (l.map fun a => pairForm (f a) d).sum := by
  induction l with
  | nil => simp [pairForm]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [pairForm_add (f a) (fun u v => (l.map fun a => f a u v).sum), ih]

/-- `[{x,y} = {u,v}]`. -/
def pairEq (x y u v : Fin n) : ℚ := if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then 1 else 0

theorem d_eq_pairForm {d : Fin n → Fin n → ℝ} (hd : IsPseudometric d) (x y : Fin n) :
    d x y = pairForm (fun u v => ((pairEq x y u v : ℚ) : ℝ)) d := by
  have key : ∀ u v : Fin n, (if u < v then ((pairEq x y u v : ℚ) : ℝ) * d u v else 0) =
      if u = min x y ∧ v = max x y ∧ x ≠ y then d x y else 0 := by
    intro u v
    simp only [pairEq]
    by_cases huv : u < v
    · rw [ite_eq_left huv]
      by_cases hc : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
      · rw [ite_eq_left hc]
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [ite_eq_left ⟨(min_eq_left huv.le).symm, (max_eq_right huv.le).symm, ne_of_lt huv⟩]
          simp
        · rw [ite_eq_left ⟨(min_eq_right huv.le).symm, (max_eq_left huv.le).symm, ne_of_gt huv⟩,
            hd.symm]
          simp
      · rw [ite_eq_right hc, ite_eq_right]
        · simp
        rintro ⟨h1, h2, -⟩
        apply hc
        rcases le_total x y with hxy | hxy
        · left
          rw [min_eq_left hxy] at h1
          rw [max_eq_right hxy] at h2
          exact ⟨h1.symm, h2.symm⟩
        · right
          rw [min_eq_right hxy] at h1
          rw [max_eq_left hxy] at h2
          exact ⟨h2.symm, h1.symm⟩
    · rw [ite_eq_right huv, ite_eq_right]
      rintro ⟨h1, h2, h3⟩
      apply huv
      rw [h1, h2]
      exact min_lt_max.2 h3
  simp only [pairForm, key]
  by_cases hxy : x = y
  · subst hxy
    simp [hd.self_eq_zero]
  · simp [hxy, ite_and]

/-- `∑_{u,v} w_u w_v d(u,v) = 2 ∑_{u<v} w_u w_v d_uv` for a pseudometric. -/
theorem sum_mass_eq {d : Fin n → Fin n → ℝ} (hd : IsPseudometric d) (w : Fin n → ℝ) :
    ∑ u, ∑ v, w u * w v * d u v = 2 * pairForm (fun u v => w u * w v) d := by
  have hsplit : ∀ u v, w u * w v * d u v =
      (if u < v then w u * w v * d u v else 0) + (if v < u then w v * w u * d v u else 0) := by
    intro u v
    rcases lt_trichotomy u v with h | h | h
    · simp [h, not_lt.2 h.le]
    · subst h; simp [hd.self_eq_zero]
    · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h, hd.symm v u]; ring
  rw [show (∑ u, ∑ v, w u * w v * d u v) = ∑ u, ∑ v, ((if u < v then w u * w v * d u v else 0) +
      (if v < u then w v * w u * d v u else 0)) from
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hsplit u v]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun u v => if v < u then w v * w u * d v u else 0)]
  simp only [pairForm]
  ring

/-- The edge sum of a graph on `Fin n`, for a pseudometric, as a pair form. -/
theorem edgeSum_eq_pairForm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : Fin n → Fin n → ℝ} (hd : IsPseudometric d) :
    edgeSum G d = pairForm (fun u v => if G.Adj u v then 1 else 0) d := by
  unfold edgeSum
  rw [sum_edgeFinset_eq]
  simp only [pairForm, Sym2.lift_mk]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [hd.symm v u]
  by_cases h1 : u < v <;> by_cases h2 : G.Adj u v <;> simp [h1, h2]

/-! ### Certificates -/

/-- An identity certificate for the graph `ofEdges n edges` (format of
`graphs/census6/r13_certificates.json`, plus a map `colour` attaining `L`). -/
structure IdCert (n : ℕ) where
  /-- the edges `(u, v)` -/
  edges : List (Fin n × Fin n)
  /-- the value `L(G)` -/
  L : ℚ
  /-- the mass rows `(β, λ)` -/
  cuts : List (ℚ × List ℚ)
  /-- the triangle rows `(μ, (x, y, z))` for `d_xz + d_zy − d_xy` -/
  tris : List (ℚ × Fin n × Fin n × Fin n)
  /-- the nonnegativity rows `(ρ, (u, v))` -/
  rho : List (ℚ × Fin n × Fin n)
  /-- a map `V → {0,1,2}` attaining `L` -/
  colour : List (Fin 3)

namespace IdCert

variable (c : IdCert n)

/-- Adjacency in `ofEdges n c.edges`. -/
def adj (u v : Fin n) : Bool := decide (u ≠ v ∧ ((u, v) ∈ c.edges ∨ (v, u) ∈ c.edges))

/-- The vector `λ` of a mass row, as a function. -/
def lam (l : List ℚ) (i : Fin n) : ℚ := l.getD i 0

/-- The total coefficient of `d_uv` on the right-hand side. -/
def coef (u v : Fin n) : ℚ :=
  (c.cuts.map fun r => -(4 * r.1 * lam r.2 u * lam r.2 v)).sum +
  (c.tris.map fun t => t.1 * (pairEq t.2.1 t.2.2.2 u v + pairEq t.2.2.2 t.2.2.1 u v -
    pairEq t.2.1 t.2.2.1 u v)).sum +
  (c.rho.map fun r => r.1 * pairEq r.2.1 r.2.2 u v).sum

/-- The colour of a vertex. -/
def col (u : Fin n) : Fin 3 := c.colour.getD u 0

/-- The weight `w_ij` of the colouring: edges `u < v` with `{col u, col v} = {i, j}`. -/
def weight (i j : Fin 3) : ℕ :=
  ((List.finRange n).map fun u => ((List.finRange n).map fun v =>
    if decide (u < v) && c.adj u v && decide (s(c.col u, c.col v) = s(i, j)) then 1 else 0).sum).sum

/-- The Boolean checker. -/
def check : Bool :=
  c.cuts.all (fun r => decide (0 ≤ r.1) && r.2.length == n && r.2.all (fun x => decide (0 ≤ x)) &&
    ((List.finRange n).map (lam r.2)).sum == 1) &&
  c.tris.all (fun t => decide (0 ≤ t.1)) &&
  c.rho.all (fun r => decide (0 ≤ r.1)) &&
  (c.cuts.map Prod.fst).sum == c.L &&
  (List.finRange n).all (fun u => (List.finRange n).all fun v =>
    !(decide (u < v)) || c.coef u v == if c.adj u v then -1 else 0) &&
  ωQ (c.weight 0 1) (c.weight 0 2) (c.weight 1 2) == c.L

/-! ### Soundness -/

theorem adj_iff (u v : Fin n) : (ofEdges n c.edges).Adj u v ↔ c.adj u v = true := by
  simp [adj, ofEdges, SimpleGraph.fromRel_adj]

theorem check_spec (hc : c.check = true) :
    (∀ r ∈ c.cuts, 0 ≤ r.1 ∧ r.2.length = n ∧ (∀ x ∈ r.2, 0 ≤ x) ∧
      ((List.finRange n).map (lam r.2)).sum = 1) ∧
    (∀ t ∈ c.tris, 0 ≤ t.1) ∧ (∀ r ∈ c.rho, 0 ≤ r.1) ∧ (c.cuts.map Prod.fst).sum = c.L ∧
    (∀ u v : Fin n, u < v → c.coef u v = if c.adj u v then -1 else 0) ∧
    ωQ (c.weight 0 1) (c.weight 0 2) (c.weight 1 2) = c.L := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.mem_finRange,
    true_implies] at hc
  obtain ⟨⟨⟨⟨⟨hcuts, htris⟩, hrho⟩, hL⟩, hcoef⟩, hω⟩ := hc
  refine ⟨fun r hr => ?_, htris, hrho, hL, fun u v huv => ?_, hω⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hcuts r hr
    exact ⟨h1, h2, h3, h4⟩
  · rcases hcoef u v with h | h
    · exact absurd huv (not_lt.2 h)
    · exact h

/-- The real coefficient tables of the three kinds of rows. -/
noncomputable def cutT (r : ℚ × List ℚ) (u v : Fin n) : ℝ :=
  4 * (r.1 : ℝ) * (lam r.2 u : ℝ) * (lam r.2 v : ℝ)

noncomputable def triT (t : ℚ × Fin n × Fin n × Fin n) (u v : Fin n) : ℝ :=
  (t.1 : ℝ) * (((pairEq t.2.1 t.2.2.2 u v : ℚ) : ℝ) + ((pairEq t.2.2.2 t.2.2.1 u v : ℚ) : ℝ) -
    ((pairEq t.2.1 t.2.2.1 u v : ℚ) : ℝ))

noncomputable def rhoT (r : ℚ × Fin n × Fin n) (u v : Fin n) : ℝ :=
  (r.1 : ℝ) * ((pairEq r.2.1 r.2.2 u v : ℚ) : ℝ)

theorem coef_cast (u v : Fin n) :
    ((c.coef u v : ℚ) : ℝ) = (c.cuts.map fun r => -cutT r u v).sum +
      (c.tris.map fun t => triT t u v).sum + (c.rho.map fun r => rhoT r u v).sum := by
  simp [coef, cutT, triT, rhoT, Rat.cast_list_sum, List.map_map, Function.comp_def]

/-- **Soundness of identity certificates**: `∑_E d ≤ L C(d)` for every pseudometric `d`. -/
theorem sound (hc : c.check = true) {d : Fin n → Fin n → ℝ} (hd : IsPseudometric d) :
    edgeSum (ofEdges n c.edges) d ≤ (c.L : ℝ) * Cq d := by
  obtain ⟨hcuts, htris, hrho, hL, hcoef, -⟩ := c.check_spec hc
  have hE : edgeSum (ofEdges n c.edges) d = pairForm (fun u v => -((c.coef u v : ℚ) : ℝ)) d := by
    rw [edgeSum_eq_pairForm _ hd]
    simp only [pairForm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : u < v
    · rw [ite_eq_left huv, ite_eq_left huv, hcoef u v huv]
      by_cases ha : c.adj u v = true
      · rw [ite_eq_left ((c.adj_iff u v).2 ha), ite_eq_left ha]
        norm_num
      · rw [ite_eq_right (fun h => ha ((c.adj_iff u v).1 h)), ite_eq_right ha]
        norm_num
    · rw [ite_eq_right huv, ite_eq_right huv]
  have hneg : ∀ t : Fin n → Fin n → ℝ, pairForm (fun u v => -t u v) d = -pairForm t d := by
    intro t
    have := pairForm_smul (-1) t d
    simp only [neg_one_mul] at this
    exact this
  simp_rw [coef_cast] at hE
  rw [hneg, pairForm_add, pairForm_add, pairForm_list_sum, pairForm_list_sum, pairForm_list_sum]
    at hE
  simp only [hneg] at hE
  -- each piece
  have hcut : ∀ r ∈ c.cuts, pairForm (cutT r) d ≤ (r.1 : ℝ) * Cq d := by
    intro r hr
    obtain ⟨hβ, hlen, hnn, hsum⟩ := hcuts r hr
    let w : Fin n → ℝ := fun i => (lam r.2 i : ℝ)
    have hw : w ∈ probVec (Fin n) := by
      refine ⟨fun i => ?_, ?_⟩
      · show (0 : ℝ) ≤ ((r.2.getD i 0 : ℚ) : ℝ)
        have : (0 : ℚ) ≤ r.2.getD i 0 := by
          rw [List.getD_eq_getElem?_getD]
          cases h : r.2[(i : ℕ)]? with
          | none => simp
          | some x => exact hnn x (List.mem_of_getElem? h)
        exact_mod_cast this
      · have : (∑ i : Fin n, lam r.2 i) = 1 := by rw [Fin.sum_univ_def]; exact hsum
        show ∑ i : Fin n, ((lam r.2 i : ℚ) : ℝ) = 1
        exact_mod_cast this
    have h1 := le_Cq d hw
    rw [sum_mass_eq hd] at h1
    have h2 : pairForm (cutT r) d = (r.1 : ℝ) * (4 * pairForm (fun u v => w u * w v) d) := by
      rw [← pairForm_smul, ← pairForm_smul]
      congr 1
      ext u v
      simp only [cutT, w]
      ring
    rw [h2]
    have hβ' : (0 : ℝ) ≤ r.1 := by exact_mod_cast hβ
    nlinarith
  have htri : ∀ t ∈ c.tris, 0 ≤ pairForm (triT t) d := by
    intro t ht
    have hμ : (0 : ℝ) ≤ t.1 := by exact_mod_cast htris t ht
    have : pairForm (triT t) d = (t.1 : ℝ) * (d t.2.1 t.2.2.2 + d t.2.2.2 t.2.2.1 - d t.2.1 t.2.2.1) := by
      rw [show triT t = fun u v => (t.1 : ℝ) * (((pairEq t.2.1 t.2.2.2 u v : ℚ) : ℝ) +
        ((pairEq t.2.2.2 t.2.2.1 u v : ℚ) : ℝ) - ((pairEq t.2.1 t.2.2.1 u v : ℚ) : ℝ)) from rfl]
      rw [pairForm_smul]
      congr 1
      rw [show (fun u v => ((pairEq t.2.1 t.2.2.2 u v : ℚ) : ℝ) + ((pairEq t.2.2.2 t.2.2.1 u v : ℚ) : ℝ) -
          ((pairEq t.2.1 t.2.2.1 u v : ℚ) : ℝ)) = (fun u v => (((pairEq t.2.1 t.2.2.2 u v : ℚ) : ℝ) +
          ((pairEq t.2.2.2 t.2.2.1 u v : ℚ) : ℝ)) + (-1) * ((pairEq t.2.1 t.2.2.1 u v : ℚ) : ℝ)) from by
          ext u v; ring]
      rw [pairForm_add, pairForm_add, pairForm_smul, ← d_eq_pairForm hd, ← d_eq_pairForm hd,
        ← d_eq_pairForm hd]
      ring
    rw [this]
    exact mul_nonneg hμ (by linarith [hd.triangle t.2.1 t.2.2.2 t.2.2.1])
  have hrh : ∀ r ∈ c.rho, 0 ≤ pairForm (rhoT r) d := by
    intro r hr
    have hρ : (0 : ℝ) ≤ r.1 := by exact_mod_cast hrho r hr
    have : pairForm (rhoT r) d = (r.1 : ℝ) * d r.2.1 r.2.2 := by
      rw [show rhoT r = fun u v => (r.1 : ℝ) * ((pairEq r.2.1 r.2.2 u v : ℚ) : ℝ) from rfl]
      rw [pairForm_smul, ← d_eq_pairForm hd]
    rw [this]
    exact mul_nonneg hρ (hd.nonneg _ _)
  -- assemble
  have hsumcut : (c.cuts.map fun r => pairForm (cutT r) d).sum ≤
      (c.cuts.map fun r => (r.1 : ℝ) * Cq d).sum := List.sum_le_sum fun r hr => hcut r hr
  have hLc : (c.cuts.map fun r => (r.1 : ℝ) * Cq d).sum = (c.L : ℝ) * Cq d := by
    rw [List.sum_map_mul_right, ← hL, Rat.cast_list_sum, List.map_map]
    rfl
  have h0t : 0 ≤ (c.tris.map fun t => pairForm (triT t) d).sum := List.sum_nonneg (by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    exact htri t ht)
  have h0r : 0 ≤ (c.rho.map fun r => pairForm (rhoT r) d).sum := List.sum_nonneg (by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact hrh r hr)
  have hneg' : (c.cuts.map fun r => -pairForm (cutT r) d).sum =
      -(c.cuts.map fun r => pairForm (cutT r) d).sum := by
    induction c.cuts with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hE, hneg']
  linarith

theorem crossWeight_eq (i j : Fin 3) :
    crossWeight (ofEdges n c.edges) c.col i j = c.weight i j := by
  unfold crossWeight weight
  rw [Finset.card_filter, sum_edgeFinset_eq]
  simp only [Fin.sum_univ_def, Sym2.map_mk]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  congr 1
  refine List.map_congr_left fun v _ => ?_
  by_cases h1 : u < v <;> by_cases h2 : c.adj u v = true <;>
    by_cases h3 : s(c.col u, c.col v) = s(i, j) <;> simp [h1, h2, h3, adj_iff]

/-- The value `L` of a valid certificate is at most `L(G)` (the colouring attains it). -/
theorem L_le (hc : c.check = true) : (c.L : ℝ) ≤ PartII.L (ofEdges n c.edges) := by
  obtain ⟨-, -, -, -, -, hω⟩ := c.check_spec hc
  have h := le_L (ofEdges n c.edges) c.col
  rw [c.crossWeight_eq, c.crossWeight_eq, c.crossWeight_eq, ω_natCast, hω] at h
  exact h

/-- **Theorem 8.6(i) for a certified graph**: `∑_E d ≤ L(G) C(d)` for every pseudometric. -/
theorem bound (hc : c.check = true) {d : Fin n → Fin n → ℝ} (hd : IsPseudometric d) :
    edgeSum (ofEdges n c.edges) d ≤ PartII.L (ofEdges n c.edges) * Cq d :=
  (c.sound hc hd).trans (mul_le_mul_of_nonneg_right (c.L_le hc) (Cq_nonneg hd.nonneg))

end IdCert

end CapsetPaper.PartII

end
