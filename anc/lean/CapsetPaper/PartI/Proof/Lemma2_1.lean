module

public import CapsetPaper.PartI.Statements
public import CapsetPaper.PartI.Euclid.Relabel
public import CapsetPaper.PartI.Euclid.Group
public import CapsetPaper.PartI.Euclid.Dist
public import CapsetPaper.Tensor.Strassen.RankLemmas
public import CapsetPaper.Metric.Proof.Hull

/-!
# Lemma 2.1 (hull points)

"Adjoin to `Δ_V(2)` a leg carrying the same label.  Its price is `δ(V)` when the new leg sits at a
point of `V`, it is convex in the position of the new leg by (H5), and it is continuous by (H1).
So it is at most `δ(V)` on the closed convex hull, and contracting the new leg shows that it is at
least `δ(V)`."

Lean, with `W = V ∪ {z}` and `φ(y)` the price of `⟨2⟩` on the legs `W`, the leg `z` placed at `y`:
* `group_unit_le_unit`: `⟨r⟩` grouped along any placement restricts to `⟨r⟩` on the parties (this
  gives `φ ≤ δ(V)` on `V`, and `δ(V) ≤ δ(W)`);
* `price_move_le`: prices are Lipschitz in the placement, from (H1)'s index-moving bound through
  the local form (`localForm_wire`: `d(a, b) = δ_S · d_{F_S}(a, b)`);
* (H5) convexity, and the minimality of the closed convex hull.
-/

@[expose] public section

namespace CapsetPaper.PartI

open Set CapsetPaper.Geom CapsetPaper.Tensor

universe u

/-! ### Tensors -/

section TensorLemmas

variable {K : Type u} [CommSemiring K]

/-- `⟨r⟩` on the legs `ι`, grouped along any placement `q : ι → R`, restricts to `⟨r⟩` on `R`
(copies of a label at one party are contracted to one; parties without legs get the all-ones
vector). -/
theorem group_unit_le_unit {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]
    (q : ι → R) (r : ℕ) : (unit r : Tensor K ι).group q ≤ (unit r : Tensor K R) := by
  classical
  refine ⟨fun ρ (g : {l : ι // q l = ρ} → Fin r) (t : Fin r) =>
    if ∀ l, g l = t then (1 : K) else 0, fun (G : (ρ : R) → {l : ι // q l = ρ} → Fin r) => ?_⟩
  show ∑ u : Fin r, ∏ l, (if G (q l) ⟨l, rfl⟩ = u then (1 : K) else 0) =
    ∑ t : R → Fin r, (∏ ρ, (if ∀ l, G ρ l = t ρ then (1 : K) else 0)) *
      ∑ u : Fin r, ∏ ρ, (if t ρ = u then (1 : K) else 0)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun ρ (t : Fin r) => (if ∀ l, G ρ l = t then (1 : K) else 0) *
      (if t = u then (1 : K) else 0))]
  have e1 : ∀ ρ, (∑ t : Fin r, (if ∀ l, G ρ l = t then (1 : K) else 0) *
      (if t = u then (1 : K) else 0)) = if ∀ l, G ρ l = u then (1 : K) else 0 := by
    intro ρ
    rw [Finset.sum_eq_single u]
    · simp
    · intro t _ htu; simp [htu]
    · intro h; exact absurd (Finset.mem_univ u) h
  simp_rw [e1]
  rw [Fintype.prod_boole, Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · rintro h ρ ⟨l, rfl⟩
    exact h l
  · intro h l
    exact h (q l) ⟨l, rfl⟩

end TensorLemmas

section WireLemmas

variable {k : Type u} [Field k] {S : Type} [Fintype S] [DecidableEq S]

/-- A wire at a single party is restriction-equivalent to `⟨1⟩`: `d_F(a, a) = 0`. -/
theorem spectralPoint_d_self [Nonempty S] (F : SpectralPoint k S) (a : S) : F.d a a = 0 := by
  have hnz : (wire s(a, a) 2 : Tensor k S).Nonzero := by
    refine ⟨fun j => ⟨0, by split_ifs <;> omega⟩, ?_⟩
    show ∑ t : Fin 2, ∏ j, (if j ∈ s(a, a) then (if ((⟨0, _⟩ : Fin _) : ℕ) = (t : ℕ) then (1 : k)
      else 0) else 1) ≠ 0
    rw [Fin.sum_univ_two]
    have h0 : (∏ j : S, (if j ∈ s(a, a) then (if ((0 : ℕ) = ((0 : Fin 2) : ℕ)) then (1 : k)
        else 0) else 1)) = 1 := Finset.prod_eq_one fun j _ => by split_ifs <;> simp_all
    have h1 : (∏ j : S, (if j ∈ s(a, a) then (if ((0 : ℕ) = ((1 : Fin 2) : ℕ)) then (1 : k)
        else 0) else 1)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    simp only [h0, h1, add_zero]
    exact one_ne_zero
  have hle : (wire s(a, a) 2 : Tensor k S) ≤ unit 1 := by
    refine le_of_maps (X := wire s(a, a) 2) (Y := unit 1) (fun _ _ => (0 : Fin 1))
      fun (i : (j : S) → Fin (if j ∈ s(a, a) then 2 else 1)) => ?_
    show ∑ t : Fin 2, ∏ j, (if j ∈ s(a, a) then
      (if ((i j : Fin (if j ∈ s(a, a) then 2 else 1)) : ℕ) = (t : ℕ) then (1 : k)
      else 0) else 1) = ∑ t : Fin 1, ∏ j : S, (if (0 : Fin 1) = t then (1 : k) else 0)
    have hia : ((i a : Fin (if a ∈ s(a, a) then 2 else 1)) : ℕ) < 2 := by
      have := (i a : Fin (if a ∈ s(a, a) then 2 else 1)).isLt
      simpa using this
    have key : ∀ t : Fin 2, (∏ j, (if j ∈ s(a, a) then
        (if ((i j : Fin (if j ∈ s(a, a) then 2 else 1)) : ℕ) = (t : ℕ) then
        (1 : k) else 0) else 1)) =
        if ((i a : Fin (if a ∈ s(a, a) then 2 else 1)) : ℕ) = (t : ℕ) then 1 else 0 := by
      intro t
      rw [Finset.prod_eq_single a]
      · simp
      · intro j _ hja
        have : j ∉ s(a, a) := by simpa [Sym2.mem_iff] using hja
        simp [this]
      · intro h; exact absurd (Finset.mem_univ a) h
    simp_rw [key]
    rw [Finset.sum_eq_single (⟨((i a : Fin (if a ∈ s(a, a) then 2 else 1)) : ℕ), hia⟩ : Fin 2)]
    · simp
    · intro t _ ht
      have : ((i a : Fin (if a ∈ s(a, a) then 2 else 1)) : ℕ) ≠ (t : ℕ) := fun h =>
        ht (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 : F (wire s(a, a) 2) = 1 := by
    have := le_antisymm (F.mono' _ _ hle) (F.mono' _ _ (unit_one_le hnz))
    rw [this, F.map_unit' 1, Nat.cast_one]
  unfold SpectralPoint.d SpectralPoint.price
  rw [h1, NNReal.coe_one, Real.logb_one]

/-- For parties `a ≠ b`, the wire `E_{ab}(2)` and `⟨2⟩` on two legs placed at `a, b` have the same
value at every spectral point. -/
theorem spectralPoint_wire_eq' (F : SpectralPoint k S) {a b : S} (hab : a ≠ b) :
    F (wire s(a, b) 2) = F ((unit 2 : Tensor k (Fin 2)).group ![a, b]) := by
  classical
  have hinj : Function.Injective (![a, b] : Fin 2 → S) := by
    intro l l' h
    fin_cases l <;> fin_cases l' <;> simp_all [eq_comm]
  have hmem : ∀ s, s ∈ Set.range (![a, b] : Fin 2 → S) ↔ s ∈ s(a, b) := by
    intro s
    constructor
    · rintro ⟨l, rfl⟩
      fin_cases l <;> simp
    · intro hs
      rcases Sym2.mem_iff.1 hs with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have h1 : (wire s(a, b) 2 : Tensor k S) ≤ (unit 2 : Tensor k (Fin 2)).group ![a, b] :=
    le_trans' (diag_le_diag (K := k) (fun s hs => (hmem s).2 hs) 2)
      (diag_range_le_group (K := k) ![a, b] 2)
  have h2 : (unit 2 : Tensor k (Fin 2)).group ![a, b] ≤ (wire s(a, b) 2 : Tensor k S) :=
    le_trans' (group_le_diag_range (K := k) hinj 2)
      (diag_le_diag (K := k) (fun s hs => (hmem s).1 hs) 2)
  exact le_antisymm (F.mono' _ _ h1) (F.mono' _ _ h2)

end WireLemmas

/-! ### The local form: distances and the scale -/

section LocalForm

variable {k : Type u} [Field k] {Y : Type} [MetricSpace Y]

open Classical in
/-- In the local form on `S`, distances are the scale times the wire prices, and the scale is
nonnegative. -/
theorem localForm_wire (P : SpectralSpace k Y) {S : Finset Y} (hS : 0 < Metric.diam (S : Set Y))
    (F : SpectralPoint k S)
    (hF : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Tensor k ι) (x : ι → S), T.Nonzero →
      P.price T (fun i => (x i : Y)) =
        P.price (Tensor.unit 2 : Tensor k S) (fun s => (s : Y)) * Real.logb 2 (F (T.group x) : ℝ)) :
    (∀ a b : S, dist (a : Y) (b : Y) =
        P.price (Tensor.unit 2 : Tensor k S) (fun s => (s : Y)) * F.d a b) ∧
      0 ≤ P.price (Tensor.unit 2 : Tensor k S) (fun s => (s : Y)) := by
  have : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : (S : Set Y) = ∅ := by
      ext y; simp only [Finset.mem_coe, Set.mem_empty_iff_false, iff_false]
      exact fun hy => h.elim ⟨y, hy⟩
    rw [this, Metric.diam_empty] at hS
    exact lt_irrefl _ hS
  set δS := P.price (Tensor.unit 2 : Tensor k S) (fun s => (s : Y)) with hδS
  have hw : ∀ a b : S, dist (a : Y) (b : Y) = δS * F.d a b := by
    intro a b
    by_cases hab : a = b
    · subst hab; rw [dist_self, spectralPoint_d_self, mul_zero]
    have h1 := hF (Fin 2) (Tensor.unit 2) ![a, b] (Euclid.unit_two_nonzero (Fin 2))
    have h2 : (fun i => ((![a, b] i : S) : Y)) = ![(a : Y), (b : Y)] := by
      funext i; fin_cases i <;> rfl
    rw [h2, P.price_wire] at h1
    rw [h1]
    unfold SpectralPoint.d SpectralPoint.price
    rw [spectralPoint_wire_eq' F hab]
  refine ⟨hw, ?_⟩
  -- two distinct points of `S`
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
    by_contra h
    push Not at h
    have : Metric.diam (S : Set Y) = 0 := by
      apply le_antisymm _ Metric.diam_nonneg
      refine Metric.diam_le_of_forall_dist_le le_rfl fun x hx y hy => ?_
      rw [h x hx y hy, dist_self]
    rw [this] at hS
    exact lt_irrefl _ hS
  have hd := hw ⟨a, ha⟩ ⟨b, hb⟩
  have hpos : 0 < dist a b := dist_pos.2 hab
  have hdab : 0 ≤ F.d ⟨a, ha⟩ ⟨b, hb⟩ := by
    have hne : (⟨a, ha⟩ : S) ≠ ⟨b, hb⟩ := fun h => hab (congrArg Subtype.val h)
    unfold SpectralPoint.d SpectralPoint.price
    rw [spectralPoint_wire_eq' F hne]
    exact Real.logb_nonneg (by norm_num)
      (Euclid.one_le_spectralPoint F (Euclid.group_unit_two_nonzero _))
  by_contra hneg
  push Not at hneg
  have : δS * F.d ⟨a, ha⟩ ⟨b, hb⟩ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le hdab
  simp only at hd
  linarith

open Classical in
/-- **Prices are Lipschitz in the placement** ((H1), index moving, through the local form). -/
theorem price_move_le (hmove : H_calc_move k) (P : SpectralSpace k Y) {ι : Type} [Fintype ι]
    [DecidableEq ι] (T : Tensor k ι) (hT : T.Nonzero) (x x' : ι → Y) :
    |P.price T x - P.price T x'| ≤
      ∑ i, dist (x i) (x' i) * Real.logb 2 (Fintype.card (T.idx i)) := by
  set S : Finset Y := Finset.univ.image x ∪ Finset.univ.image x' with hS
  have hxS : ∀ i, x i ∈ S := fun i =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i))
  have hx'S : ∀ i, x' i ∈ S := fun i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem x' (Finset.mem_univ i))
  have hcard : ∀ i, 0 ≤ Real.logb 2 (Fintype.card (T.idx i)) := by
    intro i
    obtain ⟨g, -⟩ := hT
    have : (1 : ℝ) ≤ Fintype.card (T.idx i) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨g i⟩
    exact Real.logb_nonneg (by norm_num) this
  have hbdd : Bornology.IsBounded (S : Set Y) := S.finite_toSet.isBounded
  rcases (Metric.diam_nonneg (s := (S : Set Y))).eq_or_lt with h0 | hpos
  · have heq : ∀ i, x i = x' i := fun i => dist_le_zero.1 (by
      have := Metric.dist_le_diam_of_mem hbdd (hxS i) (hx'S i)
      rw [← h0] at this; exact this)
    have : x = x' := funext heq
    subst this
    simp only [sub_self, abs_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg dist_nonneg (hcard i)
  obtain ⟨F, hF⟩ := P.local_form S hpos
  obtain ⟨hw, hδ0⟩ := localForm_wire P hpos F hF
  set q : ι → S := fun i => ⟨x i, hxS i⟩ with hq
  set q' : ι → S := fun i => ⟨x' i, hx'S i⟩ with hq'
  have h1 := hF ι T q hT
  have h2 := hF ι T q' hT
  have hmv := hmove S F ι T hT q q'
  show |P.price T (fun i => ((q i : S) : Y)) - P.price T (fun i => ((q' i : S) : Y))| ≤ _
  rw [h1, h2, ← mul_sub, abs_mul, abs_of_nonneg hδ0]
  calc P.price (Tensor.unit 2 : Tensor k S) (fun s => (s : Y)) *
        |Real.logb 2 (F (T.group q) : ℝ) - Real.logb 2 (F (T.group q') : ℝ)|
      ≤ P.price (Tensor.unit 2 : Tensor k S) (fun s => (s : Y)) *
        ∑ i, F.d (q i) (q' i) * Real.logb 2 (Fintype.card (T.idx i)) :=
        mul_le_mul_of_nonneg_left hmv hδ0
    _ = ∑ i, dist (x i) (x' i) * Real.logb 2 (Fintype.card (T.idx i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, ← hw]

end LocalForm

/-! ### Lemma 2.1 -/

open Classical in
/-- **Lemma 2.1 (hull points).** -/
theorem lemma2_1 : Lemma2_1.{u} := by
  intro k _ hcalc hgeod Y _ P hHad V z hz
  by_cases hzV : z ∈ V
  · rw [Finset.insert_eq_of_mem hzV]
  have hVne : V.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hsub : geodClosedConvexHull ((∅ : Finset Y) : Set Y) ⊆ ∅ :=
      Set.sInter_subset_of_mem ⟨isClosed_empty, fun x hx => hx.elim, by simp⟩
    exact hsub hz
  obtain ⟨v₀, hv₀⟩ := hVne
  set W : Finset Y := insert z V with hW
  have hzW : z ∈ W := Finset.mem_insert_self z V
  have : Nonempty W := ⟨⟨z, hzW⟩⟩
  have : Nonempty V := ⟨⟨v₀, hv₀⟩⟩
  -- the price with the `z`-leg at `y`
  let pl : Y → W → Y := fun y w => if (w : Y) = z then y else (w : Y)
  let φ : Y → ℝ := fun y => P.price (Tensor.unit 2 : Tensor k W) (pl y)
  have hφz : φ z = P.δ W := by
    show P.price (Tensor.unit 2 : Tensor k W) (pl z) =
      P.price (Tensor.unit 2 : Tensor k W) (fun s : W => (s : Y))
    congr 1
    funext w
    simp only [pl]
    split_ifs with h
    · exact h.symm
    · rfl
  have hWV : ∀ w : W, (w : Y) ≠ z → (w : Y) ∈ V := fun w h =>
    (Finset.mem_insert.1 w.2).resolve_left h
  -- (1) `φ ≤ δ(V)` on `V`
  have h1 : ∀ v ∈ V, φ v ≤ P.δ V := by
    intro v hv
    rcases (Metric.diam_nonneg (s := (V : Set Y))).eq_or_lt with h0 | hpos
    · -- `V = {v}`: both prices vanish
      have hbdd : Bornology.IsBounded (V : Set Y) := V.finite_toSet.isBounded
      have hall : ∀ y ∈ V, y = v := fun y hy => dist_le_zero.1 (by
        have := Metric.dist_le_diam_of_mem hbdd hy hv; rw [← h0] at this; exact this)
      have e1 : φ v = 0 := by
        refine P.price_site W (Tensor.unit 2) (pl v) (Euclid.unit_two_nonzero W) fun w w' => ?_
        have hpl : ∀ w : W, pl v w = v := by
          intro w
          simp only [pl]
          split_ifs with h
          · rfl
          · exact hall _ (hWV w h)
        rw [hpl, hpl]
      have e2 : P.δ V = 0 :=
        P.price_site V (Tensor.unit 2) (fun s => (s : Y)) (Euclid.unit_two_nonzero V)
          fun s s' => by rw [hall _ s.2, hall _ s'.2]
      rw [e1, e2]
    obtain ⟨F, hF⟩ := P.local_form V hpos
    obtain ⟨-, hδ0⟩ := localForm_wire P hpos F hF
    let qv : W → V := fun w => if h : (w : Y) = z then ⟨v, hv⟩ else ⟨w, hWV w h⟩
    have hq : pl v = fun w => ((qv w : V) : Y) := by
      funext w
      simp only [pl, qv]
      split_ifs <;> rfl
    have e1 : φ v = P.price (Tensor.unit 2 : Tensor k V) (fun s => (s : Y)) *
        Real.logb 2 (F ((Tensor.unit 2 : Tensor k W).group qv) : ℝ) := by
      show P.price _ (pl v) = _
      rw [hq]
      exact hF W (Tensor.unit 2) qv (Euclid.unit_two_nonzero W)
    have e2 : P.δ V = P.price (Tensor.unit 2 : Tensor k V) (fun s => (s : Y)) *
        Real.logb 2 (F ((Tensor.unit 2 : Tensor k V).group id) : ℝ) :=
      hF V (Tensor.unit 2) id (Euclid.unit_two_nonzero V)
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left ?_ hδ0
    have hle : (Tensor.unit 2 : Tensor k W).group qv ≤ (Tensor.unit 2 : Tensor k V).group id :=
      Tensor.le_trans' (group_unit_le_unit qv 2) (Tensor.le_group_id _)
    exact Real.logb_le_logb_of_le (by norm_num)
      (lt_of_lt_of_le one_pos (Euclid.one_le_spectralPoint F (Euclid.group_unit_two_nonzero _)))
      (by exact_mod_cast F.mono' _ _ hle)
  -- (2) convexity along geodesics
  have h2 : ∀ (γ : ℝ → Y) (a b : Y), IsConstSpeedGeodesic γ a b →
      ConvexOn ℝ (Icc 0 1) (fun t => φ (γ t)) := by
    intro γ a b hγ
    have := hgeod.2 Y P W (Tensor.unit 2) (Euclid.unit_two_nonzero W)
      (fun w t => if (w : Y) = z then γ t else (w : Y)) (pl a) (pl b) (fun w => by
        by_cases h : (w : Y) = z
        · simp only [pl, h, ite_true]
          exact hγ
        · simp only [pl, h, ite_false]
          refine ⟨rfl, rfl, fun s _ t _ => by simp⟩)
    exact this
  -- (3) continuity
  have h3 : Continuous φ := by
    have hlip : ∀ y y', dist (φ y) (φ y') ≤ 1 * dist y y' := by
      intro y y'
      rw [Real.dist_eq, one_mul]
      refine (price_move_le hcalc.2.1 P (Tensor.unit 2) (Euclid.unit_two_nonzero W)
        (pl y) (pl y')).trans (le_of_eq ?_)
      have hc : ∀ w : W, Real.logb 2 (Fintype.card ((Tensor.unit 2 : Tensor k W).idx w)) = 1 := by
        intro w
        show Real.logb 2 (Fintype.card (Fin 2)) = 1
        rw [Fintype.card_fin]; norm_num
      simp_rw [hc, mul_one]
      rw [Finset.sum_eq_single (⟨z, hzW⟩ : W)]
      · simp [pl]
      · intro w _ hw
        have : (w : Y) ≠ z := fun h => hw (Subtype.ext h)
        simp [pl, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
      rw [NNReal.coe_one]; exact hlip y y').continuous
  -- (4) `δ(V) ≤ δ(W)` (contract the new leg)
  have h4 : P.δ V ≤ P.δ W := by
    have hpos : 0 < Metric.diam (W : Set Y) := by
      have hbdd : Bornology.IsBounded (W : Set Y) := W.finite_toSet.isBounded
      have hne : z ≠ v₀ := fun h => hzV (h ▸ hv₀)
      exact lt_of_lt_of_le (dist_pos.2 hne)
        (Metric.dist_le_diam_of_mem hbdd hzW (Finset.mem_insert_of_mem hv₀))
    obtain ⟨F, hF⟩ := P.local_form W hpos
    obtain ⟨-, hδ0⟩ := localForm_wire P hpos F hF
    let ιV : V → W := fun s => ⟨s, Finset.mem_insert_of_mem s.2⟩
    have e1 : P.δ V = P.price (Tensor.unit 2 : Tensor k W) (fun s => (s : Y)) *
        Real.logb 2 (F ((Tensor.unit 2 : Tensor k V).group ιV) : ℝ) :=
      hF V (Tensor.unit 2) ιV (Euclid.unit_two_nonzero V)
    have e2 : P.δ W = P.price (Tensor.unit 2 : Tensor k W) (fun s => (s : Y)) *
        Real.logb 2 (F ((Tensor.unit 2 : Tensor k W).group id) : ℝ) :=
      hF W (Tensor.unit 2) id (Euclid.unit_two_nonzero W)
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left ?_ hδ0
    have hle : (Tensor.unit 2 : Tensor k V).group ιV ≤ (Tensor.unit 2 : Tensor k W).group id :=
      Tensor.le_trans' (group_unit_le_unit ιV 2) (Tensor.le_group_id _)
    exact Real.logb_le_logb_of_le (by norm_num)
      (lt_of_lt_of_le one_pos (Euclid.one_le_spectralPoint F (Euclid.group_unit_two_nonzero _)))
      (by exact_mod_cast F.mono' _ _ hle)
  -- the sublevel set `{φ ≤ δ(V)}` is closed, convex and contains `V`
  have hgeo : IsGeodesicSpace Y := hHad.1.1
  have hC : IsClosed {y | φ y ≤ P.δ V} := isClosed_le h3 continuous_const
  have hconv : IsGeodConvex {y | φ y ≤ P.δ V} := by
    intro a ha b hb
    refine ⟨hgeo a b, fun c hc => ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rcases (dist_nonneg (x := a) (y := b)).eq_or_lt with hd | hd
    · have : s = 0 := le_antisymm (by rw [hd]; exact hs.2) hs.1
      rw [this, hc.1]; exact ha
    -- the constant-speed reparametrization
    set γ : ℝ → Y := fun t => c (t * dist a b) with hγ
    have hγg : IsConstSpeedGeodesic γ a b := by
      refine ⟨by simp [γ, hc.1], by simp [γ, hc.2.1], fun s hs t ht => ?_⟩
      simp only [γ]
      rw [hc.2.2 _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ _
        ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, ← sub_mul, abs_mul, abs_of_pos hd]
    have hcv := h2 γ a b hγg
    have hmem : s / dist a b ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hd.le, (div_le_one hd).2 hs.2⟩
    have hle := hcv.le_max_of_mem_Icc (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩ hmem
    have e0 : γ 0 = a := by simp [γ, hc.1]
    have e1 : γ 1 = b := by simp [γ, hc.2.1]
    have es : γ (s / dist a b) = c s := by simp only [γ]; rw [div_mul_cancel₀ _ hd.ne']
    simp only [e0, e1, es] at hle
    exact hle.trans (max_le ha hb)
  have hzC : z ∈ {y | φ y ≤ P.δ V} := Set.mem_sInter.1 hz _ ⟨hC, hconv, fun v hv => h1 v hv⟩
  have : P.δ W ≤ P.δ V := hφz ▸ hzC
  exact le_antisymm this h4

end CapsetPaper.PartI

end

#print axioms CapsetPaper.PartI.lemma2_1
