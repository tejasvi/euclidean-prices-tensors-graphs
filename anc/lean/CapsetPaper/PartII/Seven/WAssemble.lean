module

public import CapsetPaper.PartII.Seven.WBox
public import CapsetPaper.PartII.Identity

/-!
# Weighted graphs: normalization, automorphisms, and the false-twin lift (Theorem 8.34 (ii))

* `wedge m adj wp d = ∑_{u<v, adj u v} w(u, v) d(u, v)`, the weighted edge sum of a weighted graph on
  `Fin m`; `wbound_of_normalized` reduces `wedge ≤ L C(d)` to pseudometrics normalized at a longest
  edge (as `Box.bound_of_normalized`); `wedge_aut` is its invariance under weight-preserving
  automorphisms; `wgraph_bound_of_files` combines one certificate file per edge orbit (as
  `Box.graph_bound_of_files`).
* `twin_lift`: if the weighted graph `Q` arises from `G` by identifying false twins, an averaging over
  sections `σ : V(Q) → V(G)` — the identity `|S| · ∑_{E(G)} d = ∑_σ wedge Q (d ∘ σ)`, checked coefficient
  by coefficient — and `C(d ∘ σ) ≤ C(d)` transfer the bound from `Q` to `G` (the proof of Lemma 8.33 for
  all classes of twins at once).
-/

@[expose] public section

namespace CapsetPaper.PartII.Seven.WBox

open CapsetPaper.PartII CapsetPaper.PartII.Box CapsetPaper.PartII.Census

/-- The weighted edge sum of the weighted graph `(adj, wp)` on `Fin m`. -/
noncomputable def wedge (m : ℕ) (adj : ℕ → ℕ → Bool) (wp : ℕ × ℕ → ℚ) (d : Fin m → Fin m → ℝ) : ℝ :=
  ∑ u : Fin m, ∑ v : Fin m,
    if u < v then (if adj u v = true then (wp (u, v) : ℝ) * d u v else 0) else 0

theorem wsum_eq_wedge (C : Ctx) (wp : ℕ × ℕ → ℚ) (hN : C.N = (pairsList C.n).length)
    (d : Fin C.n → Fin C.n → ℝ) : wsum C wp d = wedge C.n C.adj wp d :=
  wsum_eq C wp hN d

theorem wedge_smul (m : ℕ) (adj : ℕ → ℕ → Bool) (wp : ℕ × ℕ → ℚ) (c : ℝ) (d : Fin m → Fin m → ℝ) :
    wedge m adj wp (fun u v => c * d u v) = c * wedge m adj wp d := by
  unfold wedge
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

/-- Weights from a list of `((u, v), w)` entries (`0` for pairs not listed). -/
def wpOf (l : List ((ℕ × ℕ) × ℚ)) (p : ℕ × ℕ) : ℚ := ((l.find? fun x => x.1 == p).map (·.2)).getD 0

/-! ## Normalization -/

theorem wbound_of_normalized {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (adj : ℕ → ℕ → Bool) (hG : ∀ u v : Fin m, G.Adj u v ↔ adj u v = true)
    (wp : ℕ × ℕ → ℚ) (L : ℝ) (hL : 0 ≤ L) (P : (Fin m → Fin m → ℝ) → Prop)
    (hPscale : ∀ d c, P d → 0 < c → P (fun u v => c * d u v))
    (hPpm : ∀ d, P d → IsPseudometric d)
    (hcase : ∀ u v : Fin m, G.Adj u v → ∀ d, P d → d u v = 1 → (∀ a b, G.Adj a b → d a b ≤ 1) →
      wedge m adj wp d ≤ L * Cq d) :
    ∀ d, P d → wedge m adj wp d ≤ L * Cq d := by
  intro d hd
  have hpm := hPpm d hd
  by_cases h0 : ∀ a b, G.Adj a b → d a b = 0
  · have : wedge m adj wp d = 0 := by
      unfold wedge
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      by_cases h1 : u < v
      · rw [ite_eq_left h1]
        by_cases h2 : adj u v = true
        · rw [ite_eq_left h2, h0 u v ((hG u v).2 h2), mul_zero]
        · rw [ite_eq_right h2]
      · rw [ite_eq_right h1]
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
      rw [wedge_smul, Cq_smul _ (by positivity)] at key
      have := mul_le_mul_of_nonneg_left key hM.le
      have h1 : d u v * (1 / d u v * wedge m adj wp d) = wedge m adj wp d := by
        field_simp
      have h2 : d u v * (L * (1 / d u v * Cq d)) = L * Cq d := by
        field_simp
      rw [h1, h2] at this
      exact this

/-! ## Weight-preserving automorphisms -/

/-- The symmetric weight of a pair. -/
def wsym (wp : ℕ × ℕ → ℚ) (u v : ℕ) : ℚ := wp (min u v, max u v)

/-- `σ` preserves the weights of the edges. -/
def wtOK (n : ℕ) (adj : ℕ → ℕ → Bool) (wp : ℕ × ℕ → ℚ) (σ : List ℕ) : Bool :=
  (List.range n).all fun u => (List.range n).all fun v =>
    !(adj u v) || wsym wp (σ.getD u 0) (σ.getD v 0) == wsym wp u v

/-- The full double sum of a symmetric weighted edge sum. -/
theorem two_wedge {m : ℕ} (adj : ℕ → ℕ → Bool) (wp : ℕ × ℕ → ℚ)
    (hsym : ∀ u v : Fin m, adj u v = adj v u) (hloop : ∀ u : Fin m, adj u u = false)
    {d : Fin m → Fin m → ℝ} (hd : ∀ u v, d u v = d v u) :
    2 * wedge m adj wp d = ∑ u : Fin m, ∑ v : Fin m,
      if adj u v = true then (wsym wp u v : ℝ) * d u v else 0 := by
  have hterm : ∀ u v : Fin m, (if adj u v = true then (wsym wp u v : ℝ) * d u v else 0) =
      (if u < v then (if adj u v = true then (wp (u, v) : ℝ) * d u v else 0) else 0) +
      (if v < u then (if adj v u = true then (wp (v, u) : ℝ) * d v u else 0) else 0) := by
    intro u v
    rcases lt_trichotomy u v with h | h | h
    · have h' : ¬ v < u := not_lt.mpr h.le
      rw [ite_eq_left h, ite_eq_right h', add_zero]
      unfold wsym
      rw [min_eq_left (Fin.val_le_of_le h.le), max_eq_right (Fin.val_le_of_le h.le)]
    · subst h
      rw [hloop u]
      simp
    · have h' : ¬ u < v := not_lt.mpr h.le
      rw [ite_eq_right h', ite_eq_left h, zero_add, hsym u v, hd u v]
      unfold wsym
      rw [min_eq_right (Fin.val_le_of_le h.le), max_eq_left (Fin.val_le_of_le h.le)]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hB : (∑ x : Fin m, ∑ y : Fin m, if y < x then (if adj y x = true then (wp (y, x) : ℝ) * d y x
      else 0) else 0) = wedge m adj wp d := by
    rw [Finset.sum_comm]; rfl
  rw [hB]
  unfold wedge
  ring

/-- **Invariance** of the weighted edge sum under a weight-preserving automorphism. -/
theorem wedge_aut {m : ℕ} (G : SimpleGraph (Fin m)) (adj : ℕ → ℕ → Bool)
    (hG : ∀ u v : Fin m, G.Adj u v ↔ adj u v = true) (wp : ℕ × ℕ → ℚ) (σ : List ℕ)
    (hσ : autOK m adj σ = true) (hw : wtOK m adj wp σ = true)
    {d : Fin m → Fin m → ℝ} (hd : IsPseudometric d) :
    wedge m adj wp (fun x y => d ((isoOfPerm G adj hG σ hσ).symm x) ((isoOfPerm G adj hG σ hσ).symm y))
      = wedge m adj wp d := by
  set φ := isoOfPerm G adj hG σ hσ
  have hsym : ∀ u v : Fin m, adj u v = adj v u := fun u v => by
    rcases h : adj u v with _ | _
    · rcases h' : adj v u with _ | _
      · rfl
      · exact absurd ((hG u v).1 ((hG v u).2 h').symm) (by rw [h]; decide)
    · exact ((hG v u).1 ((hG u v).2 h).symm).symm
  have hloop : ∀ u : Fin m, adj u u = false := fun u => by
    rcases h : adj u u with _ | _
    · rfl
    · exact absurd ((hG u u).2 h) (G.irrefl)
  have hd' : ∀ u v, (fun x y => d (φ.symm x) (φ.symm y)) u v = (fun x y => d (φ.symm x) (φ.symm y)) v u :=
    fun u v => hd.symm _ _
  have e1 := two_wedge (m := m) adj wp hsym hloop hd'
  have e2 := two_wedge (m := m) adj wp hsym hloop (d := d) (fun u v => hd.symm u v)
  have key : (∑ u : Fin m, ∑ v : Fin m, if adj u v = true then
      (wsym wp u v : ℝ) * d (φ.symm u) (φ.symm v) else 0) =
      ∑ u : Fin m, ∑ v : Fin m, if adj u v = true then (wsym wp u v : ℝ) * d u v else 0 := by
    rw [← Equiv.sum_comp φ.toEquiv]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp φ.toEquiv]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hx : φ.symm (φ.toEquiv x) = x := φ.symm_apply_apply x
    have hy : φ.symm (φ.toEquiv y) = y := φ.symm_apply_apply y
    have hadj : adj (φ.toEquiv x) (φ.toEquiv y) = adj x y := by
      have := φ.map_adj_iff (v := x) (w := y)
      rcases h : adj x y with _ | _
      · rcases h' : adj (φ.toEquiv x) (φ.toEquiv y) with _ | _
        · rfl
        · exact absurd (this.1 ((hG _ _).2 h')) (by rw [hG]; simp [h])
      · exact (hG _ _).1 (this.2 ((hG _ _).2 h))
    show (if adj (φ x) (φ y) = true then (wsym wp (φ x) (φ y) : ℝ) * d (φ.symm (φ x)) (φ.symm (φ y))
      else 0) = if adj x y = true then (wsym wp x y : ℝ) * d x y else 0
    have hadj' : adj (φ x) (φ y) = adj x y := hadj
    rw [hadj', φ.symm_apply_apply, φ.symm_apply_apply]
    by_cases ha : adj x y = true
    · rw [ite_eq_left ha, ite_eq_left ha]
      congr 2
      have h1 := hw
      unfold wtOK at h1
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq] at h1
      rcases h1 x x.2 y y.2 with h | h
      · rw [ha] at h; exact absurd h (by decide)
      · rw [isoOfPerm_apply, isoOfPerm_apply] at *
        exact_mod_cast h
    · rw [ite_eq_right ha, ite_eq_right ha]
  linarith

/-! ## Combining the files of a weighted graph -/

theorem wgraph_bound_of_files {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (adj : ℕ → ℕ → Bool) (hG : ∀ u v : Fin m, G.Adj u v ↔ adj u v = true)
    (wp : ℕ × ℕ → ℚ) (L : ℝ) (hL : 0 ≤ L)
    (reps : List (ℕ × ℕ))
    (hfiles : ∀ j < reps.length, ∀ d : Fin m → Fin m → ℝ, IsPseudometric d → IsPtolemaic d →
      ∀ a b : Fin m, (a : ℕ) = (reps.getD j (0, 0)).1 → (b : ℕ) = (reps.getD j (0, 0)).2 →
        d a b = 1 → (∀ u v, G.Adj u v → d u v ≤ 1) → wedge m adj wp d ≤ L * Cq d)
    (orbit : ℕ → ℕ × List ℕ) (horbit : orbitOK m adj reps orbit = true)
    (hwt : ∀ u v : Fin m, u < v → adj u v = true → wtOK m adj wp (orbit (pix m u v)).2 = true) :
    ∀ d : Fin m → Fin m → ℝ, IsPseudometric d → IsPtolemaic d → wedge m adj wp d ≤ L * Cq d := by
  intro d hd hpt
  refine wbound_of_normalized G adj hG wp L hL (fun d => IsPseudometric d ∧ IsPtolemaic d)
    (fun d c h hc => ⟨?_, ?_⟩) (fun d h => h.1) ?_ d ⟨hd, hpt⟩
  · obtain ⟨h1, -⟩ := h
    exact ⟨fun x => by simp [h1.self_eq_zero], fun x y => by rw [h1.symm],
      fun x y z => by nlinarith [h1.triangle x y z]⟩
  · obtain ⟨-, h2⟩ := h
    intro a b c' e
    have := h2 a b c' e
    nlinarith [mul_pos hc hc]
  · have main : ∀ u v : Fin m, (u : ℕ) < v → G.Adj u v → ∀ d, (IsPseudometric d ∧ IsPtolemaic d) →
        d u v = 1 → (∀ a b, G.Adj a b → d a b ≤ 1) → wedge m adj wp d ≤ L * Cq d := by
      intro u v huv hadj d ⟨hd, hpt⟩ h1 hcap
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
      have hd' : IsPseudometric d' := hd.comp _
      have hpt' : IsPtolemaic d' := hpt.comp _
      have hcap' : ∀ a b, G.Adj a b → d' a b ≤ 1 := fun a b hab =>
        hcap _ _ (φ.symm.map_adj_iff.2 hab)
      have hval : ∀ x y : Fin m, d' (φ x) (φ y) = d x y := fun x y => by simp [d']
      have hfin : wedge m adj wp d' ≤ L * Cq d' := by
        rcases hmap with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · refine hfiles j hj d' hd' hpt' (φ u) (φ v) ?_ ?_ ?_ hcap'
          · rw [isoOfPerm_apply]; exact ha
          · rw [isoOfPerm_apply]; exact hb
          · rw [hval]; exact h1
        · refine hfiles j hj d' hd' hpt' (φ v) (φ u) ?_ ?_ ?_ hcap'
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
    · exact main v u h hadj.symm d hP (by rw [hP.1.symm]; exact h1) hcap

/-! ## The false-twin lift -/

theorem Cq_le_of_forall' {V : Type} [Fintype V] [Nonempty V] {d : V → V → ℝ} {B : ℝ}
    (h : ∀ w ∈ probVec V, 2 * ∑ u, ∑ v, w u * w v * d u v ≤ B) : Cq d ≤ B := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hw : (fun v => if v = v₀ then (1 : ℝ) else 0) ∈ probVec V := by
    refine ⟨fun v => ?_, ?_⟩
    · show 0 ≤ (if v = v₀ then (1 : ℝ) else 0)
      split_ifs <;> norm_num
    · simp
  unfold Cq
  have hne : ((fun w : V → ℝ => ∑ u, ∑ v, w u * w v * d u v) '' probVec V).Nonempty :=
    ⟨_, ⟨_, hw, rfl⟩⟩
  have : sSup ((fun w : V → ℝ => ∑ u, ∑ v, w u * w v * d u v) '' probVec V) ≤ B / 2 :=
    csSup_le hne (by rintro _ ⟨w, hw, rfl⟩; linarith [h w hw])
  linarith

/-- The pullback of a pseudometric along any map has no larger `C`. -/
theorem Cq_comp_le {m n : ℕ} (σ : Fin m → Fin n) {d : Fin n → Fin n → ℝ} (hd : IsPseudometric d) :
    Cq (fun a b => d (σ a) (σ b)) ≤ Cq d := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : probVec (Fin 0) = ∅ := by
      ext w; simp [probVec]
    unfold Cq
    rw [this, Set.image_empty, Real.sSup_empty, mul_zero]
    exact Cq_nonneg hd.nonneg
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine Cq_le_of_forall' fun w hw => ?_
  let w' : Fin n → ℝ := fun x => ∑ a, if σ a = x then w a else 0
  have hpush : ∀ g : Fin n → ℝ, ∑ x, w' x * g x = ∑ a, w a * g (σ a) := by
    intro g
    simp only [w', Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (σ a)]
    · simp
    · intro b _ hb; rw [ite_eq_right (Ne.symm hb), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hw' : w' ∈ probVec (Fin n) := by
    refine ⟨fun x => Finset.sum_nonneg fun a _ => ?_, ?_⟩
    · split_ifs
      · exact hw.1 a
      · exact le_refl 0
    · have := hpush (fun _ => 1)
      simp only [mul_one] at this
      rw [this, hw.2]
  have h := le_Cq d hw'
  have e : ∑ x, ∑ y, w' x * w' y * d x y = ∑ a, ∑ b, w a * w b * d (σ a) (σ b) := by
    have e1 : ∀ x, ∑ y, w' x * w' y * d x y = w' x * ∑ b, w b * d x (σ b) := by
      intro x
      rw [← hpush (fun y => d x y), Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    simp_rw [e1]
    rw [hpush (fun x => ∑ b, w b * d x (σ b)), Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e] at h
  exact h

/-- The section `a ↦ σ.getD a 0` as a map `Fin m → Fin n`. -/
def secMap {m n : ℕ} (σ : List ℕ) (hn : 0 < n) (a : Fin m) : Fin n := ⟨σ.getD a 0 % n, Nat.mod_lt _ hn⟩

/-- The coefficient of `d(u, v)` in `wedge Q (d ∘ σ)`. -/
def secCoef (m n : ℕ) (hn : 0 < n) (adj : ℕ → ℕ → Bool) (wp : ℕ × ℕ → ℚ) (σ : List ℕ)
    (u v : Fin n) : ℚ :=
  ∑ a : Fin m, ∑ b : Fin m,
    if a < b ∧ adj a b = true then wp (a, b) * pairEq (secMap σ hn a) (secMap σ hn b) u v else 0

/-- The averaging identity, coefficient by coefficient, for the pairs `u < v`. -/
def liftOK (n m : ℕ) (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : ℕ → ℕ → Bool) (wp : ℕ × ℕ → ℚ) (S : List (List ℕ)) : Bool :=
  (List.finRange n).all fun u => (List.finRange n).all fun v =>
    !(decide (u < v)) ||
      ((S.map fun σ => secCoef m n hn adj wp σ u v).sum == if G.Adj u v then (S.length : ℚ) else 0)

theorem pairForm_sum {n : ℕ} {ι : Type*} (s : Finset ι) (t : ι → Fin n → Fin n → ℝ)
    (d : Fin n → Fin n → ℝ) :
    ∑ i ∈ s, pairForm (t i) d = pairForm (fun u v => ∑ i ∈ s, t i u v) d := by
  unfold pairForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rw [Finset.sum_mul]
  · simp

theorem wedge_comp_eq {m n : ℕ} (hn : 0 < n) (adj : ℕ → ℕ → Bool) (wp : ℕ × ℕ → ℚ) (σ : List ℕ)
    {d : Fin n → Fin n → ℝ} (hd : IsPseudometric d) :
    wedge m adj wp (fun a b => d (secMap σ hn a) (secMap σ hn b)) =
      pairForm (fun u v => ((secCoef m n hn adj wp σ u v : ℚ) : ℝ)) d := by
  have h1 : ∀ a b : Fin m, (if a < b then (if adj a b = true then (wp (a, b) : ℝ) *
      d (secMap σ hn a) (secMap σ hn b) else 0) else 0) =
      pairForm (fun u v => ((if a < b ∧ adj a b = true then
        wp (a, b) * pairEq (secMap σ hn a) (secMap σ hn b) u v else 0 : ℚ) : ℝ)) d := by
    intro a b
    by_cases hab : a < b ∧ adj a b = true
    · rw [ite_eq_left hab.1, ite_eq_left hab.2, d_eq_pairForm hd]
      simp only [ite_eq_left hab, Rat.cast_mul]
      rw [← pairForm_smul]
    · have h0 : (if a < b then (if adj a b = true then (wp (a, b) : ℝ) *
          d (secMap σ hn a) (secMap σ hn b) else 0) else 0) = 0 := by
        by_cases h1 : a < b
        · rw [ite_eq_left h1, ite_eq_right (fun h2 => hab ⟨h1, h2⟩)]
        · rw [ite_eq_right h1]
      rw [h0]
      unfold pairForm
      simp [hab]
  unfold wedge
  simp_rw [h1]
  rw [Finset.sum_congr rfl fun a _ => pairForm_sum Finset.univ _ d, pairForm_sum]
  unfold secCoef
  push_cast
  rfl

/-- **False-twin lift.** -/
theorem twin_lift {n m : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : ℕ → ℕ → Bool) (wp : ℕ × ℕ → ℚ) (S : List (List ℕ)) (hS : 0 < S.length)
    (hlift : liftOK n m hn G adj wp S = true) (L : ℝ)
    (P : (Fin n → Fin n → ℝ) → Prop) (Pm : (Fin m → Fin m → ℝ) → Prop)
    (hPpm : ∀ d, P d → IsPseudometric d)
    (hpull : ∀ d, P d → ∀ f : Fin m → Fin n, Pm (fun a b => d (f a) (f b)))
    (hQ : ∀ d', Pm d' → wedge m adj wp d' ≤ L * Cq d') (hL : 0 ≤ L) :
    ∀ d, P d → edgeSum G d ≤ L * Cq d := by
  intro d hdP
  have hd := hPpm d hdP
  have hid : (S.length : ℝ) * edgeSum G d =
      (S.map fun σ => wedge m adj wp (fun a b => d (secMap σ hn a) (secMap σ hn b))).sum := by
    rw [edgeSum_eq_pairForm G hd]
    have e : (S.map fun σ => wedge m adj wp (fun a b => d (secMap σ hn a) (secMap σ hn b))) =
        S.map fun σ => pairForm (fun u v => ((secCoef m n hn adj wp σ u v : ℚ) : ℝ)) d :=
      List.map_congr_left fun σ _ => wedge_comp_eq hn adj wp σ hd
    rw [e, ← pairForm_list_sum, ← pairForm_smul]
    unfold pairForm
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : u < v
    · rw [ite_eq_left huv, ite_eq_left huv]
      congr 1
      unfold liftOK at hlift
      have h1 := List.all_eq_true.mp hlift u (List.mem_finRange u)
      have h2 := List.all_eq_true.mp h1 v (List.mem_finRange v)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at h2
      rcases h2 with h2 | h2
      · exact absurd huv h2
      · have hsum : (S.map fun σ => ((secCoef m n hn adj wp σ u v : ℚ) : ℝ)).sum =
            (((S.map fun σ => secCoef m n hn adj wp σ u v).sum : ℚ) : ℝ) := by
          rw [Rat.cast_list_sum, List.map_map]; rfl
        show (S.length : ℝ) * (if G.Adj u v then 1 else 0) =
          (S.map fun σ => ((secCoef m n hn adj wp σ u v : ℚ) : ℝ)).sum
        rw [hsum, h2]
        split_ifs <;> simp
    · rw [ite_eq_right huv, ite_eq_right huv]
  have hle : (S.map fun σ => wedge m adj wp (fun a b => d (secMap σ hn a) (secMap σ hn b))).sum ≤
      (S.map fun _ => L * Cq d).sum := by
    apply List.sum_le_sum
    intro σ _
    have h1 := hQ _ (hpull d hdP (secMap σ hn))
    have h2 := Cq_comp_le (m := m) (secMap (m := m) σ hn) hd
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hL)
  rw [← hid, List.map_const', List.sum_replicate, nsmul_eq_mul] at hle
  have hSpos : (0 : ℝ) < S.length := by exact_mod_cast hS
  exact le_of_mul_le_mul_left hle hSpos

end CapsetPaper.PartII.Seven.WBox

end
