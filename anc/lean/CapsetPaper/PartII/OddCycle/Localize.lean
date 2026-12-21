module

public import CapsetPaper.PartII.OddCycle.WindowCert
public import CapsetPaper.PartII.Lemmas

/-!
# The localization lemma for Theorem 8.31 (Lemma 2.1 of the proof)

Let `G` have `N` edges and let `d` be a pseudometric with a longest edge `A₀A₁`, normalized to
`d(A₀, A₁) = 1` (so every edge has length `≤ 1`).  A window of `nw` further vertices placed
injectively in `G`, with its local inner edges and coordinate edges (edges to `A₀` or `A₁`) edges
of `G`, and a mixture of window probability vectors `λ = ℓ / (2N − 3)` on `{A₀, A₁} ∪ W`, satisfy

  `∑ θ (2 L_N λᵀ D λ) − ∑_E d = F(1 / (N − 2)) + ∑_far (1 − d(e))`,

so `F(1 / (N − 2)) ≥ 0` implies `∑_E d ≤ L_N C(d)` (`localization_bound`).  Together with the
window certificates (`leafOK_sound`) this reduces Theorem 8.31 to the choice of the window.
-/

@[expose] public section

namespace CapsetPaper.PartII.OddCycle

open Finset CapsetPaper CapsetPaper.PartII

/-- Well-formed window: inner edges `(a, b)` with `a < b < nw`, coordinate edges `(i, k)` with
`i < nw` and `k ≤ 1`, both without repetition. -/
def WinSpec.wf (spec : WinSpec) : Bool :=
  spec.inner.all (fun e => decide (e.1 < e.2) && decide (e.2 < spec.nw)) &&
    decide spec.inner.Nodup &&
    spec.coord.all (fun c => decide (c.1 < spec.nw) && decide (c.2 ≤ 1)) &&
    decide spec.coord.Nodup

/-- A placement of a window in `G` relative to the frame `(A₀, A₁)`. -/
structure Placement {V : Type} (G : SimpleGraph V) (spec : WinSpec) (A₀ A₁ : V) where
  w : Fin spec.nw → V
  inj : Function.Injective w
  ne0 : ∀ i, w i ≠ A₀
  ne1 : ∀ i, w i ≠ A₁
  inner_adj : ∀ e ∈ spec.inner, ∀ (h1 : e.1 < spec.nw) (h2 : e.2 < spec.nw),
    G.Adj (w ⟨e.1, h1⟩) (w ⟨e.2, h2⟩)
  coord_adj : ∀ c ∈ spec.coord, ∀ (h : c.1 < spec.nw),
    G.Adj (w ⟨c.1, h⟩) (if c.2 = 0 then A₀ else A₁)

variable {V : Type} {G : SimpleGraph V} {spec : WinSpec} {A₀ A₁ : V}

/-- The window vertex with index `i` (`A₀` out of range). -/
noncomputable def Placement.wN (P : Placement G spec A₀ A₁) (i : ℕ) : V :=
  if h : i < spec.nw then P.w ⟨i, h⟩ else A₀

theorem Placement.wN_lt (P : Placement G spec A₀ A₁) {i : ℕ} (h : i < spec.nw) :
    P.wN i = P.w ⟨i, h⟩ := by
  unfold Placement.wN; rw [dite_eq_left h]

/-- The window data `r_i = d(x_i, A₀)`, `s_i = d(x_i, A₁)`, `D_ij = d(x_i, x_j)`. -/
noncomputable def Placement.r (P : Placement G spec A₀ A₁) (d : V → V → ℝ) (i : ℕ) : ℝ :=
  d (P.wN i) A₀

noncomputable def Placement.s (P : Placement G spec A₀ A₁) (d : V → V → ℝ) (i : ℕ) : ℝ :=
  d (P.wN i) A₁

noncomputable def Placement.D (P : Placement G spec A₀ A₁) (d : V → V → ℝ) (i j : ℕ) : ℝ :=
  d (P.wN i) (P.wN j)

/-- Ptolemy's inequality on all quadruples containing `A₀, A₁`, in its three pairings. -/
def FramePtolemy (d : V → V → ℝ) (A₀ A₁ : V) : Prop :=
  ∀ x y : V, d A₀ A₁ * d x y ≤ d A₀ x * d A₁ y + d A₀ y * d A₁ x ∧
    d A₀ x * d A₁ y ≤ d A₀ A₁ * d x y + d A₀ y * d A₁ x ∧
    d A₀ y * d A₁ x ≤ d A₀ A₁ * d x y + d A₀ x * d A₁ y

theorem wf_inner {spec : WinSpec} (h : spec.wf = true) : ∀ e ∈ spec.inner, e.1 < e.2 ∧ e.2 < spec.nw := by
  unfold WinSpec.wf at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact fun e he => h.1.1.1 e he

theorem wf_inner_nodup {spec : WinSpec} (h : spec.wf = true) : spec.inner.Nodup := by
  unfold WinSpec.wf at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact h.1.1.2

theorem wf_coord {spec : WinSpec} (h : spec.wf = true) : ∀ c ∈ spec.coord, c.1 < spec.nw ∧ c.2 ≤ 1 := by
  unfold WinSpec.wf at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact fun c hc => h.1.2 c hc

theorem wf_coord_nodup {spec : WinSpec} (h : spec.wf = true) : spec.coord.Nodup := by
  unfold WinSpec.wf at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact h.2

/-- The window data satisfy the local hypotheses of the certificates. -/
theorem Placement.localData (P : Placement G spec A₀ A₁) (hwf : spec.wf = true) {d : V → V → ℝ}
    (hd : IsPseudometric d) (h1 : d A₀ A₁ = 1) (hmax : ∀ u v, G.Adj u v → d u v ≤ 1)
    (hP : FramePtolemy d A₀ A₁) :
    LocalData spec (P.r d) (P.s d) (P.D d) where
  D_nonneg := fun i _ j _ => hd.nonneg _ _
  D_symm := fun i _ j _ => hd.symm _ _
  D_self := fun i _ => hd.self_eq_zero _
  tri_r := fun i _ j _ => by
    simp only [Placement.r, Placement.D]
    refine ⟨?_, ?_, ?_⟩
    · have := hd.triangle (P.wN i) A₀ (P.wN j); rw [hd.symm A₀] at this; exact this
    · exact hd.triangle (P.wN i) (P.wN j) A₀
    · have := hd.triangle (P.wN j) (P.wN i) A₀; rw [hd.symm (P.wN j) (P.wN i)] at this; exact this
  tri_s := fun i _ j _ => by
    simp only [Placement.s, Placement.D]
    refine ⟨?_, ?_, ?_⟩
    · have := hd.triangle (P.wN i) A₁ (P.wN j); rw [hd.symm A₁] at this; exact this
    · exact hd.triangle (P.wN i) (P.wN j) A₁
    · have := hd.triangle (P.wN j) (P.wN i) A₁; rw [hd.symm (P.wN j) (P.wN i)] at this; exact this
  ptol := fun i _ j _ => by
    simp only [Placement.r, Placement.s, Placement.D]
    obtain ⟨p1, p2, p3⟩ := hP (P.wN i) (P.wN j)
    rw [h1, one_mul] at p1
    rw [h1, one_mul] at p2 p3
    rw [hd.symm A₀ (P.wN i), hd.symm A₁ (P.wN j), hd.symm A₀ (P.wN j), hd.symm A₁ (P.wN i)] at p1 p2 p3
    refine ⟨by linarith, by linarith, by linarith⟩
  tri_D := fun i _ j _ k _ => by
    simp only [Placement.D]
    have := hd.triangle (P.wN i) (P.wN k) (P.wN j)
    rw [hd.symm (P.wN k) (P.wN j)] at this
    exact this
  me_inner := fun e he => by
    obtain ⟨h12, h2⟩ := wf_inner hwf e he
    simp only [Placement.D]
    rw [P.wN_lt (lt_trans h12 h2), P.wN_lt h2]
    exact hmax _ _ (P.inner_adj e he _ _)
  me_coord0 := fun i hi => by
    have hc := wf_coord hwf (i, 0) hi
    simp only [Placement.r]
    rw [P.wN_lt hc.1]
    have := P.coord_adj (i, 0) hi hc.1
    simp only [ite_true] at this
    exact hmax _ _ this
  me_coord1 := fun i hi => by
    have hc := wf_coord hwf (i, 1) hi
    simp only [Placement.s]
    rw [P.wN_lt hc.1]
    have := P.coord_adj (i, 1) hi hc.1
    simp only [one_ne_zero, ite_false] at this
    exact hmax _ _ this

/-! ## The edge sum: local edges and far edges -/

/-- The local edges: the frame edge, the inner edges and the coordinate edges. -/
noncomputable def Placement.locList (P : Placement G spec A₀ A₁) : List (Sym2 V) :=
  s(A₀, A₁) :: (spec.inner.map (fun e => s(P.wN e.1, P.wN e.2)) ++
    spec.coord.map (fun c => s(P.wN c.1, if c.2 = 0 then A₀ else A₁)))

theorem Placement.wN_ne0 (P : Placement G spec A₀ A₁) {i : ℕ} (h : i < spec.nw) : P.wN i ≠ A₀ := by
  rw [P.wN_lt h]; exact P.ne0 _

theorem Placement.wN_ne1 (P : Placement G spec A₀ A₁) {i : ℕ} (h : i < spec.nw) : P.wN i ≠ A₁ := by
  rw [P.wN_lt h]; exact P.ne1 _

theorem Placement.wN_inj (P : Placement G spec A₀ A₁) {i j : ℕ} (hi : i < spec.nw) (hj : j < spec.nw)
    (h : P.wN i = P.wN j) : i = j := by
  rw [P.wN_lt hi, P.wN_lt hj] at h
  exact congrArg Fin.val (P.inj h)

theorem Placement.locList_nodup (P : Placement G spec A₀ A₁) (hwf : spec.wf = true) (hA : A₀ ≠ A₁) :
    P.locList.Nodup := by
  have hin := wf_inner hwf
  have hco := wf_coord hwf
  unfold Placement.locList
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro hmem
    rcases List.mem_append.mp hmem with h | h
    · obtain ⟨e, he, heq⟩ := List.mem_map.mp h
      have h1 := (hin e he)
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact P.wN_ne0 (lt_trans h1.1 h1.2) ha
      · exact P.wN_ne1 (lt_trans h1.1 h1.2) ha
    · obtain ⟨c, hc, heq⟩ := List.mem_map.mp h
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact P.wN_ne0 (hco c hc).1 ha
      · exact P.wN_ne1 (hco c hc).1 ha
  · refine List.Nodup.append ?_ ?_ ?_
    · refine List.Nodup.map_on ?_ (wf_inner_nodup hwf)
      intro e he e' he' heq
      have h1 := hin e he
      have h2 := hin e' he'
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have := P.wN_inj (lt_trans h1.1 h1.2) (lt_trans h2.1 h2.2) ha
        have := P.wN_inj h1.2 h2.2 hb
        exact Prod.ext (by assumption) (by assumption)
      · have e1 := P.wN_inj (lt_trans h1.1 h1.2) h2.2 ha
        have e2 := P.wN_inj h1.2 (lt_trans h2.1 h2.2) hb
        omega
    · refine List.Nodup.map_on ?_ (wf_coord_nodup hwf)
      intro c hc c' hc' heq
      have h1 := hco c hc
      have h2 := hco c' hc'
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, _⟩
      · have e1 := P.wN_inj h1.1 h2.1 ha
        have e2 : c.2 = c'.2 := by
          by_cases hc0 : c.2 = 0 <;> by_cases hc0' : c'.2 = 0 <;> simp only [hc0, hc0', ite_true,
            ite_false] at hb
          · rw [hc0, hc0']
          · exact absurd hb hA
          · exact absurd hb.symm hA
          · omega
        exact Prod.ext e1 e2
      · split_ifs at ha
        · exact absurd ha (P.wN_ne0 h1.1)
        · exact absurd ha (P.wN_ne1 h1.1)
    · intro x hx hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      obtain ⟨c, hc, heq⟩ := List.mem_map.mp hy
      have h1 := hin e he
      rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨_, hb⟩
      · split_ifs at hb
        · exact P.wN_ne0 h1.2 hb.symm
        · exact P.wN_ne1 h1.2 hb.symm
      · split_ifs at hb
        · exact P.wN_ne0 (lt_trans h1.1 h1.2) hb.symm
        · exact P.wN_ne1 (lt_trans h1.1 h1.2) hb.symm

/-- `∑_E d ≤ 1 + ∑_inner d + ∑_coord d + (N − 1 − n_int − n_coord)`. -/
theorem Placement.edgeSum_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : Placement G spec A₀ A₁) (hwf : spec.wf = true) {d : V → V → ℝ}
    (hd : IsPseudometric d) (hadj : G.Adj A₀ A₁) (h1 : d A₀ A₁ = 1)
    (hmax : ∀ u v, G.Adj u v → d u v ≤ 1) :
    edgeSum G d ≤ 1 + (spec.inner.map fun e => P.D d e.1 e.2).sum +
      (spec.coord.map fun c => if c.2 = 0 then P.r d c.1 else P.s d c.1).sum +
      ((G.edgeFinset.card : ℝ) - 1 - (spec.inner.length : ℝ) - (spec.coord.length : ℝ)) := by
  classical
  have hA : A₀ ≠ A₁ := G.ne_of_adj hadj
  have hin := wf_inner hwf
  have hco := wf_coord hwf
  have hnd := P.locList_nodup hwf hA
  obtain ⟨val, hvaldef⟩ : ∃ f : Sym2 V → ℝ,
      f = Sym2.lift ⟨fun u v => (d u v + d v u) / 2, fun u v => by simp only [add_comm]⟩ := ⟨_, rfl⟩
  have hES : edgeSum G d = ∑ e ∈ G.edgeFinset, val e := by rw [hvaldef]; rfl
  have hval : ∀ u v, val s(u, v) = d u v := fun u v => by
    rw [hvaldef]; simp only [Sym2.lift_mk]; rw [hd.symm v u]; ring
  have hsub : P.locList.toFinset ⊆ G.edgeFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx
    unfold Placement.locList at hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact G.mem_edgeFinset.mpr hadj
    · rcases List.mem_append.mp hmem with h | h
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        have h1' := hin e he
        rw [G.mem_edgeFinset, SimpleGraph.mem_edgeSet, P.wN_lt (lt_trans h1'.1 h1'.2), P.wN_lt h1'.2]
        exact P.inner_adj e he _ _
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
        rw [G.mem_edgeFinset, SimpleGraph.mem_edgeSet, P.wN_lt (hco c hc).1]
        exact P.coord_adj c hc _
  have hcard : P.locList.toFinset.card = 1 + spec.inner.length + spec.coord.length := by
    rw [List.toFinset_card_of_nodup hnd]
    simp only [Placement.locList, List.length_cons, List.length_append, List.length_map]
    omega
  have hsplit : ∑ e ∈ G.edgeFinset, val e =
      ∑ e ∈ P.locList.toFinset, val e + ∑ e ∈ G.edgeFinset \ P.locList.toFinset, val e := by
    rw [← Finset.sum_sdiff hsub]
    ring
  have hloc : ∑ e ∈ P.locList.toFinset, val e = 1 + (spec.inner.map fun e => P.D d e.1 e.2).sum +
      (spec.coord.map fun c => if c.2 = 0 then P.r d c.1 else P.s d c.1).sum := by
    rw [List.sum_toFinset val hnd]
    simp only [Placement.locList, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
      List.map_map]
    rw [hval, h1]
    have e1 : (spec.inner.map (val ∘ fun e => s(P.wN e.1, P.wN e.2))).sum =
        (spec.inner.map fun e => P.D d e.1 e.2).sum := by
      congr 1; refine List.map_congr_left fun e _ => ?_
      simp only [Function.comp, hval, Placement.D]
    have e2 : (spec.coord.map (val ∘ fun c => s(P.wN c.1, if c.2 = 0 then A₀ else A₁))).sum =
        (spec.coord.map fun c => if c.2 = 0 then P.r d c.1 else P.s d c.1).sum := by
      congr 1; refine List.map_congr_left fun c _ => ?_
      simp only [Function.comp, Placement.r, Placement.s]
      split_ifs <;> exact hval _ _
    rw [e1, e2]; ring
  have hfar : ∑ e ∈ G.edgeFinset \ P.locList.toFinset, val e ≤
      ((G.edgeFinset.card : ℝ) - 1 - (spec.inner.length : ℝ) - (spec.coord.length : ℝ)) := by
    have hle : P.locList.toFinset.card ≤ G.edgeFinset.card := Finset.card_le_card hsub
    calc ∑ e ∈ G.edgeFinset \ P.locList.toFinset, val e
        ≤ ∑ _e ∈ G.edgeFinset \ P.locList.toFinset, (1 : ℝ) := by
          refine Finset.sum_le_sum fun e he => ?_
          have he' := (Finset.mem_sdiff.mp he).1
          induction e using Sym2.ind with
          | h u v => rw [hval]; exact hmax u v (G.mem_edgeFinset.mp he')
      _ = ((G.edgeFinset \ P.locList.toFinset).card : ℝ) := by simp
      _ = _ := by
          rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub hle, hcard]
          push_cast; ring
  rw [hES, hsplit, hloc]
  linarith

/-! ## One window vector: the probability vector and Lemma 2.1 -/

/-- `∑_{i < nw} ℓ_i = M₀ + M₁ + 1`. -/
theorem sum_ell2 (spec : WinSpec) (t : WinMixTerm) :
    ∑ i ∈ range spec.nw, ((getN t.ell2 i : ℝ) / 2) =
      (t.m0_2 : ℝ) / 2 + (t.m1_2 spec.nw : ℝ) / 2 + 1 := by
  have h := sumTo_cast spec.nw (fun i => (getN t.ell2 i : ℤ))
  have hm : (t.m1_2 spec.nw : ℝ) = ((sumTo spec.nw (fun i => (getN t.ell2 i : ℤ)) : ℤ) : ℝ) - 2 -
      (t.m0_2 : ℝ) := by
    unfold WinMixTerm.m1_2; push_cast; ring
  rw [hm, h, ← Finset.sum_div]
  push_cast
  ring

theorem sym_sum_real (f : ℕ → ℕ → ℝ) (n : ℕ) (hf : ∀ i < n, ∀ j < n, f i j = f j i)
    (hdiag : ∀ i < n, f i i = 0) :
    ∑ i ∈ range n, ∑ j ∈ range n, f i j =
      2 * ∑ i ∈ range n, ∑ j ∈ range n, if i < j then f i j else 0 := by
  have h : ∑ p ∈ range n, ∑ q ∈ range n, ((1 : ℤ) : ℝ) * f p q =
      ∑ p ∈ range n, ∑ q ∈ range n, if p < q then (((1 : ℤ) + (1 : ℤ) : ℤ) : ℝ) * f p q else 0 :=
    sym2 f (fun _ _ => (1 : ℤ)) n hf (fun p hp => by rw [hdiag p hp]; ring)
  simp only [Int.cast_one, one_mul] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · push_cast; ring
  · ring

/-- The window probability vector `λ = ℓ / (2n − 3)` of one mixture term. -/
noncomputable def Placement.lamW [DecidableEq V] (P : Placement G spec A₀ A₁) (t : WinMixTerm) (n : ℝ) : V → ℝ :=
  fun v =>
    (if v = A₀ then (n - 2 - (t.m0_2 : ℝ) / 2) / (2 * n - 3) else 0) +
      (if v = A₁ then (n - 2 - (t.m1_2 spec.nw : ℝ) / 2) / (2 * n - 3) else 0) +
      ∑ i ∈ range spec.nw, (if P.wN i = v then ((getN t.ell2 i : ℝ) / 2) / (2 * n - 3) else 0)

theorem Placement.lamW_mul_sum [Fintype V] [DecidableEq V] (P : Placement G spec A₀ A₁) (t : WinMixTerm) (n : ℝ) (f : V → ℝ) :
    ∑ v, P.lamW t n v * f v =
      (n - 2 - (t.m0_2 : ℝ) / 2) / (2 * n - 3) * f A₀ +
        (n - 2 - (t.m1_2 spec.nw : ℝ) / 2) / (2 * n - 3) * f A₁ +
        ∑ i ∈ range spec.nw, ((getN t.ell2 i : ℝ) / 2) / (2 * n - 3) * f (P.wN i) := by
  simp only [Placement.lamW, add_mul, Finset.sum_add_distrib]
  have e1 : ∑ v, (if v = A₀ then (n - 2 - (t.m0_2 : ℝ) / 2) / (2 * n - 3) else 0) * f v =
      (n - 2 - (t.m0_2 : ℝ) / 2) / (2 * n - 3) * f A₀ := by
    rw [Finset.sum_eq_single A₀ (fun v _ hv => by simp [hv]) (by simp)]; simp
  have e2 : ∑ v, (if v = A₁ then (n - 2 - (t.m1_2 spec.nw : ℝ) / 2) / (2 * n - 3) else 0) * f v =
      (n - 2 - (t.m1_2 spec.nw : ℝ) / 2) / (2 * n - 3) * f A₁ := by
    rw [Finset.sum_eq_single A₁ (fun v _ hv => by simp [hv]) (by simp)]; simp
  have e3 : ∑ v, (∑ i ∈ range spec.nw,
      (if P.wN i = v then ((getN t.ell2 i : ℝ) / 2) / (2 * n - 3) else 0)) * f v =
      ∑ i ∈ range spec.nw, ((getN t.ell2 i : ℝ) / 2) / (2 * n - 3) * f (P.wN i) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (P.wN i) (fun v _ hv => by simp [Ne.symm hv]) (by simp)]
    simp
  rw [e1, e2, e3]

theorem Placement.lamW_prob [Fintype V] [DecidableEq V] (P : Placement G spec A₀ A₁) (t : WinMixTerm) (n : ℝ) (hn : 3 ≤ n)
    (hM0 : (t.m0_2 : ℝ) / 2 ≤ n - 2) (hM1 : (t.m1_2 spec.nw : ℝ) / 2 ≤ n - 2) :
    P.lamW t n ∈ probVec V := by
  have ha : 0 < 2 * n - 3 := by linarith
  refine ⟨fun v => ?_, ?_⟩
  · simp only [Placement.lamW]
    have h1' : 0 ≤ (if v = A₀ then (n - 2 - (t.m0_2 : ℝ) / 2) / (2 * n - 3) else 0) := by
      split_ifs
      · exact div_nonneg (by linarith) ha.le
      · exact le_rfl
    have h2' : 0 ≤ (if v = A₁ then (n - 2 - (t.m1_2 spec.nw : ℝ) / 2) / (2 * n - 3) else 0) := by
      split_ifs
      · exact div_nonneg (by linarith) ha.le
      · exact le_rfl
    have h3' : 0 ≤ ∑ i ∈ range spec.nw,
        (if P.wN i = v then ((getN t.ell2 i : ℝ) / 2) / (2 * n - 3) else 0) :=
      Finset.sum_nonneg fun i _ => by
        split_ifs
        · exact div_nonneg (by positivity) ha.le
        · exact le_rfl
    linarith
  · have h := P.lamW_mul_sum t n (fun _ => 1)
    simp only [mul_one] at h
    rw [h, ← Finset.sum_div, sum_ell2 spec t]
    have ha' : 2 * n - 3 ≠ 0 := ne_of_gt ha
    rw [← add_div, ← add_div, div_eq_one_iff_eq ha']
    ring

/-- The window sums `∑ ℓ_i r_i`, `∑ ℓ_i s_i`, `∑_{i<j} ℓ_i ℓ_j D_ij`. -/
noncomputable def Placement.wSr (P : Placement G spec A₀ A₁) (d : V → V → ℝ) (t : WinMixTerm) : ℝ :=
  ∑ i ∈ range spec.nw, ((getN t.ell2 i : ℝ) / 2) * P.r d i

noncomputable def Placement.wSs (P : Placement G spec A₀ A₁) (d : V → V → ℝ) (t : WinMixTerm) : ℝ :=
  ∑ i ∈ range spec.nw, ((getN t.ell2 i : ℝ) / 2) * P.s d i

noncomputable def Placement.wSD (P : Placement G spec A₀ A₁) (d : V → V → ℝ) (t : WinMixTerm) : ℝ :=
  ∑ i ∈ range spec.nw, ∑ j ∈ range spec.nw,
    if i < j then ((getN t.ell2 i : ℝ) / 2) * ((getN t.ell2 j : ℝ) / 2) * P.D d i j else 0

/-- The quadratic form of the window vector. -/
theorem Placement.lamW_quad [Fintype V] [DecidableEq V] (P : Placement G spec A₀ A₁) {d : V → V → ℝ} (hd : IsPseudometric d)
    (h1 : d A₀ A₁ = 1) (t : WinMixTerm) (n : ℝ) :
    ∑ u, ∑ v, P.lamW t n u * P.lamW t n v * d u v =
      2 * ((n - 2 - (t.m0_2 : ℝ) / 2) / (2 * n - 3)) * ((n - 2 - (t.m1_2 spec.nw : ℝ) / 2) / (2 * n - 3)) +
        2 * ((n - 2 - (t.m0_2 : ℝ) / 2) / (2 * n - 3)) * (P.wSr d t / (2 * n - 3)) +
        2 * ((n - 2 - (t.m1_2 spec.nw : ℝ) / 2) / (2 * n - 3)) * (P.wSs d t / (2 * n - 3)) +
        2 * (P.wSD d t / (2 * n - 3) / (2 * n - 3)) := by
  have hstep : ∑ u, ∑ v, P.lamW t n u * P.lamW t n v * d u v =
      ∑ u, P.lamW t n u * (∑ v, P.lamW t n v * d u v) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
  rw [hstep]
  simp only [P.lamW_mul_sum]
  simp only [hd.self_eq_zero, h1, hd.symm A₁ A₀, mul_zero, add_zero, zero_add, mul_one]
  have hr : ∀ i, d A₀ (P.wN i) = P.r d i := fun i => by simp only [Placement.r]; exact hd.symm _ _
  have hs : ∀ i, d A₁ (P.wN i) = P.s d i := fun i => by simp only [Placement.s]; exact hd.symm _ _
  have hrw : ∀ i, d (P.wN i) A₀ = P.r d i := fun _ => rfl
  have hsw : ∀ i, d (P.wN i) A₁ = P.s d i := fun _ => rfl
  have hDw : ∀ i j, d (P.wN i) (P.wN j) = P.D d i j := fun _ _ => rfl
  simp only [hr, hs, hrw, hsw, hDw]
  have hlinr : ∑ i ∈ range spec.nw, ((getN t.ell2 i : ℝ) / 2) / (2 * n - 3) * P.r d i =
      P.wSr d t / (2 * n - 3) := by
    unfold Placement.wSr; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  have hlins : ∑ i ∈ range spec.nw, ((getN t.ell2 i : ℝ) / 2) / (2 * n - 3) * P.s d i =
      P.wSs d t / (2 * n - 3) := by
    unfold Placement.wSs; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  have hdouble : ∑ i ∈ range spec.nw, ((getN t.ell2 i : ℝ) / 2) / (2 * n - 3) *
      ∑ j ∈ range spec.nw, ((getN t.ell2 j : ℝ) / 2) / (2 * n - 3) * P.D d i j =
      2 * (P.wSD d t / (2 * n - 3) / (2 * n - 3)) := by
    have h : ∑ i ∈ range spec.nw, ∑ j ∈ range spec.nw,
        ((getN t.ell2 i : ℝ) / 2) * ((getN t.ell2 j : ℝ) / 2) * P.D d i j =
        2 * ∑ i ∈ range spec.nw, ∑ j ∈ range spec.nw,
          if i < j then ((getN t.ell2 i : ℝ) / 2) * ((getN t.ell2 j : ℝ) / 2) * P.D d i j else 0 :=
      sym_sum_real (fun i j => ((getN t.ell2 i : ℝ) / 2) * ((getN t.ell2 j : ℝ) / 2) * P.D d i j)
        spec.nw (fun i _ j _ => by simp only [Placement.D]; rw [hd.symm]; ring)
        (fun i _ => by simp only [Placement.D, hd.self_eq_zero, mul_zero])
    have h' : ∑ i ∈ range spec.nw, ((getN t.ell2 i : ℝ) / 2) / (2 * n - 3) *
        ∑ j ∈ range spec.nw, ((getN t.ell2 j : ℝ) / 2) / (2 * n - 3) * P.D d i j =
        (∑ i ∈ range spec.nw, ∑ j ∈ range spec.nw,
          ((getN t.ell2 i : ℝ) / 2) * ((getN t.ell2 j : ℝ) / 2) * P.D d i j) /
          (2 * n - 3) / (2 * n - 3) := by
      rw [Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h', h]
    unfold Placement.wSD
    ring
  have hmix : ∑ i ∈ range spec.nw, ((getN t.ell2 i : ℝ) / 2) / (2 * n - 3) *
      ((n - 2 - (t.m0_2 : ℝ) / 2) / (2 * n - 3) * P.r d i +
        (n - 2 - (t.m1_2 spec.nw : ℝ) / 2) / (2 * n - 3) * P.s d i +
        ∑ j ∈ range spec.nw, ((getN t.ell2 j : ℝ) / 2) / (2 * n - 3) * P.D d i j) =
      (n - 2 - (t.m0_2 : ℝ) / 2) / (2 * n - 3) * (P.wSr d t / (2 * n - 3)) +
        (n - 2 - (t.m1_2 spec.nw : ℝ) / 2) / (2 * n - 3) * (P.wSs d t / (2 * n - 3)) +
        ∑ i ∈ range spec.nw, ((getN t.ell2 i : ℝ) / 2) / (2 * n - 3) *
          ∑ j ∈ range spec.nw, ((getN t.ell2 j : ℝ) / 2) / (2 * n - 3) * P.D d i j := by
    rw [← hlinr, ← hlins, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hmix, hdouble, hlinr, hlins]
  ring

/-- The algebra of Lemma 2.1. -/
theorem core_alg (n M0 M1 Sr Ss SD ni nc Si Sc C E Q : ℝ) (hn : 3 ≤ n)
    (hQ : Q = 2 * ((n - 2 - M0) / (2 * n - 3)) * ((n - 2 - M1) / (2 * n - 3)) +
      2 * ((n - 2 - M0) / (2 * n - 3)) * (Sr / (2 * n - 3)) +
      2 * ((n - 2 - M1) / (2 * n - 3)) * (Ss / (2 * n - 3)) +
      2 * (SD / (2 * n - 3) / (2 * n - 3)))
    (hup : (n - 1 + 1 / (4 * (n - 2))) * (2 * Q) ≤ (n - 1 + 1 / (4 * (n - 2))) * C)
    (hE : E ≤ 1 + Si + Sc + (n - 1 - ni - nc)) :
    (ni + nc - 2 - M0 - M1) + (Sr + Ss) - Si - Sc +
        1 / (n - 2) * (M0 * M1 - (M0 * Sr + M1 * Ss) + SD) ≤
      (n - 1 + 1 / (4 * (n - 2))) * C - E := by
  have hn2 : n - 2 ≠ 0 := by intro h; linarith
  have ha : 2 * n - 3 ≠ 0 := by intro h; linarith
  have hc : (2 * n - 3)⁻¹ * (2 * n - 3) = 1 := inv_mul_cancel₀ ha
  have he : (n - 2)⁻¹ * (n - 2) = 1 := inv_mul_cancel₀ hn2
  have hL : 1 / (4 * (n - 2)) = (n - 2)⁻¹ / 4 := by rw [one_div, mul_inv]; ring
  have he' : 1 / (n - 2) = (n - 2)⁻¹ := one_div _
  have key : (n - 1 + 1 / (4 * (n - 2))) * (2 * Q) - (1 + (n - 1 - ni - nc)) =
      (ni + nc - 2 - M0 - M1) + (Sr + Ss) + 1 / (n - 2) * (M0 * M1 - (M0 * Sr + M1 * Ss) + SD) := by
    rw [hQ, hL, he']
    simp only [div_eq_mul_inv]
    linear_combination
      ((n - 2)⁻¹ * ((2 * n - 3)⁻¹ * (2 * n - 3) + 1) *
        ((n - 2 - M0) * (n - 2 - M1) + (n - 2 - M0) * Sr + (n - 2 - M1) * Ss + SD)) * hc +
      ((n - 2 - M0 - M1 + Sr + Ss) - 4 * (n - 1) * ((2 * n - 3)⁻¹) ^ 2 *
        ((n - 2 - M0) * (n - 2 - M1) + (n - 2 - M0) * Sr + (n - 2 - M1) * Ss + SD)) * he
  linarith

/-- **Lemma 2.1 for one window vector**: with `κ = 1 / (N − 2)`, the localized functional is at
most `L_N C(d) − ∑_E d`. -/
theorem Placement.term_bound [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : Placement G spec A₀ A₁) (hwf : spec.wf = true) {d : V → V → ℝ}
    (hd : IsPseudometric d) (hadj : G.Adj A₀ A₁) (h1 : d A₀ A₁ = 1)
    (hmax : ∀ u v, G.Adj u v → d u v ≤ 1) (t : WinMixTerm)
    (hN : 3 ≤ G.edgeFinset.card)
    (hM0 : (t.m0_2 : ℝ) / 2 ≤ (G.edgeFinset.card : ℝ) - 2)
    (hM1 : (t.m1_2 spec.nw : ℝ) / 2 ≤ (G.edgeFinset.card : ℝ) - 2) :
    evalTermF spec t (1 / ((G.edgeFinset.card : ℝ) - 2)) (P.r d) (P.s d) (P.D d) ≤
      oddCycleBound G.edgeFinset.card * Cq d - edgeSum G d := by
  have hn3 : (3 : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hN
  have hprob := P.lamW_prob t (G.edgeFinset.card : ℝ) hn3 hM0 hM1
  have hQ := P.lamW_quad hd h1 t (G.edgeFinset.card : ℝ)
  have hCq := le_Cq d hprob
  have hLN0 : 0 ≤ oddCycleBound G.edgeFinset.card := by
    unfold oddCycleBound
    have : 0 < 4 * ((G.edgeFinset.card : ℝ) - 2) := by linarith
    have : 0 ≤ 1 / (4 * ((G.edgeFinset.card : ℝ) - 2)) := by positivity
    linarith
  have hup := mul_le_mul_of_nonneg_left hCq hLN0
  unfold oddCycleBound at hup
  have hE := P.edgeSum_le hwf hd hadj h1 hmax
  have hsplit0 : ∑ i ∈ range spec.nw, ((getN t.ell2 i : ℝ) / 2) * (P.r d i + P.s d i) =
      P.wSr d t + P.wSs d t := by
    unfold Placement.wSr Placement.wSs
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsplit1 : ∑ i ∈ range spec.nw, ((getN t.ell2 i : ℝ) / 2) *
      (((t.m0_2 : ℝ) / 2) * P.r d i + ((t.m1_2 spec.nw : ℝ) / 2) * P.s d i) =
      (t.m0_2 : ℝ) / 2 * P.wSr d t + (t.m1_2 spec.nw : ℝ) / 2 * P.wSs d t := by
    unfold Placement.wSr Placement.wSs
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hA0 : termA0 spec t (P.r d) (P.s d) (P.D d) =
      ((spec.inner.length : ℝ) + (spec.coord.length : ℝ) - 2 - (t.m0_2 : ℝ) / 2 -
          (t.m1_2 spec.nw : ℝ) / 2) + (P.wSr d t + P.wSs d t) -
        (spec.inner.map fun e => P.D d e.1 e.2).sum -
        (spec.coord.map fun c => if c.2 = 0 then P.r d c.1 else P.s d c.1).sum := by
    unfold termA0; rw [hsplit0]
  have hA1 : termA1 spec t (P.r d) (P.s d) (P.D d) =
      (t.m0_2 : ℝ) / 2 * ((t.m1_2 spec.nw : ℝ) / 2) -
        ((t.m0_2 : ℝ) / 2 * P.wSr d t + (t.m1_2 spec.nw : ℝ) / 2 * P.wSs d t) + P.wSD d t := by
    unfold termA1; rw [hsplit1]; rfl
  unfold evalTermF oddCycleBound
  rw [hA0, hA1]
  exact core_alg _ _ _ _ _ _ _ _ _ _ _ _ _ hn3 hQ hup hE

/-! ## The localization bound -/

/-- **Localization (Lemma 2.1 with Lemma 1.1)**: if the localized functional of a valid mixture is
nonnegative at `κ = 1 / (N − 2)`, then `∑_E d ≤ L_N C(d)`. -/
theorem Placement.localization_bound [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : Placement G spec A₀ A₁) (hwf : spec.wf = true)
    {d : V → V → ℝ} (hd : IsPseudometric d) (hadj : G.Adj A₀ A₁) (h1 : d A₀ A₁ = 1)
    (hmax : ∀ u v, G.Adj u v → d u v ≤ 1) {mix : WinMix} (hmix : mix.valid spec = true)
    (hN : spec.k1Den + 2 ≤ G.edgeFinset.card)
    (hF : 0 ≤ evalMixF spec mix (1 / ((G.edgeFinset.card : ℝ) - 2)) (P.r d) (P.s d) (P.D d)) :
    edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  unfold WinMix.valid at hmix
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hmix
  obtain ⟨⟨⟨hK, hdTh⟩, hsum⟩, hterms⟩ := hmix
  have hN3 : 3 ≤ G.edgeFinset.card := by omega
  have hKN : (spec.k1Den : ℝ) ≤ (G.edgeFinset.card : ℝ) - 2 := by
    have : ((spec.k1Den + 2 : ℕ) : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hN
    push_cast at this; linarith
  have hterm : ∀ t ∈ mix.terms,
      evalTermF spec t (1 / ((G.edgeFinset.card : ℝ) - 2)) (P.r d) (P.s d) (P.D d) ≤
        oddCycleBound G.edgeFinset.card * Cq d - edgeSum G d := by
    intro t ht
    obtain ⟨⟨hm0, _⟩, hm1⟩ := hterms t ht
    refine P.term_bound hwf hd hadj h1 hmax t hN3 ?_ ?_
    · have : (t.m0_2 : ℝ) ≤ 2 * (spec.k1Den : ℝ) := by exact_mod_cast hm0
      linarith
    · have : (t.m1_2 spec.nw : ℝ) ≤ 2 * (spec.k1Den : ℝ) := by exact_mod_cast hm1
      linarith
  have hdTh' : (0 : ℝ) < mix.dTh := by exact_mod_cast hdTh
  have hθ : (mix.terms.map fun t => (t.thNum : ℝ) / (mix.dTh : ℝ)).sum = 1 := by
    have hs : (mix.terms.map fun t => (t.thNum : ℝ)).sum = (mix.dTh : ℝ) := by
      rw [← hsum, Nat.cast_list_sum, List.map_map]; rfl
    have : (mix.terms.map fun t => (t.thNum : ℝ) / (mix.dTh : ℝ)).sum =
        (1 / (mix.dTh : ℝ)) * (mix.terms.map fun t => (t.thNum : ℝ)).sum := by
      rw [← lsum_map_mul_left]
      exact lsum_map_congr _ _ _ fun t _ => by ring
    rw [this, hs, one_div, inv_mul_cancel₀ (ne_of_gt hdTh')]
  have hgap : 0 ≤ (mix.terms.map fun t => ((t.thNum : ℝ) / (mix.dTh : ℝ)) *
      ((oddCycleBound G.edgeFinset.card * Cq d - edgeSum G d) -
        evalTermF spec t (1 / ((G.edgeFinset.card : ℝ) - 2)) (P.r d) (P.s d) (P.D d))).sum :=
    lsum_map_nonneg _ _ fun t ht =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) hdTh'.le) (sub_nonneg.mpr (hterm t ht))
  have hsplit : (mix.terms.map fun t => ((t.thNum : ℝ) / (mix.dTh : ℝ)) *
      ((oddCycleBound G.edgeFinset.card * Cq d - edgeSum G d) -
        evalTermF spec t (1 / ((G.edgeFinset.card : ℝ) - 2)) (P.r d) (P.s d) (P.D d))).sum =
      (oddCycleBound G.edgeFinset.card * Cq d - edgeSum G d) -
        evalMixF spec mix (1 / ((G.edgeFinset.card : ℝ) - 2)) (P.r d) (P.s d) (P.D d) := by
    unfold evalMixF
    have h1' := lsum_map_add mix.terms
      (fun t => (oddCycleBound G.edgeFinset.card * Cq d - edgeSum G d) *
        ((t.thNum : ℝ) / (mix.dTh : ℝ)))
      (fun t => (-1) * (((t.thNum : ℝ) / (mix.dTh : ℝ)) *
        evalTermF spec t (1 / ((G.edgeFinset.card : ℝ) - 2)) (P.r d) (P.s d) (P.D d)))
    rw [lsum_map_mul_left, lsum_map_mul_left, hθ] at h1'
    have e : (mix.terms.map fun t => ((t.thNum : ℝ) / (mix.dTh : ℝ)) *
        ((oddCycleBound G.edgeFinset.card * Cq d - edgeSum G d) -
          evalTermF spec t (1 / ((G.edgeFinset.card : ℝ) - 2)) (P.r d) (P.s d) (P.D d))).sum =
        (mix.terms.map fun t => (oddCycleBound G.edgeFinset.card * Cq d - edgeSum G d) *
          ((t.thNum : ℝ) / (mix.dTh : ℝ)) + (-1) * (((t.thNum : ℝ) / (mix.dTh : ℝ)) *
            evalTermF spec t (1 / ((G.edgeFinset.card : ℝ) - 2)) (P.r d) (P.s d) (P.D d))).sum :=
      lsum_map_congr _ _ _ fun t _ => by ring
    rw [e, h1']
    ring
  linarith

end CapsetPaper.PartII.OddCycle
