module

public import CapsetPaper.PartII.OddCycle.Region
public import CapsetPaper.PartII.OddCycle.Cycle

/-!
# Normalized frames, the far lemma, and windows on odd cycles (Theorem 8.31)

* `Frame G d A₀ A₁`: `A₀A₁` is an edge with `d(A₀, A₁) = 1`, every edge has length `≤ 1`, Ptolemy
  holds on the quadruples containing `A₀, A₁`, and every vertex is near (`σ_x ≤ 2`).
* `far_bound` (Section 2.2 of the proof): a vertex with `σ_x ≥ 2` gives `∑_E d ≤ L_N C(d)` at once.
* `win_bound`: a window of positions on an odd cycle, satisfying the sign constraints of a certified
  region, gives `∑_E d ≤ L_N C(d)`; `window_signs` derives the sign constraints from the signs of
  `η_y = ± δ_y` (`epAt`: the first sign change and the next sign).
-/

@[expose] public section

namespace CapsetPaper.PartII.OddCycle

open Finset CapsetPaper CapsetPaper.PartII

variable {V : Type} {G : SimpleGraph V}

/-! ## Frames -/

theorem FramePtolemy.swap {d : V → V → ℝ} (hd : IsPseudometric d) {A₀ A₁ : V}
    (h : FramePtolemy d A₀ A₁) : FramePtolemy d A₁ A₀ := by
  intro x y
  obtain ⟨p1, p2, p3⟩ := h x y
  rw [hd.symm A₁ A₀]
  refine ⟨?_, ?_, ?_⟩
  · linarith [mul_comm (d A₀ x) (d A₁ y), mul_comm (d A₀ y) (d A₁ x)]
  · linarith [mul_comm (d A₀ x) (d A₁ y), mul_comm (d A₀ y) (d A₁ x)]
  · linarith [mul_comm (d A₀ x) (d A₁ y), mul_comm (d A₀ y) (d A₁ x)]

/-- A normalized frame in the near region. -/
structure Frame (G : SimpleGraph V) (d : V → V → ℝ) (A₀ A₁ : V) : Prop where
  pm : IsPseudometric d
  adj : G.Adj A₀ A₁
  one : d A₀ A₁ = 1
  max : ∀ u v, G.Adj u v → d u v ≤ 1
  ptol : FramePtolemy d A₀ A₁
  near : ∀ x, d x A₀ + d x A₁ ≤ 2

theorem Frame.swap {d : V → V → ℝ} {A₀ A₁ : V} (F : Frame G d A₀ A₁) : Frame G d A₁ A₀ where
  pm := F.pm
  adj := F.adj.symm
  one := by rw [F.pm.symm]; exact F.one
  max := F.max
  ptol := F.ptol.swap F.pm
  near := fun x => by linarith [F.near x]

theorem Frame.ne {d : V → V → ℝ} {A₀ A₁ : V} (F : Frame G d A₀ A₁) : A₀ ≠ A₁ := F.adj.ne

/-! ## The far lemma -/

theorem edgeSum_le_card [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {d : V → V → ℝ}
    (hmax : ∀ u v, G.Adj u v → d u v ≤ 1) :
    edgeSum G d ≤ G.edgeFinset.card := by
  unfold edgeSum
  have h := Finset.sum_le_card_nsmul G.edgeFinset
    (fun e => Sym2.lift ⟨fun u v => (d u v + d v u) / 2, fun u v => by simp only [add_comm]⟩ e) 1
    (fun e he => by
      induction e using Sym2.ind with
      | h a b =>
        simp only [Sym2.lift_mk]
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        linarith [hmax a b he, hmax b a he.symm])
  rw [nsmul_eq_mul, mul_one] at h
  exact h

theorem sum_indicator_mul [Fintype V] [DecidableEq V] (a : V) (g : V → ℝ) :
    ∑ v, (if v = a then (1 : ℝ) else 0) * g v = g a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- `C(d) ≥ 4/9 (d(a,b) + d(a,x) + d(b,x))` (uniform weights on `a, b, x`). -/
theorem Cq_ge_three [Fintype V] [DecidableEq V] {d : V → V → ℝ} (hd : IsPseudometric d)
    (a b x : V) : 4 / 9 * (d a b + d a x + d b x) ≤ Cq d := by
  let w : V → ℝ := fun u =>
    ((if u = a then (1 : ℝ) else 0) + (if u = b then 1 else 0) + (if u = x then 1 else 0)) / 3
  have hsw : ∀ g : V → ℝ, ∑ v, w v * g v = (g a + g b + g x) / 3 := by
    intro g
    have e : ∀ v, w v * g v = ((if v = a then (1 : ℝ) else 0) * g v +
        (if v = b then (1 : ℝ) else 0) * g v + (if v = x then (1 : ℝ) else 0) * g v) / 3 :=
      fun v => by simp only [w]; ring
    rw [Finset.sum_congr rfl (fun v _ => e v), ← Finset.sum_div, Finset.sum_add_distrib,
      Finset.sum_add_distrib, sum_indicator_mul, sum_indicator_mul, sum_indicator_mul]
  have hw : w ∈ probVec V := by
    refine ⟨fun v => ?_, ?_⟩
    · show 0 ≤ ((if v = a then (1 : ℝ) else 0) + (if v = b then 1 else 0) +
        (if v = x then 1 else 0)) / 3
      apply div_nonneg _ (by norm_num)
      split_ifs <;> norm_num
    · have := hsw (fun _ => 1)
      simp only [mul_one] at this
      rw [this]; norm_num
  have hq : ∑ u, ∑ v, w u * w v * d u v = 2 / 9 * (d a b + d a x + d b x) := by
    have e : ∀ u, ∑ v, w u * w v * d u v = w u * ((d u a + d u b + d u x) / 3) := by
      intro u
      rw [← hsw (fun v => d u v), Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [Finset.sum_congr rfl (fun u _ => e u), hsw (fun u => (d u a + d u b + d u x) / 3)]
    simp only [hd.self_eq_zero]
    rw [hd.symm b a, hd.symm x a, hd.symm x b]
    ring
  have := le_Cq d hw
  rw [hq] at this
  linarith

/-- `N ≤ (4/3) L_N` for `N ≥ 3`. -/
theorem card_le_bound (N : ℕ) (hN : 3 ≤ N) : (N : ℝ) ≤ oddCycleBound N * (4 / 3) := by
  unfold oddCycleBound
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  set t : ℝ := (N : ℝ) - 2 with ht
  have htpos : 0 < t := by linarith
  have key : 0 ≤ t - 2 + 1 / t := by
    have := div_nonneg (sq_nonneg (t - 1)) (le_of_lt htpos)
    rwa [show (t - 1) ^ 2 / t = t - 2 + 1 / t by field_simp; ring] at this
  rw [show 1 / (4 * t) = 1 / 4 * (1 / t) by rw [one_div_mul_one_div]]
  nlinarith

theorem oddCycleBound_nonneg (N : ℕ) (hN : 3 ≤ N) : 0 ≤ oddCycleBound N := by
  unfold oddCycleBound
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have : 0 < 1 / (4 * ((N : ℝ) - 2)) := by apply div_pos one_pos; linarith
  linarith

/-- **Far lemma.** -/
theorem far_bound [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {d : V → V → ℝ}
    (hd : IsPseudometric d) {A₀ A₁ : V} (h1 : d A₀ A₁ = 1) (hmax : ∀ u v, G.Adj u v → d u v ≤ 1)
    {x : V} (hx : 2 ≤ d x A₀ + d x A₁) (hN : 3 ≤ G.edgeFinset.card) :
    edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  have hE := edgeSum_le_card hmax
  have hC := Cq_ge_three hd A₀ A₁ x
  rw [h1, hd.symm A₀ x, hd.symm A₁ x] at hC
  have hC' : 4 / 3 ≤ Cq d := by linarith
  have hL := card_le_bound _ hN
  have hL0 := oddCycleBound_nonneg _ hN
  calc edgeSum G d ≤ G.edgeFinset.card := hE
    _ ≤ oddCycleBound G.edgeFinset.card * (4 / 3) := hL
    _ ≤ oddCycleBound G.edgeFinset.card * Cq d := mul_le_mul_of_nonneg_left hC' hL0

/-! ## Windows on odd cycles -/

/-- `δ_y = d(f y, A₀) − d(f y, A₁)`. -/
noncomputable def dlt (C : OddCyc G) (d : V → V → ℝ) (A₀ A₁ : V) (y : ℤ) : ℝ :=
  d (C.f y) A₀ - d (C.f y) A₁

/-- `η_y = δ_y` at odd positions and `−δ_y` at even positions. -/
noncomputable def etaOf (δ : ℤ → ℝ) (y : ℤ) : ℝ := if y % 2 = 1 then δ y else -δ y

/-- A window placed on an odd cycle by positions. -/
def cycPlacement (C : OddCyc G) (spec : WinSpec) {A₀ A₁ : V} (pos : ℕ → ℤ)
    (hinj : ∀ i j, i < spec.nw → j < spec.nw → C.f (pos i) = C.f (pos j) → i = j)
    (h0 : ∀ i < spec.nw, C.f (pos i) ≠ A₀) (h1 : ∀ i < spec.nw, C.f (pos i) ≠ A₁)
    (hin : ∀ e ∈ spec.inner, ∀ (_ : e.1 < spec.nw) (_ : e.2 < spec.nw),
      G.Adj (C.f (pos e.1)) (C.f (pos e.2)))
    (hco : ∀ c ∈ spec.coord, ∀ (_ : c.1 < spec.nw),
      G.Adj (C.f (pos c.1)) (if c.2 = 0 then A₀ else A₁)) :
    Placement G spec A₀ A₁ where
  w := fun i => C.f (pos i)
  inj := fun i j h => Fin.ext (hinj i j i.2 j.2 h)
  ne0 := fun i => h0 i i.2
  ne1 := fun i => h1 i i.2
  inner_adj := fun e he h1' h2' => hin e he h1' h2'
  coord_adj := fun c hc h => hco c hc h

/-- **Window bound.** -/
theorem win_bound [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {d : V → V → ℝ} {A₀ A₁ : V}
    (F : Frame G d A₀ A₁) (C : OddCyc G) {spec : WinSpec} (R : RegionCert spec) (pos : ℕ → ℤ)
    (hspan : ∀ i j, i < spec.nw → j < spec.nw → i ≠ j →
      pos i ≠ pos j ∧ pos i < pos j + C.n ∧ pos j < pos i + C.n)
    (hav : ∀ i < spec.nw, C.f (pos i) ≠ A₀ ∧ C.f (pos i) ≠ A₁)
    (hin : ∀ e ∈ spec.inner, ∀ (_ : e.1 < spec.nw) (_ : e.2 < spec.nw),
      G.Adj (C.f (pos e.1)) (C.f (pos e.2)))
    (hco : ∀ c ∈ spec.coord, ∀ (_ : c.1 < spec.nw),
      G.Adj (C.f (pos c.1)) (if c.2 = 0 then A₀ else A₁))
    (hsg : ∀ i < spec.nw, (getZ R.sv i = 1 → 0 ≤ dlt C d A₀ A₁ (pos i)) ∧
      (getZ R.sv i = -1 → dlt C d A₀ A₁ (pos i) ≤ 0))
    (hN : spec.k1Den + 2 = G.edgeFinset.card ∨
      (R.free = true ∧ spec.k1Den + 2 ≤ G.edgeFinset.card)) :
    edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  have hinj : ∀ i j, i < spec.nw → j < spec.nw → C.f (pos i) = C.f (pos j) → i = j := by
    intro i j hi hj he
    by_contra hne
    obtain ⟨h1, h2, h3⟩ := hspan i j hi hj hne
    exact C.ne' h1 h2 h3 he
  let P := cycPlacement C spec pos hinj (fun i hi => (hav i hi).1) (fun i hi => (hav i hi).2) hin hco
  have hw : ∀ i < spec.nw, P.wN i = C.f (pos i) := fun i hi => by rw [P.wN_lt hi]; rfl
  refine P.region_bound R F.pm F.adj F.one F.max F.ptol F.near (fun i hi => ?_) hN
  rw [hw i hi]
  exact hsg i hi

/-! ## Signs from the first sign change -/

/-- The sign of `η_p` known from the first sign change `y` (`η > 0` on `[1, y]`, `η_{y+1} ≤ 0`)
and the next sign `sub` (`+1`: `η_{y+2} > 0`, `−1`: `η_{y+2} ≤ 0`). -/
def epAt (y sub p : ℤ) : ℤ :=
  if 1 ≤ p ∧ p ≤ y then 1 else if p = y + 1 then -1 else if p = y + 2 then sub else 0

theorem epAt_facts (η : ℤ → ℝ) (y sub : ℤ) (hpos : ∀ x, 1 ≤ x → x ≤ y → 0 < η x)
    (hneg : η (y + 1) ≤ 0) (hsub : (sub = 1 → 0 < η (y + 2)) ∧ (sub = -1 → η (y + 2) ≤ 0))
    (p : ℤ) : (epAt y sub p = 1 → 0 < η p) ∧ (epAt y sub p = -1 → η p ≤ 0) := by
  unfold epAt
  split_ifs with h1 h2 h3
  · exact ⟨fun _ => hpos p h1.1 h1.2, fun h => absurd h (by decide)⟩
  · subst h2; exact ⟨fun h => absurd h (by decide), fun _ => hneg⟩
  · subst h3; exact hsub
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

theorem window_signs (δ : ℤ → ℝ) (y sub : ℤ)
    (H : ∀ p : ℤ, (epAt y sub p = 1 → 0 < etaOf δ p) ∧ (epAt y sub p = -1 → etaOf δ p ≤ 0))
    (pos : ℕ → ℤ) (nw : ℕ) (sv : List ℤ) (ep pl : ℕ → ℤ)
    (hep : ∀ i < nw, epAt y sub (pos i) = ep i) (hpl : ∀ i < nw, pos i % 2 = pl i)
    (hsv : ∀ i < nw, getZ sv i ≠ 0 → getZ sv i = ep i * (if pl i = 1 then 1 else -1)) :
    ∀ i < nw, (getZ sv i = 1 → 0 ≤ δ (pos i)) ∧ (getZ sv i = -1 → δ (pos i) ≤ 0) := by
  intro i hi
  have Hp := (H (pos i)).1
  have Hn := (H (pos i)).2
  rw [hep i hi] at Hp Hn
  unfold etaOf at Hp Hn
  rw [hpl i hi] at Hp Hn
  have hs := hsv i hi
  constructor
  · intro h1
    have e := hs (by rw [h1]; decide)
    rw [h1] at e
    by_cases hp1 : pl i = 1
    · rw [ite_eq_left hp1, mul_one] at e
      rw [ite_eq_left hp1] at Hp
      exact le_of_lt (Hp e.symm)
    · rw [ite_eq_right hp1] at e Hn
      have : ep i = -1 := by omega
      linarith [Hn this]
  · intro h1
    have e := hs (by rw [h1]; decide)
    rw [h1] at e
    by_cases hp1 : pl i = 1
    · rw [ite_eq_left hp1, mul_one] at e
      rw [ite_eq_left hp1] at Hn
      exact Hn e.symm
    · rw [ite_eq_right hp1] at e Hp
      have : ep i = 1 := by omega
      linarith [Hp this]

/-! ## Adjacency of windows -/

theorem hin_path (C : OddCyc G) {spec : WinSpec} (pos : ℕ → ℤ)
    (h : ∀ e ∈ spec.inner, pos e.2 = pos e.1 + 1 ∨ pos e.1 = pos e.2 + 1) :
    ∀ e ∈ spec.inner, ∀ (_ : e.1 < spec.nw) (_ : e.2 < spec.nw),
      G.Adj (C.f (pos e.1)) (C.f (pos e.2)) := by
  intro e he _ _
  rcases h e he with h' | h'
  · rw [h']; exact C.adj _
  · rw [h']; exact C.adj' _

end CapsetPaper.PartII.OddCycle
