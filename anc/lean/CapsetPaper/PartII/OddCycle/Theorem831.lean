module

public import CapsetPaper.PartII.OddCycle.CaseI
public import CapsetPaper.PartII.OddCycle.CaseII
public import CapsetPaper.PartII.OddCycle.K3K2
public import CapsetPaper.PartII.Iso

/-!
# Theorem 8.31 (`gr:thm:degtwo`)

`oddCycle_bound_main : Theorem_8_31`.  For a longest edge `uv` with Ptolemy on the quadruples through it,
scale `d(u, v) = 1`; a far vertex gives the bound at once (`far_bound`); otherwise the edge lies on an
odd cycle (Case I), or an odd cycle meets it in one vertex (Case IIa) or in none (Case IIi; a chord
of an odd cycle lies on an odd cycle, `OddCyc.chord`).  The only graph where Case IIi with a
triangle and `N = 4` occurs is `K₃ ⊔ K₂` with isolated vertices (`iso_of_tri`), where every
Ptolemaic `d` satisfies the bound by the box certificates (`k3k2_bound`).
-/

@[expose] public section

namespace CapsetPaper.PartII.OddCycle

open Finset CapsetPaper CapsetPaper.PartII

variable {V : Type}

/-! ## Local copies of three facts on `κ` and `C(d)` -/

/-- A bound on a class of pseudometrics bounds `κ` over the class. -/
theorem kappaOver_le_of [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cls : (V → V → ℝ) → Prop) (hcls : ∀ d, cls d → IsPseudometric d) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ d, cls d → edgeSum G d ≤ B * Cq d) : kappaOver G cls ≤ B := by
  unfold kappaOver
  rcases Set.eq_empty_or_nonempty
      {r : ℝ | ∃ d : V → V → ℝ, cls d ∧ d ≠ 0 ∧ r = edgeSum G d / Cq d} with he | hne
  · rw [he, Real.sSup_empty]; exact hB0
  · refine csSup_le hne ?_
    rintro _ ⟨d, hd, hne', rfl⟩
    have hpm := hcls d hd
    have hCpos : 0 < Cq d := by
      obtain ⟨u, hu⟩ := Function.ne_iff.1 hne'
      obtain ⟨v, hv⟩ := Function.ne_iff.1 hu
      have h0 := hpm.nonneg u v
      have h1 := dist_le_Cq hpm u v
      simp only [Pi.zero_apply] at hv
      exact lt_of_lt_of_le (lt_of_le_of_ne h0 (Ne.symm hv)) h1
    rw [div_le_iff₀ hCpos]
    exact hB d hd

theorem Cq_le_of_forall' [Fintype V] [Nonempty V] {d : V → V → ℝ} {B : ℝ}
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

/-- `C(d|_p) ≤ C(d)`. -/
theorem Cq_restrict_le' [Fintype V] (p : V → Prop) [DecidablePred p] {d : V → V → ℝ}
    (hd : IsPseudometric d) : Cq (fun a b : {v // p v} => d a b) ≤ Cq d := by
  classical
  rcases isEmpty_or_nonempty {v // p v} with hS | hS
  · have : probVec {v // p v} = ∅ := by
      ext w; simp [probVec]
    unfold Cq
    rw [this, Set.image_empty, Real.sSup_empty, mul_zero]
    exact Cq_nonneg hd.nonneg
  refine Cq_le_of_forall' fun w hw => ?_
  let w' : V → ℝ := fun v => if h : p v then w ⟨v, h⟩ else 0
  have hsum : ∀ f : V → ℝ, (∀ v, ¬ p v → f v = 0) → ∑ v, f v = ∑ a : {v // p v}, f a := by
    intro f hf
    rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rfl
    · exact hf v h
  have hw' : w' ∈ probVec V := by
    refine ⟨fun v => ?_, ?_⟩
    · simp only [w']; split_ifs <;> simp [hw.1]
    · rw [← hw.2, hsum w' (fun v hv => by simp [w', hv])]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [w', v.2]
  have h := le_Cq d hw'
  have e : ∑ u, ∑ v, w' u * w' v * d u v =
      ∑ a : {v // p v}, ∑ b : {v // p v}, w a * w b * d a b := by
    rw [hsum _ (fun u hu => by
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [w', hu])]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsum _ (fun v hv => by simp [w', hv])]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [w', a.2, b.2]
  rw [e] at h
  exact h

/-- `∑_E d` on the graph induced on the non-isolated vertices. -/
theorem edgeSum_induce_nonIsolated [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidablePred (· ∈ nonIsolated G)] [DecidableRel (G.induce (nonIsolated G)).Adj]
    (d : V → V → ℝ) :
    edgeSum (G.induce (nonIsolated G)) (fun a b => d a b) = edgeSum G d := by
  have hmap : (G.induce (nonIsolated G)).edgeFinset.map
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ = G.edgeFinset := by
    ext e
    simp only [Finset.mem_map, SimpleGraph.mem_edgeFinset, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | h a b => simpa using he'
    · intro he
      induction e using Sym2.ind with
      | h a b =>
        refine ⟨s(⟨a, b, he⟩, ⟨b, a, he.symm⟩), ?_, rfl⟩
        simpa using he
  unfold edgeSum
  rw [← hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | h a b => rfl

theorem edgeSum_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeSum G (fun _ _ => (1 : ℝ)) = G.edgeFinset.card := by
  unfold edgeSum
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | h a b => simp

/-! ## `K₃ ⊔ K₂` -/

/-- **`K₃ ⊔ K₂` with isolated vertices**: every Ptolemaic pseudometric satisfies the bound. -/
theorem k3k2_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : G.induce (nonIsolated G) ≃g graphK3K2) {d : V → V → ℝ} (hd : IsPseudometric d)
    (hP : IsPtolemaic d) : edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  classical
  let ψ := φ.symm
  have hE : edgeSum G d = edgeSum graphK3K2 (fun i j => d (ψ i) (ψ j)) := by
    rw [← edgeSum_induce_nonIsolated G d]
    exact (edgeSum_iso ψ (fun a b : nonIsolated G => d a b)).symm
  have hcard : (G.edgeFinset.card : ℝ) = 4 := by
    rw [← edgeSum_one, ← edgeSum_induce_nonIsolated G (fun _ _ => (1 : ℝ)),
      ← edgeSum_iso ψ (fun _ _ : nonIsolated G => (1 : ℝ)), edgeSum_one]
    norm_num [show graphK3K2.edgeFinset.card = 4 by decide]
  have hb := k3k2_ptolemaic_bound (fun i j => d (ψ i) (ψ j)) (hd.comp _) (hP.comp _)
  have hC : Cq (fun i j => d (ψ i) (ψ j)) = Cq (fun a b : nonIsolated G => d a b) :=
    Cq_equiv ψ.toEquiv (fun a b : nonIsolated G => d a b)
  have hR := Cq_restrict_le' (· ∈ nonIsolated G) hd
  have hL : oddCycleBound G.edgeFinset.card = 25 / 8 := by
    unfold oddCycleBound; rw [hcard]; norm_num
  rw [hE, hL]
  rw [hC] at hb
  calc edgeSum graphK3K2 (fun i j => d (ψ i) (ψ j)) ≤ 25 / 8 * Cq (fun a b : nonIsolated G => d a b) := hb
    _ ≤ 25 / 8 * Cq d := mul_le_mul_of_nonneg_left hR (by norm_num)

/-- A triangle and a disjoint edge with `N = 4` make `G` a `K₃ ⊔ K₂` with isolated vertices. -/
theorem iso_of_tri [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : OddCyc G) (hn : C.n = 3) {a b : V} (hab : G.Adj a b) (ha : ¬ C.Mem a) (hb : ¬ C.Mem b)
    (hN : G.edgeFinset.card = 4) : Nonempty (G.induce (nonIsolated G) ≃g graphK3K2) := by
  classical
  obtain ⟨x0, hx0⟩ : ∃ x, x = C.f 0 := ⟨_, rfl⟩
  obtain ⟨x1, hx1⟩ : ∃ x, x = C.f 1 := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x, x = C.f 2 := ⟨_, rfl⟩
  have h01 : x0 ≠ x1 := by rw [hx0, hx1]; exact C.ne' (by omega) (by omega) (by omega)
  have h02 : x0 ≠ x2 := by rw [hx0, hx2]; exact C.ne' (by omega) (by omega) (by omega)
  have h12 : x1 ≠ x2 := by rw [hx1, hx2]; exact C.ne' (by omega) (by omega) (by omega)
  have ha0 : a ≠ x0 := fun h => ha ⟨0, by rw [← hx0, h]⟩
  have ha1 : a ≠ x1 := fun h => ha ⟨1, by rw [← hx1, h]⟩
  have ha2 : a ≠ x2 := fun h => ha ⟨2, by rw [← hx2, h]⟩
  have hb0 : b ≠ x0 := fun h => hb ⟨0, by rw [← hx0, h]⟩
  have hb1 : b ≠ x1 := fun h => hb ⟨1, by rw [← hx1, h]⟩
  have hb2 : b ≠ x2 := fun h => hb ⟨2, by rw [← hx2, h]⟩
  have hab' : a ≠ b := hab.ne
  have e01 : G.Adj x0 x1 := by
    have := C.adj 0; rw [zero_add] at this; rw [hx0, hx1]; exact this
  have e12 : G.Adj x1 x2 := by
    have := C.adj 1; rw [show (1 : ℤ) + 1 = 2 by norm_num] at this; rw [hx1, hx2]; exact this
  have e02 : G.Adj x0 x2 := by
    have := C.adj 2
    rw [show (2 : ℤ) + 1 = 0 + C.n by omega, C.per] at this
    rw [hx0, hx2]; exact this.symm
  let E4 : Finset (Sym2 V) := {s(x0, x1), s(x1, x2), s(x0, x2), s(a, b)}
  have hsub : E4 ⊆ G.edgeFinset := by
    intro e he
    simp only [E4, Finset.mem_insert, Finset.mem_singleton] at he
    rw [SimpleGraph.mem_edgeFinset]
    rcases he with rfl | rfl | rfl | rfl
    · exact e01
    · exact e12
    · exact e02
    · exact hab
  have hcard4 : E4.card = 4 := by
    simp only [E4]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h
      simp [ha0.symm, hb0.symm] at h
    · intro h
      simp [h12, h01.symm, ha1.symm, hb1.symm] at h
    · intro h
      simp [h01, h02, h12, h01.symm, ha0.symm, hb0.symm] at h
  have hE : E4 = G.edgeFinset := Finset.eq_of_subset_of_card_le hsub (by rw [hN, hcard4])
  have hadj : ∀ p q, G.Adj p q ↔ s(p, q) ∈ E4 := fun p q => by
    rw [hE, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  let g : Fin 5 → V := ![x0, x1, x2, a, b]
  have hg : ∀ i j : Fin 5, G.Adj (g i) (g j) ↔ graphK3K2.Adj i j := by
    have hK : ∀ i j : Fin 5, graphK3K2.Adj i j ↔
        (i, j) ∈ [((0 : Fin 5), (1 : Fin 5)), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1), (3, 4), (4, 3)] := by
      decide
    intro i j
    rw [hK, hadj]
    fin_cases i <;> fin_cases j <;>
      simp [g, E4, h01, h02, h12, h01.symm, h02.symm, h12.symm, ha0, ha1, ha2, hb0, hb1,
        hb2, ha0.symm, ha1.symm, ha2.symm, hb0.symm, hb1.symm, hb2.symm, hab', hab'.symm]
  have hmem : ∀ i, g i ∈ nonIsolated G := by
    intro i
    fin_cases i
    · exact ⟨x1, e01⟩
    · exact ⟨x0, e01.symm⟩
    · exact ⟨x0, e02.symm⟩
    · exact ⟨b, hab⟩
    · exact ⟨a, hab.symm⟩
  have hinj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; simp [g, h01, h02, h12, h01.symm, h02.symm, h12.symm, ha0, ha1, ha2, hb0, hb1,
          hb2, ha0.symm, ha1.symm, ha2.symm, hb0.symm, hb1.symm, hb2.symm, hab', hab'.symm] at hij)
  have hsurj : ∀ v ∈ nonIsolated G, ∃ i, g i = v := by
    rintro v ⟨w, hw⟩
    rw [hadj] at hw
    simp only [E4, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hw
    rcases hw with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) |
      (⟨h, _⟩ | ⟨h, _⟩)
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
    · exact ⟨0, h.symm⟩
    · exact ⟨2, h.symm⟩
    · exact ⟨3, h.symm⟩
    · exact ⟨4, h.symm⟩
  let e : Fin 5 ≃ nonIsolated G := Equiv.ofBijective (fun i => ⟨g i, hmem i⟩)
    ⟨fun i j h => hinj (congrArg Subtype.val h), fun ⟨v, hv⟩ => by
      obtain ⟨i, hi⟩ := hsurj v hv
      exact ⟨i, Subtype.ext hi⟩⟩
  let ι : graphK3K2 ≃g G.induce (nonIsolated G) :=
    { toEquiv := e
      map_rel_iff' := fun {i j} => by
        show G.Adj (g i) (g j) ↔ graphK3K2.Adj i j
        exact hg i j }
  exact ⟨ι.symm⟩

/-! ## Assembly -/

theorem FramePtolemy.smul {d : V → V → ℝ} {u v : V} (h : FramePtolemy d u v) (c : ℝ) :
    FramePtolemy (fun a b => c * d a b) u v := by
  intro x y
  obtain ⟨p1, p2, p3⟩ := h x y
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  refine ⟨?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left p1 hc2
    show c * d u v * (c * d x y) ≤ c * d u x * (c * d v y) + c * d u y * (c * d v x)
    nlinarith
  · have := mul_le_mul_of_nonneg_left p2 hc2
    show c * d u x * (c * d v y) ≤ c * d u v * (c * d x y) + c * d u y * (c * d v x)
    nlinarith
  · have := mul_le_mul_of_nonneg_left p3 hc2
    show c * d u y * (c * d v x) ≤ c * d u v * (c * d x y) + c * d u x * (c * d v y)
    nlinarith

theorem framePtolemy_of_ptolemaic {d : V → V → ℝ} (hd : IsPseudometric d) (hP : IsPtolemaic d)
    (u v : V) : FramePtolemy d u v := by
  intro x y
  refine ⟨hP u v x y, ?_, ?_⟩
  · have := hP u x v y; rwa [hd.symm x v] at this
  · have := hP u y v x; rwa [hd.symm y x, hd.symm y v] at this

section

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The bound for a normalized longest edge `uv` with Ptolemy on the frame. -/
theorem bound_normalized (C₀ : OddCyc G) {d : V → V → ℝ} (hd : IsPseudometric d) {u v : V}
    (huv : G.Adj u v) (h1 : d u v = 1) (hmax : ∀ a b, G.Adj a b → d a b ≤ 1)
    (hP : FramePtolemy d u v)
    (hK : ∀ C : OddCyc G, C.n = 3 → ¬ C.Mem u → ¬ C.Mem v → G.edgeFinset.card ≠ 4) :
    edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  have hN3 : 3 ≤ G.edgeFinset.card := le_trans C₀.three_le C₀.n_le_card
  by_cases hfar : ∃ x, 2 ≤ d x u + d x v
  · obtain ⟨x, hx⟩ := hfar
    exact far_bound hd h1 hmax hx hN3
  · have hnear : ∀ x, d x u + d x v ≤ 2 := fun x => by
      by_contra h
      exact hfar ⟨x, le_of_lt (not_le.mp h)⟩
    have F : Frame G d u v := ⟨hd, huv, h1, hmax, hP, hnear⟩
    by_cases hon : OnOddCycle G u v
    · obtain ⟨C, h0, h1'⟩ := hon
      exact caseI F C h0 h1'
    · have hnot : ¬ (C₀.Mem u ∧ C₀.Mem v) := fun ⟨hu, hv⟩ => hon (C₀.chord huv hu hv)
      by_cases hu : C₀.Mem u
      · have hv : ¬ C₀.Mem v := fun hv => hnot ⟨hu, hv⟩
        obtain ⟨i, hi⟩ := hu
        exact caseIIa F.swap (C₀.rot i) (by rw [OddCyc.rot_f, zero_add, hi])
          (fun ⟨k, hk⟩ => hv ⟨k + i, hk⟩)
      · by_cases hv : C₀.Mem v
        · obtain ⟨i, hi⟩ := hv
          exact caseIIa F (C₀.rot i) (by rw [OddCyc.rot_f, zero_add, hi])
            (fun ⟨k, hk⟩ => hu ⟨k + i, hk⟩)
        · exact caseIIi F C₀ hu hv (fun h3 => hK C₀ h3 hu hv)

/-- The bound for a longest edge `uv` with Ptolemy on the frame. -/
theorem bound_longest (C₀ : OddCyc G) {d : V → V → ℝ} (hd : IsPseudometric d) {u v : V}
    (huv : G.Adj u v) (hmax : ∀ a b, G.Adj a b → d a b ≤ d u v) (hP : FramePtolemy d u v)
    (hK : ∀ C : OddCyc G, C.n = 3 → ¬ C.Mem u → ¬ C.Mem v → G.edgeFinset.card ≠ 4) :
    edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
  have hN3 : 3 ≤ G.edgeFinset.card := le_trans C₀.three_le C₀.n_le_card
  have hL0 := oddCycleBound_nonneg _ hN3
  rcases eq_or_lt_of_le (hd.nonneg u v) with ht | ht
  · have hE : edgeSum G d ≤ 0 := by
      unfold edgeSum
      refine Finset.sum_nonpos fun e he => ?_
      induction e using Sym2.ind with
      | h a b =>
        simp only [Sym2.lift_mk]
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        linarith [hmax a b he, hmax b a he.symm]
    linarith [mul_nonneg hL0 (Cq_nonneg hd.nonneg)]
  · set t := d u v with htdef
    have hc : 0 ≤ 1 / t := le_of_lt (one_div_pos.mpr ht)
    have hd' : IsPseudometric (fun a b => 1 / t * d a b) :=
      ⟨fun a => by simp [hd.self_eq_zero], fun a b => by rw [hd.symm],
        fun a b c => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hd.triangle a b c) hc⟩
    have h1' : 1 / t * d u v = 1 := one_div_mul_cancel (ne_of_gt ht)
    have hmax' : ∀ a b, G.Adj a b → 1 / t * d a b ≤ 1 := fun a b h => by
      calc 1 / t * d a b ≤ 1 / t * t := mul_le_mul_of_nonneg_left (hmax a b h) hc
        _ = 1 := one_div_mul_cancel (ne_of_gt ht)
    have key := bound_normalized C₀ hd' huv h1' hmax' (hP.smul (1 / t)) hK
    rw [Box.edgeSum_smul, Box.Cq_smul _ hc] at key
    have : edgeSum G d = t * (1 / t * edgeSum G d) := by
      rw [← mul_assoc, mul_one_div_cancel (ne_of_gt ht), one_mul]
    rw [this]
    calc t * (1 / t * edgeSum G d) ≤ t * (oddCycleBound G.edgeFinset.card * (1 / t * Cq d)) :=
          mul_le_mul_of_nonneg_left key (le_of_lt ht)
      _ = oddCycleBound G.edgeFinset.card * Cq d := by
        rw [mul_left_comm, ← mul_assoc t, mul_one_div_cancel (ne_of_gt ht), one_mul]

end

/-- **Theorem 8.31.** -/
theorem oddCycle_bound_main : Theorem_8_31 := by
  intro V _ _ G _ hodd
  obtain ⟨u₀, c, hc, hlen⟩ := hodd
  obtain ⟨C₀, -, -⟩ := OddCyc.exists_of_walk c hc hlen
  have hN3 : 3 ≤ G.edgeFinset.card := le_trans C₀.three_le C₀.n_le_card
  have h3 : ¬ Nonempty (G.induce (nonIsolated G) ≃g graphK3K2) →
      ∀ d : V → V → ℝ, IsLongestEdgePtolemaic G d →
        edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
    intro hnot d ⟨hd, a, b, hab, hmax, hP⟩
    exact bound_longest C₀ hd hab hmax hP
      (fun C hn ha hb hN4 => hnot (iso_of_tri C hn hab ha hb hN4))
  have h1 : ∀ d : V → V → ℝ, IsPseudometric d → IsPtolemaic d →
      edgeSum G d ≤ oddCycleBound G.edgeFinset.card * Cq d := by
    intro d hd hP
    by_cases hiso : Nonempty (G.induce (nonIsolated G) ≃g graphK3K2)
    · obtain ⟨φ⟩ := hiso
      classical
      exact k3k2_bound G φ hd hP
    · classical
      have hne : (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).Nonempty :=
        ⟨(C₀.f 0, C₀.f 1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; simpa using C₀.adj 0⟩
      obtain ⟨⟨a, b⟩, hab, hmax⟩ := Finset.exists_max_image _ (fun p : V × V => d p.1 p.2) hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
      refine h3 hiso d ⟨hd, a, b, hab, fun x y hxy => ?_, framePtolemy_of_ptolemaic hd hP a b⟩
      exact hmax (x, y) (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hxy)
  refine ⟨h1, ?_, h3⟩
  exact kappaOver_le_of G _ (fun d hd => hd.1) (oddCycleBound_nonneg _ hN3)
    (fun d hd => h1 d hd.1 hd.2)

end CapsetPaper.PartII.OddCycle
