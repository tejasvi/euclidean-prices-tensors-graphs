module

public import CapsetPaper.PartII.Box.CSound
public import CapsetPaper.Metric.Proof.Ptolemy
public import CapsetPaper.Metric.Proof.CAT0Basic

/-!
# Assembling CAT(0) certificate files

* `catRows_of_cat0`: configurations in CAT(0) spaces induce pseudometrics of the class `CatRows`
  ( `cat0_Ptolemaic`, `cat0_bergNikolaev`, `cat0_book_row`).
* `CatRows.comp`, `CatRows.scale`: the class is closed under relabelling and positive scaling.
* `fileC_chains`: the symmetry chains of a file are discharged by relabelling with an automorphism
  (from a checked list) that fixes the normalized pair and sorts the chain values.
* `graphC_bound_of_files`: edge orbits and normalization, as `graph_bound_of_files`.
-/

@[expose] public section

namespace CapsetPaper.PartII.Box

open Census

variable {n : ℕ}

theorem CatRows.comp {m : ℕ} {d : Fin n → Fin n → ℝ} (h : CatRows d) (f : Fin m → Fin n) :
    CatRows (fun x y => d (f x) (f y)) :=
  ⟨h.pm.comp f, h.pt.comp f, fun _ _ _ _ => h.bn _ _ _ _,
    fun _ _ _ _ t m1 m2 ht0 ht1 hm1 hm2 => h.book _ _ _ _ t m1 m2 ht0 ht1 hm1 hm2⟩

theorem CatRows.scale {d : Fin n → Fin n → ℝ} (h : CatRows d) {c : ℝ} (hc : 0 < c) :
    CatRows (fun x y => c * d x y) := by
  refine ⟨⟨fun x => by simp [h.pm.self_eq_zero], fun x y => by rw [h.pm.symm],
    fun x y z => by nlinarith [h.pm.triangle x y z]⟩, fun a b c' e => ?_, fun x y z w => ?_,
    fun a b c₁ c₂ t m1 m2 ht0 ht1 hm1 hm2 => ?_⟩
  · have := mul_le_mul_of_nonneg_left (h.pt a b c' e) (le_of_lt (mul_pos hc hc))
    nlinarith [this]
  · have := mul_le_mul_of_nonneg_left (h.bn x y z w) (le_of_lt (mul_pos hc hc))
    nlinarith [this]
  · have hb := h.book a b c₁ c₂ t (m1 / c) (m2 / c) ht0 ht1 (div_pos hm1 hc) (div_pos hm2 hc)
    have e1 : c * (((1 - t) * d c₁ a ^ 2 + t * d c₁ b ^ 2 - t * (1 - t) * d a b ^ 2 +
        (m1 / c) ^ 2) / (2 * (m1 / c))) = ((1 - t) * (c * d c₁ a) ^ 2 + t * (c * d c₁ b) ^ 2 -
        t * (1 - t) * (c * d a b) ^ 2 + m1 ^ 2) / (2 * m1) := by
      field_simp
    have e2 : c * (((1 - t) * d c₂ a ^ 2 + t * d c₂ b ^ 2 - t * (1 - t) * d a b ^ 2 +
        (m2 / c) ^ 2) / (2 * (m2 / c))) = ((1 - t) * (c * d c₂ a) ^ 2 + t * (c * d c₂ b) ^ 2 -
        t * (1 - t) * (c * d a b) ^ 2 + m2 ^ 2) / (2 * m2) := by
      field_simp
    have := mul_le_mul_of_nonneg_left hb hc.le
    rw [mul_add, e1, e2] at this
    exact this

/-- Configurations in CAT(0) spaces induce pseudometrics of the class `CatRows`. -/
theorem catRows_of_cat0 {Y : Type*} [MetricSpace Y] (hY : Geom.IsCAT0 Y) (x : Fin n → Y) :
    CatRows (fun u v => dist (x u) (x v)) where
  pm := ⟨fun _ => dist_self _, fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩
  pt := fun a b c e => Geom.cat0_Ptolemaic Y hY (x a) (x b) (x c) (x e)
  bn := fun a b c e => Geom.cat0_bergNikolaev Y hY (x a) (x b) (x c) (x e)
  book := fun a b c c' t m1 m2 ht0 ht1 hm1 hm2 =>
    Geom.cat0_book_row Y hY (x a) (x b) (x c) (x c') t m1 m2 ht0 ht1 hm1 hm2

theorem dpair_iso (G : SimpleGraph (Fin n)) (adj : ℕ → ℕ → Bool)
    (hG : ∀ u v : Fin n, G.Adj u v ↔ adj u v = true) {τ : List ℕ} (h : autOK n adj τ = true)
    (d : Fin n → Fin n → ℝ) {a b : ℕ} (ha : a < n) (hb : b < n) :
    dpair n (fun x y => d (isoOfPerm G adj hG τ h x) (isoOfPerm G adj hG τ h y)) (a, b) =
      dpair n d (τ.getD a 0, τ.getD b 0) := by
  have ha' : τ.getD a 0 < n := autOK_lt h ⟨a, ha⟩
  have hb' : τ.getD b 0 < n := autOK_lt h ⟨b, hb⟩
  unfold dpair
  rw [dite_eq_left ⟨ha, hb⟩, dite_eq_left ⟨ha', hb'⟩]
  rfl

/-- **Symmetry chains**: a file theorem with chain hypotheses gives the theorem without them, given
automorphisms (fixing the normalized pair) that sort the chain values. -/
theorem fileC_chains (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (adj : ℕ → ℕ → Bool)
    (hG : ∀ u v : Fin n, G.Adj u v ↔ adj u v = true) (L : ℝ) (chains : List (ℕ × ℕ × ℕ))
    (r : ℕ × ℕ) (hr1 : r.1 < n) (hr2 : r.2 < n)
    (hfile : ∀ d : Fin n → Fin n → ℝ, CatRows d → ChainsHold chains d →
      d ⟨r.1, hr1⟩ ⟨r.2, hr2⟩ = 1 → (∀ u v, G.Adj u v → d u v ≤ 1) → edgeSum G d ≤ L * Cq d)
    (perms : List (List ℕ))
    (hperms : perms.all (fun τ => autOK n adj τ &&
      ((decide (τ.getD r.1 0 = r.1) && decide (τ.getD r.2 0 = r.2)) ||
        (decide (τ.getD r.1 0 = r.2) && decide (τ.getD r.2 0 = r.1)))) = true)
    (hchn : chains.all (fun t => decide (t.1 < n) && decide (t.2.1 < n) && decide (t.2.2 < n)) =
      true)
    (hsort : ∀ d : Fin n → Fin n → ℝ, ∃ τ ∈ perms, ∀ t ∈ chains,
      dpair n d (τ.getD t.1 0, τ.getD t.2.1 0) ≤ dpair n d (τ.getD t.1 0, τ.getD t.2.2 0)) :
    ∀ d : Fin n → Fin n → ℝ, CatRows d → d ⟨r.1, hr1⟩ ⟨r.2, hr2⟩ = 1 →
      (∀ u v, G.Adj u v → d u v ≤ 1) → edgeSum G d ≤ L * Cq d := by
  intro d hC h1 hcap
  obtain ⟨τ, hτ, hs⟩ := hsort d
  have hτ' := List.all_eq_true.1 hperms τ hτ
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hτ'
  obtain ⟨hauto, hfix⟩ := hτ'
  set φ := isoOfPerm G adj hG τ hauto with hφ
  have hC' : CatRows (fun x y => d (φ x) (φ y)) := hC.comp φ
  have hch' : ChainsHold chains (fun x y => d (φ x) (φ y)) := by
    intro t ht
    have := List.all_eq_true.1 hchn t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    rw [hφ, dpair_iso G adj hG hauto d h1 h2, dpair_iso G adj hG hauto d h1 h3]
    exact hs t ht
  have hn1 : d (φ ⟨r.1, hr1⟩) (φ ⟨r.2, hr2⟩) = 1 := by
    rcases hfix with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have f1 : φ ⟨r.1, hr1⟩ = ⟨r.1, hr1⟩ := Fin.ext (by rw [hφ, isoOfPerm_apply]; exact e1)
      have f2 : φ ⟨r.2, hr2⟩ = ⟨r.2, hr2⟩ := Fin.ext (by rw [hφ, isoOfPerm_apply]; exact e2)
      rw [f1, f2]; exact h1
    · have f1 : φ ⟨r.1, hr1⟩ = ⟨r.2, hr2⟩ := Fin.ext (by rw [hφ, isoOfPerm_apply]; exact e1)
      have f2 : φ ⟨r.2, hr2⟩ = ⟨r.1, hr1⟩ := Fin.ext (by rw [hφ, isoOfPerm_apply]; exact e2)
      rw [f1, f2, hC.pm.symm]; exact h1
  have hcap' : ∀ u v, G.Adj u v → d (φ u) (φ v) ≤ 1 := fun u v huv =>
    hcap _ _ (φ.map_adj_iff.2 huv)
  have key := hfile _ hC' hch' hn1 hcap'
  have e1 : edgeSum G (fun x y => d (φ x) (φ y)) = edgeSum G d := edgeSum_iso φ d
  have e2 : Cq (fun x y => d (φ x) (φ y)) = Cq d := Cq_equiv φ.toEquiv d
  rw [e1, e2] at key
  exact key

/-- Edge orbits and normalization for the class `CatRows`. -/
theorem graphC_bound_of_files (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : ℕ → ℕ → Bool) (hG : ∀ u v : Fin n, G.Adj u v ↔ adj u v = true) (L : ℝ) (hL : 0 ≤ L)
    (reps : List (ℕ × ℕ))
    (hfiles : ∀ j < reps.length, ∀ d : Fin n → Fin n → ℝ, CatRows d →
      ∀ a b : Fin n, (a : ℕ) = (reps.getD j (0, 0)).1 → (b : ℕ) = (reps.getD j (0, 0)).2 →
        d a b = 1 → (∀ u v, G.Adj u v → d u v ≤ 1) → edgeSum G d ≤ L * Cq d)
    (orbit : ℕ → ℕ × List ℕ) (horbit : orbitOK n adj reps orbit = true) :
    ∀ d : Fin n → Fin n → ℝ, CatRows d → edgeSum G d ≤ L * Cq d := by
  intro d hd
  refine bound_of_normalized G L hL CatRows (fun d c h hc => h.scale hc) (fun d h => h.pm) ?_ d hd
  have main : ∀ u v : Fin n, (u : ℕ) < v → G.Adj u v → ∀ d, CatRows d →
      d u v = 1 → (∀ a b, G.Adj a b → d a b ≤ 1) → edgeSum G d ≤ L * Cq d := by
    intro u v huv hadj d hC h1 hcap
    have hcheck := horbit
    unfold orbitOK at hcheck
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck u u.2 v v.2 with (h | h) | ⟨⟨hj, hσ⟩, hmap⟩
    · exact absurd huv h
    · exact absurd ((hG u v).1 hadj) (by simpa using h)
    set j := (orbit (pix n u v)).1
    set σl := (orbit (pix n u v)).2
    let φ := isoOfPerm G adj hG σl hσ
    let d' : Fin n → Fin n → ℝ := fun x y => d (φ.symm x) (φ.symm y)
    have hC' : CatRows d' := hC.comp _
    have hcap' : ∀ a b, G.Adj a b → d' a b ≤ 1 := fun a b hab =>
      hcap _ _ (φ.symm.map_adj_iff.2 hab)
    have hval : ∀ x y : Fin n, d' (φ x) (φ y) = d x y := fun x y => by simp [d']
    have hfin : edgeSum G d' ≤ L * Cq d' := by
      rcases hmap with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine hfiles j hj d' hC' (φ u) (φ v) ?_ ?_ ?_ hcap'
        · rw [isoOfPerm_apply]; exact ha
        · rw [isoOfPerm_apply]; exact hb
        · rw [hval]; exact h1
      · refine hfiles j hj d' hC' (φ v) (φ u) ?_ ?_ ?_ hcap'
        · rw [isoOfPerm_apply]; exact hb
        · rw [isoOfPerm_apply]; exact ha
        · rw [hval, hC.pm.symm]; exact h1
    have e1 : edgeSum G d' = edgeSum G d := edgeSum_iso φ.symm d
    have e2 : Cq d' = Cq d := by
      have := Cq_equiv φ.symm.toEquiv d
      simpa [d'] using this
    rw [e1, e2] at hfin
    exact hfin
  intro u v hadj d hP h1 hcap
  rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with h | h
  · exact main u v h hadj d hP h1 hcap
  · exact main v u h hadj.symm d hP (by rw [hP.pm.symm]; exact h1) hcap

end CapsetPaper.PartII.Box

end
