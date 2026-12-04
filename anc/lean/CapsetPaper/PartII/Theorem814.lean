module

public import CapsetPaper.PartII.Lemma89
public import CapsetPaper.PartII.Iso

/-!
# Theorem 8.15: the exact data

For `G = K₁ ∨ (K₄ ⊔ K₂)` and the configuration in `T₄ × T₃`:
* `dist_config` — the distance table (`720, 650, 485, 723, 952`);
* `edgeSum_config` — `∑_E d = 9766`;
* `Cq_config` — `C(d) = 8356035/7237` (the stationary vector `λ*` and an exact `LDLᵀ`
  certificate for `v* J − D`, computed by `tools/gen/partII/sos_814.py`).
-/

@[expose] public section

namespace CapsetPaper.PartII

open Finset

/-! ### Distances -/

theorem dist_starPt {k : ℕ} {ℓ : ℝ} (i j : Fin k) (t s : ℝ) (ht : 0 ≤ t ∧ t ≤ ℓ)
    (hs : 0 ≤ s ∧ s ≤ ℓ) :
    dist (starPt i t ht : metricStar k ℓ) (starPt j s hs) = if i = j then |t - s| else t + s := by
  show dist (WithLp.toLp 1 (Pi.single i t) : PiLp 1 (fun _ : Fin k => ℝ))
    (WithLp.toLp 1 (Pi.single j s)) = _
  rw [PiLp.dist_eq_of_L1]
  simp only [WithLp.ofLp_toLp, Real.dist_eq]
  split_ifs with hij
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  · rw [Fintype.sum_eq_add i j hij]
    · simp [Pi.single_apply, hij, Ne.symm hij, abs_of_nonneg ht.1, abs_of_nonneg hs.1]
    · rintro x ⟨hxi, hxj⟩
      simp [Pi.single_apply, hxi, hxj]

theorem dist_prod_two {α β : Type*} [MetricSpace α] [MetricSpace β] (x y : WithLp 2 (α × β)) :
    dist x y = Real.sqrt (dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) := by
  rw [WithLp.prod_dist_eq_add (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [Real.sqrt_eq_rpow]

/-- The distance table of the configuration (vertices `a₁..a₄ = 0..3`, `b₁, b₂ = 4, 5`, `c = 6`). -/
def D814 : Fin 7 → Fin 7 → ℝ := ![
  ![0, 720, 720, 720, 485, 485, 723],
  ![720, 0, 720, 720, 485, 485, 723],
  ![720, 720, 0, 720, 485, 485, 723],
  ![720, 720, 720, 0, 485, 485, 723],
  ![485, 485, 485, 485, 0, 650, 952],
  ![485, 485, 485, 485, 650, 0, 952],
  ![723, 723, 723, 723, 952, 952, 0]]

theorem sqrt_eq_of_sq {x z : ℝ} (hz : 0 ≤ z) (h : x = z ^ 2) : Real.sqrt x = z := by
  rw [h, Real.sqrt_sq hz]

theorem dist_config (u v : Fin 7) :
    dist (configK1K4K2 u) (configK1K4K2 v) = D814 u v := by
  rw [dist_prod_two]
  fin_cases u <;> fin_cases v <;>
    simp only [configK1K4K2, WithLp.toLp_fst, WithLp.toLp_snd, dist_starPt] <;>
    norm_num [D814] <;>
    first
    | exact sqrt_eq_of_sq (by norm_num) (by norm_num)
    | skip

/-- The pseudometric induced by the configuration. -/
noncomputable def d814 : Fin 7 → Fin 7 → ℝ := fun u v => dist (configK1K4K2 u) (configK1K4K2 v)

theorem d814_eq : d814 = D814 := funext fun u => funext fun v => dist_config u v

/-- `∑_E d = 9766`. -/
theorem edgeSum_config : edgeSum graphK1K4K2 d814 = 9766 := by
  rw [d814_eq]
  unfold edgeSum
  rw [sum_edgeFinset_eq]
  simp only [Fin.sum_univ_seven, Sym2.lift_mk]
  simp (config := { decide := true }) [D814, graphK1K4K2, SimpleGraph.fromRel_adj]
  norm_num

/-- The stationary probability vector `λ*`. -/
noncomputable def lam814 : Fin 7 → ℝ :=
  ![8737 / 57896, 8737 / 57896, 8737 / 57896, 8737 / 57896, 1071 / 14474, 1071 / 14474, 3595 / 14474]

theorem lam814_mem : lam814 ∈ probVec (Fin 7) := by
  refine ⟨fun v => ?_, ?_⟩
  · fin_cases v <;> norm_num [lam814]
  · simp only [Fin.sum_univ_seven, lam814]
    norm_num

/-- `C(d) = 8356035/7237`. -/
theorem Cq_config : Cq d814 = 8356035 / 7237 := by
  rw [d814_eq]
  apply le_antisymm
  · unfold Cq
    have hne : ((fun w : Fin 7 → ℝ => ∑ u, ∑ v, w u * w v * D814 u v) '' probVec (Fin 7)).Nonempty :=
      ⟨_, ⟨lam814, lam814_mem, rfl⟩⟩
    have hle : sSup ((fun w : Fin 7 → ℝ => ∑ u, ∑ v, w u * w v * D814 u v) '' probVec (Fin 7)) ≤
        8356035 / 14474 := by
      refine csSup_le hne ?_
      rintro _ ⟨w, ⟨-, hw1⟩, rfl⟩
      simp only [Fin.sum_univ_seven] at hw1 ⊢
      simp only [D814, Matrix.cons_val]
      have key : (8356035 / 14474 : ℝ) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6) ^ 2 -
          (w 0 * w 0 * 0 + w 0 * w 1 * 720 + w 0 * w 2 * 720 + w 0 * w 3 * 720 + w 0 * w 4 * 485 +
            w 0 * w 5 * 485 + w 0 * w 6 * 723 +
          (w 1 * w 0 * 720 + w 1 * w 1 * 0 + w 1 * w 2 * 720 + w 1 * w 3 * 720 + w 1 * w 4 * 485 +
            w 1 * w 5 * 485 + w 1 * w 6 * 723) +
          (w 2 * w 0 * 720 + w 2 * w 1 * 720 + w 2 * w 2 * 0 + w 2 * w 3 * 720 + w 2 * w 4 * 485 +
            w 2 * w 5 * 485 + w 2 * w 6 * 723) +
          (w 3 * w 0 * 720 + w 3 * w 1 * 720 + w 3 * w 2 * 720 + w 3 * w 3 * 0 + w 3 * w 4 * 485 +
            w 3 * w 5 * 485 + w 3 * w 6 * 723) +
          (w 4 * w 0 * 485 + w 4 * w 1 * 485 + w 4 * w 2 * 485 + w 4 * w 3 * 485 + w 4 * w 4 * 0 +
            w 4 * w 5 * 650 + w 4 * w 6 * 952) +
          (w 5 * w 0 * 485 + w 5 * w 1 * 485 + w 5 * w 2 * 485 + w 5 * w 3 * 485 + w 5 * w 4 * 650 +
            w 5 * w 5 * 0 + w 5 * w 6 * 952) +
          (w 6 * w 0 * 723 + w 6 * w 1 * 723 + w 6 * w 2 * 723 + w 6 * w 3 * 723 + w 6 * w 4 * 952 +
            w 6 * w 5 * 952 + w 6 * w 6 * 0)) =
        (8356035/14474:ℝ) * ((1:ℝ) * w 0 + (-137683/557069:ℝ) * w 1 + (-137683/557069:ℝ) * w 2 +
          (-137683/557069:ℝ) * w 3 + (267229/1671207:ℝ) * w 4 + (267229/1671207:ℝ) * w 5 +
          (-702889/2785345:ℝ) * w 6)^2 +
        (301957920/557069:ℝ) * ((1:ℝ) * w 1 + (-137683/419386:ℝ) * w 2 + (-137683/419386:ℝ) * w 3 +
          (267229/1258158:ℝ) * w 4 + (267229/1258158:ℝ) * w 5 + (-5809/17330:ℝ) * w 6)^2 +
        (101413080/209693:ℝ) * ((1:ℝ) * w 2 + (-137683/281703:ℝ) * w 3 + (267229/845109:ℝ) * w 4 +
          (267229/845109:ℝ) * w 5 + (-702889/1408515:ℝ) * w 6)^2 +
        (34564800/93901:ℝ) * ((1:ℝ) * w 3 + (267229/432060:ℝ) * w 4 + (267229/432060:ℝ) * w 5 +
          (-702889/720100:ℝ) * w 6)^2 +
        (7537936/21603:ℝ) * ((1:ℝ) * w 4 + (-3252007/3768968:ℝ) * w 5 + (-6471/158360:ℝ) * w 6)^2 +
        (168012325/1884484:ℝ) * ((1:ℝ) * w 5 + (-1071/3595:ℝ) * w 6)^2 := by ring
      rw [hw1] at key
      have hsos : 0 ≤ (8356035/14474:ℝ) * ((1:ℝ) * w 0 + (-137683/557069:ℝ) * w 1 +
          (-137683/557069:ℝ) * w 2 + (-137683/557069:ℝ) * w 3 + (267229/1671207:ℝ) * w 4 +
          (267229/1671207:ℝ) * w 5 + (-702889/2785345:ℝ) * w 6)^2 +
        (301957920/557069:ℝ) * ((1:ℝ) * w 1 + (-137683/419386:ℝ) * w 2 + (-137683/419386:ℝ) * w 3 +
          (267229/1258158:ℝ) * w 4 + (267229/1258158:ℝ) * w 5 + (-5809/17330:ℝ) * w 6)^2 +
        (101413080/209693:ℝ) * ((1:ℝ) * w 2 + (-137683/281703:ℝ) * w 3 + (267229/845109:ℝ) * w 4 +
          (267229/845109:ℝ) * w 5 + (-702889/1408515:ℝ) * w 6)^2 +
        (34564800/93901:ℝ) * ((1:ℝ) * w 3 + (267229/432060:ℝ) * w 4 + (267229/432060:ℝ) * w 5 +
          (-702889/720100:ℝ) * w 6)^2 +
        (7537936/21603:ℝ) * ((1:ℝ) * w 4 + (-3252007/3768968:ℝ) * w 5 + (-6471/158360:ℝ) * w 6)^2 +
        (168012325/1884484:ℝ) * ((1:ℝ) * w 5 + (-1071/3595:ℝ) * w 6)^2 := by positivity
      linarith
    linarith
  · have h := le_Cq D814 lam814_mem
    have hval : ∑ u, ∑ v, lam814 u * lam814 v * D814 u v = 8356035 / 14474 := by
      simp only [Fin.sum_univ_seven, lam814, D814]
      norm_num
    linarith

/-! ### `L(G) = 169/20` -/

/-- The weights `w_ij(π)` of `K₁ ∨ (K₄ ⊔ K₂)` as pair counts. -/
def wsum814 (π : Fin 7 → Fin 3) (i j : Fin 3) : ℕ :=
  ∑ u : Fin 7, ∑ v : Fin 7, if u < v ∧ graphK1K4K2.Adj u v ∧ s(π u, π v) = s(i, j) then 1 else 0

/-- The map `V → {0,1,2}` with base-3 code `c`. -/
def πc (c : ℕ) : Fin 7 → Fin 3 := fun u => ⟨c / 3 ^ (u : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩

theorem πc_eq (π : Fin 7 → Fin 3) : πc (finFunctionFinEquiv π : ℕ) = π := by
  funext u
  have h := congrArg (fun f => (f u : ℕ)) (finFunctionFinEquiv.symm_apply_apply π)
  exact Fin.ext h

theorem enum814_0 : ∀ j < 243, ωQ (wsum814 (πc (243 * 0 + j)) 0 1)
    (wsum814 (πc (243 * 0 + j)) 0 2) (wsum814 (πc (243 * 0 + j)) 1 2) ≤ 169 / 20 := by
  decide +kernel

theorem enum814_1 : ∀ j < 243, ωQ (wsum814 (πc (243 * 1 + j)) 0 1)
    (wsum814 (πc (243 * 1 + j)) 0 2) (wsum814 (πc (243 * 1 + j)) 1 2) ≤ 169 / 20 := by
  decide +kernel

theorem enum814_2 : ∀ j < 243, ωQ (wsum814 (πc (243 * 2 + j)) 0 1)
    (wsum814 (πc (243 * 2 + j)) 0 2) (wsum814 (πc (243 * 2 + j)) 1 2) ≤ 169 / 20 := by
  decide +kernel

theorem enum814_3 : ∀ j < 243, ωQ (wsum814 (πc (243 * 3 + j)) 0 1)
    (wsum814 (πc (243 * 3 + j)) 0 2) (wsum814 (πc (243 * 3 + j)) 1 2) ≤ 169 / 20 := by
  decide +kernel

theorem enum814_4 : ∀ j < 243, ωQ (wsum814 (πc (243 * 4 + j)) 0 1)
    (wsum814 (πc (243 * 4 + j)) 0 2) (wsum814 (πc (243 * 4 + j)) 1 2) ≤ 169 / 20 := by
  decide +kernel

theorem enum814_5 : ∀ j < 243, ωQ (wsum814 (πc (243 * 5 + j)) 0 1)
    (wsum814 (πc (243 * 5 + j)) 0 2) (wsum814 (πc (243 * 5 + j)) 1 2) ≤ 169 / 20 := by
  decide +kernel

theorem enum814_6 : ∀ j < 243, ωQ (wsum814 (πc (243 * 6 + j)) 0 1)
    (wsum814 (πc (243 * 6 + j)) 0 2) (wsum814 (πc (243 * 6 + j)) 1 2) ≤ 169 / 20 := by
  decide +kernel

theorem enum814_7 : ∀ j < 243, ωQ (wsum814 (πc (243 * 7 + j)) 0 1)
    (wsum814 (πc (243 * 7 + j)) 0 2) (wsum814 (πc (243 * 7 + j)) 1 2) ≤ 169 / 20 := by
  decide +kernel

theorem enum814_8 : ∀ j < 243, ωQ (wsum814 (πc (243 * 8 + j)) 0 1)
    (wsum814 (πc (243 * 8 + j)) 0 2) (wsum814 (πc (243 * 8 + j)) 1 2) ≤ 169 / 20 := by
  decide +kernel

theorem enum814 (c : ℕ) (hc : c < 2187) : ωQ (wsum814 (πc c) 0 1) (wsum814 (πc c) 0 2)
    (wsum814 (πc c) 1 2) ≤ 169 / 20 := by
  have hm' : c = 243 * (c / 243) + c % 243 := (Nat.div_add_mod c 243).symm
  have hj : c % 243 < 243 := Nat.mod_lt _ (by norm_num)
  have hk : c / 243 < 9 := by omega
  generalize c / 243 = k at hk hm'
  generalize c % 243 = j at hj hm'
  subst hm'
  match k, hk with
  | 0, _ => exact enum814_0 j hj
  | 1, _ => exact enum814_1 j hj
  | 2, _ => exact enum814_2 j hj
  | 3, _ => exact enum814_3 j hj
  | 4, _ => exact enum814_4 j hj
  | 5, _ => exact enum814_5 j hj
  | 6, _ => exact enum814_6 j hj
  | 7, _ => exact enum814_7 j hj
  | 8, _ => exact enum814_8 j hj
  | _ + 9, h => exact absurd h (by omega)

theorem L_K1K4K2 : L graphK1K4K2 = 169 / 20 := by
  apply le_antisymm
  · unfold L
    refine Finset.sup'_le _ _ fun π _ => ?_
    rw [crossWeight_eq_sum, crossWeight_eq_sum, crossWeight_eq_sum]
    have h := enum814 (finFunctionFinEquiv π : ℕ) (finFunctionFinEquiv π).isLt
    rw [πc_eq] at h
    have h' := ω_natCast (wsum814 π 0 1) (wsum814 π 0 2) (wsum814 π 1 2)
    simp only [wsum814] at h h'
    rw [h']
    have h2 := (Rat.cast_le (K := ℝ)).2 h
    rw [show ((169 / 20 : ℚ) : ℝ) = 169 / 20 by norm_num] at h2
    exact h2
  · have h := le_L graphK1K4K2 (πc 1737)
    rw [crossWeight_eq_sum, crossWeight_eq_sum, crossWeight_eq_sum] at h
    have h1 : wsum814 (πc 1737) 0 1 = 5 := by decide
    have h2 : wsum814 (πc 1737) 0 2 = 3 := by decide
    have h3 : wsum814 (πc 1737) 1 2 = 3 := by decide
    simp only [wsum814] at h1 h2 h3
    rw [h1, h2, h3, ω_natCast] at h
    have : ωQ ((5 : ℕ) : ℚ) ((3 : ℕ) : ℚ) ((3 : ℕ) : ℚ) = 169 / 20 := by norm_num [ωQ]
    rw [this, show ((169 / 20 : ℚ) : ℝ) = 169 / 20 by norm_num] at h
    exact h

/-! ### Theorem 8.15 -/

theorem edgeSum_le_card_mul {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : V → V → ℝ} (hd : IsPseudometric d) :
    edgeSum G d ≤ G.edgeFinset.card * Cq d := by
  unfold edgeSum
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun e _ => ?_
  induction e using Sym2.ind with
  | h a b =>
    simp only [Sym2.lift_mk]
    rw [hd.symm b a]
    linarith [dist_le_Cq hd a b]

theorem kappa_bddAbove {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    BddAbove {r : ℝ | ∃ d : V → V → ℝ, IsCAT0Config d ∧ d ≠ 0 ∧ r = edgeSum G d / Cq d} := by
  refine ⟨G.edgeFinset.card, ?_⟩
  rintro _ ⟨d, ⟨Y, _, -, x, hx⟩, hne, rfl⟩
  have hd : IsPseudometric d := by
    have : d = fun u v => dist (x u) (x v) := funext fun u => funext fun v => hx u v
    rw [this]
    exact ⟨fun _ => dist_self _, fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩
  obtain ⟨u, v, huv⟩ : ∃ u v, d u v ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hne (funext fun u => funext fun v => h u v)
  have hpos : 0 < Cq d := lt_of_lt_of_le
    (lt_of_le_of_ne (hd.nonneg u v) (Ne.symm huv)) (dist_le_Cq hd u v)
  rw [div_le_iff₀ hpos]
  exact edgeSum_le_card_mul G hd

/-- **Theorem 8.15**, assuming that `X = T₄ × T₃` (with the `ℓ₂` metric) is CAT(0) (metric trees
and `ℓ₂` products of CAT(0) spaces are CAT(0) [BH, II.1.15, II.1.16]: the library statements
`RTree_CAT0`, `l2Prod_CAT0`, together with `metricStar` being an ℝ-tree). -/
theorem theorem_8_14_of_cat0 (hX : Geom.IsCAT0 XStar) : Theorem_8_14 := by
  have hE : edgeSum graphK1K4K2 (fun u v => dist (configK1K4K2 u) (configK1K4K2 v)) = 9766 :=
    edgeSum_config
  have hC : Cq (fun u v => dist (configK1K4K2 u) (configK1K4K2 v)) = 8356035 / 7237 := Cq_config
  unfold Theorem_8_14
  intro d
  refine ⟨L_K1K4K2, ?_, hE, hC, ?_, by norm_num⟩
  · have hmem : (70676542 / 8356035 : ℝ) ∈ {r : ℝ | ∃ d : Fin 7 → Fin 7 → ℝ, IsCAT0Config d ∧
        d ≠ 0 ∧ r = edgeSum graphK1K4K2 d / Cq d} := by
      refine ⟨fun u v => dist (configK1K4K2 u) (configK1K4K2 v),
        ⟨XStar, inferInstance, hX, configK1K4K2, fun _ _ => rfl⟩, ?_, ?_⟩
      · intro h
        have := congrFun (congrFun h 0) 1
        simp only [Pi.zero_apply] at this
        rw [dist_config] at this
        norm_num [D814] at this
      · rw [hE, hC]; norm_num
    exact le_csSup (kappa_bddAbove graphK1K4K2) hmem
  · rw [hE, hC]; norm_num

end CapsetPaper.PartII

end
