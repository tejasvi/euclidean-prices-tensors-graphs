module

public import CapsetPaper.PartII.NegType.Defs
public import CapsetPaper.Tensor.GraphLemmas
public import CapsetPaper.Tensor.Group

/-!
# Proposition 8.20: `H`-rainbow decompositions (`τ(G) = t · τ(H)`)

Unconditional proof over every field `K`:
* `asymptoticRank_bigTmul_le`: submultiplicativity `R̃(⊗_{i∈ι} F i) ≤ ∏_{i∈ι} R̃(F i)` for any
  finite family of tensors on a nonempty party set (from `rank_bigTmul_le` + `tendsto_asymptoticRank`).
* `graphTensorEmbed_asymptoticRank_le`: embedding `T(H, 2)` into party set `V` along an injective
  map `f : W → V` (with `1`-dimensional legs outside `range f`) does not increase asymptotic rank.
* `hRainbow_asymptoticRank_le`: edge-partition bijection `ι × H.edgeSet ≃ G.edgeSet` gives
  `T(G, 2) ≤ ⊗_i T(H_i, 2)`, hence `R̃(T(G, 2)) ≤ R̃(T(H, 2))^t`.
* `hRainbow_asymptoticRank_ge`: grouping the parties of `T(G, 2)` along `φ : G →g H` yields
  `T(H, 2)^{⊗t} ≤ T(G, 2).group φ`, hence `R̃(T(H, 2))^t ≤ R̃(T(G, 2))` via
  `Tensor.asymptoticRank_group_le`.
* `proposition_8_20`: taking `log₂` yields `τ(G) = t · τ(H)` (including the degenerate cases
  `t = 0` or empty `W`/`V`).
-/

@[expose] public section

namespace CapsetPaper.PartII.NegType

open Finset Filter Topology CapsetPaper CapsetPaper.Tensor

universe u

/-! ## Submultiplicativity of `asymptoticRank` under `bigTmul` -/

theorem rank_bigTmul_le {K : Type u} [CommSemiring K] {J ι : Type}
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype ι] [DecidableEq ι]
    (F : ι → Tensor K J) :
    (Tensor.bigTmul F).rank ≤ ∏ i : ι, (F i).rank := by
  classical
  have hdec : ∀ i : ι, HasDecomp (F i) (F i).rank := fun i => exists_decomp_rank (F i)
  choose v hv using hdec
  let e : ((i : ι) → Fin (F i).rank) ≃ Fin (∏ i : ι, (F i).rank) :=
    Fintype.equivFinOfCardEq (by simp)
  refine rank_le_of_hasDecomp
    ⟨fun s j (x : (i : ι) → (F i).idx j) => ∏ i : ι, v i (e.symm s i) j (x i),
      fun (c : (j : J) → (i : ι) → (F i).idx j) => ?_⟩
  show (∏ i : ι, (F i).coeff (fun j => c j i)) =
    ∑ s : Fin (∏ i : ι, (F i).rank), ∏ j : J, ∏ i : ι, v i (e.symm s i) j (c j i)
  rw [← Equiv.sum_comp e (fun s => ∏ j : J, ∏ i : ι, v i (e.symm s i) j (c j i))]
  simp only [Equiv.symm_apply_apply]
  have hcomm : ∀ f : (i : ι) → Fin (F i).rank,
      (∏ j : J, ∏ i : ι, v i (f i) j (c j i)) = ∏ i : ι, ∏ j : J, v i (f i) j (c j i) :=
    fun _ => Finset.prod_comm
  simp_rw [hcomm]
  rw [← Fintype.prod_sum (fun i a => ∏ j : J, v i a j (c j i))]
  exact Finset.prod_congr rfl fun i _ => hv i (fun j => c j i)

theorem bigTmul_tpow_le {K : Type u} [CommSemiring K] {J ι : Type}
    [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    (F : ι → Tensor K J) (m : ℕ) :
    (Tensor.bigTmul F).tpow m ≤ Tensor.bigTmul (fun i => (F i).tpow m) := by
  refine le_of_maps (X := (Tensor.bigTmul F).tpow m)
    (Y := Tensor.bigTmul (fun i => (F i).tpow m))
    (fun j (x : Fin m → (i : ι) → (F i).idx j) (i : ι) (k : Fin m) => x k i)
    (fun (c : (j : J) → Fin m → (i : ι) → (F i).idx j) => ?_)
  show (∏ k : Fin m, ∏ i : ι, (F i).coeff (fun j => c j k i)) =
    ∏ i : ι, ∏ k : Fin m, (F i).coeff (fun j => c j k i)
  exact Finset.prod_comm

theorem asymptoticRank_bigTmul_le {K : Type u} [CommSemiring K] {J ι : Type}
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype ι] [DecidableEq ι]
    (F : ι → Tensor K J) :
    (Tensor.bigTmul F).asymptoticRank ≤ ∏ i : ι, (F i).asymptoticRank := by
  have hL := tendsto_asymptoticRank (Tensor.bigTmul F)
  have hR : Tendsto (fun m : ℕ => ∏ i : ι, (((F i).tpow m).rank : ℝ) ^ ((m : ℝ)⁻¹))
      atTop (𝓝 (∏ i : ι, (F i).asymptoticRank)) :=
    tendsto_finsetProd Finset.univ fun i _ => tendsto_asymptoticRank (F i)
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [eventually_ge_atTop 1] with m _
  have hr : ((Tensor.bigTmul F).tpow m).rank ≤ ∏ i : ι, ((F i).tpow m).rank :=
    (rank_mono (bigTmul_tpow_le F m)).trans (rank_bigTmul_le (fun i => (F i).tpow m))
  calc (((Tensor.bigTmul F).tpow m).rank : ℝ) ^ ((m : ℝ)⁻¹)
      ≤ ((∏ i : ι, ((F i).tpow m).rank : ℕ) : ℝ) ^ ((m : ℝ)⁻¹) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hr) (by positivity)
    _ = (∏ i : ι, (((F i).tpow m).rank : ℝ)) ^ ((m : ℝ)⁻¹) := by rw [Nat.cast_prod]
    _ = ∏ i : ι, (((F i).tpow m).rank : ℝ) ^ ((m : ℝ)⁻¹) :=
        (Real.finsetProd_rpow Finset.univ _ (fun i _ => Nat.cast_nonneg _) _).symm

/-! ## Edgeless graphs have `tau = 0` -/

theorem tau_eq_zero_of_isEmpty_edgeSet {K : Type u} [Field K] {V : Type}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : IsEmpty G.edgeSet) : tau K G = 0 := by
  have h1 : (graphTensor K G 2).asymptoticRank = 1 := by
    have hcoeff : ∀ c, (graphTensor K G 2).coeff c = 1 := fun c => by
      show ∏ e : G.edgeSet, _ = 1
      exact Finset.prod_of_isEmpty _
    rcases isEmpty_or_nonempty V with hV | hV
    · exact Tensor.asymptoticRank_eq_one_of_isEmpty K _ hcoeff
    · refine le_antisymm ?_ (one_le_asymptoticRank (graphTensor_nonzero K G (by norm_num)))
      have hr : ((graphTensor K G 2).tpow 1).rank ≤ 1 :=
        rank_le_of_hasDecomp ⟨fun _ _ _ => 1, fun c => by
          show ∏ k : Fin 1, (graphTensor K G 2).coeff (fun v => c v k) = _
          simp [hcoeff]⟩
      calc (graphTensor K G 2).asymptoticRank
          ≤ (((graphTensor K G 2).tpow 1).rank : ℝ) ^ ((1 : ℕ) : ℝ)⁻¹ :=
            asymptoticRank_le_rpow _ one_ne_zero
        _ ≤ (1 : ℝ) ^ ((1 : ℕ) : ℝ)⁻¹ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hr) (by positivity)
        _ = 1 := by norm_num
  rw [tau, h1, Real.logb_one]

/-! ## Embedding `T(H, n)` into a larger vertex set `V` along an injection `f : W → V` -/

/-- `T(H, n)` embedded into party set `V` along `f : W → V` (with `1`-dimensional spaces outside
the range of `f`). -/
def graphTensorEmbed (K : Type u) [Field K] {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (f : W → V) (n : ℕ) :
    Tensor K V :=
  Tensor.bigTmul (fun e : H.edgeSet => Tensor.wire (e.1.map f) n)

theorem graphTensorEmbed_coeff (K : Type u) [Field K] {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (f : W → V) (n : ℕ)
    (c : (v : V) → (e : H.edgeSet) → Fin (if v ∈ e.1.map f then n else 1)) :
    (graphTensorEmbed K H f n).coeff c =
      ∏ e : H.edgeSet,
        if ∀ u v, u ∈ e.1.map f → v ∈ e.1.map f → ((c u e : ℕ) = (c v e : ℕ)) then 1 else 0 := by
  show ∏ e : H.edgeSet, (Tensor.wire (e.1.map f) n : Tensor K V).coeff (fun v => c v e) = _
  refine Finset.prod_congr rfl fun e _ => ?_
  exact Tensor.diag_coeff (· ∈ e.1.map f) n (Sym2.exists_mem' (e.1.map f)) (fun v => c v e)

theorem mem_map_iff_of_inj {V W : Type} {f : W → V} (hf : Function.Injective f)
    {e : Sym2 W} {w : W} : f w ∈ e.map f ↔ w ∈ e := by
  constructor
  · intro h
    obtain ⟨a, ha, hfa⟩ := Sym2.mem_map.mp h
    exact (hf hfa) ▸ ha
  · intro ha
    exact Sym2.mem_map.mpr ⟨w, ha, rfl⟩

theorem graphTensorEmbed_asymptoticRank_le (K : Type u) [Field K] {V W : Type}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype W] [DecidableEq W] [Nonempty W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {f : W → V} (hf : Function.Injective f) (n : ℕ) :
    (graphTensorEmbed K H f n).asymptoticRank ≤ (graphTensor K H n).asymptoticRank := by
  classical
  have hL := tendsto_asymptoticRank (graphTensorEmbed K H f n)
  have hR := tendsto_asymptoticRank (graphTensor K H n)
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [eventually_ge_atTop 1] with m _
  have hr : ((graphTensorEmbed K H f n).tpow m).rank ≤ ((graphTensor K H n).tpow m).rank := by
    obtain ⟨v, hv⟩ := exists_decomp_rank ((graphTensor K H n).tpow m)
    let castW : ∀ (w : W) (u : V), f w = u →
        (Fin m → (e : H.edgeSet) → Fin (if u ∈ e.1.map f then n else 1)) →
        (Fin m → (e : H.edgeSet) → Fin (if w ∈ e.1 then n else 1)) :=
      fun w u hw x k e =>
        Fin.cast (by subst hw; simp only [mem_map_iff_of_inj hf]) (x k e)
    let v' : Fin ((graphTensor K H n).tpow m).rank → (u : V) →
        (Fin m → (e : H.edgeSet) → Fin (if u ∈ e.1.map f then n else 1)) → K :=
      fun s u x =>
        if h : ∃ w : W, f w = u then
          v s (Classical.choose h) (castW (Classical.choose h) u (Classical.choose_spec h) x)
        else 1
    refine rank_le_of_hasDecomp
      ⟨v', fun (c : (u : V) → Fin m → (e : H.edgeSet) → Fin (if u ∈ e.1.map f then n else 1)) => ?_⟩
    have hprod_eq : ∀ s, (∏ u : V, v' s u (c u)) =
        ∏ w : W, v s w (castW w (f w) rfl (c (f w))) := by
      intro s
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : V => ∃ w : W, f w = u)]
      have hout : ∏ u ∈ Finset.univ.filter (fun u : V => ¬ ∃ w : W, f w = u), v' s u (c u) = 1 :=
        Finset.prod_eq_one fun u hu => by
          dsimp only [v']; exact dite_eq_right (Finset.mem_filter.mp hu).2
      rw [hout, mul_one]
      have himg : Finset.univ.filter (fun u : V => ∃ w : W, f w = u) = Finset.univ.image f := by
        ext u; simp
      rw [himg, Finset.prod_image (fun a _ b _ h => hf h)]
      refine Finset.prod_congr rfl fun w _ => ?_
      dsimp only [v']
      have hex : ∃ w' : W, f w' = f w := ⟨w, rfl⟩
      rw [dite_eq_left hex]
      have hcast_eq : ∀ (w₁ w₂ : W) (h₁ : f w₁ = f w) (h₂ : f w₂ = f w), w₁ = w₂ →
          v s w₁ (castW w₁ (f w) h₁ (c (f w))) = v s w₂ (castW w₂ (f w) h₂ (c (f w))) := by
        rintro w₁ _ h₁ h₂ rfl; rfl
      exact hcast_eq (Classical.choose hex) w (Classical.choose_spec hex) rfl
        (hf (Classical.choose_spec hex))
    simp_rw [hprod_eq]
    rw [← hv (fun w => castW w (f w) rfl (c (f w)))]
    show ∏ k : Fin m, (graphTensorEmbed K H f n).coeff (fun u e => c u k e) =
      ∏ k : Fin m, (graphTensor K H n).coeff (fun w e => castW w (f w) rfl (c (f w)) k e)
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [graphTensorEmbed_coeff K H f n (fun u e => c u k e),
      graphTensor_coeff K H n (fun w e => castW w (f w) rfl (c (f w)) k e)]
    refine Finset.prod_congr rfl fun e _ => ?_
    refine if_congr ⟨fun h a b ha hb => ?_, fun h u u' hu hu' => ?_⟩ rfl rfl
    · have := h (f a) (f b) (Sym2.mem_map.mpr ⟨a, ha, rfl⟩) (Sym2.mem_map.mpr ⟨b, hb, rfl⟩)
      simpa only [castW, Fin.val_cast] using this
    · obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hu
      obtain ⟨b, hb, rfl⟩ := Sym2.mem_map.mp hu'
      have := h a b ha hb
      simpa only [castW, Fin.val_cast] using this
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hr) (by positivity)

/-! ## Edge bijection and both inequalities for `IsHRainbowDecomp` -/

/-- Edge equivalence `ι × H.edgeSet ≃ G.edgeSet` induced by an `H`-rainbow decomposition. -/
noncomputable def rainbowEdgeEquiv {V W ι : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {emb : ι → (H →g G)} {φ : G →g H} (hD : IsHRainbowDecomp G H emb φ) :
    (ι × H.edgeSet) ≃ G.edgeSet :=
  Equiv.ofBijective
    (fun p => ⟨p.2.1.map (emb p.1), by
      obtain ⟨e, he⟩ := p.2
      induction e using Sym2.ind with
      | h a b => exact (emb p.1).map_rel he⟩)
    ⟨by
      rintro ⟨i₁, ⟨e₁, he₁⟩⟩ ⟨i₂, ⟨e₂, he₂⟩⟩ h
      have hmap : e₁.map (emb i₁) = e₂.map (emb i₂) := congrArg Subtype.val h
      induction e₁ using Sym2.ind with
      | h a b =>
        have hadj : G.Adj (emb i₁ a) (emb i₁ b) := (emb i₁).map_rel he₁
        obtain ⟨p, -, huniq⟩ := hD.edge_partition (emb i₁ a) (emb i₁ b) hadj
        have h1 : (i₁, s(a, b)) = p := huniq (i₁, s(a, b)) ⟨he₁, rfl⟩
        have h2 : (i₂, e₂) = p := huniq (i₂, e₂) ⟨he₂, hmap.symm⟩
        have heq := h1.trans h2.symm
        cases Prod.mk.inj heq |>.1
        cases Prod.mk.inj heq |>.2
        rfl,
     by
      rintro ⟨eG, heG⟩
      induction eG using Sym2.ind with
      | h u v =>
        obtain ⟨⟨i, eH⟩, ⟨heH, hmap⟩, -⟩ := hD.edge_partition u v heG
        exact ⟨(i, ⟨eH, heH⟩), Subtype.ext hmap⟩⟩

theorem prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hga := hfg a (Finset.mem_insert_self a t)
    have hft : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have iht := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga iht hft (le_trans hfa hga)

theorem rainbowEdgeEquiv_val {V W ι : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {emb : ι → (H →g G)} {φ : G →g H} (hD : IsHRainbowDecomp G H emb φ)
    (i : ι) (eH : H.edgeSet) : (rainbowEdgeEquiv hD (i, eH)).1 = eH.1.map (emb i) := rfl

theorem hRainbow_asymptoticRank_le (K : Type u) [Field K] {V W ι : Type}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype W] [DecidableEq W] [Nonempty W]
    [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    {emb : ι → (H →g G)} {φ : G →g H} (hD : IsHRainbowDecomp G H emb φ) :
    (graphTensor K G 2).asymptoticRank ≤
      (graphTensor K H 2).asymptoticRank ^ Fintype.card ι := by
  let eEquiv := rainbowEdgeEquiv hD
  have hle : graphTensor K G 2 ≤ Tensor.bigTmul (fun i : ι => graphTensorEmbed K H (emb i) 2) := by
    refine le_of_maps (X := graphTensor K G 2)
      (Y := Tensor.bigTmul (fun i : ι => graphTensorEmbed K H (emb i) 2))
      (fun v (x : (e : G.edgeSet) → Fin (if v ∈ e.1 then 2 else 1)) i eH =>
        Fin.cast (by rw [rainbowEdgeEquiv_val hD i eH]) (x (eEquiv (i, eH))))
      (fun (c : (v : V) → (e : G.edgeSet) → Fin (if v ∈ e.1 then 2 else 1)) => ?_)
    show (graphTensor K G 2).coeff c =
      ∏ i : ι, (graphTensorEmbed K H (emb i) 2).coeff
        (fun v eH => Fin.cast (by rw [rainbowEdgeEquiv_val hD i eH]) (c v (eEquiv (i, eH))))
    rw [graphTensor_coeff K G 2 c]
    have hE : ∀ i : ι, (graphTensorEmbed K H (emb i) 2).coeff
        (fun v eH => Fin.cast (by rw [rainbowEdgeEquiv_val hD i eH]) (c v (eEquiv (i, eH)))) =
        ∏ eH : H.edgeSet, if ∀ u v, u ∈ (eEquiv (i, eH)).1 → v ∈ (eEquiv (i, eH)).1 →
          ((c u (eEquiv (i, eH)) : ℕ) = (c v (eEquiv (i, eH)) : ℕ)) then (1 : K) else 0 := by
      intro i
      rw [graphTensorEmbed_coeff]
      refine Finset.prod_congr rfl fun eH _ => ?_
      have hv : (eEquiv (i, eH)).1 = eH.1.map (emb i) := rainbowEdgeEquiv_val hD i eH
      simp only [Fin.val_cast, hv]
    simp_rw [hE]
    rw [← Equiv.prod_comp eEquiv, Fintype.prod_prod_type]
  calc (graphTensor K G 2).asymptoticRank
      ≤ (Tensor.bigTmul (fun i : ι => graphTensorEmbed K H (emb i) 2)).asymptoticRank :=
        asymptoticRank_mono hle
    _ ≤ ∏ i : ι, (graphTensorEmbed K H (emb i) 2).asymptoticRank :=
        asymptoticRank_bigTmul_le _
    _ ≤ ∏ _i : ι, (graphTensor K H 2).asymptoticRank :=
        prod_le_prod_real Finset.univ (fun _ _ => asymptoticRank_nonneg _)
          (fun i _ => graphTensorEmbed_asymptoticRank_le K H (hD.emb_inj i) 2)
    _ = (graphTensor K H 2).asymptoticRank ^ Fintype.card ι := by
        rw [Finset.prod_const, Finset.card_univ]

theorem hRainbow_asymptoticRank_ge (K : Type u) [Field K] {V W ι : Type}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype W] [DecidableEq W] [Nonempty W]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    {emb : ι → (H →g G)} {φ : G →g H} (hD : IsHRainbowDecomp G H emb φ) :
    (graphTensor K H 2).asymptoticRank ^ Fintype.card ι ≤
      (graphTensor K G 2).asymptoticRank := by
  let eEquiv := rainbowEdgeEquiv hD
  let t : ℕ := Fintype.card ι
  have ht : 0 < t := Fintype.card_pos
  let eι : Fin t ≃ ι := (Fintype.equivFin ι).symm
  choose α hα using hD.phi_iso
  let eAlpha : ∀ i : ι, H.edgeSet ≃ H.edgeSet := fun i =>
    { toFun := fun e => ⟨e.1.map (α i), by
        obtain ⟨s, hs⟩ := e
        induction s using Sym2.ind with | h a b => exact (α i).map_rel_iff.mpr hs⟩
      invFun := fun e => ⟨e.1.map (α i).symm, by
        obtain ⟨s, hs⟩ := e
        induction s using Sym2.ind with | h a b => exact (α i).symm.map_rel_iff.mpr hs⟩
      left_inv := fun ⟨s, _⟩ => Subtype.ext (by simp [Sym2.map_map])
      right_inv := fun ⟨s, _⟩ => Subtype.ext (by simp [Sym2.map_map]) }
  have hmem_eAlpha : ∀ (u : V) (eG : G.edgeSet), u ∈ eG.1 →
      φ u ∈ (eAlpha (eEquiv.symm eG).1 (eEquiv.symm eG).2).1 := by
    intro u eG hu
    have heq : eG.1 = (eEquiv.symm eG).2.1.map (emb (eEquiv.symm eG).1) :=
      (congrArg Subtype.val (eEquiv.apply_symm_apply eG)).symm
    rw [heq] at hu
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hu
    rw [hα]
    exact Sym2.mem_map.mpr ⟨a, ha, rfl⟩
  have hle : (graphTensor K H 2).tpow t ≤ (graphTensor K G 2).group (φ : V → W) := by
    refine le_of_maps (X := (graphTensor K H 2).tpow t)
      (Y := (graphTensor K G 2).group (φ : V → W))
      (fun w (x : Fin t → (e : H.edgeSet) → Fin (if w ∈ e.1 then 2 else 1)) u eG =>
        if hu : u.1 ∈ eG.1 then
          Fin.cast
            (by
              have hw : w ∈ (eAlpha (eEquiv.symm eG).1 (eEquiv.symm eG).2).1 :=
                u.2 ▸ hmem_eAlpha u.1 eG hu
              rw [ite_eq_left hw, ite_eq_left hu])
            (x (eι.symm (eEquiv.symm eG).1) (eAlpha (eEquiv.symm eG).1 (eEquiv.symm eG).2))
        else ⟨0, by rw [ite_eq_right hu]; exact Nat.one_pos⟩)
      (fun (c : (w : W) → Fin t → (e : H.edgeSet) → Fin (if w ∈ e.1 then 2 else 1)) => ?_)
    let fG : (u : V) → (eG : G.edgeSet) → Fin (if u ∈ eG.1 then 2 else 1) := fun u eG =>
      if hu : u ∈ eG.1 then
        Fin.cast
          (by rw [ite_eq_left (hmem_eAlpha u eG hu), ite_eq_left hu])
          (c (φ u) (eι.symm (eEquiv.symm eG).1) (eAlpha (eEquiv.symm eG).1 (eEquiv.symm eG).2))
      else ⟨0, by rw [ite_eq_right hu]; exact Nat.one_pos⟩
    have hL : ∀ k : Fin t, (graphTensor K H 2).coeff (fun w => c w k) =
        ∏ e : H.edgeSet, if ∀ a b, a ∈ e.1 → b ∈ e.1 →
          ((c a k e : ℕ) = (c b k e : ℕ)) then (1 : K) else 0 :=
      fun k => graphTensor_coeff K H 2 (fun w => c w k)
    have hR : (graphTensor K G 2).coeff fG =
        ∏ eG : G.edgeSet, if ∀ u v, u ∈ eG.1 → v ∈ eG.1 →
          ((fG u eG : ℕ) = (fG v eG : ℕ)) then (1 : K) else 0 :=
      graphTensor_coeff K G 2 fG
    change (∏ k : Fin t, (graphTensor K H 2).coeff (fun w => c w k)) =
      (graphTensor K G 2).coeff fG
    rw [hR]
    simp_rw [hL]
    rw [← Equiv.prod_comp eι.symm]
    have hreidx : ∀ i : ι,
        (∏ eH' : H.edgeSet, if ∀ a b, a ∈ eH'.1 → b ∈ eH'.1 →
            ((c a (eι.symm i) eH' : ℕ) = (c b (eι.symm i) eH' : ℕ)) then (1 : K) else 0) =
        ∏ eH : H.edgeSet, if ∀ a b, a ∈ (eAlpha i eH).1 → b ∈ (eAlpha i eH).1 →
            ((c a (eι.symm i) (eAlpha i eH) : ℕ) = (c b (eι.symm i) (eAlpha i eH) : ℕ))
          then (1 : K) else 0 :=
      fun i => (Equiv.prod_comp (eAlpha i) _).symm
    simp_rw [hreidx]
    conv_rhs => rw [← Equiv.prod_comp eEquiv, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun eH _ => ?_
    have heq : (eEquiv (i, eH)).1 = eH.1.map (emb i) := rainbowEdgeEquiv_val hD i eH
    have hval : ∀ (u : V) (hu : u ∈ (eEquiv (i, eH)).1),
        (fG u (eEquiv (i, eH)) : ℕ) = (c (φ u) (eι.symm i) (eAlpha i eH) : ℕ) := by
      intro u hu
      have hfst : ∀ (p q : ι × H.edgeSet), p = q →
          (c (φ u) (eι.symm p.1) (eAlpha p.1 p.2) : ℕ) =
          (c (φ u) (eι.symm q.1) (eAlpha q.1 q.2) : ℕ) := by
        rintro p _ rfl; rfl
      simp only [fG, dite_eq_left hu, Fin.val_cast]
      exact hfst (eEquiv.symm (eEquiv (i, eH))) (i, eH) (eEquiv.symm_apply_apply (i, eH))
    refine if_congr ⟨fun h u v hu hv => ?_, fun h a b ha hb => ?_⟩ rfl rfl
    · rw [hval u hu, hval v hv]
      have hmu := hmem_eAlpha u (eEquiv (i, eH)) hu
      have hmv := hmem_eAlpha v (eEquiv (i, eH)) hv
      simp only [Equiv.symm_apply_apply] at hmu hmv
      exact h (φ u) (φ v) hmu hmv
    · obtain ⟨a₀, ha₀, rfl⟩ := Sym2.mem_map.mp ha
      obtain ⟨b₀, hb₀, rfl⟩ := Sym2.mem_map.mp hb
      have hu : emb i a₀ ∈ (eEquiv (i, eH)).1 := heq.symm ▸ Sym2.mem_map.mpr ⟨a₀, ha₀, rfl⟩
      have hv : emb i b₀ ∈ (eEquiv (i, eH)).1 := heq.symm ▸ Sym2.mem_map.mpr ⟨b₀, hb₀, rfl⟩
      have h' := h (emb i a₀) (emb i b₀) hu hv
      rw [hval _ hu, hval _ hv] at h'
      have ha' : ∀ (w₁ w₂ : W), w₁ = w₂ →
          (c w₁ (eι.symm i) (eAlpha i eH) : ℕ) = (c w₂ (eι.symm i) (eAlpha i eH) : ℕ) := by
        rintro w₁ _ rfl; rfl
      exact (ha' _ _ (hα i a₀)).symm.trans (h'.trans (ha' _ _ (hα i b₀)))
  calc (graphTensor K H 2).asymptoticRank ^ t
      = ((graphTensor K H 2).tpow t).asymptoticRank := (asymptoticRank_tpow _ ht).symm
    _ ≤ ((graphTensor K G 2).group (φ : V → W)).asymptoticRank := asymptoticRank_mono hle
    _ ≤ (graphTensor K G 2).asymptoticRank := asymptoticRank_group_le _ _

end CapsetPaper.PartII.NegType

namespace CapsetPaper.PartII

open NegType

universe u

/-- **Proposition 8.20**. -/
theorem proposition_8_20 : Proposition_8_20.{u} := by
  intro K _ V W ι _ _ _ _ _ _ G _ H _ emb φ hD
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hEG : IsEmpty G.edgeSet := ⟨fun ⟨e, he⟩ => by
      induction e using Sym2.ind with
      | h u v =>
        obtain ⟨⟨i, _⟩, -, -⟩ := hD.edge_partition u v he
        exact isEmptyElim i⟩
    rw [tau_eq_zero_of_isEmpty_edgeSet G hEG, Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
  · rcases isEmpty_or_nonempty W with hW | hW
    · have hEH : IsEmpty H.edgeSet := ⟨fun ⟨e, _⟩ => by
        induction e using Sym2.ind with | h a _ => exact isEmptyElim a⟩
      have hEG : IsEmpty G.edgeSet := ⟨fun ⟨e, he⟩ => by
        induction e using Sym2.ind with
        | h u v =>
          obtain ⟨⟨_, eH⟩, ⟨heH, _⟩, -⟩ := hD.edge_partition u v he
          exact hEH.false ⟨eH, heH⟩⟩
      rw [tau_eq_zero_of_isEmpty_edgeSet G hEG, tau_eq_zero_of_isEmpty_edgeSet H hEH, mul_zero]
    · have : Nonempty V := ⟨emb (Classical.arbitrary ι) (Classical.arbitrary W)⟩
      have hEq : (graphTensor K G 2).asymptoticRank =
          (graphTensor K H 2).asymptoticRank ^ Fintype.card ι :=
        le_antisymm (hRainbow_asymptoticRank_le K hD) (hRainbow_asymptoticRank_ge K hD)
      rw [tau, hEq, Real.logb_pow, ← tau]

end CapsetPaper.PartII
