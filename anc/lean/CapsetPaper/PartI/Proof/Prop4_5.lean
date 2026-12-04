module

public import CapsetPaper.PartI.Proof.Lemma2_2
public import CapsetPaper.Metric.Proof.Hull

/-!
# Proposition 4.5 (the interior case): proof

`prop4_5 : Prop4_5`.  The tangent space at the Fermat point is Hadamard (Lemma 2.2 (i)); `Σ̄_q Y`
is complete, CAT(1), of diameter `≤ π` (II.3.19); the given embedding agrees with the one of
`Geom.tangent_cone_embedding` (both are cone embeddings agreeing on the dense set of directions),
so its image is convex; (8) is the first-order condition at the Fermat point
(`Geom.fermat_first_order`) on directions, extended by density and continuity; the price
inequality is `tangent_price_le` for the shared bit.
-/

@[expose] public section

namespace CapsetPaper.PartI

open Set Filter Topology CapsetPaper.Geom

universe u

/-- Two cone embeddings that agree on the (dense) directions agree. -/
theorem cone_emb_agree {Y : Type} [MetricSpace Y] {y : Y} {Sig : Type} [MetricSpace Sig]
    {dir : (ℝ → Y) → Sig}
    (hdense : ∀ z : Sig, ∀ ε : ℝ, 0 < ε → ∃ c : ℝ → Y, IsGeodesicFrom c y ∧ dist (dir c) z < ε)
    {L : Type} [MetricSpace L] {emb emb' : ℝ → Sig → L} (h1 : IsConeEmbedding emb)
    (h2 : IsConeEmbedding emb')
    (hag : ∀ c : ℝ → Y, IsGeodesicFrom c y → ∀ t : ℝ, 0 ≤ t → emb t (dir c) = emb' t (dir c)) :
    ∀ t : ℝ, 0 ≤ t → ∀ ξ : Sig, emb t ξ = emb' t ξ := by
  intro t ht ξ
  apply dist_eq_zero.1
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_le_add'
  intro ε hε
  obtain ⟨c, hc, hcξ⟩ := hdense ξ (ε / (2 * t + 1)) (by positivity)
  have e1 : dist (emb t ξ) (emb t (dir c)) ≤ t * dist (dir c) ξ := by
    rw [h1 _ _ _ _ ht ht, dist_comm (dir c)]; exact coneDist_same_le ht _ _
  have e2 : dist (emb' t (dir c)) (emb' t ξ) ≤ t * dist (dir c) ξ := by
    rw [h2 _ _ _ _ ht ht]; exact coneDist_same_le ht _ _
  have htri := dist_triangle (emb t ξ) (emb t (dir c)) (emb' t ξ)
  have e3 : dist (emb t (dir c)) (emb' t ξ) = dist (emb' t (dir c)) (emb' t ξ) := by
    rw [hag c hc t ht]
  have hd : dist (dir c) ξ ≤ ε / (2 * t + 1) := hcξ.le
  have h4 : 2 * t * dist (dir c) ξ ≤ ε := by
    calc 2 * t * dist (dir c) ξ ≤ 2 * t * (ε / (2 * t + 1)) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith

theorem unit2_nonzero (k : Type u) [Field k] : (Tensor.unit 2 : Tensor k (Fin 3)).Nonzero :=
  ⟨fun (_ : Fin 3) => (0 : Fin 2), by simp [Tensor.unit]⟩

theorem prop4_5 : Prop4_5.{u} := by
  intro k _ _hcalc _hlim hgeod _hcat w hw Y _ P hHad x q hq hqx Sig _ dir hdir ω L _ cls htan PL
    hPL emb hemb hchar
  dsimp only
  have hY : IsCAT0 Y := hHad.1
  have hSig := directions_CAT1_proof Y hY q Sig dir hdir
  have hs : ∀ n, 0 ≤ tangentScale n := fun n => by show (0 : ℝ) ≤ (n : ℝ) + 1; positivity
  have hLhad : IsHadamard L :=
    ⟨ultralimit_CAT0 (Y := fun _ => Y) ω (fun _ => q) tangentScale cls htan.1 hs htan.2
      (fun _ => hY),
      (ultralimit_complete_geodesic_proof (fun _ => Y) ω (fun _ => q) tangentScale L cls htan.1 hs
        htan.2).1⟩
  -- the image of `emb` is convex
  obtain ⟨emb', hemb', hchar'⟩ := tangent_cone_embedding hY htan hdir
  have hagree := cone_emb_agree hdir.2.2 hemb hemb'.1
    (fun c hc t ht => by rw [hchar c hc t ht, hchar' c hc t ht])
  have himg : coneImage emb = coneImage emb' := by
    ext p
    constructor
    · rintro ⟨t, ht, ξ, rfl⟩; exact ⟨t, ht, ξ, (hagree t ht ξ).symm⟩
    · rintro ⟨t, ht, ξ, rfl⟩; exact ⟨t, ht, ξ, hagree t ht ξ⟩
  have hconv : IsConvexConeEmbedding emb := ⟨hemb, himg ▸ hemb'.2⟩
  have hgx : ∀ i, IsGeodesicFrom (geodPath q (x i)) q := fun i => by
    have hg := geodPath_spec (hY.1 q (x i))
    exact ⟨hg.1, dist q (x i), dist_pos.2 (hqx i), hg.2.2⟩
  refine ⟨⟨⟨hLhad, hdir.1, hSig.1, hSig.2, hconv, fun i => dist_pos.2 (hqx i)⟩, hw, ?_⟩, ?_, ?_⟩
  · -- (8): first variation on directions, then density
    have hdirs : ∀ c : ℝ → Y, IsGeodesicFrom c q →
        ∑ i, w i * Real.cos (dist (dir c) (directionOf dir q (x i))) ≤ 0 := by
      intro c hc
      have h := fermat_first_order hY hq hqx hc
      have e : ∀ i, dist (dir c) (directionOf dir q (x i)) = alexAngle c (geodPath q (x i)) :=
        fun i => hdir.2.1 c _ hc (hgx i)
      simp only [e]
      exact h
    intro v
    by_contra hpos
    push Not at hpos
    have hcont : Continuous fun v' : Sig => ∑ i, w i * Real.cos (dist v' (directionOf dir q (x i))) :=
      by fun_prop
    have hev := hcont.continuousAt.eventually (lt_mem_nhds hpos)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨c, hc, hcv⟩ := hdir.2.2 v ε hε
    have := hball hcv
    have := hdirs c hc
    linarith
  · -- the Fermat–Weber value
    haveI : Nonempty Y := ⟨q⟩
    unfold FW
    have hbdd : BddBelow (range fun p : Y => fw w x p) :=
      ⟨0, by rintro _ ⟨p, rfl⟩; unfold fw; exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (hw i) dist_nonneg⟩
    rw [le_antisymm (ciInf_le hbdd q) (le_ciInf hq)]
    rfl
  · exact tangent_price_le hgeod P hY hdir hemb hchar hPL (Tensor.unit 2) (unit2_nonzero k) x

end CapsetPaper.PartI

end

#print axioms CapsetPaper.PartI.prop4_5
