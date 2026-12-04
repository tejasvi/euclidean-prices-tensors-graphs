module

public import CapsetPaper.PartI.Proof.Prop4_3
public import CapsetPaper.PartI.Proof.Prop4_5
public import CapsetPaper.PartI.Proof.Lemma3_1

/-!
# Theorem 4.6 (the reduction)

`fw_le_delta3_of_coneIneq`: under the hypotheses of Theorem 4.6, (7) `FW_w(x) ≤ δ(x)` holds for
three sites of every Hadamard spectral space.  A weighted Fermat point exists (Lemma 3.1); if it is
a site, Proposition 4.3; otherwise Proposition 4.5 (with tangent-space models from Lemma 2.2) and
the cone inequality.

`thm4_6_of_cor3_3 : Cor3_3 → Thm4_6`: the second assertion of Theorem 4.6 is Corollary 3.3.
-/

@[expose] public section

namespace CapsetPaper.PartI

open Set Filter Topology CapsetPaper.Geom

universe u

/-- **(7) from the cone inequality** (first assertion of Theorem 4.6). -/
theorem fw_le_delta3_of_coneIneq {k : Type u} [Field k] (hcalc : H_calc k) (hlim : H_limits k)
    (hgeod : H_geod k) (hcat : H_cat k) (hpatch : H_patch k) {w : Fin 3 → ℝ}
    (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1) (hflat : IsFlatAdmissible w) (hCI : ConeInequality k w)
    (Y : Type) [MetricSpace Y] (P : SpectralSpace k Y) (hHad : IsHadamard Y) (x : Fin 3 → Y) :
    FW w x ≤ δ3 P x := by
  have hw0 : ∀ i, 0 ≤ w i := fun i => (hw i).1
  obtain ⟨q, -, hq⟩ := lemma3_1 Y hHad x w hw0
  by_cases hsite : ∃ i, q = x i
  · obtain ⟨i, rfl⟩ := hsite
    exact prop4_3 k hcalc hlim hgeod hcat hpatch w hw hflat Y P hHad x ⟨i, hq⟩
  push Not at hsite
  have hY : IsCAT0 Y := hHad.1
  -- tangent-space models at `q`
  set ω : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hω : IsNonprincipal ω := Filter.hyperfilter_le_cofinite
  obtain ⟨L, _, cls, hL⟩ := ultralimit_exists_proof (fun _ => Y) ω (fun _ => q) tangentScale
    (fun n => by show (0 : ℝ) ≤ (n : ℝ) + 1; positivity)
  have htan : IsTangentUltralimit ω q cls := ⟨hω, hL⟩
  have hg0 : IsGeodesicPath (geodPath q (x 0)) q (x 0) := geodPath_spec (hY.1 q (x 0))
  have hf0 : IsGeodesicFrom (geodPath q (x 0)) q :=
    ⟨hg0.1, dist q (x 0), dist_pos.2 (hsite 0), hg0.2.2⟩
  obtain ⟨Sig, _, dir, hdir⟩ := directions_completion_exists_proof Y q ⟨_, hf0⟩
  obtain ⟨⟨⟨PL, hPL⟩, -⟩, hrest⟩ := lemma2_2 k hcalc hlim hgeod hcat Y P hHad q ω L cls htan
  obtain ⟨emb, hemb, hchar, -⟩ := hrest Sig dir hdir
  have h45 := prop4_5 k hcalc hlim hgeod hcat w hw0 Y P hHad x q hq hsite Sig dir hdir ω L cls
    htan PL hPL emb hemb.1 hchar
  dsimp only at h45
  obtain ⟨hconf, hFW, hδ⟩ := h45
  have hcone := hCI L PL Sig emb _ _ hconf
  rw [hFW]
  exact hcone.trans hδ

/-- **Theorem 4.6** from Corollary 3.3. -/
theorem thm4_6_of_cor3_3 (h33 : Cor3_3.{u}) : Thm4_6.{u} := by
  intro k _ hcalc hlim hstar hgeod hcat hpatch w hw hflat hCI
  have h7 : ∀ (Y : Type) [MetricSpace Y] (P : SpectralSpace k Y), IsHadamard Y →
      ∀ x : Fin 3 → Y, FW w x ≤ δ3 P x := fun Y _ P hHad x =>
    fw_le_delta3_of_coneIneq hcalc hlim hgeod hcat hpatch hw hflat hCI Y P hHad x
  exact ⟨h7, h33 k hcalc hstar hgeod hcat w (fun i => (hw i).1) h7⟩

end CapsetPaper.PartI

end

#print axioms CapsetPaper.PartI.fw_le_delta3_of_coneIneq
#print axioms CapsetPaper.PartI.thm4_6_of_cor3_3
