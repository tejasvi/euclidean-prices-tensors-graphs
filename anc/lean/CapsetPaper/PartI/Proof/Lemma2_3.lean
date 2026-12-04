module

public import CapsetPaper.Metric.Proof.Join
public import CapsetPaper.PartI.Statements

/-!
# Lemma 2.3 (join formula): proof

`lemma2_3 : Lemma2_3`, assembled from `Geom.target_ray`, `Geom.target_angle`, `Geom.pair_radial`
and `Geom.join_main` (`CapsetPaper/Metric/Proof/Join.lean`).
-/

@[expose] public section

namespace CapsetPaper.PartI

open Set Filter Topology CapsetPaper.Geom

universe u v

theorem lemma2_3 : Lemma2_3.{u, v} := by
  intro Sig _ K _ emb _hcomp hcat hdiam hcone ρ v hρ t vv ht hne
  dsimp only
  have hK : IsCAT0 K := cone_CAT0_of_CAT1 hcat hdiam hcone
  have hU : IsUniquelyGeodesic K := cat0_uniquelyGeodesic K hK
  have hι := hcone.1
  obtain ⟨H, hH⟩ : ∃ H : Fin 2 → ℝ, ∀ m, H m = dist (emb ρ v) (emb (t m) (vv m)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Fin 2 → ℝ, ∀ m, C m = (t m * Real.cos (dist v (vv m)) - ρ) / H m :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin 2 → ℝ, ∀ m, S m = t m * Real.sin (dist v (vv m)) / H m :=
    ⟨_, fun _ => rfl⟩
  have hray := fun m => target_ray hU hι hcat hdiam hρ (ht m) (hne m) (hH m) (hC m) (hS m)
  have hA : ∀ m, alexAngle (geodPath (emb ρ v) (emb (t m) (vv m))) (fun s => emb (ρ + s) v) =
      Real.arccos (C m) :=
    fun m => target_angle hU hι hcat hdiam hρ (ht m) (hne m) (hH m) (hC m) (hS m)
  have hCb : ∀ m, -1 ≤ C m ∧ C m ≤ 1 := fun m => by
    obtain ⟨-, -, hu, -, -, -⟩ := hray m
    have : C m ^ 2 ≤ 1 := by nlinarith [sq_nonneg (S m)]
    exact abs_le.1 ((sq_le_one_iff_abs_le_one _).1 this)
  have hcosA : ∀ m, Real.cos (alexAngle (geodPath (emb ρ v) (emb (t m) (vv m)))
      (fun s => emb (ρ + s) v)) = C m := fun m => by
    rw [hA m, Real.cos_arccos (hCb m).1 (hCb m).2]
  have hsinA : ∀ m, Real.sin (alexAngle (geodPath (emb ρ v) (emb (t m) (vv m)))
      (fun s => emb (ρ + s) v)) = S m := fun m => by
    obtain ⟨-, -, hu, hs0, -, -⟩ := hray m
    rw [hA m, Real.sin_arccos, show 1 - C m ^ 2 = S m ^ 2 by linarith, Real.sqrt_sq hs0]
  have hβrad : S 0 = 0 ∨ S 1 = 0 → Real.cos (angleAt (emb ρ v) (emb (t 0) (vv 0))
      (emb (t 1) (vv 1))) = C 0 * C 1 := fun hrad =>
    pair_radial hU hι hcat hdiam hρ (ht 0) (ht 1) (hne 0) (hne 1) (hH 0) (hC 0) (hS 0) (hH 1)
      (hC 1) (hS 1) hrad
  have hSzero : ∀ m, dist v (vv m) = 0 → S m = 0 := fun m hm => by
    rw [hS m, hm, Real.sin_zero, mul_zero, zero_div]
  have hSpi : ∀ m, dist v (vv m) = Real.pi → S m = 0 := fun m hm => by
    rw [hS m, hm, Real.sin_pi, mul_zero, zero_div]
  have hCpi : ∀ m, dist v (vv m) = Real.pi → C m = -1 := fun m hm => by
    have hHm : H m = ρ + t m := by
      rw [hH m]; exact cone_antipodal_proof Sig K emb hι v (vv m) ρ (t m) hρ.le (ht m) hm
    have hpos : 0 < ρ + t m := by linarith [ht m]
    rw [hC m, hm, Real.cos_pi, hHm]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m _hm
    refine ⟨?_, ?_, ?_⟩
    · rw [hι _ _ _ _ hρ.le (ht m), coneDist]
    · rw [hcosA m, hC m, hH m]
    · rw [hsinA m, hS m, hH m]
  · intro hall
    rw [hcosA 0, hcosA 1, hsinA 0, hsinA 1]
    by_cases hrad : S 0 = 0 ∨ S 1 = 0
    · rw [hβrad hrad]
      rcases hrad with h | h <;> rw [h] <;> ring
    · push Not at hrad
      have hs0 : 0 < S 0 := lt_of_le_of_ne (hray 0).2.2.2.1 (Ne.symm hrad.1)
      have hs1 : 0 < S 1 := lt_of_le_of_ne (hray 1).2.2.2.1 (Ne.symm hrad.2)
      exact join_main hK hι hcat hdiam hρ (ht 0) (ht 1) (hne 0) (hne 1) (hH 0) (hC 0) (hS 0)
        (hH 1) (hC 1) (hS 1) hs0 hs1
  · intro m hm
    refine ⟨by rw [hsinA m]; exact hSzero m hm, ?_⟩
    rw [hcosA 0, hcosA 1]
    apply hβrad
    fin_cases m
    · exact Or.inl (hSzero 0 hm)
    · exact Or.inr (hSzero 1 hm)
  · intro m hm
    refine ⟨by rw [hA m, hCpi m hm, Real.arccos_neg_one], ?_⟩
    rw [hcosA 0, hcosA 1]
    apply hβrad
    fin_cases m
    · exact Or.inl (hSpi 0 hm)
    · exact Or.inr (hSpi 1 hm)

end CapsetPaper.PartI

end

#print axioms CapsetPaper.PartI.lemma2_3
