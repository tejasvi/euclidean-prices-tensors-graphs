module

public import CapsetPaper.Metric.Proof.CAT0Basic
public import CapsetPaper.Metric.Proof.Ptolemy
public import CapsetPaper.Metric.Proof.L2Prod
public import CapsetPaper.Metric.Proof.RTree
public import CapsetPaper.Metric.Proof.Angle
public import CapsetPaper.Metric.Proof.FirstVariation
public import CapsetPaper.Metric.Proof.AngleTriangle
public import CapsetPaper.Metric.Proof.Cone
public import CapsetPaper.Metric.Proof.Directions
public import CapsetPaper.Metric.Proof.Ultralimit
public import CapsetPaper.Metric.Proof.CAT1Basic
public import CapsetPaper.Metric.Proof.ConeGeod
public import CapsetPaper.Metric.Proof.SphComp
public import CapsetPaper.Metric.Proof.ConeCN
public import CapsetPaper.Metric.Proof.ConeSector
public import CapsetPaper.Metric.Proof.Midpoints
public import CapsetPaper.Metric.Proof.ConeCAT1
public import CapsetPaper.Metric.Proof.DirCAT1
public import CapsetPaper.Metric.Proof.CAT1Angle
public import CapsetPaper.Metric.Proof.CAT1Strict
public import CapsetPaper.Metric.Proof.Join
public import CapsetPaper.Metric.Proof.Tangent
public import CapsetPaper.Metric.Proof.Projection
public import CapsetPaper.Metric.Proof.Hull
public import CapsetPaper.Metric.Proof.MeanWidth3
public import CapsetPaper.Metric.Proof.CAT0Comparison

/-!
# Metric-geometry proofs (index)

Group 1: `CAT0_iff_comparison_proof` (CN ⇔ comparison, `CAT0Comparison`), `cat0_stewart`, `cat0_uniquelyGeodesic`, `cat0_bergNikolaev`, `cat0_book_row`
(`CAT0Basic`), `cat0_Ptolemaic` (`Ptolemy`), `l2Prod_CAT0_proof` (`L2Prod`), `RTree_CAT0_proof`
(`RTree`).
Group 2: `cat0_angle_strict`, `cat0_alexAngle_le_compAngle` (`Angle`), `cat0_first_variation`
(`FirstVariation`), `alexAngle_triangle_proof` (`AngleTriangle`),
`cone_exists_proof`, `cone_antipodal_proof` (`Cone`), `CAT1_unique_geodesic_proof` (`CAT1Basic`),
`cone_isGeodesic` (`ConeGeod`), `cat1_sph_stewart` (`SphComp`),
`cone_CAT0_of_CAT1` (Berestovskii `⇐`, `ConeCN`), `cone_sector_proof` (`ConeSector`),
`berestovskii_proof` (Berestovskii, both directions; `⇒` via spherical Stewart and `π`-geodesics, `ConeCAT1`),
`directions_CAT1_proof` (II.3.19: `Σ̄_y Y` is CAT(1), diameter `≤ π`; the cone over `Σ̄` is CAT(0) by approximate midpoints, `DirCAT1`),
`CAT1_angle_comparison_proof` (II.1.7(4); convexity of `cos √w`, `CAT1Angle`),
`cat1_sphQ_tendsto` (CAT(1) angles are limits of spherical comparison cosines, `CAT1Strict`),
sector charts and the join formula (`Join`; Lemma 2.3 is `PartI.lemma2_3` in `PartI/Proof`).
Group 3 (tangent cones): `ultralimit_CAT0`, `tangent_dist`, `tangent_cone_embedding` (`Tangent`;
Lemma 2.2 is `PartI.lemma2_2`).
Group 4: `cat0_projection_proof` (projections onto complete convex sets, 1-Lipschitz, `Projection`),
`hadamard_fw_min_in_hull` (Fermat–Weber minimizers in the hull, `Hull`; Lemma 3.1 is `PartI.lemma3_1`),
`meanWidthThreePoints_proof : MeanWidthThreePoints` (Gaussian symmetry + `E|⟪a,G⟫| = ‖a‖√(2/π)`, `MeanWidth3`).
Group 3: `directions_completion_exists_proof` (`Directions`), `ultralimit_exists_proof`,
`ultralimit_isGeodesic`, `ultralimit_completeSpace`, `ultralimit_complete_geodesic_proof` (`Ultralimit`).
Auxiliary: `isGeodesicSpace_of_midpoints` (complete + midpoints ⇒ geodesic, `Midpoints`).
-/
