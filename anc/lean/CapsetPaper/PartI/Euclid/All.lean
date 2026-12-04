module

public import CapsetPaper.PartI.Euclid.FlatAdm
public import CapsetPaper.PartI.Euclid.FlatIneq
public import CapsetPaper.PartI.Euclid.WMono
public import CapsetPaper.PartI.Euclid.FlatFail
public import CapsetPaper.PartI.Euclid.Coverage
public import CapsetPaper.PartI.Euclid.Group
public import CapsetPaper.PartI.Euclid.Dist
public import CapsetPaper.PartI.Euclid.DstarCalc
public import CapsetPaper.PartI.Euclid.Generic
public import CapsetPaper.PartI.Euclid.Charts
public import CapsetPaper.PartI.Euclid.Tripod
public import CapsetPaper.PartI.Euclid.PriceGroup
public import CapsetPaper.PartI.Euclid.Scaled
public import CapsetPaper.PartI.Euclid.EuclidPoint
public import CapsetPaper.PartI.Euclid.Relabel
public import CapsetPaper.PartI.Euclid.Concise
public import CapsetPaper.PartI.Euclid.Outside
public import CapsetPaper.PartI.Euclid.TripodBound
public import CapsetPaper.PartI.Euclid.ConciseRed
public import CapsetPaper.PartI.Euclid.Criterion
public import CapsetPaper.PartI.Euclid.StarBound

/-!
# Part I, Euclidean slice (Part I) — index

* `FlatAdm` — `lemma_4_1 : Lemma4_1`.
* `FlatIneq` — `lemma_4_2 : Lemma4_2` (strong duality by first-order conditions instead of Sion's
  minimax theorem; planar realization and barycentric transfer from `ℝⁿ`).
* `WMono` — `lemma_5_3 : Lemma5_3`.
* `FlatFail` — `lemma_7_1 : Lemma7_1` (explicit bounds).
* `Coverage` — `lemma_6_1 : Lemma6_1`, `lemma_6_1_bridge : Lemma6_1_bridge`.
* `Group` — grouped unit tensors and shared labels (`diag_le_diag`, `diag_range_le_group`, …).
* `Dist` — `lemma_5_1 : Lemma5_1` (`dist_le_delta3`: the lower half of (4) in a spectral space).
* `DstarCalc` — `lemma_5_2_calc` (the calculus part of Lemma 5.2).
* `Generic` — `lemma_3_5 : Lemma3_5`.
* `Charts` — `ConeCert` chart identities: `harm3_bridge`, `eMu_eq`, `xNu_eq`, radius forms
  `DstarBoundR`, `SideCertR` with homogeneity, chart B → chart F (`dstarBound_B`, `sideCertR_of_B`),
  and the normalization `certified_radii`.
* `Tripod` — Gromov arms (`gromovArms`, additivity, nonnegativity), homogeneity of `D*`, and
  `map_diag`/`map_unit`/`map_group` (tensors along maps of parties).
* `PriceGroup` — `price_group`: `H(T; q ∘ ℓ) = H(T grouped along ℓ; q)`.
* `Scaled` — rescaled spectral spaces (`Scaled Z W`, `scaledSpectral`), Hadamard preserved;
  Euclidean spaces are Hadamard (`isHadamard_inner`, `isHadamard_E2`).
* `EuclidPoint` — `lemma_3_4 : Lemma3_4`.
* `Relabel` — grouping along a placement: monotone, commutes with `⊗`, and for bijective
  placements with `⊕` and `⟨r⟩`; `relabelPoint` (spectral points pulled back along bijections).
* `Concise` — `PolyGeneric` (generic = off a nonzero polynomial), intersections of generic
  properties over infinite fields, generic local ranks (`polyGeneric_localRank`).
* `Outside` — `prop_1_1 : Prop1_1` (Euclidean spectral point of a triangle `euclid_point`, zero
  padding `exists_le_ofArray`, tensor powers, generic conciseness, Lemmas 3.4, 3.5, 7.1).
* `TripodBound` — `lemma_5_2 : Lemma5_2` (`dstar_le_delta3_tripod`: (H3) on the wires, (H1)
  over the algebraic closure, (H10); with `lemma_5_2_calc`).
* `ConciseRed` — `exists_concise`: every tensor is restriction-equivalent to one with local
  bases of sizes `r_j(T)` (projections `B L` fixing the flattening at each party).
* `Criterion` — `realize_spectralPoint` (a spectral point on three parties is realized in a
  Hadamard spectral space, by (H1), (H5), (H6)).
* `StarBound` — `star_bound_dims` (the star bound with local dimensions at every point `p`, by
  moving indices (H1) on the local form).  Prop 3.2 and Cor 3.3 themselves are
  `CapsetPaper.PartI.prop3_2`, `CapsetPaper.PartI.cor3_3`.
-/
