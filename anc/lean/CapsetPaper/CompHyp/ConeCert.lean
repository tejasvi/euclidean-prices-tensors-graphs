module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Rat.Cast.Order

/-!
# `ConeCert`: the computational hypothesis for Theorems A and B

`ConeCert` states, with exact real-valued functions, what the ancillary checker of Part I verifies
for the 46 certificates `anc/exact/certificates/p0p<A>_0p<B>_<C>.cert.xz` (23 points `(a, b)` of
Table 2, charts `C ∈ {B, F}`): **every point of the chart's parameter domain is discarded by the
first-variation feasibility test, or is certified by the `D*`/distance bound, or is certified by
the side certificate on one of the three sides at one link position `s ∈ S_LIST`, against every
adversary datum.**  The proofs derive Theorems A and B from `ConeCert` and the reduction of
§3–§5 (the docstring of `PartI/Statements.lean` records the chain).

## Files (the ancillary directory `exact/` of the paper)

`check_cert.py` (82 lines), `checklib.py` (52), `cert.py` (597), `ia.py` (52), `dualn.py` (71),
and the 46 files `certificates/*.cert.xz`; `README.txt` lists the run (all 46 PASS,
33,409,769 leaves).  The constants below were generated from the certificate headers by
`tools/gen/partI/gen_conecert_data.py` (exact rationals of the IEEE doubles used by the checker).

## Correspondence with the code

| Lean | checker | paper |
|---|---|---|
| `certTable` (`â, b̂`) | `check_cert.up(hdr['a'])`, `up(hdr['b'])`: smallest double `≥` the header decimal | §6.5 |
| domain `Icc (th12min â b̂) π × … × [0,1] × [0,1]` | `checklib.initial_boxes` (coordinates `th12, th23, th13, sigma, nu`), `r2 = 1 - σ`, `r3 = σ` | §6.1 |
| `Chart.F` (`r₁ = λ = ν`), `Chart.B` (`r₁ = 1/μ`, `μ = ν`) | `chart` = `'F'`, `'B'` | §6.1 |
| `tri`, `eMu`, `xNu`, `calW` | `cert.tri`, `cert.exc`, `cert.sqx`, `cert.Wfull` | App. A, (14) |
| `Infeasible` (leaf code 1) | `cert.infeasible` (lines 35–54), `nphi = 13` | §6.1 (a): (10), (11) |
| `DstarBound` (leaf code 2) | `cert.Dstar_mv` = max of `_Dstar_mv4/3/2` with `_dstar_G*` (lines 130–340) | §6.1 (b), Lemmas 5.1, 5.2 |
| `SideCert c i s` (leaf code `3 + 12·i + j`, `s = S_LIST[j]`) | `cert.side_certify` (515–597), `side_setup` (359), `_geom` (369), `_W_pieces` (422), `comparison_angle_up` (343) | §6.1 (c), §6.4, Prop 5.5, App. A |
| `Adversary` | `side_certify`: `Zlo/Zhi` from (A1), (A2); piece discards by (A3), (A4) | Prop 5.5 (A1)–(A4) |
| side index `0, 1, 2` | `SIDES`: `[p2,p3]`, `[p2,p1]`, `[p3,p1]` (first-named endpoint is `p_i`) | §5.3 |

## The statement is pointwise; what is trusted

The checker certifies boxes.  `ConeCert` is the pointwise consequence: at every parameter point
one of the three alternatives holds, with the exact functions.  Deriving it from a PASS run uses,
and leaves unformalized:

1. **Floating-point soundness** of `ia.py` and `dualn.py`: outward widening (`4e-15` relative +
   `1e-300` absolute per operation; `1e-13` relative + `1e-15` absolute for `cos`, `sin`,
   `arccos`, assuming the platform library is that accurate), NaN-safe decisions.  This includes
   the enclosure of the exact numbers `θ - φ = (1 - s)θ` and `-(wᵢ cos φ + wⱼ cos(θ-φ))/w_k` by
   intervals built from the floating-point values `1 - s` and `-1/w_k` (their rounding is covered
   by the widening), and of the exact `θ^min` by the grid's lower ends (`arccos` of the double
   quotient, rounded down by `1e-12` relative and absolute).
2. **The tree traversal**: `check_cert.decode` rebuilds the leaves from the 2304 boxes of the
   initial grid by midpoint bisections and checks that the byte stream is consumed exactly, so
   the leaves tile the domain; `checklib.verify` dispatches each leaf code; the library hash in
   each header matches the four library files.
3. **Mathematics used inside the checker** (formalizable; not part of this statement): the mean
   value theorem behind the mean-value forms, in its version for Lipschitz, piecewise smooth
   functions (Lebourg's theorem with generalized gradients: the clipped-arm `D*` form has a kink
   at the clip); the derivative range (13) of `D*` (Lemma 5.2) for the clamped `D*` gradient;
   Lemma 5.3 (monotonicity of `𝒲` in `R_a, R_b, h` with derivatives in `[0, 1]`, concavity in
   `c`), used for the low-corner bounds, for the monotonicity in `μ` of the chart-B excess forms,
   and to reduce `ψᵢ` to the endpoints `π - ψⱼ^hi` and `min(gᵢ, π)` of its range; the fact that
   the checker applies (A4) only under stricter conditions than Proposition 5.5 (fewer
   constraints on the adversary, so a stronger verified claim); that the cancellation-free and
   the plain forms of `tri`, `e_μ`, `x_ν` are the same real function (`cert._isect` intersects two
   enclosures of one function); and that `cos² aⱼ + sin² aⱼ = 1` and `cos² a_k + sin² a_k = 1` at
   `d, h > 0`, which justifies clipping `cos β` to `[-1, 1]` in the low-corner bounds.

## Differences of form (flagged for the audit)

* **Angle range.**  The checker's angle intervals end at `PI_UP`, the double just above `π`
  (`7074237752028441 / 2^51`), so that configurations with `θᵢⱼ = π` lie in a box.  `ia.cos_0pi`
  and `ia.sin_0pi` clip their arguments to `[0, np.pi]`, so the enclosures (in particular
  `sin ≥ 0` in derivative enclosures) are valid for `θ ≤ π` only; the statement therefore covers
  `θᵢⱼ ∈ [θᵢⱼ^min, π]`, which contains every admissible configuration (by (12)).
* **Lower ends** are the exact reals `θ^min` of §6.1 (the grid's lower ends are smaller).
* **Weights** are the exact doubles `â ≥ a`, `b̂ ≥ b` (`certTable`), as verified by the checker.
* **Link positions** `s` are the exact doubles of `S_LIST` (side certificate) and of
  `np.linspace(0.02, 0.98, 13)` (feasibility test), not the decimals.
* **`D*` conventions.**  `harm3 α = (α₁⁻¹ + α₂⁻¹ + α₃⁻¹)⁻¹` if all `αₘ > 0`, else `0`.  For
  `α ≥ 0` this is the paper's convention in (3) ("the last term is zero if some `αᵢ = 0`").
  The domain also contains non-geometric angle triples, where arms may be negative; the checker
  clips arm enclosures at `1e-300` from below, which bounds `H` from above, so its certificate
  implies the statement with this convention.  In chart B, `1/α₁` is written `μ/(1 + μ k₁)`;
  the term is `0` unless `1 + μ k₁ > 0`, `α₂ > 0`, `α₃ > 0`.  The checker uses the chart-B `D*`
  term only where `1 + μ k₁ > 1e-12` on the box (and `α₂^hi, α₃^hi > 1e-12`), with arm enclosures
  clipped at `1e-300` as in chart F, so the same clipping argument applies: `H` of the clipped arms
  bounds from above both the formula `H` and `0`, and the clamped gradient factors `qₘ ∈ [0, 1]`
  enclose the generalized gradient of the clipped function.  **Bridge (to be proved with the
  chain):** for `α ≥ 0`, `ConeCert.Dstar α₀ α₁ α₂ = CapsetPaper.Dstar ![α₀, α₁, α₂]` ( `D*`,
  convention "some `αᵢ = 0`"), since "not all `> 0`" is "some `= 0`" there.  The conventions must
  not be unified: at a negative arm `D*` can be much smaller (e.g. `α = (1, 1, -0.6)` gives
  `-1.6` against `1.4`), and `ConeCert` would then claim more than the checker verifies.
* **Divisions** follow Lean (`x / 0 = 0`); at certified boxes the checker has bounded every
  denominator away from `0` (e.g. `ρ > 1e-7`, `h > 1e-9`), and data satisfying (A1)–(A4) lie in
  pieces where `h > 1e-9` (resp. `μh > 1e-9`).
* The side certificate requires `θᵢⱼ < π` (the checker requires `θᵢⱼ^hi < π - 1e-9`).
-/

@[expose] public section

namespace CapsetPaper.CompHyp

namespace ConeCert

/-! ### Data -/

/-- The 23 certified points of Table 2, as `(a, b, â, b̂)`: the decimals `a, b` of the
certificate headers and the weights verified by the checker, `â` (resp. `b̂`) the smallest IEEE
double `≥ a` (resp. `≥ b`), as exact rationals (`check_cert.up`).  Both charts are certified at
every point (46 certificate files). -/
def certTable : List (ℚ × ℚ × ℚ × ℚ) :=
  [(16 / 25, 16 / 25, 5764607523034235 / 9007199254740992, 5764607523034235 / 9007199254740992),
   (641 / 1000, 6253 / 10000, 360850920143061 / 562949953421312,
     5632201693989543 / 9007199254740992),
   (1309 / 2000, 781 / 1250, 1473802978056995 / 2251799813685248,
     1406924523590543 / 2251799813685248),
   (1311 / 2000, 6101 / 10000, 5904219111482721 / 9007199254740992,
     686911533164685 / 1125899906842624),
   (133 / 200, 61 / 100, 748723438050345 / 1125899906842624,
     2747195772696003 / 4503599627370496),
   (1339 / 2000, 381 / 625, 6030319901049095 / 9007199254740992,
     5490788665690109 / 9007199254740992),
   (1341 / 2000, 371 / 625, 1509831775075959 / 2251799813685248,
     5346673477614253 / 9007199254740992),
   (6857 / 10000, 5931 / 10000, 6176236528975899 / 9007199254740992,
     5342169877986883 / 9007199254740992),
   (7 / 10, 23 / 40, 6305039478318695 / 9007199254740992, 5179139571476071 / 9007199254740992),
   (3519 / 5000, 5743 / 10000, 6339266835486711 / 9007199254740992,
     646604316499719 / 1125899906842624),
   (881 / 1250, 221 / 400, 1587068508685363 / 2251799813685248,
     4976477588244399 / 9007199254740992),
   (7237 / 10000, 5519 / 10000, 814813762582007 / 1125899906842624,
     2485536634345777 / 4503599627370496),
   (7247 / 10000, 5261 / 10000, 6527517299910797 / 9007199254740992,
     1184671881979809 / 2251799813685248),
   (7471 / 10000, 657 / 1250, 1682319640804249 / 2251799813685248,
     2367091964145933 / 4503599627370496),
   (3 / 4, 103 / 200, 3 / 4, 4638707616191611 / 9007199254740992),
   (7747 / 10000, 4917 / 10000, 6977877262647847 / 9007199254740992,
     2214419936778073 / 4503599627370496),
   (4 / 5, 9 / 20, 3602879701896397 / 4503599627370496, 8106479329266893 / 18014398509481984),
   (8093 / 10000, 4471 / 10000, 7289526356861885 / 9007199254740992,
     2013559393397349 / 4503599627370496),
   (2089 / 2500, 3897 / 10000, 7526415697261573 / 9007199254740992,
     3510105549572565 / 9007199254740992),
   (17 / 20, 7 / 20, 1914029841632461 / 2251799813685248, 6305039478318695 / 18014398509481984),
   (9 / 10, 7 / 25, 8106479329266893 / 9007199254740992, 1261007895663739 / 4503599627370496),
   (2291 / 2500, 491 / 2000, 4127098698522323 / 4503599627370496,
     8845069668155655 / 36028797018963968),
   (2413 / 2500, 1357 / 10000, 4346874360338003 / 4503599627370496,
     4889107755473411 / 36028797018963968)]

/-- `checklib.S_LIST`, the link positions of the side certificate, as the exact doubles
`0.12, 0.2, 0.3, 0.38, 0.44, 0.5, 0.56, 0.62, 0.67, 0.72, 0.82, 0.9`. -/
def sideS : List ℚ :=
  [1080863910568919 / 9007199254740992, 3602879701896397 / 18014398509481984,
   5404319552844595 / 18014398509481984, 3422735716801577 / 9007199254740992,
   7926335344172073 / 18014398509481984, 1 / 2, 1261007895663739 / 2251799813685248,
   5584463537939415 / 9007199254740992, 6034823500676465 / 9007199254740992,
   3242591731706757 / 4503599627370496, 7385903388887613 / 9007199254740992,
   8106479329266893 / 9007199254740992]

/-- The 13 link positions of the feasibility test, `np.linspace(0.02, 0.98, 13)` as exact
doubles (`0.02, 0.1, 0.18, …, 0.98`; `cert.infeasible`, `nphi = 13`). -/
def feasS : List ℚ :=
  [5764607523034235 / 288230376151711744, 3602879701896397 / 36028797018963968,
   3242591731706757 / 18014398509481984, 1170935903116329 / 4503599627370496,
   6124895493223875 / 18014398509481984, 3783023686991217 / 9007199254740992, 1 / 2,
   326510972984361 / 562949953421312, 5944751508129055 / 9007199254740992,
   3332663724254167 / 4503599627370496, 3692951694443807 / 4503599627370496,
   8106479329266893 / 9007199254740992, 2206763817411543 / 2251799813685248]

/-- The two radial charts (§6.1): `F`: `r₁ = λ = ν ∈ [0, 1]`; `B`: `r₁ = 1/μ`, `μ = ν ∈ [0, 1]`,
every quantity involving `p₁` written as an excess over `r₁` (so `μ = 0` is included). -/
inductive Chart
  | F
  | B
  deriving DecidableEq

/-! ### Building blocks (Appendix A, (14)) -/

/-- `tri(x, y, c) = ((x - y)² + 2xy(1 - c))^{1/2}`, the distance `|x u, y u'|` in a cone when
`cos d(u, u') = c` (`cert.tri`; Lean's `Real.sqrt` is `0` on negative arguments, as the
checker's clipping at `0`). -/
noncomputable def tri (x y c : ℝ) : ℝ := Real.sqrt ((x - y) ^ 2 + 2 * x * y * (1 - c))

/-- `e_μ(r, c) = r(μr - 2c) / (1 + ((1 - μr)² + 2μr(1 - c))^{1/2})`; equals
`tri(r, 1/μ, c) - 1/μ` for `μ > 0` (`cert.exc`). -/
noncomputable def eMu (μ r c : ℝ) : ℝ :=
  r * (μ * r - 2 * c) / (1 + Real.sqrt ((1 - μ * r) ^ 2 + 2 * μ * r * (1 - c)))

/-- `x_ν(r, c) = r(νr + 2c) / (1 + ((1 - νr)² + 2νr(1 + c))^{1/2})`; equals
`tri(r, 1/ν, -c) - 1/ν` for `ν > 0` (`cert.sqx`). -/
noncomputable def xNu (ν r c : ℝ) : ℝ :=
  r * (ν * r + 2 * c) / (1 + Real.sqrt ((1 - ν * r) ^ 2 + 2 * ν * r * (1 + c)))

/-- The paper's `𝒲(R_a, R_b, h, c) = ½[R_a + R_b + (R_a² + h² + 2R_a h c)^{1/2} +
(R_b² + h² - 2R_b h c)^{1/2}]` (14) (`cert.Wfull`). -/
noncomputable def calW (Ra Rb h c : ℝ) : ℝ :=
  (Ra + Rb + Real.sqrt (Ra ^ 2 + h ^ 2 + 2 * Ra * h * c) +
    Real.sqrt (Rb ^ 2 + h ^ 2 - 2 * Rb * h * c)) / 2

/-- `H = (α₁⁻¹ + α₂⁻¹ + α₃⁻¹)⁻¹` if all arms are positive, `0` otherwise (see the module
docstring, "`D*` conventions"). -/
noncomputable def harm3 (α₁ α₂ α₃ : ℝ) : ℝ :=
  if 0 < α₁ ∧ 0 < α₂ ∧ 0 < α₃ then (α₁⁻¹ + α₂⁻¹ + α₃⁻¹)⁻¹ else 0

/-- `D*(α) = α₁ + α₂ + α₃ - H` (3), with `harm3`. -/
noncomputable def Dstar (α₁ α₂ α₃ : ℝ) : ℝ := α₁ + α₂ + α₃ - harm3 α₁ α₂ α₃

/-- The paper's `γ(A, B; C) = arccos ((cos C - cos A cos B) / (sin A sin B))` (Proposition 5.5);
`Real.arccos` clamps to `[0, π]` as the checker's `clip` + `arccos`. -/
noncomputable def gam (A B C : ℝ) : ℝ :=
  Real.arccos ((Real.cos C - Real.cos A * Real.cos B) / (Real.sin A * Real.sin B))

/-! ### The domain (§6.1) -/

/-- `θ₁₂^min = arccos ((b - 1)/a)`. -/
noncomputable def th12min (a b : ℝ) : ℝ := Real.arccos ((b - 1) / a)

/-- `θ₁₃^min = arccos ((a - 1)/b)`. -/
noncomputable def th13min (a b : ℝ) : ℝ := Real.arccos ((a - 1) / b)

/-- `θ₂₃^min = arccos (min ((1 - a)/b, (1 - b)/a, 1))`. -/
noncomputable def th23min (a b : ℝ) : ℝ := Real.arccos (min (min ((1 - a) / b) ((1 - b) / a)) 1)

/-! ### Leaf type (a): the feasibility test -/

/-- (10) fails at `u₁`, `u₂` or `u₃` (weights `w = (1, a, b)`):
`w_k + wᵢ cos θ_ki + wⱼ cos θ_kj > 0`. -/
def N1Fails (a b θ₁₂ θ₂₃ θ₁₃ : ℝ) : Prop :=
  0 < 1 + a * Real.cos θ₁₂ + b * Real.cos θ₁₃ ∨
    0 < a + 1 * Real.cos θ₁₂ + b * Real.cos θ₂₃ ∨
    0 < b + 1 * Real.cos θ₁₃ + a * Real.cos θ₂₃

/-- (11) fails for the ordered side `(i, j)` with far vertex `k` at `φ = s θᵢⱼ`, where it
applies (`θᵢⱼ < π`):
`wᵢ cos φ + wⱼ cos(θᵢⱼ - φ) + w_k cos min(φ + θᵢₖ, θᵢⱼ - φ + θⱼₖ, π) > 0`. -/
def N2Fails (wi wj wk θij θik θjk s : ℝ) : Prop :=
  θij < Real.pi ∧
    0 < wi * Real.cos (s * θij) + wj * Real.cos (θij - s * θij) +
      wk * Real.cos (min (min (s * θij + θik) (θij - s * θij + θjk)) Real.pi)

/-- **Leaf type (a)** (`cert.infeasible`): (10) fails at some `u_k`, or (11) fails for one of
the ordered sides `(1,2;3)`, `(2,3;1)`, `(1,3;2)` at one of the 13 positions `s ∈ feasS`. -/
def Infeasible (a b θ₁₂ θ₂₃ θ₁₃ : ℝ) : Prop :=
  N1Fails a b θ₁₂ θ₂₃ θ₁₃ ∨
    ∃ s ∈ feasS, N2Fails 1 a b θ₁₂ θ₁₃ θ₂₃ s ∨ N2Fails a b 1 θ₂₃ θ₁₂ θ₁₃ s ∨
      N2Fails 1 b a θ₁₃ θ₁₂ θ₂₃ s

/-! ### Leaf type (b): the `D*`/distance bound -/

/-- **Leaf type (b)** (`cert.Dstar_mv`), `G ≥ 0` for `L = max(D*(α), d₁₂, d₁₃, d₂₃)`, in the
chart's form (Appendix A):
* chart F (`r₁ = λ = ν`): `λ + a r₂ + b r₃ ≤ max(D*(α), d₁₂, d₁₃, d₂₃)` with
  `dᵢⱼ = tri(rᵢ, rⱼ, cos θᵢⱼ)` and arms `αᵢ = ½(dᵢⱼ + dᵢₖ - dⱼₖ)`;
* chart B (`μ = ν`), everything reduced by `r₁`: `a r₂ + b r₃ ≤ max(D* - r₁, e₁₂, e₁₃)` with
  `e₁ⱼ = e_μ(rⱼ, cos θ₁ⱼ)`, `d₂₃ = tri(r₂, r₃, cos θ₂₃)`, `k₁ = ½(e₁₂ + e₁₃ - d₂₃)`,
  `α₂ = ½(e₁₂ - e₁₃ + d₂₃)`, `α₃ = ½(e₁₃ - e₁₂ + d₂₃)`, and
  `D* - r₁ = ½(e₁₂ + e₁₃ + d₂₃) - H`, `H = (μ/(1 + μk₁) + α₂⁻¹ + α₃⁻¹)⁻¹`.
Here `r₂ = 1 - σ`, `r₃ = σ`. -/
def DstarBound : Chart → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop
  | .F, a, b, θ₁₂, θ₂₃, θ₁₃, σ, ν =>
    let r₁ := ν
    let r₂ := 1 - σ
    let r₃ := σ
    let d₁₂ := tri r₁ r₂ (Real.cos θ₁₂)
    let d₁₃ := tri r₁ r₃ (Real.cos θ₁₃)
    let d₂₃ := tri r₂ r₃ (Real.cos θ₂₃)
    r₁ + a * r₂ + b * r₃ ≤
      max (max (Dstar ((d₁₂ + d₁₃ - d₂₃) / 2) ((d₁₂ + d₂₃ - d₁₃) / 2) ((d₁₃ + d₂₃ - d₁₂) / 2))
        d₁₂) (max d₁₃ d₂₃)
  | .B, a, b, θ₁₂, θ₂₃, θ₁₃, σ, ν =>
    let μ := ν
    let r₂ := 1 - σ
    let r₃ := σ
    let e₁₂ := eMu μ r₂ (Real.cos θ₁₂)
    let e₁₃ := eMu μ r₃ (Real.cos θ₁₃)
    let d₂₃ := tri r₂ r₃ (Real.cos θ₂₃)
    let k₁ := (e₁₂ + e₁₃ - d₂₃) / 2
    let α₂ := (e₁₂ - e₁₃ + d₂₃) / 2
    let α₃ := (e₁₃ - e₁₂ + d₂₃) / 2
    let H := if 0 < 1 + μ * k₁ ∧ 0 < α₂ ∧ 0 < α₃ then (μ / (1 + μ * k₁) + α₂⁻¹ + α₃⁻¹)⁻¹ else 0
    a * r₂ + b * r₃ ≤ max (max ((e₁₂ + e₁₃ + d₂₃) / 2 - H) e₁₂) e₁₃

/-! ### Leaf type (c): the side certificate -/

/-- (A1) of Proposition 5.5: `max(|θᵢₖ - φ|, |θⱼₖ - (θ - φ)|) ≤ ζ ≤ min(φ + θᵢₖ, θ - φ + θⱼₖ, π)`. -/
def AdvA1 (θ θik θjk φ ζ : ℝ) : Prop :=
  max |θik - φ| |θjk - (θ - φ)| ≤ ζ ∧ ζ ≤ min (min (φ + θik) (θ - φ + θjk)) Real.pi

/-- (A2) of Proposition 5.5: `wᵢ cos φ + wⱼ cos(θ - φ) + w_k cos ζ ≤ 0`. -/
def AdvA2 (θ wi wj wk φ ζ : ℝ) : Prop :=
  wi * Real.cos φ + wj * Real.cos (θ - φ) + wk * Real.cos ζ ≤ 0

/-- (A3) of Proposition 5.5: `ψᵢ + ψⱼ ≥ π`. -/
def AdvA3 (ψi ψj : ℝ) : Prop := Real.pi ≤ ψi + ψj

/-- (A4) of Proposition 5.5: if `0 < ζ < π`, `θⱼₖ < π` and `(θ - φ) + ζ + θⱼₖ < 2π`, then
`ψⱼ ≤ γ(θ - φ, ζ; θⱼₖ)`, and if `0 < ζ < π`, `θᵢₖ < π` and `φ + ζ + θᵢₖ < 2π`, then
`ψᵢ ≤ γ(φ, ζ; θᵢₖ)`. -/
def AdvA4 (θ θik θjk φ ζ ψi ψj : ℝ) : Prop :=
  ((0 < ζ ∧ ζ < Real.pi ∧ θjk < Real.pi ∧ (θ - φ) + ζ + θjk < 2 * Real.pi) →
      ψj ≤ gam (θ - φ) ζ θjk) ∧
    ((0 < ζ ∧ ζ < Real.pi ∧ θik < Real.pi ∧ φ + ζ + θik < 2 * Real.pi) → ψi ≤ gam φ ζ θik)

/-- The adversary's constraints (A1)–(A4) of Proposition 5.5 on link data `(ζ, ψᵢ, ψⱼ)`, for the
side point at link position `φ` on a side with link angle `θ = θᵢⱼ`, far angles `θᵢₖ, θⱼₖ`
and weights `wᵢ, wⱼ, w_k`. -/
def Adversary (θ θik θjk wi wj wk φ ζ ψi ψj : ℝ) : Prop :=
  AdvA1 θ θik θjk φ ζ ∧ AdvA2 θ wi wj wk φ ζ ∧ AdvA3 ψi ψj ∧ AdvA4 θ θik θjk φ ζ ψi ψj

/-- **Side certificate, chart F** on the side `[pᵢ, pⱼ]` (radii `rᵢ, rⱼ`) with far point `p_k`
(radius `r_k`), at `φ = sθ`, `θ = θᵢⱼ` (15): side point `y = ρv` with
`ρ = rᵢ rⱼ sin θ / (rᵢ sin φ + rⱼ sin(θ - φ))`, `Rᵢ = tri(ρ, rᵢ, cos φ)`,
`Rⱼ = tri(ρ, rⱼ, cos(θ - φ))`, `cos aⱼ = (rⱼ cos(θ - φ) - rᵢ cos φ)/dᵢⱼ`,
`sin aⱼ = (rⱼ sin(θ - φ) + rᵢ sin φ)/dᵢⱼ`, `dᵢⱼ = tri(rᵢ, rⱼ, cos θ)`.  The claim: `θ < π`, and
for all `(ζ, ψᵢ, ψⱼ) ∈ [0, π]³` satisfying (A1)–(A4),
`FW ≤ max(𝒲(Rᵢ, Rⱼ, h, cos βⱼ), 𝒲(Rⱼ, Rᵢ, h, cos βᵢ))`, where `h = tri(ρ, r_k, cos ζ)`,
`cos a_k = (r_k cos ζ - ρ)/h`, `sin a_k = r_k sin ζ / h` (Lemma 2.3) and (16)
`cos βⱼ = cos aⱼ cos a_k + sin aⱼ sin a_k cos ψⱼ`,
`cos βᵢ = -cos aⱼ cos a_k + sin aⱼ sin a_k cos ψᵢ`. -/
def SideF (θ θik θjk wi wj wk ri rj rk s FW : ℝ) : Prop :=
  θ < Real.pi ∧
    let φ := s * θ
    let ρ := ri * rj * Real.sin θ / (ri * Real.sin φ + rj * Real.sin (θ - φ))
    let d := tri ri rj (Real.cos θ)
    let Ri := tri ρ ri (Real.cos φ)
    let Rj := tri ρ rj (Real.cos (θ - φ))
    let caj := (rj * Real.cos (θ - φ) - ri * Real.cos φ) / d
    let saj := (rj * Real.sin (θ - φ) + ri * Real.sin φ) / d
    ∀ ζ ψi ψj : ℝ, ζ ∈ Set.Icc 0 Real.pi → ψi ∈ Set.Icc 0 Real.pi → ψj ∈ Set.Icc 0 Real.pi →
      Adversary θ θik θjk wi wj wk φ ζ ψi ψj →
        let h := tri ρ rk (Real.cos ζ)
        let cak := (rk * Real.cos ζ - ρ) / h
        let sak := rk * Real.sin ζ / h
        FW ≤ max (calW Ri Rj h (caj * cak + saj * sak * Real.cos ψj))
          (calW Rj Ri h (-(caj * cak) + saj * sak * Real.cos ψi))

/-- **Side certificate, chart B, side `[p₂, p₃]`** (far point `p₁`; Appendix A): `ρ, Rᵢ, Rⱼ, aⱼ`
as in chart F with `rᵢ = r₂`, `rⱼ = r₃`; for given `ζ`, `e_h = h - r₁ = e_μ(ρ, cos ζ)`,
`μh = 1 + μ e_h`, `ν_h = μ/(1 + μ e_h)`, `cos a_k = (cos ζ - μρ)/(μh)`,
`sin a_k = sin ζ/(μh)`, and
`𝒲(R_a, R_b, h, c) - r₁ = ½[R_a + R_b + x_{ν_h}(R_a, c) + x_{ν_h}(R_b, -c)] + e_h`. -/
def SideB23 (θ θik θjk wi wj wk ri rj μ s FW : ℝ) : Prop :=
  θ < Real.pi ∧
    let φ := s * θ
    let ρ := ri * rj * Real.sin θ / (ri * Real.sin φ + rj * Real.sin (θ - φ))
    let d := tri ri rj (Real.cos θ)
    let Ri := tri ρ ri (Real.cos φ)
    let Rj := tri ρ rj (Real.cos (θ - φ))
    let caj := (rj * Real.cos (θ - φ) - ri * Real.cos φ) / d
    let saj := (rj * Real.sin (θ - φ) + ri * Real.sin φ) / d
    ∀ ζ ψi ψj : ℝ, ζ ∈ Set.Icc 0 Real.pi → ψi ∈ Set.Icc 0 Real.pi → ψj ∈ Set.Icc 0 Real.pi →
      Adversary θ θik θjk wi wj wk φ ζ ψi ψj →
        let eh := eMu μ ρ (Real.cos ζ)
        let muh := 1 + μ * eh
        let nuh := μ / muh
        let cak := (Real.cos ζ - μ * ρ) / muh
        let sak := Real.sin ζ / muh
        let WB := fun Ra Rb c : ℝ => (Ra + Rb + xNu nuh Ra c + xNu nuh Rb (-c)) / 2 + eh
        FW ≤ max (WB Ri Rj (caj * cak + saj * sak * Real.cos ψj))
          (WB Rj Ri (-(caj * cak) + saj * sak * Real.cos ψi))

/-- **Side certificate, chart B, sides `[pᵢ, p₁]`, `i ∈ {2, 3}`** (far point `p_k` finite;
Appendix A): with `θ = θᵢ₁`, `φ = sθ`,
`ρ = rᵢ sin θ / (μ rᵢ sin φ + sin(θ - φ))`, `eⱼ = Rⱼ - r₁ = e_μ(ρ, cos(θ - φ))`,
`νⱼ = μ/(1 + μ eⱼ)`, `Rᵢ = tri(ρ, rᵢ, cos φ)`, `m = 1 + μ e_μ(rᵢ, cos θ)`,
`cos aⱼ = (cos(θ - φ) - μ rᵢ cos φ)/m`, `sin aⱼ = (sin(θ - φ) + μ rᵢ sin φ)/m`; `h`, `a_k` as in
chart F; and
`𝒲(Rᵢ, Rⱼ, h, c) - r₁ = ½[Rᵢ + tri(Rᵢ, h, -c) + x_{νⱼ}(h, -c)] + eⱼ`,
`𝒲(Rⱼ, Rᵢ, h, c) - r₁ = ½[Rᵢ + x_{νⱼ}(h, c) + tri(Rᵢ, h, c)] + eⱼ`. -/
def SideB1 (θ θik θjk wi wj wk ri rk μ s FW : ℝ) : Prop :=
  θ < Real.pi ∧
    let φ := s * θ
    let ρ := ri * Real.sin θ / (μ * ri * Real.sin φ + Real.sin (θ - φ))
    let Ri := tri ρ ri (Real.cos φ)
    let ej := eMu μ ρ (Real.cos (θ - φ))
    let nuj := μ / (1 + μ * ej)
    let m := 1 + μ * eMu μ ri (Real.cos θ)
    let caj := (Real.cos (θ - φ) - μ * ri * Real.cos φ) / m
    let saj := (Real.sin (θ - φ) + μ * ri * Real.sin φ) / m
    ∀ ζ ψi ψj : ℝ, ζ ∈ Set.Icc 0 Real.pi → ψi ∈ Set.Icc 0 Real.pi → ψj ∈ Set.Icc 0 Real.pi →
      Adversary θ θik θjk wi wj wk φ ζ ψi ψj →
        let h := tri ρ rk (Real.cos ζ)
        let cak := (rk * Real.cos ζ - ρ) / h
        let sak := rk * Real.sin ζ / h
        let cbj := caj * cak + saj * sak * Real.cos ψj
        let cbi := -(caj * cak) + saj * sak * Real.cos ψi
        FW ≤ max ((Ri + tri Ri h (-cbj) + xNu nuj h (-cbj)) / 2 + ej)
          ((Ri + xNu nuj h cbi + tri Ri h cbi) / 2 + ej)

/-- **Leaf type (c)** (`cert.side_certify`, leaf code `3 + 12·side + j`, `s = S_LIST[j]`): the
side certificate of Proposition 5.5 on side `0 = [p₂, p₃]`, `1 = [p₂, p₁]` or `2 = [p₃, p₁]`
(first-named endpoint `pᵢ`) at link position `s`, in the chart's form; `r₂ = 1 - σ`, `r₃ = σ`,
weights `(1, a, b)`, and `FW = λ + a r₂ + b r₃` (chart F) or `a r₂ + b r₃` (chart B, reduced by
`r₁`).  The data `(θᵢⱼ, θᵢₖ, θⱼₖ, wᵢ, wⱼ, w_k, rᵢ, rⱼ, r_k)` per side are those of
`cert.side_setup` and `cert._geom`. -/
def SideCert : Chart → Fin 3 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop
  | .F, 0, s, a, b, θ₁₂, θ₂₃, θ₁₃, σ, ν =>
      SideF θ₂₃ θ₁₂ θ₁₃ a b 1 (1 - σ) σ ν s (ν + a * (1 - σ) + b * σ)
  | .F, 1, s, a, b, θ₁₂, θ₂₃, θ₁₃, σ, ν =>
      SideF θ₁₂ θ₂₃ θ₁₃ a 1 b (1 - σ) ν σ s (ν + a * (1 - σ) + b * σ)
  | .F, 2, s, a, b, θ₁₂, θ₂₃, θ₁₃, σ, ν =>
      SideF θ₁₃ θ₂₃ θ₁₂ b 1 a σ ν (1 - σ) s (ν + a * (1 - σ) + b * σ)
  | .B, 0, s, a, b, θ₁₂, θ₂₃, θ₁₃, σ, ν =>
      SideB23 θ₂₃ θ₁₂ θ₁₃ a b 1 (1 - σ) σ ν s (a * (1 - σ) + b * σ)
  | .B, 1, s, a, b, θ₁₂, θ₂₃, θ₁₃, σ, ν =>
      SideB1 θ₁₂ θ₂₃ θ₁₃ a 1 b (1 - σ) σ ν s (a * (1 - σ) + b * σ)
  | .B, 2, s, a, b, θ₁₂, θ₂₃, θ₁₃, σ, ν =>
      SideB1 θ₁₃ θ₂₃ θ₁₂ b 1 a σ (1 - σ) ν s (a * (1 - σ) + b * σ)

/-! ### Certified points -/

/-- A parameter point `(θ₁₂, θ₂₃, θ₁₃, σ, ν)` of a chart is **certified** for the weights
`(1, a, b)`: leaf type (a), (b) or (c) holds there. -/
def Certified (c : Chart) (a b θ₁₂ θ₂₃ θ₁₃ σ ν : ℝ) : Prop :=
  Infeasible a b θ₁₂ θ₂₃ θ₁₃ ∨ DstarBound c a b θ₁₂ θ₂₃ θ₁₃ σ ν ∨
    ∃ i : Fin 3, ∃ s ∈ sideS, SideCert c i (s : ℝ) a b θ₁₂ θ₂₃ θ₁₃ σ ν

end ConeCert

open ConeCert in
/-- **`ConeCert`** (computational hypothesis for Theorems A and B; see the module docstring for
the files, the correspondence with the checker and what is trusted).  For each of the 23 points
of `certTable`, with the verified weights `(1, â, b̂)`, and for both charts, every parameter
point of the domain
`θ₁₂ ∈ [θ₁₂^min, π]`, `θ₂₃ ∈ [θ₂₃^min, π]`, `θ₁₃ ∈ [θ₁₃^min, π]`, `σ ∈ [0, 1]`, `ν ∈ [0, 1]`
(`θ^min` computed from `â, b̂`) is certified. -/
def ConeCert : Prop :=
  ∀ p ∈ certTable, ∀ c : Chart, ∀ θ₁₂ θ₂₃ θ₁₃ σ ν : ℝ,
    let a : ℝ := (p.2.2.1 : ℝ)
    let b : ℝ := (p.2.2.2 : ℝ)
    θ₁₂ ∈ Set.Icc (th12min a b) Real.pi → θ₂₃ ∈ Set.Icc (th23min a b) Real.pi →
      θ₁₃ ∈ Set.Icc (th13min a b) Real.pi → σ ∈ Set.Icc 0 1 → ν ∈ Set.Icc 0 1 →
        Certified c a b θ₁₂ θ₂₃ θ₁₃ σ ν

end CapsetPaper.CompHyp

end
