module

public import CapsetPaper.PartIII.Stars.Chain
public import CapsetPaper.PartIII.Stars.Lemma

/-!
# From a skeleton with mergeable patterns to compatible star patterns

The text after Lemma 9.15: "a skeleton of `B(n^K)` with a compatible family `𝒫` of mergeable
patterns gives a family of pairwise compatible patterns of length `K` over `Z_{2n+1}`. Take each
point of `S \ ⋃𝒫` and the vertex `0` as words, and each `P ∈ 𝒫` as the pattern with stars on its
star set and the common letters of `P` elsewhere."

The letter of a box value `s` is `s/2` for even `s` and `q - (q - s)/2` for odd `s` (`q = 2n+1`),
that is `s · 2^{-1} = s (n + 1)` in `Z_q` (`boxLetter`). Values that differ by one get letters that
differ by `±n` (`boxLetter_sep`), and the boundary values `1, 2n` get letters `∓n`
(`boxLetter_bdry`). With Lemma 9.12 this gives `skel_family_sum`. For families whose members all
have `m` stars, `theta_ge_uniform` turns it into a lower bound for `Θ`, and `lt_root_uniform`,
`root_lt_uniform` locate the positive root of `x^K = N x^m + c_0`.
-/

@[expose] public section

namespace CapsetPaper.Shannon

open Finset

/-- The letter of a box value `s`: `s/2` for even `s`, `q - (q - s)/2` for odd `s`, i.e.
`s (n + 1)` in `Z_q`, `q = 2n+1`. -/
def boxLetter (n : ℕ) (s : ℤ) : ZMod (2 * n + 1) :=
  (s : ZMod (2 * n + 1)) * ((n + 1 : ℕ) : ZMod (2 * n + 1))

theorem natCast_succ_eq_neg (n : ℕ) :
    ((n + 1 : ℕ) : ZMod (2 * n + 1)) = -((n : ℕ) : ZMod (2 * n + 1)) := by
  rw [eq_neg_iff_add_eq_zero]
  have h : ((n + 1 : ℕ) : ZMod (2 * n + 1)) + ((n : ℕ) : ZMod (2 * n + 1)) =
      ((2 * n + 1 : ℕ) : ZMod (2 * n + 1)) := by
    push_cast
    ring
  rw [h, ZMod.natCast_self]

theorem boxLetter_sep {n : ℕ} {u v : ℤ} (h : |u - v| = 1) :
    SepL (boxLetter n u) (boxLetter n v) := by
  unfold SepL boxLetter
  rw [half_two_mul_add_one, natCast_succ_eq_neg]
  rcases int_abs_eq_one.mp h with h1 | h1
  · right
    have hu : u = v + 1 := by omega
    subst hu
    push_cast
    ring
  · left
    have hu : u = v - 1 := by omega
    subst hu
    push_cast
    ring

theorem boxLetter_bdry {n : ℕ} {s : ℤ} (h : s = 1 ∨ s = 2 * (n : ℤ)) :
    SepL (boxLetter n s) 0 := by
  unfold SepL boxLetter
  rw [half_two_mul_add_one, natCast_succ_eq_neg, sub_zero]
  rcases h with rfl | rfl
  · right
    push_cast
    ring
  · left
    have h2 : ((2 * (n : ℤ) : ℤ) : ZMod (2 * n + 1)) = -1 := by
      rw [eq_neg_iff_add_eq_zero]
      have h3 : ((2 * (n : ℤ) : ℤ) : ZMod (2 * n + 1)) + 1 =
          ((2 * n + 1 : ℕ) : ZMod (2 * n + 1)) := by
        push_cast
        ring
      rw [h3, ZMod.natCast_self]
    rw [h2]
    ring

theorem not_compatible_self {n : ℕ} (hn : 1 ≤ n) {d : ℕ} (P : Pattern (2 * n + 1) d) :
    ¬ Compatible P P := by
  rintro ⟨i, a, b, ha, hb, hab⟩
  rw [ha] at hb
  cases hb
  exact SepL.ne hn hab rfl

/-- Lemma 9.12 (the sum form) for a family indexed by a finite type. -/
theorem lem912_sum_indexed {n : ℕ} (hn : 1 ≤ n) {d : ℕ} {β : Type} [Fintype β]
    (f : β → Pattern (2 * n + 1) d) (hf : ∀ a b, a ≠ b → Compatible (f a) (f b)) (t : ℕ) :
    ∑ b, alphaPow (2 * n + 1) (t + (stars (f b)).card) ≤ alphaPow (2 * n + 1) (t + d) := by
  classical
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have h := hf a b hne
    rw [hab] at h
    exact not_compatible_self hn _ h
  have hF : ∀ P ∈ Finset.univ.image f, ∀ Q ∈ Finset.univ.image f, P ≠ Q → Compatible P Q := by
    intro P hP Q hQ hPQ
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hQ
    exact hf a b (fun e => hPQ (e ▸ rfl))
  have h := lem912_sum hn (Finset.univ.image f) hF t
  rwa [Finset.sum_image (fun a _ b _ e => hinj e)] at h

section Family

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The words and patterns of the correspondence, over the coordinates `ι`: the skeleton words
(points of `S \ U`), the patterns (letters of a representative `rep k` off the star set `J k`) and
the zero word. -/
def corrWord (n : ℕ) {κ : Type} (S U : Finset (ι → ℤ)) (J : κ → Finset ι) (rep : κ → ι → ℤ) :
    ({x : ι → ℤ // x ∈ S \ U} ⊕ κ ⊕ Unit) → ι → Option (ZMod (2 * n + 1))
  | Sum.inl x => fun i => some (boxLetter n (x.1 i))
  | Sum.inr (Sum.inl k) => fun i => if i ∈ J k then none else some (boxLetter n (rep k i))
  | Sum.inr (Sum.inr _) => fun _ => some 0

/-- The same family as patterns of length `K = |ι|`, through `σ : ι ≃ Fin K`. -/
def corrPat (n : ℕ) {K : ℕ} (σ : ι ≃ Fin K) {κ : Type} (S U : Finset (ι → ℤ))
    (J : κ → Finset ι) (rep : κ → ι → ℤ) (b : {x : ι → ℤ // x ∈ S \ U} ⊕ κ ⊕ Unit) :
    Pattern (2 * n + 1) K :=
  fun i' => corrWord n S U J rep b (σ.symm i')

/-- The skeleton words, the patterns and the zero word give
`a_{t+K} ≥ (|S \ ⋃𝒫| + 1) a_t + ∑_{P ∈ 𝒫} a_{t+|J(P)|}`, `K = |ι|`. -/
theorem skel_family_sum {n : ℕ} (hn : 1 ≤ n) {κ : Type} [Fintype κ] {S : Finset (ι → ℤ)}
    {P : κ → Finset (ι → ℤ)} {J : κ → Finset ι}
    (hS : IsSkelOn (fun _ => n) S) (hF : IsCompatFamily (fun _ => n) S P J) (t : ℕ) :
    ((S \ Finset.univ.biUnion P).card + 1) * alphaPow (2 * n + 1) t +
        ∑ k, alphaPow (2 * n + 1) (t + (J k).card) ≤
      alphaPow (2 * n + 1) (t + Fintype.card ι) := by
  classical
  obtain ⟨-, hbox, hadj⟩ := hS
  obtain ⟨hmerge, -, hcomp⟩ := hF
  have hne : ∀ k, (P k).Nonempty := by
    intro k
    rw [← Finset.card_pos, (hmerge k).2.1]
    positivity
  choose rep hrep using hne
  have hmemU : ∀ x, x ∈ S \ Finset.univ.biUnion P → ∀ k, x ∉ P k := by
    intro x hx k hxk
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hxk⟩)
  have hcompat : ∀ (b b' : {x : ι → ℤ // x ∈ S \ Finset.univ.biUnion P} ⊕ κ ⊕ Unit) (i : ι)
      (u v : ZMod (2 * n + 1)),
      corrWord n S (Finset.univ.biUnion P) J rep b i = some u →
      corrWord n S (Finset.univ.biUnion P) J rep b' i = some v → SepL u v →
      Compatible (corrPat n (Fintype.equivFin ι) S (Finset.univ.biUnion P) J rep b)
        (corrPat n (Fintype.equivFin ι) S (Finset.univ.biUnion P) J rep b') := by
    intro b b' i u v hu hv huv
    refine ⟨Fintype.equivFin ι i, u, v, ?_, ?_, huv⟩
    · simp only [corrPat, Equiv.symm_apply_apply]
      exact hu
    · simp only [corrPat, Equiv.symm_apply_apply]
      exact hv
  have hf : ∀ a b, a ≠ b → Compatible
      (corrPat n (Fintype.equivFin ι) S (Finset.univ.biUnion P) J rep a)
      (corrPat n (Fintype.equivFin ι) S (Finset.univ.biUnion P) J rep b) := by
    intro a b hab
    rcases a with x | k | u <;> rcases b with y | l | v
    · -- two skeleton words
      have hxy : x.1 ≠ y.1 := fun e => hab (congrArg Sum.inl (Subtype.ext e))
      obtain ⟨i, hi⟩ := hadj x.1 (Finset.mem_sdiff.mp x.2).1 y.1 (Finset.mem_sdiff.mp y.2).1 hxy
      exact hcompat _ _ i _ _ rfl rfl (boxLetter_sep hi)
    · -- a word and a pattern
      obtain ⟨i, hiJ, hi⟩ := (hmerge l).2.2.2.2 x.1 (Finset.mem_sdiff.mp x.2).1
        (hmemU x.1 x.2 l) (rep l) (hrep l)
      refine hcompat _ _ i _ _ rfl ?_ (boxLetter_sep hi)
      show (if i ∈ J l then none else some (boxLetter n (rep l i))) = _
      rw [ite_eq_right hiJ]
    · -- a word and the zero word
      obtain ⟨-, i, hi⟩ := hbox x.1 (Finset.mem_sdiff.mp x.2).1
      exact hcompat _ _ i _ _ rfl rfl (boxLetter_bdry hi)
    · -- a pattern and a word
      obtain ⟨i, hiJ, hi⟩ := (hmerge k).2.2.2.2 y.1 (Finset.mem_sdiff.mp y.2).1
        (hmemU y.1 y.2 k) (rep k) (hrep k)
      refine hcompat _ _ i _ _ ?_ rfl (boxLetter_sep hi).symm
      show (if i ∈ J k then none else some (boxLetter n (rep k i))) = _
      rw [ite_eq_right hiJ]
    · -- two patterns
      have hkl : k ≠ l := fun e => hab (by rw [e])
      obtain ⟨i, hik, hil, hi⟩ := hcomp k l hkl
      refine hcompat _ _ i _ _ ?_ ?_ (boxLetter_sep (hi (rep k) (hrep k) (rep l) (hrep l)))
      · show (if i ∈ J k then none else some (boxLetter n (rep k i))) = _
        rw [ite_eq_right hik]
      · show (if i ∈ J l then none else some (boxLetter n (rep l i))) = _
        rw [ite_eq_right hil]
    · -- a pattern and the zero word
      obtain ⟨x₀, hx₀, i, hiJ, hbd⟩ := (hmerge k).2.2.2.1
      have hagree : rep k i = x₀ i := (hmerge k).2.2.1 _ (hrep k) _ hx₀ i hiJ
      refine hcompat _ _ i _ _ ?_ rfl (boxLetter_bdry (s := rep k i) (by rw [hagree]; exact hbd))
      show (if i ∈ J k then none else some (boxLetter n (rep k i))) = _
      rw [ite_eq_right hiJ]
    · -- the zero word and a word
      obtain ⟨-, i, hi⟩ := hbox y.1 (Finset.mem_sdiff.mp y.2).1
      exact hcompat _ _ i _ _ rfl rfl (boxLetter_bdry hi).symm
    · -- the zero word and a pattern
      obtain ⟨x₀, hx₀, i, hiJ, hbd⟩ := (hmerge l).2.2.2.1
      have hagree : rep l i = x₀ i := (hmerge l).2.2.1 _ (hrep l) _ hx₀ i hiJ
      refine hcompat _ _ i _ _ rfl ?_
        (boxLetter_bdry (s := rep l i) (by rw [hagree]; exact hbd)).symm
      show (if i ∈ J l then none else some (boxLetter n (rep l i))) = _
      rw [ite_eq_right hiJ]
    · exact absurd rfl hab
  have hsum := lem912_sum_indexed hn _ hf t
  -- the numbers of stars
  have hstar_word : ∀ x, (stars (corrPat n (Fintype.equivFin ι) S (Finset.univ.biUnion P) J rep
      (Sum.inl x))).card = 0 := by
    intro x
    rw [Finset.card_eq_zero, stars, Finset.filter_eq_empty_iff]
    intro i' _
    simp [corrPat, corrWord]
  have hstar_zero : ∀ u, (stars (corrPat n (Fintype.equivFin ι) S (Finset.univ.biUnion P) J rep
      (Sum.inr (Sum.inr u)))).card = 0 := by
    intro u
    rw [Finset.card_eq_zero, stars, Finset.filter_eq_empty_iff]
    intro i' _
    simp [corrPat, corrWord]
  have hstar_pat : ∀ k, (stars (corrPat n (Fintype.equivFin ι) S (Finset.univ.biUnion P) J rep
      (Sum.inr (Sum.inl k)))).card = (J k).card := by
    intro k
    have e : stars (corrPat n (Fintype.equivFin ι) S (Finset.univ.biUnion P) J rep
        (Sum.inr (Sum.inl k))) = (J k).map (Fintype.equivFin ι).toEmbedding := by
      ext i'
      rw [Finset.mem_map_equiv]
      unfold stars
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, corrPat, corrWord]
      split_ifs with h
      · simp [h]
      · simp [h]
    rw [e, Finset.card_map]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hsum
  simp only [hstar_word, hstar_zero, hstar_pat, Nat.add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_unique, smul_eq_mul, one_mul, Fintype.card_coe] at hsum
  linarith

omit [DecidableEq ι] in
/-- The points of a family of disjoint mergeable patterns. -/
theorem card_biUnion_family {n : ℕ} {κ : Type} [Fintype κ] {S : Finset (ι → ℤ)}
    {P : κ → Finset (ι → ℤ)} {J : κ → Finset ι} (hF : IsCompatFamily (fun _ => n) S P J) :
    (Finset.univ.biUnion P).card = ∑ k, 2 ^ (J k).card := by
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun k _ => (hF.1 k).2.1
  · intro k _ l _ hkl
    exact hF.2.1 k l hkl

omit [DecidableEq ι] in
theorem biUnion_subset_family {n : ℕ} {κ : Type} [Fintype κ] {S : Finset (ι → ℤ)}
    {P : κ → Finset (ι → ℤ)} {J : κ → Finset ι} (hF : IsCompatFamily (fun _ => n) S P J) :
    Finset.univ.biUnion P ⊆ S :=
  Finset.biUnion_subset.mpr fun k _ => (hF.1 k).1

end Family

/-! ## Families whose members all have `m` stars -/

/-- A recursion `a_{t+K} ≥ c_0 a_t + N a_{t+m}` (`1 ≤ m < K`) gives `Θ ≥ r` for every positive root
of `x^K = N x^m + c_0`. -/
theorem theta_ge_uniform {n K m N c0 : ℕ} (hm0 : 1 ≤ m) (hmK : m < K)
    (hrec : ∀ t : ℕ, c0 * alphaPow (2 * n + 1) t + N * alphaPow (2 * n + 1) (t + m) ≤
      alphaPow (2 * n + 1) (t + K))
    (r : ℝ) (hr : 0 < r) (hroot : r ^ K = (N : ℝ) * r ^ m + c0) :
    r ≤ shannonCapacity (Cbar (2 * n + 1)) := by
  let c : ℕ → ℕ := fun j => c0 * (if j = 0 then 1 else 0) + N * (if j = m then 1 else 0)
  have h0 : 0 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
  have hm : m ∈ Finset.range K := Finset.mem_range.mpr hmK
  have hrec' : ∀ t : ℕ, ∑ j ∈ Finset.range K, c j * alphaPow (2 * n + 1) (t + j) ≤
      alphaPow (2 * n + 1) (t + K) := by
    intro t
    have e : ∑ j ∈ Finset.range K, c j * alphaPow (2 * n + 1) (t + j) =
        c0 * alphaPow (2 * n + 1) t + N * alphaPow (2 * n + 1) (t + m) := by
      simp only [c, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', h0, hm, ite_true, Nat.add_zero]
    rw [e]
    exact hrec t
  refine theta_ge_of_rec c hrec' r hr ?_
  have e : ∑ j ∈ Finset.range K, (c j : ℝ) * r ^ j = (N : ℝ) * r ^ m + c0 := by
    simp only [c, Nat.cast_add, Nat.cast_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', h0, hm, ite_true, pow_zero]
    ring
  rw [e]
  exact hroot

/-- The positive root of `x^K = N x^m + c_0` exists and is unique (`c_0 > 0`, `1 ≤ m < K`). -/
theorem root_uniform_exu {K m : ℕ} {N c0 : ℝ} (hN : 0 ≤ N) (hc0 : 0 < c0) (hmK : m < K)
    (hm0 : 1 ≤ m) : ∃! r : ℝ, 0 < r ∧ r ^ K = N * r ^ m + c0 := by
  let c : ℕ → ℝ := fun j => c0 * (if j = 0 then 1 else 0) + N * (if j = m then 1 else 0)
  have h0 : 0 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
  have hm : m ∈ Finset.range K := Finset.mem_range.mpr hmK
  have hc : ∀ j, 0 ≤ c j := by
    intro j
    simp only [c]
    split_ifs <;> linarith
  have hc0' : 0 < c 0 := by
    have hm0' : (0 : ℕ) ≠ m := by omega
    simp only [c, ↓reduceIte, hm0', mul_one, mul_zero, add_zero]
    exact hc0
  obtain ⟨r, ⟨hr, hroot⟩, huniq⟩ := root_exists_unique K c hc 0 (by omega) hc0'
  have e : ∀ x : ℝ, ∑ j ∈ Finset.range K, c j * x ^ j = N * x ^ m + c0 := by
    intro x
    simp only [c, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', h0, hm, ite_true, pow_zero]
    ring
  refine ⟨r, ⟨hr, by rw [hroot, e]⟩, fun y hy => huniq y ⟨hy.1, by rw [e]; exact hy.2⟩⟩

/-- A positive `x` with `x^K < N x^m + c_0` lies below every positive root (`m ≤ K`). -/
theorem lt_root_uniform {K m : ℕ} {N c0 r x : ℝ} (hN : 0 ≤ N) (hc0 : 0 ≤ c0) (hmK : m ≤ K)
    (hr : 0 < r) (hroot : r ^ K = N * r ^ m + c0) (hx : 0 < x) (hxp : x ^ K < N * x ^ m + c0) :
    x < r := by
  by_contra h
  have hrx : r ≤ x := le_of_not_gt h
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 1 ≤ k ∧ x = k * r :=
    ⟨x / r, by rw [le_div_iff₀ hr]; linarith, by field_simp⟩
  have hkm : k ^ m ≤ k ^ K := pow_le_pow_right₀ hk hmK
  have hk0 : 1 ≤ k ^ K := one_le_pow₀ hk
  have e : (k * r) ^ K = k ^ K * (N * r ^ m + c0) := by rw [mul_pow, hroot]
  have h1 : N * (k ^ m * r ^ m) ≤ N * (k ^ K * r ^ m) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkm (pow_pos hr m).le) hN
  have h2 : c0 ≤ k ^ K * c0 := le_mul_of_one_le_left hc0 hk0
  have : N * (k * r) ^ m + c0 ≤ (k * r) ^ K := by
    rw [e, mul_pow]
    nlinarith
  linarith

/-- A positive `x` with `x^K > N x^m + c_0` lies above every positive root (`m ≤ K`). -/
theorem root_lt_uniform {K m : ℕ} {N c0 r x : ℝ} (hN : 0 ≤ N) (hc0 : 0 ≤ c0) (hmK : m ≤ K)
    (hr : 0 < r) (hroot : r ^ K = N * r ^ m + c0) (hx : 0 < x) (hxp : N * x ^ m + c0 < x ^ K) :
    r < x := by
  by_contra h
  have hxr : x ≤ r := le_of_not_gt h
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 1 ≤ k ∧ r = k * x :=
    ⟨r / x, by rw [le_div_iff₀ hx]; linarith, by field_simp⟩
  have hkm : k ^ m ≤ k ^ K := pow_le_pow_right₀ hk hmK
  have hk0 : 1 ≤ k ^ K := one_le_pow₀ hk
  have hkK : 0 < k ^ K := by positivity
  have h1 : N * (k ^ m * x ^ m) ≤ N * (k ^ K * x ^ m) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkm (pow_pos hx m).le) hN
  have h2 : c0 ≤ k ^ K * c0 := le_mul_of_one_le_left hc0 hk0
  have h3 : k ^ K * (N * x ^ m + c0) < k ^ K * x ^ K := mul_lt_mul_of_pos_left hxp hkK
  rw [mul_pow, mul_pow] at hroot
  nlinarith

end CapsetPaper.Shannon
