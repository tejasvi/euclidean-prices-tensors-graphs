module

public import CapsetPaper.Tensor.Strassen.Abstract.Basic
public import CapsetPaper.Tensor.Strassen.Abstract.Total
public import CapsetPaper.Tensor.Strassen.Abstract.Catalytic
public import CapsetPaper.Tensor.Strassen.Abstract.Extension
public import CapsetPaper.Tensor.Strassen.Abstract.Duality
public import CapsetPaper.Tensor.Strassen.Restrict
public import CapsetPaper.Tensor.Strassen.Laws
public import CapsetPaper.Tensor.Strassen.Quotient
public import CapsetPaper.Tensor.Strassen.RankLemmas
public import CapsetPaper.Tensor.Strassen.Main

/-!
# G5′: Strassen's spectral theorem — index

`CapsetPaper.strassenDuality : ∀ (K) [Field K], StrassenDuality K` (in `Main.lean`), the frozen
statement of `CapsetPaper/Spectral/Point.lean`.

* `Abstract/` — rank duality for Strassen preorders on commutative semirings
  (`Strassen.exists_monHom_ark`, `Strassen.monHom_le_ark`), proved by Zorn's lemma on "good"
  preorders, an extension lemma (catalysts and weights) and the cut homomorphism of a total
  Strassen preorder.
* `Restrict`, `Laws`, `Quotient`, `RankLemmas` — the semiring of restriction-equivalence classes of
  tensors and its Strassen axioms (`|J| ≥ 2`), with `ark (class of T) = R̃(T)`.
* `Main` — spectral points ↔ monotone homomorphisms, and `strassenDuality`.
-/
