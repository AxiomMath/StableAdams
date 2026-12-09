module

public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.Basic
public import StableAdams.AlgebraicTopology.KTheory.Connective.Rank
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The componentwise-localized geometric `ku` and its integral rank

For the block-sum Γ-space `KGeom` of complex vector spaces (its rank `rankHom : KGeom ⟶ Γ(ℕ)`) and
an arbitrary endofunctor `L` of simplicial sets:

* **`KLoc L = loc rankHom L`**, the componentwise localization of `KGeom` with rank grading `ℕ`
  unchanged, and its rank `kLocRank`;
* **`kuLoc L = ∇(KLoc L)`**, its associated connective spectrum (the Segal `∇`), with the
  **integral** rank **`kuLocToHZ : kuLoc L ⟶ Hℤ`** (`∇(kLocRank ≫ natToInt)`, with `ℕ → ℤ`, not
  `ℤ_{(p)}`).
-/

open CategoryTheory Opposite Simplicial HomologicalComplex StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
 StableAdams.ConnectiveComplexKTheory.KGeom

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

variable (L : SSet.{0} ⥤ SSet.{0}) {L} (η : 𝟭 SSet.{0} ⟶ L)

variable (L) in
/-- **The componentwise localization of the block-sum Γ-space `KGeom`**, rank grading `ℕ` unchanged. -/
abbrev KLoc : GammaSpace.{0} := loc rankHom L

variable (L) in
/-- Its rank. -/
abbrev kLocRank : KLoc L ⟶ natGammaSpace := locRank rankHom L

variable (L) in
/-- **The associated connective spectrum of `KLoc L`.** -/
abbrev kuLoc : Spectrum.{0} := (KLoc L).nabla

variable (L) in
/-- **The actual integral rank `kuLoc L ⟶ Hℤ`.** -/
abbrev kuLocToHZ : kuLoc L ⟶ HZ := GammaSpace.nablaMap (kLocRank L ≫ natToInt)

end StableAdams.AlgebraicPermutativeCategories.RankLocal
