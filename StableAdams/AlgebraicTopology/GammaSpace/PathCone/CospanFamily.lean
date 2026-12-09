module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Tensor.Cotensor
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory Opposite Simplicial MonoidalCategory
  CartesianMonoidalCategory

universe u

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.BFReal

open StableAdams.SectionedFibrationClassification.BFGamma PtSSet

variable {K : SSet.{u}}

/-- The counit `Z^L ⊗ L → Z`. -/
abbrev cotEps (Z : GammaSpace.{u}) (L : SSet.{u}) : tensObj (cotObj Z L) L ⟶ Z :=
  (cotEquiv _ L Z).symm (𝟙 _)

/-! ### The families on `E_f` and `V_d` -/

/-! ### Pointwise families on interval paths -/

/-! ### The coordinatewise action of an enriched strict cospan family -/

end StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.BFReal
