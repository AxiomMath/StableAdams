module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Basic
import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.HomotopyInvariance
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.SimplicialSet
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The totalization preserves limits

As a right adjoint (`totAdjunction`), the totalization `Tot` of cosimplicial simplicial sets
preserves limits; the instance is recorded for limits of size `{0, 0}`.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Bicosimplicial

open StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy
  SSet.modelCategoryQuillen StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy StableAdams.ArithmeticFractureSquare.Reedy
  StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCoefficient

variable (W : SimplexCategory ⥤ CosimplicialObject SSet.{u})

instance : PreservesLimitsOfSize.{0, 0} (Tot.{u}) := totAdjunction.rightAdjoint_preservesLimits

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory
  StableAdams.GammaSpaceHomotopyTheory.Diagonal.reedySSetModelCategory

end StableAdams.ArithmeticFractureSquare.Bicosimplicial
