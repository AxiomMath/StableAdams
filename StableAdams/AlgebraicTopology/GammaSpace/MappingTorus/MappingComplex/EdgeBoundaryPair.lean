module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.EdgeExtension
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.SuspensionCollapse
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Joint enriched-edge value and degree-zero boundary

The actual edge extension and positive collapse observe one Γ cylinder class.
Forward restriction constructs the whole simplex rather than assuming its square.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
open StableAdams.HomotopyCoequalizerCylinder StableAdams.SequentialMappingCone.OrderedStableSuspension
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
variable {B C : GammaSpace.{u}} (f : B ⟶ B) (j : B ⟶ C)
  (e : SSet.Edge (X := mapC B C) (gammaMapVertex j) (gammaMapVertex (f ≫ j)))

/-- The edge value and the actual degree-zero boundary of the same cylinder class. -/
def segalEdgeBoundaryPair : (gammaCylinder (𝟙 B) f).nabla.stableHomotopyGroup 1 →+
    C.nabla.stableHomotopyGroup 1 × B.nabla.stableHomotopyGroup 0 :=
  (stableHomotopyGroupMap (GammaSpace.nablaMap (gammaEdgeExtension (𝟙 B) f j e)) 1).hom.prod
    (segalPositiveBoundary f).hom

variable {A : GammaSpace.{u}} (a : A ⟶ A) (i : A ⟶ B) (hi : a ≫ i = i ≫ f)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
