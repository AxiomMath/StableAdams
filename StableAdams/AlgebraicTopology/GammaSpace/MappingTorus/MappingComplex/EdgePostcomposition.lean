module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.VertexComposition
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Target transport of actual enriched Γ edges

Postcomposition maps the whole simplex and transports its two vertex faces.
The constructed spectral extension and jointly continuous realization retain it.
-/

open CategoryTheory Opposite Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
open scoped unitInterval Topology.Homotopy
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

variable {B C D : GammaSpace.{u}} (f : B ⟶ B) (j : B ⟶ C)
  (e : SSet.Edge (X := mapC B C) (gammaMapVertex j) (gammaMapVertex (f ≫ j)))
  (d : C ⟶ D)

/-- The actual image edge, with faces transported to the literal composite vertices. -/
def gammaHomotopyEdgePostcomp :
    SSet.Edge (X := mapC B D) (gammaMapVertex (j ≫ d)) (gammaMapVertex (f ≫ (j ≫ d))) :=
  (e.map (mapPost B d)).ofEq (gammaMapVertex_postcomp j d)
    ((gammaMapVertex_postcomp (f ≫ j) d).trans
      (congrArg gammaMapVertex (Category.assoc f j d)))

/-- Transport of the endpoint proofs does not replace the original whole simplex. -/
theorem gammaHomotopyEdgePostcomp_edge :
    (gammaHomotopyEdgePostcomp f j e d).edge = e.edge ≫ d := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
