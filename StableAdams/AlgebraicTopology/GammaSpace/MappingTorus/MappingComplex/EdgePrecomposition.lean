module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.VertexComposition
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Forward restriction of enriched endomorphism edges

A strict equivariant forward map pulls back the entire mapping-complex simplex,
including its two ordered faces and its spectral extension.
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

variable {A B C : GammaSpace.{u}} (f : A ⟶ A) (g : B ⟶ B)
  (i : A ⟶ B) (hi : f ≫ i = i ≫ g) (j : B ⟶ C)
  (e : SSet.Edge (X := mapC B C) (gammaMapVertex j) (gammaMapVertex (g ≫ j)))

/-- Restriction of the actual edge along a forward equivariant Γ map. -/
def gammaHomotopyEdgePrecomp :
    SSet.Edge (X := mapC A C) (gammaMapVertex (i ≫ j))
      (gammaMapVertex (f ≫ (i ≫ j))) :=
  (e.map (mapPreC i C)).ofEq (gammaMapVertex_precomp i j)
    ((gammaMapVertex_precomp i (g ≫ j)).trans
      (congrArg gammaMapVertex (by rw [← Category.assoc, ← hi, Category.assoc])))

/-- Face transport leaves the whole restricted simplex equal to tensor precomposition. -/
theorem gammaHomotopyEdgePrecomp_edge :
    (gammaHomotopyEdgePrecomp f g i hi j e).edge = tensMapL i interval ≫ e.edge := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
