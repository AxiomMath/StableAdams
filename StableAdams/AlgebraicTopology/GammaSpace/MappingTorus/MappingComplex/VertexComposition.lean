module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.CylinderEdge
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Constant image of the enriched invariant cylinder

The constructed Γ extension sends the whole universal interval simplex to the
literal degenerate simplex of the supplied invariant map.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.SequentialMappingCone.SequentialCone
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- Postcomposition preserves the literal mapping-complex vertex of an ordinary Γ map. -/
theorem gammaMapVertex_postcomp {B C D : GammaSpace.{u}} (j : B ⟶ C) (k : C ⟶ D) :
    (mapPost B k).app (op ⦋0⦌) (gammaMapVertex j) = gammaMapVertex (j ≫ k) := by
  change (tensEps B (SSet.stdSimplex.obj ⦋0⦌) ≫ j) ≫ k =
    tensEps B (SSet.stdSimplex.obj ⦋0⦌) ≫ (j ≫ k)
  exact Category.assoc _ _ _

/-- Precomposition preserves the actual mapping-complex vertex. -/
theorem gammaMapVertex_precomp {A B C : GammaSpace.{u}} (i : A ⟶ B) (j : B ⟶ C) :
    (mapPreC i C).app (op ⦋0⦌) (gammaMapVertex j) = gammaMapVertex (i ≫ j) := by
  change tensMapL i (SSet.stdSimplex.obj ⦋0⦌) ≫
      (tensEps B (SSet.stdSimplex.obj ⦋0⦌) ≫ j) =
    tensEps A (SSet.stdSimplex.obj ⦋0⦌) ≫ (i ≫ j)
  rw [← Category.assoc, tensEps_natA, Category.assoc]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
