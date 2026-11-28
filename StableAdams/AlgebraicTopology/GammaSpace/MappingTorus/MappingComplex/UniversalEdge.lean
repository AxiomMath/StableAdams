module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.EdgeHomotopy
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.InvariantExtension
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The universal endomorphism edge

The ordered Γ pushout supplies its own enriched edge. Its spectral extension is
exactly the forward comparison on both the base and the whole interval.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra StableAdams.GammaSpaceHomotopyTheory.PtSSet
open scoped unitInterval
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

variable {B : GammaSpace.{u}} (f : B ⟶ B)

/-- The universal edge with its source vertex expressed by the literal base arrow. -/
def gammaEndomorphismEdge :
    SSet.Edge (X := mapC B (gammaCylinder (𝟙 B) f))
      (gammaMapVertex (gammaBase (𝟙 B) f))
      (gammaMapVertex (f ≫ gammaBase (𝟙 B) f)) :=
  (gammaCylinderEdge (𝟙 B) f).ofEq
    (congrArg gammaMapVertex (Category.id_comp (gammaBase (𝟙 B) f))) rfl

/-- Transport of the source vertex retains the entire universal interval simplex. -/
theorem gammaEndomorphismEdge_edge :
    (gammaEndomorphismEdge f).edge = gammaHomotopy (𝟙 B) f := rfl

/-- The universal edge's spectral extension is the already bound forward comparison. -/
theorem segalUniversalEdgeExtension :
    segalEdgeHomotopyExtension f (gammaBase (𝟙 B) f) (gammaEndomorphismEdge f) =
      endomorphismComparison f := by
  apply pushout.hom_ext
  · exact (segalEdgeHomotopyExtension_base f (gammaBase (𝟙 B) f)
      (gammaEndomorphismEdge f)).trans (endomorphismComparison_base f).symm
  · exact (segalEdgeHomotopyExtension_interval f (gammaBase (𝟙 B) f)
      (gammaEndomorphismEdge f)).trans (endomorphismComparison_interval f).symm

/-- The complete realized universal edge is the image of the original spectral cylinder. -/
theorem segalUniversalEdgeHomotopy_apply
    (t : unitInterval) (x : SSet.toTop.obj (toSSet.obj (B.nabla.E 0))) :
    segalEdgeRealizedHomotopy f (gammaBase (𝟙 B) f) (gammaEndomorphismEdge f) (t, x) =
      ClosedMappingTorus.realizedSpectrumMap (endomorphismComparison f)
        (ClosedMappingTorus.spectrumCylinder (GammaSpace.nablaMap f) (t, x)) := by
  rw [segalEdgeRealizedHomotopy_apply, segalUniversalEdgeExtension]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
