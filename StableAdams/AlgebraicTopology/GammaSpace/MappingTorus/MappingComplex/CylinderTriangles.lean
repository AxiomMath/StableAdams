module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.CylinderSquareRelative
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.TriangleSquare
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Whole-cylinder coherence from compatible enriched triangles

The original two-simplices construct a homotopy on the entire ordinary
Γ-cylinder, relative to its actual base. Provenance: fracture-adams.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SequentialMappingCone.SequentialCone
open scoped unitInterval Topology.Homotopy
noncomputable section
universe u
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open ClosedMappingTorus

variable {B C : GammaSpace.{u}} (f : B ⟶ B) (j : B ⟶ C)
  (edge₀ edge₁ : SSet.Edge (X := mapC B C)
    (gammaMapVertex j) (gammaMapVertex (f ≫ j)))
  (α β : (mapC B C).obj (op ⦋2⦌))
  (hd : (mapC B C).δ (1 : Fin 3) α = (mapC B C).δ 1 β)
  (hs₀ : (mapC B C).δ (2 : Fin 3) β = edge₀.edge)
  (hs₁ : (mapC B C).δ (0 : Fin 3) α = edge₁.edge)
  (ht₀ : (mapC B C).δ (2 : Fin 3) α = tensEps B interval ≫ j)
  (ht₁ : (mapC B C).δ (0 : Fin 3) β = tensEps B interval ≫ (f ≫ j))

/-- Both original enriched triangles give a relative homotopy on every cylinder point. -/
def gammaCylinderTrianglesRel : ContinuousMap.HomotopyRel
    (realizedSpectrumMap (GammaSpace.nablaMap (gammaEdgeExtension (𝟙 B) f j edge₀)))
    (realizedSpectrumMap (GammaSpace.nablaMap (gammaEdgeExtension (𝟙 B) f j edge₁)))
    (Set.range (realizedSpectrumMap (GammaSpace.nablaMap (gammaBase (𝟙 B) f)))) :=
  gammaCylinderMappingSquareRel f j edge₀ edge₁ (gammaTriangleSquare α β hd)
    ((gammaTriangleSquare_outer_zero α β hd).trans (congrArg (mapEquiv B interval C) hs₀))
    ((gammaTriangleSquare_outer_one α β hd).trans (congrArg (mapEquiv B interval C) hs₁))
    ((gammaTriangleSquare_inner_zero α β hd).trans (congrArg (mapEquiv B interval C) ht₀))
    ((gammaTriangleSquare_inner_one α β hd).trans (congrArg (mapEquiv B interval C) ht₁))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
