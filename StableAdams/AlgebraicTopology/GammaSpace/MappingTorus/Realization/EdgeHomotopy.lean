module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.SpectrumHomotopyExtension
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.CylinderEdge
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.EdgeExtension
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized homotopies from enriched Γ edges

Both endpoint equations come from the actual mapping-complex edge.
Its whole simplex survives realization and the ordered closed-loop trace.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory Topology StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SectionedFibrationClassification.BFGamma StableAdams.MappingTorusLoopClass
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
open scoped unitInterval Topology.Homotopy
noncomputable section
universe u
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open ClosedMappingTorus

variable {B C : GammaSpace.{u}} (f : B ⟶ B) (j : B ⟶ C)
  (e : SSet.Edge (X := mapC B C) (gammaMapVertex j) (gammaMapVertex (f ≫ j)))

/-- The full spectral extension whose endpoints are given by the enriched edge itself. -/
def segalEdgeHomotopyExtension : parallelCylinder (𝟙 B.nabla) (GammaSpace.nablaMap f) ⟶ C.nabla :=
  segalHomotopyExtension f j e.edge (gammaEdge_endpoint e false) (gammaEdge_endpoint e true)

/-- The enriched edge's spectral extension retains its actual base map. -/
theorem segalEdgeHomotopyExtension_base :
    base (𝟙 B.nabla) (GammaSpace.nablaMap f) ≫ segalEdgeHomotopyExtension f j e =
      GammaSpace.nablaMap j :=
  segalHomotopyExtension_base f j e.edge _ _

/-- The full original enriched simplex is the actual spectral interval leg. -/
theorem segalEdgeHomotopyExtension_interval :
    homotopy (𝟙 B.nabla) (GammaSpace.nablaMap f) ≫ segalEdgeHomotopyExtension f j e =
      nablaTensInv B interval ≫ GammaSpace.nablaMap e.edge :=
  segalHomotopyExtension_interval f j e.edge _ _

/-- The jointly continuous homotopy constructed from the actual enriched edge. -/
def segalEdgeRealizedHomotopy :
    (realizedSpectrumMap (GammaSpace.nablaMap j)).Homotopy
      ((realizedSpectrumMap (GammaSpace.nablaMap j)).comp
        (realizedEnd (toSSet.map ((GammaSpace.nablaMap f).f 0)))) :=
  segalRealizedHomotopy f j e.edge (gammaEdge_endpoint e false) (gammaEdge_endpoint e true)

/-- Every interval point is the realization of the whole edge's spectral cocone. -/
theorem segalEdgeRealizedHomotopy_apply (t : unitInterval)
    (x : SSet.toTop.obj (toSSet.obj (B.nabla.E 0))) :
    segalEdgeRealizedHomotopy f j e (t, x) =
      realizedSpectrumMap (segalEdgeHomotopyExtension f j e)
        (spectrumCylinder (GammaSpace.nablaMap f) (t, x)) := rfl

variable {B' C' : GammaSpace.{u}} (f' : B' ⟶ B') (i : B ⟶ B') (d : C ⟶ C')
  (hi : f ≫ i = i ≫ f') (j' : B' ⟶ C') (hj : j ≫ d = i ≫ j')
  (e' : SSet.Edge (X := mapC B' C') (gammaMapVertex j') (gammaMapVertex (f' ≫ j')))
  (he : (mapPost B d).app (op ⦋1⦌) e.edge = (mapPreC i C').app (op ⦋1⦌) e'.edge)

include hi hj he

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
