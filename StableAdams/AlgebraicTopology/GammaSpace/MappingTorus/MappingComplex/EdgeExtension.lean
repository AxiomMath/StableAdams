module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.CylinderEdge
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.HomotopyExtension
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.EndpointProjection
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Extension from an edge of the actual Γ mapping complex

The Δ[0] tensor projection is split using the literal interval endpoint.
Consequently the two faces of an enriched edge give both actual endpoint equations.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- A section of the zero-simplex tensor projection, induced by the actual endpoint. -/
def gammaZeroSection (B : GammaSpace.{u}) : B ⟶ tensObj B (SSet.stdSimplex.obj ⦋0⦌) :=
  gammaEndpoint B 0 ≫ tensMapR B (SSet.stdSimplex.map (SimplexCategory.σ 0))

/-- The section uses the actual projection and degeneracy, without changing the tensor. -/
theorem gammaZeroSection_projection (B : GammaSpace.{u}) :
    gammaZeroSection B ≫ tensEps B (SSet.stdSimplex.obj ⦋0⦌) = 𝟙 B := by
  rw [gammaZeroSection, Category.assoc, tensEps_natK, gammaEndpoint_projection]

/-- The literal mapping-complex vertices distinguish ordinary Γ maps. -/
theorem gammaMapVertex_injective {B C : GammaSpace.{u}} {f g : B ⟶ C}
    (h : gammaMapVertex f = gammaMapVertex g) : f = g := by
  have h' := congrArg (gammaZeroSection B ≫ ·) h
  change gammaZeroSection B ≫ (tensEps B (SSet.stdSimplex.obj ⦋0⦌) ≫ f) =
    gammaZeroSection B ≫ (tensEps B (SSet.stdSimplex.obj ⦋0⦌) ≫ g) at h'
  simpa only [← Category.assoc, gammaZeroSection_projection, Category.id_comp] using h'

/-- Any edge of the mapping complex has the two literal interval endpoints. -/
theorem gammaEdge_endpoint {B D : GammaSpace.{u}} {f g : B ⟶ D}
    (e : SSet.Edge (X := mapC B D) (gammaMapVertex f) (gammaMapVertex g)) (t : Bool) :
    gammaEndpoint B (if t then 1 else 0) ≫ e.edge = if t then g else f := by
  apply gammaMapVertex_injective
  cases t
  · have h := e.src_eq
    change tensMapR B (SSet.stdSimplex.map (SimplexCategory.δ 1)) ≫ e.edge =
      tensEps B (SSet.stdSimplex.obj ⦋0⦌) ≫ f at h
    rw [gammaTensorFace, Category.assoc] at h
    exact h
  · have h := e.tgt_eq
    change tensMapR B (SSet.stdSimplex.map (SimplexCategory.δ 0)) ≫ e.edge =
      tensEps B (SSet.stdSimplex.obj ⦋0⦌) ≫ g at h
    rw [gammaTensorFace, Category.assoc] at h
    exact h

variable {B C D : GammaSpace.{u}} (a b : B ⟶ C) (j : C ⟶ D)
  (e : SSet.Edge (X := mapC B D) (gammaMapVertex (a ≫ j)) (gammaMapVertex (b ≫ j)))

/-- An actual enriched edge constructs descent from the literal Γ cylinder. -/
def gammaEdgeExtension : gammaCylinder a b ⟶ D :=
  gammaHomotopyExtension a b j e.edge (gammaEdge_endpoint e false) (gammaEdge_endpoint e true)

/-- Extension of the enriched edge retains its prescribed base map. -/
theorem gammaEdgeExtension_base : gammaBase a b ≫ gammaEdgeExtension a b j e = j :=
  gammaHomotopyExtension_base a b j e.edge _ _

/-- The entire supplied enriched simplex is retained by the constructed extension. -/
theorem gammaEdgeExtension_interval :
    gammaHomotopy a b ≫ gammaEdgeExtension a b j e = e.edge :=
  gammaHomotopyExtension_interval a b j e.edge _ _

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
