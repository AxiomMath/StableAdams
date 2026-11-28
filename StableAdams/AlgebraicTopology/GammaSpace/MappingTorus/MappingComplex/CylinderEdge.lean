module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.Cylinder
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Tensor.Diagonal
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.CylinderCocone
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual Γ cylinder as an enriched homotopy

The full interval cocone is a literal one-simplex of the simplicial
mapping complex. Its faces are the ordered base maps, with forward naturality.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.SequentialMappingCone.SequentialCone
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- The vertex of the actual mapping complex represented by an ordinary Γ map. -/
def gammaMapVertex {B C : GammaSpace.{u}} (f : B ⟶ C) :
    (mapC B C).obj (op ⦋0⦌) := tensEps B (SSet.stdSimplex.obj ⦋0⦌) ≫ f

/-- A face of the literal Γ interval tensor is its ordered endpoint after projection. -/
theorem gammaTensorFace (B : GammaSpace.{u}) (e : Fin 2) :
    tensMapR B (SSet.stdSimplex.map (SimplexCategory.δ e)) =
      tensEps B (SSet.stdSimplex.obj ⦋0⦌) ≫ gammaEndpoint B (if e = 0 then 1 else 0) := by
  apply gamma_hom_ext
  intro S
  apply NatTrans.ext
  funext k
  apply PointedSmash.hom_ext
  intro x y
  rcases y with _ | y
  · change PointedSmash.mk (X := (B.obj.obj S).obj k)
        (Y := (PtSSet.plus.obj interval).obj k) x none =
      PointedSmash.mk (X := (B.obj.obj S).obj k)
        (Y := (PtSSet.plus.obj interval).obj k) ((B.obj.obj S).obj k).point
        (some (endpoint (if e = 0 then 1 else 0) k))
    exact (PointedSmash.mk_point_right (Y := (PtSSet.plus.obj interval).obj k) x).trans
      (PointedSmash.mk_point_left (X := (B.obj.obj S).obj k)
        (Y := (PtSSet.plus.obj interval).obj k) _).symm
  · change PointedSmash.mk (X := (B.obj.obj S).obj k)
        (Y := (PtSSet.plus.obj interval).obj k) x
        (some ((SSet.stdSimplex.map (SimplexCategory.δ e)).app k y)) =
      PointedSmash.mk (X := (B.obj.obj S).obj k)
        (Y := (PtSSet.plus.obj interval).obj k) x
        (some (endpoint (if e = 0 then 1 else 0) k))
    congr 2
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply DFunLike.ext
    intro t
    change CircleQuotient.toMono ((CircleQuotient.vertex e).app k y) t =
      (if e = 0 then 1 else 0)
    rw [CircleQuotient.vertex_app_toMono]
    fin_cases e <;> rfl

/-- The full ordered Γ cylinder cocone is a one-simplex between its actual base arrows. -/
def gammaCylinderEdge {B C : GammaSpace.{u}} (a b : B ⟶ C) :
    SSet.Edge (X := mapC B (gammaCylinder a b))
      (gammaMapVertex (a ≫ gammaBase a b)) (gammaMapVertex (b ≫ gammaBase a b)) :=
  SSet.Edge.mk (gammaHomotopy a b)
    (by
      change tensMapR B (SSet.stdSimplex.map (SimplexCategory.δ 1)) ≫ gammaHomotopy a b = _
      rw [gammaTensorFace, Category.assoc]
      change tensEps B (SSet.stdSimplex.obj ⦋0⦌) ≫
        (gammaEndpoint B 0 ≫ gammaHomotopy a b) = _
      rw [show gammaEndpoint B 0 ≫ gammaHomotopy a b = a ≫ gammaBase a b from
        gammaHomotopy_endpoint a b false]
      rfl)
    (by
      change tensMapR B (SSet.stdSimplex.map (SimplexCategory.δ 0)) ≫ gammaHomotopy a b = _
      rw [gammaTensorFace, Category.assoc]
      change tensEps B (SSet.stdSimplex.obj ⦋0⦌) ≫
        (gammaEndpoint B 1 ≫ gammaHomotopy a b) = _
      rw [show gammaEndpoint B 1 ≫ gammaHomotopy a b = b ≫ gammaBase a b from
        gammaHomotopy_endpoint a b true]
      rfl)

/-- The edge retains the entire actual interval map, not merely its face equations. -/
theorem gammaCylinderEdge_edge {B C : GammaSpace.{u}} (a b : B ⟶ C) :
    (gammaCylinderEdge a b).edge = gammaHomotopy a b := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
