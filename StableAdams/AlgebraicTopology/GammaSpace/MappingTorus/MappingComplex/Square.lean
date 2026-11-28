module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.IntervalTensorProjection
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Tensor.Cotensor
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.VertexComposition

@[expose] public section

/-!
# Squares in the actual Γ mapping complex

The tensor adjunction turns a supplied simplicial square into its two-parameter
Γ map. Its four literal side equations give relative realized torus descent.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SequentialMappingCone.SequentialCone
open scoped unitInterval Topology.Homotopy
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- The side with fixed outer homotopy parameter and varying original interval. -/
def squareOuterSide (e : Fin 2) : interval.{u} ⟶ interval ⊗ interval where
  app k := TypeCat.ofHom fun t => (t, endpoint e k)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The side with fixed original endpoint and varying outer homotopy parameter. -/
def squareInnerSide (e : Fin 2) : interval.{u} ⟶ interval ⊗ interval where
  app k := TypeCat.ofHom fun s => (endpoint e k, s)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Transpose of an actual simplicial mapping-complex square in the literal iterated tensor. -/
def gammaMappingSquare {B C : GammaSpace.{u}} (Ψ : interval ⊗ interval ⟶ mapC B C) :
    tensObj (tensObj B interval) interval ⟶ C :=
  (tensAssoc B interval interval).inv ≫ (mapEquiv B (interval ⊗ interval) C).symm Ψ

private theorem outerSide_tensor (B : GammaSpace.{u}) (e : Fin 2) :
    gammaEndpoint (tensObj B interval) e ≫ (tensAssoc B interval interval).inv =
      tensMapR B (squareOuterSide e) := by
  apply gamma_hom_ext
  intro S
  apply NatTrans.ext
  funext k
  apply PointedSmash.hom_ext
  intro x y
  rcases y with _ | y
  · change (assocInner (B.obj.obj S) interval interval (endpoint e k)).toFun
      (PointedSmash.mk x ((plus.obj interval).obj k).point) =
        PointedSmash.mk x ((plus.obj (interval ⊗ interval)).obj k).point
    rw [PointedSmash.mk_point_right,
      (assocInner (B.obj.obj S) interval interval (endpoint e k)).map_point,
      PointedSmash.mk_point_right]
  · rfl

private theorem innerSide_tensor (B : GammaSpace.{u}) (e : Fin 2) :
    tensMapL (gammaEndpoint B e) interval ≫ (tensAssoc B interval interval).inv =
      tensMapR B (squareInnerSide e) := by
  apply gamma_hom_ext
  intro S
  apply NatTrans.ext
  funext k
  apply PointedSmash.hom_ext
  intro x y
  rcases y with _ | y
  · change ((assocPtInv (B.obj.obj S) interval interval).app k).toFun
      (PointedSmash.mk (PointedSmash.mk x (some (endpoint e k)))
        ((plus.obj interval).obj k).point) =
        PointedSmash.mk x ((plus.obj (interval ⊗ interval)).obj k).point
    rw [PointedSmash.mk_point_right,
      ((assocPtInv (B.obj.obj S) interval interval).app k).map_point,
      PointedSmash.mk_point_right]
  · rfl

private theorem transpose_restrict {B C : GammaSpace.{u}} {K L : SSet.{u}}
    (Ψ : K ⟶ mapC B C) (r : L ⟶ K) (H : tensObj B L ⟶ C)
    (hr : r ≫ Ψ = mapEquiv B L C H) :
    tensMapR B r ≫ (mapEquiv B K C).symm Ψ = H := by
  apply (mapEquiv B L C).injective
  rw [mapEquiv_natK, Equiv.apply_symm_apply, hr]

/-- Restriction of the outer simplicial side gives the full original Γ interval map. -/
theorem gammaMappingSquare_outer {B C : GammaSpace.{u}}
    (Ψ : interval ⊗ interval ⟶ mapC B C) (e : Fin 2) (H : tensObj B interval ⟶ C)
    (he : squareOuterSide e ≫ Ψ = mapEquiv B interval C H) :
    gammaEndpoint (tensObj B interval) e ≫ gammaMappingSquare Ψ = H := by
  rw [gammaMappingSquare, ← Category.assoc, outerSide_tensor]
  exact transpose_restrict Ψ (squareOuterSide e) H he

/-- Restriction of an inner side gives its actual constant Γ endpoint map. -/
theorem gammaMappingSquare_inner {B C : GammaSpace.{u}}
    (Ψ : interval ⊗ interval ⟶ mapC B C) (e : Fin 2) (j : B ⟶ C)
    (he : squareInnerSide e ≫ Ψ = mapEquiv B interval C (tensEps B interval ≫ j)) :
    tensMapL (gammaEndpoint B e) interval ≫ gammaMappingSquare Ψ = tensEps B interval ≫ j := by
  rw [gammaMappingSquare, ← Category.assoc, innerSide_tensor]
  exact transpose_restrict Ψ (squareInnerSide e) _ he

variable {B C : GammaSpace.{u}} (f : B ⟶ B) (j : B ⟶ C)
  (e₀ e₁ : SSet.Edge (X := mapC B C) (gammaMapVertex j) (gammaMapVertex (f ≫ j)))
  (Ψ : interval ⊗ interval ⟶ mapC B C)
  (hs₀ : squareOuterSide 0 ≫ Ψ = mapEquiv B interval C e₀.edge)
  (hs₁ : squareOuterSide 1 ≫ Ψ = mapEquiv B interval C e₁.edge)
  (ht₀ : squareInnerSide 0 ≫ Ψ = mapEquiv B interval C (tensEps B interval ≫ j))
  (ht₁ : squareInnerSide 1 ≫ Ψ = mapEquiv B interval C (tensEps B interval ≫ (f ≫ j)))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
