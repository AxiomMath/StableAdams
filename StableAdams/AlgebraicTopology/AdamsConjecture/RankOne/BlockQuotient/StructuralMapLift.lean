module

public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Monodromy.Lift
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-! Naturality of the actual structural map on paths and strict fibre endpoints. -/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedSmashFibration.SectionMaps
open scoped unitInterval

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.RankOneFiberDegree

section Structural

variable {G : GradedGamma.{u}} (A : RigS G) {m k : ℕ}
  (d : FinPt.of m ⟶ FinPt.of k) (J : Vec m) (i : Fin k)

abbrev realizedBlockProjection :=
  SSet.toTop.map (rQuotProj A d J (blockSubset d.toFun i.succ))

abbrev realizedBlockStructural :=
  SSet.toTop.map (structuralQuotientMap A d J i.succ)

abbrev realizedStructuralBase :=
  SSet.toTop.map (baseAct A d J)

abbrev realizedStructuralTargetProjection :=
  SSet.toTop.map (rretr A (MonoidGamma.push d J) (sing i))

/-- The realized structural map is a map over the actual base map. -/
theorem realizedStructuralProjection_square :
    realizedBlockStructural A d J i ≫ realizedStructuralTargetProjection A d J i =
      realizedBlockProjection A d J i ≫ realizedStructuralBase A d J := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg SSet.toTop.map (structural_base A d J i.succ)

abbrev realizedStructuralFibreMap (b : Bse (A.sec m J ⋙ SSet.toTop)) :=
  fiberTopMap (realizedBlockStructural A d J i) (realizedStructuralBase A d J)
    (realizedStructuralProjection_square A d J i) b

theorem realizedStructuralFibreMap_eq (b : Bse (A.sec m J ⋙ SSet.toTop)) :
    (realizedStructuralFibreMap A d J i b).hom = structuralFibreMap A d J i.succ b := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  rfl

variable {G' : GradedGamma.{u}} (B : RigS G') (f : RigSHom A B)

abbrev realizedBlockMap :=
  SSet.toTop.map (rQuotMapH f d J (blockSubset d.toFun i.succ))

theorem realizedBlockMap_projection :
    realizedBlockMap A d J i B f ≫ realizedBlockProjection B d J i =
      realizedBlockProjection A d J i ≫ SSet.toTop.map (f.φ m J (zeroRS m)) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg SSet.toTop.map (rQuotMapH_proj f d J (blockSubset d.toFun i.succ))

/-- The actual block lift commutes strictly with a map of rigid rows. -/
theorem realizedStructuralProjection_natural :
    realizedBlockMap A d J i B f ≫ realizedBlockStructural B d J i =
      realizedBlockStructural A d J i ≫
        SSet.toTop.map (f.φ k (MonoidGamma.push d J) (sing i)) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg SSet.toTop.map
    (pdTo_natural A d J (blockSubset d.toFun i.succ) (sing i)
      (block_image_le d J i.succ) f)

theorem realizedStructuralBase_natural :
    SSet.toTop.map (f.φ m J (zeroRS m)) ≫ realizedStructuralBase B d J =
      realizedStructuralBase A d J ≫ SSet.toTop.map (f.φ k (MonoidGamma.push d J) (zeroRS k)) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg SSet.toTop.map (baseAct_natural A d J f)

end Structural

section Lift

variable {G : GradedGamma.{u}} (A : RigS G) {m k : ℕ}
  (d : FinPt.of m ⟶ FinPt.of k) (J : Vec m) (i : Fin k)
  {X : TopCat.{u}} {x y : Bse (A.sec m J ⋙ SSet.toTop)} (γ : Path x y)
  (L : C(X × I, SSet.toTop.obj (rQuot A d J (blockSubset d.toFun i.succ))))
  (hL : ∀ z, realizedBlockProjection A d J i (L z) = γ z.2)

include hL in
theorem structuralFibreLift_over (z : X × I) :
    realizedStructuralTargetProjection A d J i
      ((realizedBlockStructural A d J i).hom.comp L z) =
      (γ.map (realizedStructuralBase A d J).hom.continuous) z.2 := by
  have hw := ConcreteCategory.congr_hom (realizedStructuralProjection_square A d J i) (L z)
  exact hw.trans (congrArg (realizedStructuralBase A d J) (hL z))

/-- The literal projection of a specified lift gives the same endpoint
as projecting the strict fibre at the endpoint. -/
theorem structuralFibreLiftEndpoint_natural :
    fibreLiftEndpoint (realizedBlockProjection A d J i) γ L hL ≫
        realizedStructuralFibreMap A d J i y =
      fibreLiftEndpoint (realizedStructuralTargetProjection A d J i)
        (γ.map (realizedStructuralBase A d J).hom.continuous)
        ((realizedBlockStructural A d J i).hom.comp L)
        (structuralFibreLift_over A d J i γ L hL) :=
  ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl

end Lift
end StableAdams.RankOneFiberDegree
