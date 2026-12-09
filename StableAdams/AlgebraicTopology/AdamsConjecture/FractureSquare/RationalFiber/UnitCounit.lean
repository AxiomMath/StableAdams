module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.Unit
public import StableAdams.AlgebraicTopology.Localization.Rationalization.FiberSequence
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
namespace StableAdams.RankOneFiberDegree

theorem rationalSourceUnit_counit (K : SSet.{u}) :
    rationalSourceUnit K ≫ sSetTopAdj.counit.app (rationalRealization.obj K) =
      TopCat.ofHom (aU K) := by
  change SSet.toTop.map (ratCompletionUnit K ≫
      sSetTopAdj.unit.app (ratCompletionFunctor.obj K)) ≫
        sSetTopAdj.counit.app (SSet.toTop.obj (ratCompletionFunctor.obj K)) =
      SSet.toTop.map (ratCompletionUnit K)
  simp only [Functor.map_comp, Category.assoc]
  exact (congrArg (fun m ↦ SSet.toTop.map (ratCompletionUnit K) ≫ m)
    (sSetTopAdj.left_triangle_components (ratCompletionFunctor.obj K))).trans
      (Category.comp_id _)

end StableAdams.RankOneFiberDegree
