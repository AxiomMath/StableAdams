module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusionRealization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.BKCompleteness

noncomputable section
set_option autoImplicit false
universe w v u
namespace StableAdams.RankOneFiberDegree

abbrev rationalDiagramFunctor (J : Type w) [Category.{v} J] :
    (J ⥤ SSet.{u}) ⥤ (J ⥤ TopCat.{u}) :=
  (Functor.whiskeringRight J SSet.{u} TopCat.{u}).obj rationalSourceRealization

theorem rationalSourceRealization_weak {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f) :
    IsCubicalWeakEquivalence (rationalSourceRealization.map f).hom :=
  StableAdams.ConnectiveComplexKTheory.isCubicalWeakEquivalence_toTop_map _
    (isWeakEquivalence_toSSet_map _ (weq_ratCompletion f hf))

theorem rationalDiagramFunctor_map_weak {J : Type w} [Category.{v} J]
    {F G : J ⥤ SSet.{u}} (a : F ⟶ G) (j : J)
    (ha : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (a.app j)) :
    IsCubicalWeakEquivalence (((rationalDiagramFunctor J).map a).app j).hom :=
  rationalSourceRealization_weak (a.app j) ha

end StableAdams.RankOneFiberDegree
