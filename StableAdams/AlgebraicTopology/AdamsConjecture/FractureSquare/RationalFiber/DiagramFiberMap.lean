module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.DiagramFunctor
public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.Diagram
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

theorem rationalSourceFibreMap_eq_diagram (R : Type u) [CommRing R] (k : ℕ)
    {A A' : RigSObj.{u}} (a : A ⟶ A') (n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (rationalSourceRealization.obj ((A'.X.sec n J).obj (zeroRS n)))]
    (z : rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n)))
    (w : rationalSourceRealization.obj ((A'.X.sec n J).obj (zeroRS n))) :
    letI : SimplyConnectedSpace (((rationalDiagramFunctor (RS n)).obj (A'.X.sec n J)).obj (zeroRS n)) :=
      inferInstanceAs (SimplyConnectedSpace (rationalSourceRealization.obj ((A'.X.sec n J).obj (zeroRS n))))
    anchoredHomotopyFibreMap R k (rationalSourceSectionMap a n J S).hom
        (rationalSourceSectionMap a n J (zeroRS n)).hom
        (congrArg TopCat.Hom.hom (rationalSourceSectionMap_projection a n J S)) z w =
      diagramFibreMap R k ((rationalDiagramFunctor (RS n)).map (secNat a n J))
        (StableAdams.SectionedFibrationClassification.RigidSubset.retr (zeroRS_le n S)) z w := rfl

end StableAdams.RankOneFiberDegree
