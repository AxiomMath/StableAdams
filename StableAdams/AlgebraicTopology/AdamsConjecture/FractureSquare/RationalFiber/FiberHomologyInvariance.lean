module

public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.Square
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.FiberHomologyMonoInvariance
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

def rationalSourceAnchoredFibreIso (R : Type u) [CommRing R] (k : ℕ)
    {A B : RigSObj.{u}} {a : A ⟶ B} (ha : RigSObj.IsEquiv a)
    (n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (rationalSourceRealization.obj ((B.X.sec n J).obj (zeroRS n)))]
    (z : rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n)))
    (w : rationalSourceRealization.obj ((B.X.sec n J).obj (zeroRS n))) :
    homotopyFibreHomology R k (rationalSourceProjection A n J S).hom z ≅
      homotopyFibreHomology R k (rationalSourceProjection B n J S).hom w := by
  let M := anchoredTopFibreMap R k
    (rationalSourceSectionMap a n J S) (rationalSourceSectionMap a n J (zeroRS n))
    (rationalSourceSectionMap_projection a n J S) z w
  have : IsIso M := anchoredTopFibreMap_isIso R k _ _ _ z w
    (rationalSourceSectionMap_weak_of_isEquiv a ha n J S)
    (rationalSourceSectionMap_weak_of_isEquiv a ha n J (zeroRS n))
  exact asIso M

theorem rationalSourceAnchoredFibreIso_hom (R : Type u) [CommRing R] (k : ℕ)
    {A B : RigSObj.{u}} {a : A ⟶ B} (ha : RigSObj.IsEquiv a)
    (n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (rationalSourceRealization.obj ((B.X.sec n J).obj (zeroRS n)))]
    (z : rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n)))
    (w : rationalSourceRealization.obj ((B.X.sec n J).obj (zeroRS n))) :
    (rationalSourceAnchoredFibreIso R k ha n J S z w).hom =
      anchoredTopFibreMap R k
        (rationalSourceSectionMap a n J S) (rationalSourceSectionMap a n J (zeroRS n))
        (rationalSourceSectionMap_projection a n J S) z w := rfl

end StableAdams.RankOneFiberDegree
