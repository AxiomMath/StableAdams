module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.FiberHomologyInvariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.UncompletedAnalyticSourceEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section
set_option autoImplicit false
namespace StableAdams.RankOneFiberDegree

variable (R : Type 1) [CommRing R] (k : ℕ)
  (e0 : Vtx (diagF (𝟭 SSet.{0}))) (eT eT₁ : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
  (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0}))) (n : ℕ) (J : Vec n) (S : RS n)
  [SimplyConnectedSpace (rationalSourceRealization.obj
    (((rowS (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n J).obj (zeroRS n)))]
  (zA : rationalSourceRealization.obj ((rigSObjAnU.X.sec n J).obj (zeroRS n)))
  (zS : rationalSourceRealization.obj
    (((rowS (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n J).obj (zeroRS n)))
  (zEN : rationalSourceRealization.obj
    (((rowEN (singularAnalyticRealization (𝟭 SSet.{0})) eT₁).X.sec n J).obj (zeroRS n)))

def analyticRowRationalFibreIso :
    homotopyFibreHomology R k (rationalSourceProjection rigSObjAnU n J S).hom zA ≅
      homotopyFibreHomology R k
        (rationalSourceProjection (rowEN (singularAnalyticRealization (𝟭 SSet.{0})) eT₁) n J S).hom zEN :=
  rationalSourceAnchoredFibreIso R k (isEquiv_anToRealU_SN e0 eT) n J S zA zS ≪≫
    (rationalSourceAnchoredFibreIso R k (isEquiv_rigZ hzT eT₁ eT) n J S zEN zS).symm

end StableAdams.RankOneFiberDegree
