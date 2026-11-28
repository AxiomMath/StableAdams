module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.LocalizationRationalProjection
public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.Square
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Special
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

abbrev plRationalSourceProjection (G : RigSObj.{u}) (n : ℕ) (J : Vec n) (S : RS n) :=
  rationalSourceRealization.map (SR.map (projZero G n J S))

abbrev realizedPLRationalProjection (p : ℕ) [Fact p.Prime] (G : RigSObj.{u})
    (n : ℕ) (J : Vec n) (S : RS n) :=
  SSet.toTop.map (plRationalSourceSectionMap p G n J S)

theorem realizedPLRationalProjection_square (p : ℕ) [Fact p.Prime] (G : RigSObj.{u})
    (n : ℕ) (J : Vec n) (S : RS n) :
    realizedPLRationalProjection p G n J S ≫ plRationalSourceProjection G n J S =
      realizedProjection (componentwisePLocalization p G) n J S ≫
        realizedPLRationalProjection p G n J (zeroRS n) := by
  have h := congrArg SSet.toTop.map
    (plRationalSourceSectionMap_naturality p G n J
      (StableAdams.SectionedFibrationClassification.RigidSubset.retr (zeroRS_le n S)))
  simpa only [Functor.map_comp, realizedPLRationalProjection, plRationalSourceProjection,
    rationalSourceRealization, realizedProjection, projZero, Functor.comp_map] using h.symm

def plRationalFibreHomologyMap (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] (k : ℕ)
    (G : RigSObj.{u}) (n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (rationalSourceRealization.obj (SR.obj ((G.X.sec n J).obj (zeroRS n))))]
    (b : SSet.toTop.obj (((componentwisePLocalization p G).X.sec n J).obj (zeroRS n)))
    (d : rationalSourceRealization.obj (SR.obj ((G.X.sec n J).obj (zeroRS n)))) :
    homotopyFibreHomology R k (realizedProjection (componentwisePLocalization p G) n J S).hom b ⟶
      homotopyFibreHomology R k (plRationalSourceProjection G n J S).hom d := by
  letI : SimplyConnectedSpace (SSet.toTop.obj (TopCat.toSSet.obj
      (rationalRealization.obj (TopCat.toSSet.obj (SSet.toTop.obj ((G.X.sec n J).obj (zeroRS n))))))) :=
    inferInstanceAs (SimplyConnectedSpace (rationalSourceRealization.obj
      (SR.obj ((G.X.sec n J).obj (zeroRS n)))))
  exact anchoredTopFibreMap R k (realizedPLRationalProjection p G n J S)
    (realizedPLRationalProjection p G n J (zeroRS n))
    (realizedPLRationalProjection_square p G n J S) b d

end StableAdams.RankOneFiberDegree
