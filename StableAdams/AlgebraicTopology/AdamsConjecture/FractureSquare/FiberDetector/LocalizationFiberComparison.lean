module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.LocalizationRationalFiber
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

abbrev rationalKanSectionMap {A G : RigSObj.{u}} (f : A ⟶ G)
    (n : ℕ) (J : Vec n) (S : RS n) :=
  rationalSourceRealization.map
    ((secNat f n J).app S ≫ sSetTopAdj.unit.app ((G.X.sec n J).obj S))

theorem rationalKanSectionMap_projection {A G : RigSObj.{u}} (f : A ⟶ G)
    (n : ℕ) (J : Vec n) (S : RS n) :
    rationalKanSectionMap f n J S ≫ plRationalSourceProjection G n J S =
      rationalSourceProjection A n J S ≫ rationalKanSectionMap f n J (zeroRS n) := by
  let t := secNat f n J ≫ Functor.whiskerLeft (G.X.sec n J) sSetTopAdj.unit
  have h := t.naturality (StableAdams.SectionedFibrationClassification.RigidSubset.retr (zeroRS_le n S))
  exact (rationalSourceRealization.map_comp _ _).symm.trans
    ((congrArg rationalSourceRealization.map h.symm).trans
      (rationalSourceRealization.map_comp _ _))

variable (p : ℕ) [Fact p.Prime]
variable {A G G' : RigSObj.{u}} (f : A ⟶ G) (η : G ⟶ G')
  (β : Psi G' ⟶ Psi G ⋙ completionFunctor p)
  (hβ : PsiMap η ≫ β = Functor.whiskerLeft (Psi G) (completionUnitNatTrans p))

theorem realizedPLRationalProjection_cmpHom (n : ℕ) (J : Vec n) (S : RS n) :
    realizedSectionMap (cmpHom p f η β hβ) n J S ≫ realizedPLRationalProjection p G n J S =
      realizedAFSRationalProjection (f ≫ η) n J S ≫ rationalKanSectionMap f n J S := by
  exact (SSet.toTop.map_comp _ _).symm.trans
    ((congrArg SSet.toTop.map (cmpHom_rationalSourceSectionMap_square p f η β hβ n J S)).trans
      (SSet.toTop.map_comp _ _))

theorem cmpHom_rationalFibreHomologyMap_square (R : Type u) [CommRing R] (k : ℕ)
    (n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (SSet.toTop.obj (((componentwisePLocalization p G).X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (rationalSourceRealization.obj (SR.obj ((G.X.sec n J).obj (zeroRS n))))]
    (x : SSet.toTop.obj (((afsObj (f ≫ η)).X.sec n J).obj (zeroRS n)))
    (y : SSet.toTop.obj (((componentwisePLocalization p G).X.sec n J).obj (zeroRS n)))
    (z : rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n)))
    (w : rationalSourceRealization.obj (SR.obj ((G.X.sec n J).obj (zeroRS n)))) :
    anchoredTopFibreMap R k
        (realizedSectionMap (cmpHom p f η β hβ) n J S)
        (realizedSectionMap (cmpHom p f η β hβ) n J (zeroRS n))
        (realizedSectionMap_projection (cmpHom p f η β hβ) n J S) x y ≫
      plRationalFibreHomologyMap p R k G n J S y w =
    afsRationalFibreHomologyMap R k (f ≫ η) n J S x z ≫
      anchoredTopFibreMap R k
        (rationalKanSectionMap f n J S) (rationalKanSectionMap f n J (zeroRS n))
        (rationalKanSectionMap_projection f n J S) z w := by
  letI : SimplyConnectedSpace (SSet.toTop.obj (TopCat.toSSet.obj
      (rationalRealization.obj (TopCat.toSSet.obj (SSet.toTop.obj ((G.X.sec n J).obj (zeroRS n))))))) :=
    inferInstanceAs (SimplyConnectedSpace (rationalSourceRealization.obj
      (SR.obj ((G.X.sec n J).obj (zeroRS n)))))
  letI : SimplyConnectedSpace (SSet.toTop.obj (TopCat.toSSet.obj
      (SSet.toTop.obj (StableAdams.ArithmeticFractureSquare.BKRational.ratCompletionFunctor.obj ((A.X.sec n J).obj (zeroRS n)))))) :=
    inferInstanceAs (SimplyConnectedSpace (rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n))))
  exact anchoredTopFibreMap_square R k
    (realizedSectionMap (cmpHom p f η β hβ) n J S)
    (realizedSectionMap (cmpHom p f η β hβ) n J (zeroRS n))
    (realizedSectionMap_projection (cmpHom p f η β hβ) n J S)
    (realizedPLRationalProjection p G n J S) (realizedPLRationalProjection p G n J (zeroRS n))
    (realizedPLRationalProjection_square p G n J S)
    (realizedAFSRationalProjection (f ≫ η) n J S)
    (realizedAFSRationalProjection (f ≫ η) n J (zeroRS n))
    (realizedAFSRationalProjection_square (f ≫ η) n J S)
    (rationalKanSectionMap f n J S) (rationalKanSectionMap f n J (zeroRS n))
    (rationalKanSectionMap_projection f n J S)
    (realizedPLRationalProjection_cmpHom p f η β hβ n J S)
    (realizedPLRationalProjection_cmpHom p f η β hβ n J (zeroRS n)) x y z w

end StableAdams.RankOneFiberDegree
