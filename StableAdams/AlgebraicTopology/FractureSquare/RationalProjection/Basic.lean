module

public import StableAdams.AlgebraicTopology.Localization.Rationalization.StrictFiber
public import StableAdams.AlgebraicTopology.FractureSquare.RationalProjection.HomotopyPullbackProjection
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

variable (p : ℕ) [Fact p.Prime]

def pURationalSourceProjection (K : SSet.{u}) : C(PUp p K, rationalRealization.obj K) :=
  homotopyPullbackSourceProjection (rU p K) (lU p K)

theorem pURationalSourceProjection_unit (K : SSet.{u}) :
    (pURationalSourceProjection p K).comp (thetaPU p K).hom = aU K := rfl

theorem pURationalSourceProjection_natural {K L : SSet.{u}} (f : K ⟶ L) :
    (pURationalSourceProjection p L).comp (PUMap p f).hom =
      (rationalRealization.map f).hom.comp (pURationalSourceProjection p K) := rfl

def pURationalFibreProjection {KE KB : SSet.{u}} (pK : KE ⟶ KB)
    (b : SSet.toTop.obj KB) :
    C(fiber (endpointMap (PUMap p pK).hom) ((thetaPU p KB).hom b),
      fiber (endpointMap (rationalRealization.map pK).hom) (aU KB b)) :=
  homotopyFibreSquareMap (pURationalSourceProjection p KE) (pURationalSourceProjection p KB)
    (pURationalSourceProjection_natural p pK).symm ((thetaPU p KB).hom b)

theorem pURationalFibreProjection_comparison {E B : TopCat.{u}} (q : E ⟶ B) (b : B) :
    (pURationalFibreProjection p (TopCat.toSSet.map q)
      (realPt _ (strictFibreSingularBase b))).comp (localizedStrictFibreComparison p q b) =
    (rationalStrictFibreComparison q b).comp
      (pURationalSourceProjection p (TopCat.toSSet.obj (fiberTop q b))) := by
  ext z <;> rfl

theorem pURationalFibreProjection_homology_square (R : Type u) [CommRing R] (k : ℕ)
    {E B : TopCat.{u}} (q : E ⟶ B) (b : B) :
    nH R k (TopCat.toSSet.map (TopCat.ofHom (localizedStrictFibreComparison p q b))) ≫
      nH R k (TopCat.toSSet.map (TopCat.ofHom (pURationalFibreProjection p (TopCat.toSSet.map q)
        (realPt _ (strictFibreSingularBase b))))) =
    nH R k (TopCat.toSSet.map (TopCat.ofHom
      (pURationalSourceProjection p (TopCat.toSSet.obj (fiberTop q b))))) ≫
      nH R k (TopCat.toSSet.map (TopCat.ofHom (rationalStrictFibreComparison q b))) := by
  have h := congrArg (fun f ↦ nH R k (TopCat.toSSet.map (TopCat.ofHom f)))
    (pURationalFibreProjection_comparison p q b)
  simpa only [TopCat.ofHom_comp, Functor.map_comp, nH_comp] using h

end StableAdams.RankOneFiberDegree
