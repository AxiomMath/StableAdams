module

public import StableAdams.AlgebraicTopology.FractureSquare.RationalProjection.Basic
public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.Functoriality
import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.Mono
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

def anchoredPURationalFibreHomologyMap (p : ℕ) [Fact p.Prime]
    (R : Type u) [CommRing R] (k : ℕ) {KE KB : SSet.{u}} (f : KE ⟶ KB)
    [SimplyConnectedSpace (rationalRealization.obj KB)]
    (b : PUp p KB) (d : rationalRealization.obj KB) :
    homotopyFibreHomology R k (PUMap p f).hom b ⟶
      homotopyFibreHomology R k (rationalRealization.map f).hom d :=
  anchoredHomotopyFibreMap R k (pURationalSourceProjection p KE)
    (pURationalSourceProjection p KB) (pURationalSourceProjection_natural p f).symm b d

theorem anchoredPURationalFibreHomologyMap_mono (p : ℕ) [Fact p.Prime]
    (R : Type u) [CommRing R] (k : ℕ) {KE KB : SSet.{u}} (f : KE ⟶ KB)
    [SimplyConnectedSpace (PUp p KB)] [SimplyConnectedSpace (rationalRealization.obj KB)]
    (b₀ : SSet.toTop.obj KB) (b : PUp p KB) (d : rationalRealization.obj KB)
    (h : Mono (nH R k (TopCat.toSSet.map (TopCat.ofHom
      (pURationalFibreProjection p f b₀))))) :
    Mono (anchoredPURationalFibreHomologyMap p R k f b d) :=
  anchoredHomotopyFibreMap_mono_of_at R k (pURationalSourceProjection p KE)
    (pURationalSourceProjection p KB) (pURationalSourceProjection_natural p f).symm
    ((thetaPU p KB).hom b₀) b d h

end StableAdams.RankOneFiberDegree
