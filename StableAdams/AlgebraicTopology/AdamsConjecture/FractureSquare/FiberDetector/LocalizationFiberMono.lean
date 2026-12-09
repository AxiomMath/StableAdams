module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.LocalizationRationalFiber
public import StableAdams.AlgebraicTopology.FractureSquare.RationalProjection.HomotopyFiberHomologyMono
import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.SingularRealizationMono
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

theorem plRationalFibreHomologyMap_mono_of_pU (p : ℕ) [Fact p.Prime]
    (R : Type u) [CommRing R] (k : ℕ) (G : RigSObj.{u}) (n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (PUp p (SR.obj ((G.X.sec n J).obj (zeroRS n))))]
    [SimplyConnectedSpace (rationalRealization.obj (SR.obj ((G.X.sec n J).obj (zeroRS n))))]
    [SimplyConnectedSpace (rationalSourceRealization.obj (SR.obj ((G.X.sec n J).obj (zeroRS n))))]
    (b : SSet.toTop.obj (((componentwisePLocalization p G).X.sec n J).obj (zeroRS n)))
    (d : rationalSourceRealization.obj (SR.obj ((G.X.sec n J).obj (zeroRS n))))
    (h : Mono (anchoredPURationalFibreHomologyMap p R k (SR.map (projZero G n J S))
      ((sSetTopAdj.counit.app (PUp p (SR.obj ((G.X.sec n J).obj (zeroRS n))))).hom b)
      ((sSetTopAdj.counit.app (rationalRealization.obj (SR.obj ((G.X.sec n J).obj (zeroRS n))))).hom d))) :
    Mono (plRationalFibreHomologyMap p R k G n J S b d) := by
  let KE := SR.obj ((G.X.sec n J).obj S)
  let KB := SR.obj ((G.X.sec n J).obj (zeroRS n))
  let f := SR.map (projZero G n J S)
  let a : PUp p KE ⟶ rationalRealization.obj KE := TopCat.ofHom (pURationalSourceProjection p KE)
  let c : PUp p KB ⟶ rationalRealization.obj KB := TopCat.ofHom (pURationalSourceProjection p KB)
  have sq : a ≫ rationalRealization.map f = PUMap p f ≫ c :=
    TopCat.hom_ext (pURationalSourceProjection_natural p f).symm
  letI : SimplyConnectedSpace (singularRealizationFunctor.obj (rationalRealization.obj KB)) :=
    inferInstanceAs (SimplyConnectedSpace (rationalSourceRealization.obj
      (SR.obj ((G.X.sec n J).obj (zeroRS n)))))
  exact singularRealization_anchoredFibreMap_mono R k a c sq b d h

end StableAdams.RankOneFiberDegree
