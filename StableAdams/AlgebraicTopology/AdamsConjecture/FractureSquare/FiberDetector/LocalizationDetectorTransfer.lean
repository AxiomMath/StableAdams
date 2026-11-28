module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.LocalizationRationalFiber
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusionRealization
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.LocalizationFiberComparison
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

theorem cmpHom_afsRationalFibreHomologyMap_mono (p : ℕ) [Fact p.Prime]
    {A G G' : RigSObj.{u}} (f : A ⟶ G) (η : G ⟶ G')
    (β : Psi G' ⟶ Psi G ⋙ completionFunctor p)
    (hβ : PsiMap η ≫ β = Functor.whiskerLeft (Psi G) (completionUnitNatTrans p))
    (hC : RigSObj.IsEquiv (cmpHom p f η β hβ))
    (R : Type u) [CommRing R] (k n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (SSet.toTop.obj (((componentwisePLocalization p G).X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (rationalSourceRealization.obj (SR.obj ((G.X.sec n J).obj (zeroRS n))))]
    (x : SSet.toTop.obj (((afsObj (f ≫ η)).X.sec n J).obj (zeroRS n)))
    (y : SSet.toTop.obj (((componentwisePLocalization p G).X.sec n J).obj (zeroRS n)))
    (z : rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n)))
    (w : rationalSourceRealization.obj (SR.obj ((G.X.sec n J).obj (zeroRS n))))
    (h : Mono (plRationalFibreHomologyMap p R k G n J S y w)) :
    Mono (afsRationalFibreHomologyMap R k (f ≫ η) n J S x z) := by
  have hs := cmpHom_rationalFibreHomologyMap_square p f η β hβ R k n J S x y z w
  have : IsIso (anchoredTopFibreMap R k
      (realizedSectionMap (cmpHom p f η β hβ) n J S)
      (realizedSectionMap (cmpHom p f η β hβ) n J (zeroRS n))
      (realizedSectionMap_projection (cmpHom p f η β hβ) n J S) x y) :=
    anchoredTopFibreMap_isIso R k _ _ _ x y
      (StableAdams.ConnectiveComplexKTheory.isCubicalWeakEquivalence_toTop_map _ (hC n J S))
      (StableAdams.ConnectiveComplexKTheory.isCubicalWeakEquivalence_toTop_map _ (hC n J (zeroRS n)))
  have : Mono (afsRationalFibreHomologyMap R k (f ≫ η) n J S x z ≫
      anchoredTopFibreMap R k
        (rationalKanSectionMap f n J S) (rationalKanSectionMap f n J (zeroRS n))
        (rationalKanSectionMap_projection f n J S) z w) := by
    rw [← hs]
    infer_instance
  exact mono_of_mono _ (anchoredTopFibreMap R k
    (rationalKanSectionMap f n J S) (rationalKanSectionMap f n J (zeroRS n))
    (rationalKanSectionMap_projection f n J S) z w)

end StableAdams.RankOneFiberDegree
