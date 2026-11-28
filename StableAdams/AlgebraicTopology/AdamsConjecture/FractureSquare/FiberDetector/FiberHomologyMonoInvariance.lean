module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusionRealization
import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.Square
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.BKCompleteness
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

theorem rationalSourceSectionMap_weak_of_isEquiv {A A' : RigSObj.{u}} (a : A ⟶ A')
    (ha : RigSObj.IsEquiv a) (n : ℕ) (J : Vec n) (S : RS n) :
    IsCubicalWeakEquivalence (rationalSourceSectionMap a n J S).hom :=
  StableAdams.ConnectiveComplexKTheory.isCubicalWeakEquivalence_toTop_map _
    (isWeakEquivalence_toSSet_map _ (weq_ratCompletion _ (ha n J S)))

theorem afsRationalFibreHomologyMap_mono_iff_of_isEquiv
    (R : Type u) [CommRing R] (k : ℕ)
    {A B A' B' : RigSObj.{u}} {κ : A ⟶ B} {κ' : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (sq : a ≫ κ' = κ ≫ b)
    (ha : RigSObj.IsEquiv a) (hAFS : RigSObj.IsEquiv (afsHom a b sq))
    (n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (SSet.toTop.obj (((afsObj κ').X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (rationalSourceRealization.obj ((A'.X.sec n J).obj (zeroRS n)))]
    (x : SSet.toTop.obj (((afsObj κ).X.sec n J).obj (zeroRS n)))
    (y : SSet.toTop.obj (((afsObj κ').X.sec n J).obj (zeroRS n)))
    (z : rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n)))
    (w : rationalSourceRealization.obj ((A'.X.sec n J).obj (zeroRS n))) :
    Mono (afsRationalFibreHomologyMap R k κ n J S x z) ↔
      Mono (afsRationalFibreHomologyMap R k κ' n J S y w) := by
  let L := anchoredTopFibreMap R k
    (realizedSectionMap (afsHom a b sq) n J S)
    (realizedSectionMap (afsHom a b sq) n J (zeroRS n))
    (realizedSectionMap_projection (afsHom a b sq) n J S) x y
  let M := anchoredTopFibreMap R k
    (rationalSourceSectionMap a n J S) (rationalSourceSectionMap a n J (zeroRS n))
    (rationalSourceSectionMap_projection a n J S) z w
  have : IsIso L := anchoredTopFibreMap_isIso R k _ _ _ x y
    (StableAdams.ConnectiveComplexKTheory.isCubicalWeakEquivalence_toTop_map _ (hAFS n J S))
    (StableAdams.ConnectiveComplexKTheory.isCubicalWeakEquivalence_toTop_map _ (hAFS n J (zeroRS n)))
  have : IsIso M := anchoredTopFibreMap_isIso R k _ _ _ z w
    (rationalSourceSectionMap_weak_of_isEquiv a ha n J S)
    (rationalSourceSectionMap_weak_of_isEquiv a ha n J (zeroRS n))
  have hs := afsRationalFibreHomologyMap_square R k a b sq n J S x y z w
  change L ≫ afsRationalFibreHomologyMap R k κ' n J S y w =
    afsRationalFibreHomologyMap R k κ n J S x z ≫ M at hs
  rw [← mono_comp_iff_of_isIso L, hs, mono_comp_iff_of_mono]

end StableAdams.RankOneFiberDegree
