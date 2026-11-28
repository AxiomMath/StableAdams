module

public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.FiberHomology.ReplacedFiber
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.UnitEquivalence
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusionRealization
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial HomotopicalAlgebra
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
open StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.GammaSpaceHomotopyTheory

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

def strictHomotopyFibreMap {E B : TopCat.{u}} (p : E ⟶ B) (b : B) :
    C(fiberTop p b, fiber (endpointMap p.hom) b) :=
  fiberMapOver (mappingPathConst p.hom) (ContinuousMap.id B) rfl b

theorem strictHomotopyFibreMap_weak {E B : TopCat.{u}} (p : E ⟶ B)
    (hp : IsSerreFibration p.hom) (b : B) :
    IsCubicalWeakEquivalence (strictHomotopyFibreMap p b) :=
  isCubicalWeakEquivalence_fiberMapOver hp (isSerreFibration_endpointMap p.hom) _ _ rfl
    (isCubicalWeakEquivalence_mappingPathConst p.hom) (isCubicalWeakEquivalence_id B) b

def strictHomotopyFibreHomologyIso (R : Type u) [CommRing R] (k : ℕ)
    {E B : TopCat.{u}} (p : E ⟶ B) (hp : IsSerreFibration p.hom) (b : B) :
    NH R k (TopCat.toSSet.obj (fiberTop p b)) ≅ homotopyFibreHomology R k p.hom b :=
  weakSingularHomologyIso R k (TopCat.ofHom (strictHomotopyFibreMap p b))
    (strictHomotopyFibreMap_weak p hp b)

def sectionReplacementFibreHomologyIso (R : Type u) [CommRing R] (k : ℕ)
    (A : RigSObj.{u}) (n : ℕ) (J : Vec n) (S : RS n)
    (x : SSet.toTop.obj ((A.X.sec n J).obj (zeroRS n)))
    (y : SSet.toTop.obj (((RF.obj A).X.sec n J).obj (zeroRS n)))
    [SimplyConnectedSpace (SSet.toTop.obj (((RF.obj A).X.sec n J).obj (zeroRS n)))] :
    homotopyFibreHomology R k (realizedProjection A n J S).hom x ≅
      anchoredFibreHomology R k A n J S y :=
  homotopyFibreSquareHomologyIso R k
      (realizedSectionMap (ηR.app A) n J S).hom
      (realizedSectionMap (ηR.app A) n J (zeroRS n)).hom
      (congrArg TopCat.Hom.hom (realizedSectionMap_projection (ηR.app A) n J S))
      (StableAdams.ConnectiveComplexKTheory.isCubicalWeakEquivalence_toTop_map _ (isEquiv_ηR A n J S))
      (StableAdams.ConnectiveComplexKTheory.isCubicalWeakEquivalence_toTop_map _ (isEquiv_ηR A n J (zeroRS n))) x ≪≫
    (strictHomotopyFibreHomologyIso R k (realizedProjection (RF.obj A) n J S)
      (replacedProjection_serre A n J S) _).symm ≪≫
    orientationContinuation R k (realizedProjection (RF.obj A) n J S) _ y

end StableAdams.RankOneFiberDegree
