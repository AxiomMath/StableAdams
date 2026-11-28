module

public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.SerreFibration
public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.Functor
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.UnitEquivalence
import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.FiniteMatchingObject
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial HomotopicalAlgebra
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

abbrev realizedSectionMap {A B : RigSObj.{u}} (f : A ⟶ B) (n : ℕ) (J : Vec n) (S : RS n) :=
  SSet.toTop.map ((secNat f n J).app S)

abbrev realizedProjection (A : RigSObj.{u}) (n : ℕ) (J : Vec n) (S : RS n) :=
  SSet.toTop.map (projZero A n J S)

theorem realizedSectionMap_projection {A B : RigSObj.{u}} (f : A ⟶ B) (n : ℕ) (J : Vec n) (S : RS n) :
    realizedSectionMap f n J S ≫ realizedProjection B n J S =
      realizedProjection A n J S ≫ realizedSectionMap f n J (zeroRS n) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg SSet.toTop.map ((secNat f n J).naturality _).symm

theorem replacedProjection_serre (A : RigSObj.{u}) (n : ℕ) (J : Vec n) (S : RS n) :
    IsSerreFibration (realizedProjection (RF.obj A) n J S).hom := by
  let : Fibration (projZero (RF.obj A) n J S) :=
    ⟨R_isRigidReedyReplacementU.proj_fib A n J S⟩
  exact StableAdams.GammaSpaceHomotopyTheory.FiniteMatchingRealization.realization_serre _

def replacedFibreMap {A B : RigSObj.{u}} (f : A ⟶ B) (n : ℕ) (J : Vec n) (S : RS n)
    (b : SSet.toTop.obj (((RF.obj A).X.sec n J).obj (zeroRS n))) :
    fiberTop (realizedProjection (RF.obj A) n J S) b ⟶
      fiberTop (realizedProjection (RF.obj B) n J S)
        (realizedSectionMap (RF.map f) n J (zeroRS n) b) :=
  fiberTopMap (realizedSectionMap (RF.map f) n J S)
    (realizedSectionMap (RF.map f) n J (zeroRS n))
    (realizedSectionMap_projection (RF.map f) n J S) b

instance replacedProjection_singular_fibration (A : RigSObj.{u}) (n : ℕ) (J : Vec n) (S : RS n) :
    Fibration (TopCat.toSSet.map (realizedProjection (RF.obj A) n J S)) :=
  isKanFibration_toSSet_map _ (replacedProjection_serre A n J S)

theorem orientationContinuation_comp (R : Type u) [CommRing R] (k : ℕ)
    {E B : TopCat.{u}} (p : E ⟶ B) [Fibration (TopCat.toSSet.map p)] [SimplyConnectedSpace B]
    (b x y : B) :
    orientationContinuation R k p b x ≪≫ orientationContinuation R k p x y =
      orientationContinuation R k p b y := by
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic
    ((PathConnectedSpace.somePath b x).trans (PathConnectedSpace.somePath x y))
    (PathConnectedSpace.somePath b y)
  exact (monodromy_trans R k p _ _).symm.trans (monodromy_eq_of_homotopy R k p H)

end StableAdams.RankOneFiberDegree
