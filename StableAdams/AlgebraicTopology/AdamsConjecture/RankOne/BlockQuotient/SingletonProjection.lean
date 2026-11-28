module

public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.SerreFibrationSquare
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.FiberHomology.ComparisonNaturality
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SingletonFiberProjection
public import StableAdams.Tactic.Extensions

@[expose] public section

/-! Homology of the literal singleton projection on the replaced row. -/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedSmashFibration.SectionMaps

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.RankOneFiberDegree

variable (A : RigSObj.{u}) (n : ℕ) (J : Vec n) (i : Fin n)

local notation "J₁" => singletonGrade n J i
local notation "P" => realizedProjection (RF.obj A) n J (sing i)
local notation "Q" => realizedProjection (RF.obj A) 1 J₁ (fullRS 1)
local notation "a" => SSet.toTop.map (singletonMap (RF.obj A).X n J i)
local notation "c" => SSet.toTop.map (singletonBaseMap (RF.obj A).X n J i)

variable (R : Type u) [CommRing R] (k : ℕ)
  (b : SSet.toTop.obj (((RF.obj A).X.sec n J).obj (zeroRS n)))

abbrev replacedSingletonBasePoint :
    SSet.toTop.obj (((RF.obj A).X.sec 1 J₁).obj (zeroRS 1)) := c b

def replacedSingletonProjectionHomology
    [SimplyConnectedSpace (SSet.toTop.obj (((RF.obj A).X.sec 1 J₁).obj (zeroRS 1)))] :=
  anchoredStrictFibreMap (p := P) (p' := Q) R k a c
    (singleton_realized_projection (RF.obj A).X n J i) b (replacedSingletonBasePoint A n J i b)

theorem replacedSingletonProjectionHomology_isIso
    [SimplyConnectedSpace (SSet.toTop.obj (((RF.obj A).X.sec 1 J₁).obj (zeroRS 1)))]
    (H : Clause2 (RF.obj A).X n J) :
    IsIso (replacedSingletonProjectionHomology A n J i R k b) := by
  let f := fiberTopMap (p := P) (p' := Q) a c
    (singleton_realized_projection (RF.obj A).X n J i) b
  have hw : StableAdams.ArithmeticFractureSquare.Serre.IsCubicalWeakEquivalence f.hom :=
    singletonFibreMap_weak (RF.obj A).X n J i b H
  let e := weakSingularHomologyIso R k f hw
  change IsIso (e.hom ≫ (orientationContinuation R k Q (c b) (c b)).hom)
  infer_instance

theorem replacedSingletonProjection_adamsSquare (f : A ⟶ A)
    [SimplyConnectedSpace (SSet.toTop.obj (((RF.obj A).X.sec n J).obj (zeroRS n)))]
    [SimplyConnectedSpace (SSet.toTop.obj (((RF.obj A).X.sec 1 J₁).obj (zeroRS 1)))] :
    anchoredReplacedFibreHomologyMap R k f n J (sing i) b b ≫
        replacedSingletonProjectionHomology A n J i R k b =
      replacedSingletonProjectionHomology A n J i R k b ≫
        anchoredReplacedFibreHomologyMap R k f 1 J₁ (fullRS 1)
          (replacedSingletonBasePoint A n J i b) (replacedSingletonBasePoint A n J i b) := by
  let φ := RF.map f
  let L := (show RigSHom (RF.obj A).X (RF.obj A).X from φ)
  have ha : realizedSectionMap φ n J (sing i) ≫ a =
      a ≫ realizedSectionMap φ 1 J₁ (fullRS 1) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg SSet.toTop.map (liftTo_natural _ (FinPt.proj n i) J (sing i)
      (fullRS 1) (le_fullRS _ _) L)
  have hc : realizedSectionMap φ n J (zeroRS n) ≫ c =
      c ≫ realizedSectionMap φ 1 J₁ (zeroRS 1) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg SSet.toTop.map (baseAct_natural _ (FinPt.proj n i) J L)
  let sq : a ≫ Q = P ≫ c := singleton_realized_projection (RF.obj A).X n J i
  let hp := replacedProjection_serre A n J (sing i)
  let hq := replacedProjection_serre A 1 J₁ (fullRS 1)
  exact anchoredStrictFibreMap_square R k hp hp hq hq _ _
    (realizedSectionMap_projection φ n J (sing i)) a c sq a c sq _ _
    (realizedSectionMap_projection φ 1 J₁ (fullRS 1)) ha hc b b (c b) (c b)

end StableAdams.RankOneFiberDegree
