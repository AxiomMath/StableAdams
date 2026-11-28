module

public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.IntegerGammaSpace
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Morphism.ULift
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.ArithmeticFractureSquare.Coherent

noncomputable section

set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma

open RankOneUpstreamIntegralRank

abbrev liftedIntegerGamma : GammaSpace.{1} :=
  gammaUL (MonoidGamma.gammaSpace ℤ)

private def representVector {X : FinPt} (a : MonoidGamma.Vec ℤ X) :
    MonoidGamma.Vec (ULift.{1} ℤ) X :=
  ⟨fun i => ULift.up (a.1 i), by
    change ULift.up (a.1 0) = 0
    exact congrArg ULift.up a.2⟩

private def readVector {X : FinPt} (a : MonoidGamma.Vec (ULift.{1} ℤ) X) :
    MonoidGamma.Vec ℤ X :=
  ⟨fun i => (a.1 i).down, congrArg ULift.down a.2⟩

private theorem representVector_push {X Y : FinPt} (f : X ⟶ Y) (a : MonoidGamma.Vec ℤ X) :
    representVector (MonoidGamma.push f a) = MonoidGamma.push f (representVector a) := by
  apply Subtype.ext
  funext i
  by_cases hi : i = 0
  · subst i
    exact (representVector (MonoidGamma.push f a)).2.trans
      (MonoidGamma.push f (representVector a)).2.symm
  · change ULift.up ((MonoidGamma.push f a).1 i) =
      (MonoidGamma.push f (representVector a)).1 i
    rw [MonoidGamma.push_apply_ne _ _ hi, MonoidGamma.push_apply_ne _ _ hi]
    apply ULift.ext
    exact (map_sum (AddEquiv.ulift (α := ℤ))
      (fun j => (representVector a).1 j) (Finset.univ.filter fun j => f.toFun j = i)).symm

private def coefficientVectorIso (X : FinPt) :
    ptUL.obj (MonoidGamma.ptVec ℤ X) ≅ MonoidGamma.ptVec (ULift.{1} ℤ) X where
  hom := ⟨fun a => representVector a.down, rfl⟩
  inv := ⟨fun a => ULift.up (readVector a), rfl⟩
  hom_inv_id := Pointed.Hom.ext (funext fun a => by
    apply ULift.ext
    apply Subtype.ext
    rfl)
  inv_hom_id := Pointed.Hom.ext (funext fun a => by
    apply Subtype.ext
    funext i
    apply ULift.ext
    rfl)

private def coefficientLevelIso (X : FinPt) :
    liftedIntegerGamma.obj.obj X ≅ integralGamma.obj.obj X :=
  NatIso.ofComponents (fun _ => coefficientVectorIso X) (fun _ => rfl)

private def coefficientFunctorIso : liftedIntegerGamma.obj ≅ integralGamma.obj :=
  NatIso.ofComponents coefficientLevelIso fun {_ _} f => by
    refine NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun a => ?_))
    change representVector (MonoidGamma.push f a.down) =
      MonoidGamma.push f (representVector a.down)
    exact representVector_push f a.down

def coefficientIso : integralGamma ≅ liftedIntegerGamma :=
  (ObjectProperty.isoMk IsReduced coefficientFunctorIso).symm

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma
