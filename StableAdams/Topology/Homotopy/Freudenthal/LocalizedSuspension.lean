module

public import StableAdams.Topology.Homotopy.Freudenthal.MappingSpaceSuspension
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.Freudenthal.SphereStableRange
import StableAdams.Topology.Homotopy.Freudenthal.SuspensionTranslation
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section
namespace StableAdams.PLocalPicardGroup.HomotopyExcision

private abbrev pointClass {m n : ℕ} [NeZero m] [NeZero n] (f : PtMap.{0} (sphereBase m) (sphereBase n)) :=
  sphereComponentsEquiv.{0} m (sphereBase n) (ZerothHomotopy.mk f)

private theorem exists_pointClass {m n : ℕ} [NeZero m] [NeZero n]
    (a : HomotopyGroup (Fin m) (CubeSphere n) (sphereBase n)) :
    ∃ f, pointClass f = a := by
  obtain ⟨c,rfl⟩ := (sphereComponentsEquiv.{0} m (sphereBase n)).surjective a
  induction c using Quotient.inductionOn with | h f => exact ⟨f,rfl⟩

private theorem pointClass_translate {m n : ℕ} [NeZero m] [NeZero n] (i : Fin m)
    (f g : PtMap.{0} (sphereBase m) (sphereBase n)) :
    pointClass ((sphereTranslateAt m (sphereBase n) i
      (sphereLoopEquiv m _ (WithGeneratedByTopology.equiv f))).toFun g) = pointClass g * pointClass f := by
  exact (congrArg hcls (sphereLoopEquiv_sphereTranslateAt m (sphereBase n) i
    (sphereLoopEquiv m _ (WithGeneratedByTopology.equiv f)) g)).trans
      (hcls_mul i _ _).symm

private theorem suspend_pointClass {m n : ℕ} [NeZero m] [NeZero n]
    (f : PtMap.{0} (sphereBase m) (sphereBase n)) :
    cubeSuspendOnClasses m n (pointClass f) = pointClass (cubeSphereSuspendPtMap m n f) :=
  cubeSuspendOnClasses_mk m n (WithGeneratedByTopology.equiv f)

def cubeSuspendOnClassesHom (m n : ℕ) [NeZero m] [NeZero n] :
    HomotopyGroup (Fin m) (CubeSphere n) (sphereBase n) →*
      HomotopyGroup (Fin (m+1)) (CubeSphere (n+1)) (sphereBase (n+1)) :=
  MonoidHom.mk' (cubeSuspendOnClasses m n) fun a b => by
    obtain ⟨g,rfl⟩ := exists_pointClass a
    obtain ⟨f,rfl⟩ := exists_pointClass b
    rw [← pointClass_translate (0 : Fin m), suspend_pointClass, suspend_pointClass, suspend_pointClass,
      ← pointClass_translate (Fin.castAdd 1 (0 : Fin m))]
    exact congrArg pointClass (cubeSphereSuspendPtMap_translate m n f g)

open scoped TensorProduct

private abbrev spherePi (a b : ℕ) :=
  Additive (HomotopyGroup (Fin (a+2)) (CubeSphere (b+2)) (sphereBase (b+2)))

private def doubleSuspendLinear (a b : ℕ) : spherePi a b →ₗ[ℤ] spherePi (a+2) (b+2) :=
  ((cubeSuspendOnClassesHom (a+3) (b+3)).comp
    (cubeSuspendOnClassesHom (a+2) (b+2))).toAdditive.toIntLinearMap

/-- Tensor the geometric double suspension with coefficients in an abelian group. -/
def localizedDoubleCubeSuspend (R : Type*) [AddCommGroup R] (a b : ℕ) :
    R ⊗[ℤ] spherePi a b →ₗ[ℤ] R ⊗[ℤ] spherePi (a+2) (b+2) :=
  (doubleSuspendLinear a b).lTensor R

theorem localizedDoubleCubeSuspend_bijective (R : Type*) [AddCommGroup R] (a b : ℕ)
    (hr : a+2 ≤ 2*(b+2)-2) : Function.Bijective (localizedDoubleCubeSuspend R a b) := by
  have h : Function.Bijective (doubleSuspendLinear a b) :=
    (cubeSuspendOnClasses_bijective (a+3) (b+3) (by omega) (by omega)).comp
      (cubeSuspendOnClasses_bijective (a+2) (b+2) (by omega) hr)
  exact ((LinearEquiv.ofBijective (doubleSuspendLinear a b) h).lTensor R).bijective

end StableAdams.PLocalPicardGroup.HomotopyExcision
