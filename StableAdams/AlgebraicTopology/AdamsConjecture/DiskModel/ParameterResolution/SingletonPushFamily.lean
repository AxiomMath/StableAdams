module

public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.SingletonProjectionNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak rigid pushes from weak singleton pushes

For continuous fixed-smash action data and the singleton rigid categories `𝒞_J^S = singRigidK P J S`
(`singPushS`, `fwdProjS`, `fwdProjS_push`, `isWeak_fwdProjS`):

* **`isWeak_pushRigidK_of_singPushS`**: if the singleton push `singPushS φ` of a fixed-smash map `φ`
  is a weak equivalence on singular nerves at a rigid section, so is the forward rigid push of `φ`
  (two out of three through the natural, weak singleton projections).
-/

open CategoryTheory Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.ForwardMay.KSub StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.GammaBar

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

variable {P Q R : FixedSmashData.{0}} {A : Type} [DecidableEq A] [LinearOrder A] [Fintype A] {a₀ : A}
  {J : NatGrade A a₀}

/-- **The forward rigid push is weak when its singleton push is.** -/
theorem isWeak_pushRigidK_of_singPushS (φ : FixedSmashHom P Q) (S : RigidSubset A a₀)
    (h : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (singPushS φ J S).singNerveMap) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (StableAdams.ConnectiveComplexKTheory.MayGamma.pushRigidK φ J S).singNerveMap := by
  have e : (StableAdams.ConnectiveComplexKTheory.MayGamma.pushRigidK φ J S).singNerveMap ≫ (fwdProjS Q J S).singNerveMap =
      (fwdProjS P J S).singNerveMap ≫ (singPushS φ J S).singNerveMap := by
    rw [← KArrowFunctor.singNerveMap_comp, ← KArrowFunctor.singNerveMap_comp, fwdProjS_push]
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left (isWeak_fwdProjS S).1
    (e ▸ (isWeak_fwdProjS S).1.comp h)

end StableAdams.ArithmeticFractureSquare.Coherent
