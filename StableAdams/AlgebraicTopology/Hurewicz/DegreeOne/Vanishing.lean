module

public import StableAdams.AlgebraicTopology.Hurewicz.DegreeOne
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Integral.HomologyIso
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Integral.SingularComparison
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial

namespace StableAdams.McDuffSegalGroupCompletion

attribute [local instance 0] ULift.module ULift.smulLeft

def hurewiczIntegralAddEquiv (X : TopCat.{1}) [PathConnectedSpace X] (x : X) :
    Additive (Group.Abelianization (FundamentalGroup X x)) ≃+
      (SSet.homology (TopCat.toSSet.obj X) integralCoefficient 1 : ModuleCat.{1} ℤ) :=
  (HurewiczOne.hurewiczHomologyAddEquiv x).trans
    (integralHomologyIso (TopCat.toSSet.obj X) 1).toLinearEquiv.toAddEquiv

def h1HurewiczOfComm {X : Type 1} [TopologicalSpace X] [PathConnectedSpace X]
    (x : X) {G : Type 1} [CommGroup G] (θ : HomotopyGroup (Fin 1) X x ≃* G) :
    Additive G ≃+
      (SSet.homology (TopCat.toSSet.obj (TopCat.of X)) integralCoefficient 1 : ModuleCat.{1} ℤ) :=
  let e : FundamentalGroup X x ≃* G := HomotopyGroup.pi1MulEquivFundamentalGroup.symm.trans θ
  let a : Group.Abelianization (FundamentalGroup X x) ≃* G :=
    e.abelianizationCongr.trans Group.Abelianization.equivOfComm.symm
  (MulEquiv.toAdditive a).symm.trans (hurewiczIntegralAddEquiv (TopCat.of X) x)

theorem pi1_subsingleton_of_h1_zero {X : Type 1} [TopologicalSpace X] [PathConnectedSpace X]
    (x : X) (hcomm : ∀ a b : HomotopyGroup (Fin 1) X x, a * b = b * a)
    (hH : Subsingleton
      (SSet.homology (TopCat.toSSet.obj (TopCat.of X)) integralCoefficient 1 : ModuleCat.{1} ℤ)) :
    Subsingleton (HomotopyGroup (Fin 1) X x) := by
  let _ : CommGroup (HomotopyGroup (Fin 1) X x) :=
    { (inferInstance : Group _) with mul_comm := hcomm }
  let θ := h1HurewiczOfComm x (MulEquiv.refl (HomotopyGroup (Fin 1) X x))
  have : Subsingleton (Additive (HomotopyGroup (Fin 1) X x)) :=
    ⟨fun a b => θ.injective (hH.elim _ _)⟩
  exact Additive.ofMul.injective.subsingleton

theorem pi1_subsingleton_of_singH_zero {X : Type 1} [TopologicalSpace X] [PathConnectedSpace X]
    (x : X) (hcomm : ∀ a b : HomotopyGroup (Fin 1) X x, a * b = b * a)
    (hH : Subsingleton (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ) (TopCat.of X) 1)) :
    Subsingleton (HomotopyGroup (Fin 1) X x) :=
  pi1_subsingleton_of_h1_zero x hcomm ((subsingleton_singH_iff (TopCat.of X) 1).1 hH)

end StableAdams.McDuffSegalGroupCompletion
