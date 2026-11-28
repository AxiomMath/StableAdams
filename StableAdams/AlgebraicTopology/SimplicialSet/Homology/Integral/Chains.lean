module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped Simplicial

namespace StableAdams.McDuffSegalGroupCompletion

abbrev integerRestriction : ModuleCat.{1} (ULift.{1} ℤ) ⥤ ModuleCat.{1} ℤ :=
  ModuleCat.restrictScalars liftedIntegerRingEquiv.symm.toRingHom

abbrev integralCoefficient : ModuleCat.{1} ℤ :=
  ModuleCat.of ℤ (ULift.{1} ℤ)

def integralCoefficientIso :
    integerRestriction.obj liftedIntegerCoefficient ≅ integralCoefficient :=
  (AddEquiv.toLinearEquiv
    (M := ↑(integerRestriction.obj liftedIntegerCoefficient))
    (M₂ := ↑integralCoefficient)
    (show (integerRestriction.obj liftedIntegerCoefficient) ≃+ integralCoefficient
      from AddEquiv.refl _)
    (fun n x => by
      change ULift.up (n * x.down) = n • x
      rfl)).toModuleIso

@[simp] theorem integralCoefficientIso_hom_apply (n : ULift.{1} ℤ) :
    integralCoefficientIso.hom n = n := rfl

@[simp] theorem integralCoefficientIso_inv_apply (n : ULift.{1} ℤ) :
    integralCoefficientIso.inv n = n := rfl

instance integerRestriction_preservesCoproducts (T : Type 1) :
    PreservesColimitsOfShape (Discrete T) integerRestriction where
  preservesColimit {K} := ModuleCat.preservesColimit_restrictScalars _ K

def integralChainsIso :
    ((SSet.chainComplexFunctor (ModuleCat.{1} (ULift.{1} ℤ))).obj liftedIntegerCoefficient :
      SSet.{1} ⥤ ChainComplex (ModuleCat.{1} (ULift.{1} ℤ)) ℕ) ⋙
      integerRestriction.mapHomologicalComplex (.down ℕ) ≅
    (SSet.chainComplexFunctor (ModuleCat.{1} ℤ)).obj integralCoefficient :=
  SSet.chainComplexFunctorObjCompMapIso integerRestriction liftedIntegerCoefficient ≪≫
    (SSet.chainComplexFunctor (ModuleCat.{1} ℤ)).mapIso integralCoefficientIso

theorem integralChainsIso_natural {X Y : SSet.{1}} (f : X ⟶ Y) :
    (integerRestriction.mapHomologicalComplex (.down ℕ)).map
        (SSet.chainComplexMap f liftedIntegerCoefficient) ≫
      integralChainsIso.hom.app Y =
    integralChainsIso.hom.app X ≫ SSet.chainComplexMap f integralCoefficient :=
  integralChainsIso.hom.naturality f

end StableAdams.McDuffSegalGroupCompletion
