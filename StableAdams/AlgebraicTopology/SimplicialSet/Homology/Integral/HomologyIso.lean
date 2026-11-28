module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Integral.Chains
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped Simplicial

namespace StableAdams.McDuffSegalGroupCompletion

instance integerRestriction_isEquivalence : integerRestriction.IsEquivalence :=
  ModuleCat.restrictScalars_isEquivalence_of_ringEquiv liftedIntegerRingEquiv.symm

def restrictedHomologyIso (X : SSet.{1}) (q : ℕ) :
    integerRestriction.obj (SSet.homology X liftedIntegerCoefficient q) ≅
      ((integerRestriction.mapHomologicalComplex (.down ℕ)).obj
        (X.chainComplex liftedIntegerCoefficient)).homology q :=
  (((X.chainComplex liftedIntegerCoefficient).sc q).mapHomologyIso integerRestriction).symm

def integralHomologyIso (X : SSet.{1}) (q : ℕ) :
    integerRestriction.obj (SSet.homology X liftedIntegerCoefficient q) ≅
      SSet.homology X integralCoefficient q :=
  restrictedHomologyIso X q ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{1} ℤ) (.down ℕ) q).mapIso
      (integralChainsIso.app X)

theorem integralHomologyIso_natural {X Y : SSet.{1}} (f : X ⟶ Y) (q : ℕ) :
    integerRestriction.map (SSet.homologyMap f liftedIntegerCoefficient q) ≫
      (integralHomologyIso Y q).hom =
    (integralHomologyIso X q).hom ≫ SSet.homologyMap f integralCoefficient q := by
  have h1 := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ (.down ℕ) q).map
      (SSet.chainComplexMap f liftedIntegerCoefficient)) integerRestriction
  have h2 := congrArg (fun g => HomologicalComplex.homologyMap g q)
    (integralChainsIso_natural f)
  simp only [HomologicalComplex.homologyMap_comp] at h2
  change integerRestriction.map (SSet.homologyMap f liftedIntegerCoefficient q) ≫
      (restrictedHomologyIso Y q).hom =
    (restrictedHomologyIso X q).hom ≫ HomologicalComplex.homologyMap
      ((integerRestriction.mapHomologicalComplex (.down ℕ)).map
        (SSet.chainComplexMap f liftedIntegerCoefficient)) q at h1
  change integerRestriction.map (SSet.homologyMap f liftedIntegerCoefficient q) ≫
      ((restrictedHomologyIso Y q).hom ≫
        HomologicalComplex.homologyMap (integralChainsIso.hom.app Y) q) =
    ((restrictedHomologyIso X q).hom ≫
      HomologicalComplex.homologyMap (integralChainsIso.hom.app X) q) ≫
        SSet.homologyMap f integralCoefficient q
  rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc]

theorem integral_homologyMap_factor {X Y : SSet.{1}} (f : X ⟶ Y) (q : ℕ) :
    SSet.homologyMap f integralCoefficient q =
      (integralHomologyIso X q).inv ≫
        integerRestriction.map (SSet.homologyMap f liftedIntegerCoefficient q) ≫
          (integralHomologyIso Y q).hom := by
  rw [integralHomologyIso_natural, Iso.inv_hom_id_assoc]

theorem isIso_integral_homologyMap_of_weak {X Y : SSet.{1}} (f : X ⟶ Y)
    (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f) (q : ℕ) :
    IsIso (SSet.homologyMap f integralCoefficient q) := by
  have := isIso_homologyMap_of_weak (ULift.{1} ℤ) f hf q
  rw [integral_homologyMap_factor]
  infer_instance

end StableAdams.McDuffSegalGroupCompletion
