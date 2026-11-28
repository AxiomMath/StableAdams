module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SelfMapDegree.Equiv
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.WeakEquivalence
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits
open StableAdams.ArithmeticFractureSquare
open scoped Simplicial

noncomputable section

namespace StableAdams.SuspendedPowerMapDegree.PLocalCoefficient

variable (p : ℕ) [Fact p.Prime]

abbrev liftedPLocal : Type 1 := ULift.{1} (PLocal.R p)

def ringEquiv : SerreLocal.RP.{1} p ≃+* liftedPLocal p :=
  (ULift.ringEquiv : SerreLocal.RP.{1} p ≃+*
    LocalizationCalculus.R (ArithmeticFracture.SP p)).trans
    ((ArithmeticFracture.eP p).trans
      (ULift.ringEquiv : liftedPLocal p ≃+* PLocal.R p).symm)

theorem eP_eq_degree_ringEquiv :
    ArithmeticFracture.eP p = LocalizedSphereDegree.ringEquiv p := rfl

@[simp] theorem ringEquiv_apply (x : SerreLocal.RP.{1} p) :
    ringEquiv p x = ULift.up (ArithmeticFracture.eP p x.down) := rfl

@[simp] theorem ringEquiv_symm_apply (x : liftedPLocal p) :
    (ringEquiv p).symm x = ULift.up ((ArithmeticFracture.eP p).symm x.down) := rfl

abbrev coeffFunctor : ModuleCat.{1} (SerreLocal.RP.{1} p) ⥤
    ModuleCat.{1} (liftedPLocal p) :=
  ModuleCat.restrictScalars (ringEquiv p).symm.toRingHom

instance (T : Type 1) : PreservesColimitsOfShape (Discrete T) (coeffFunctor p) := by
  have : (coeffFunctor p).IsEquivalence := inferInstance
  exact (Adjunction.isEquivalence_preservesColimits (coeffFunctor p)).preservesColimitsOfShape

instance : (coeffFunctor p).PreservesHomology := inferInstance

abbrev sourceCoeff : ModuleCat.{1} (SerreLocal.RP.{1} p) :=
  ModuleCat.of (SerreLocal.RP.{1} p) (SerreLocal.RP.{1} p)

abbrev targetCoeff : ModuleCat.{1} (liftedPLocal p) :=
  ModuleCat.of (liftedPLocal p) (liftedPLocal p)

def coeffIso : (coeffFunctor p).obj (sourceCoeff p) ≅ targetCoeff p :=
  ModuleCat.restrictScalarsIsoOfEquiv (ringEquiv p).symm

@[simp] theorem coeffIso_hom_apply (x : SerreLocal.RP.{1} p) :
    (coeffIso p).hom x = ULift.up (ArithmeticFracture.eP p x.down) := rfl

@[simp] theorem coeffIso_inv_apply (x : liftedPLocal p) :
    (coeffIso p).inv x = ULift.up ((ArithmeticFracture.eP p).symm x.down) := rfl

def chainIso (X : SSet.{1}) :
    ((coeffFunctor p).mapHomologicalComplex (.down ℕ)).obj (X.chainComplex (sourceCoeff p)) ≅
      X.chainComplex (targetCoeff p) :=
  IntegralCoeff.absIso (coeffFunctor p) (coeffIso p) X

theorem chainIso_naturality {X Y : SSet.{1}} (f : X ⟶ Y) :
    ((coeffFunctor p).mapHomologicalComplex (.down ℕ)).map
        (SSet.chainComplexMap f (sourceCoeff p)) ≫ (chainIso p Y).hom =
      (chainIso p X).hom ≫ SSet.chainComplexMap f (targetCoeff p) :=
  IntegralCoeff.absIso_naturality (coeffFunctor p) (coeffIso p) f

def liftedHomologyIso (K : ChainComplex (ModuleCat.{1} (SerreLocal.RP.{1} p)) ℕ)
    (n : ℕ) :
    (coeffFunctor p).obj (K.homology n) ≅
      ((coeffFunctor p).mapHomologicalComplex (.down ℕ)).obj K |>.homology n :=
  ((K.sc n).mapHomologyIso (coeffFunctor p)).symm

theorem liftedHomologyIso_naturality
    {K L : ChainComplex (ModuleCat.{1} (SerreLocal.RP.{1} p)) ℕ} (f : K ⟶ L) (n : ℕ) :
    (coeffFunctor p).map (HomologicalComplex.homologyMap f n) ≫
        (liftedHomologyIso p L n).hom =
      (liftedHomologyIso p K n).hom ≫ HomologicalComplex.homologyMap
        (((coeffFunctor p).mapHomologicalComplex (.down ℕ)).map f) n := by
  exact ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ (.down ℕ) n).map f) (coeffFunctor p)

def homologyIso (X : SSet.{1}) (n : ℕ) :
    (coeffFunctor p).obj (SSet.homology X (sourceCoeff p) n) ≅
      SSet.homology X (targetCoeff p) n :=
  liftedHomologyIso p (X.chainComplex (sourceCoeff p)) n ≪≫
    HomologicalComplex.homologyMapIso (chainIso p X) n

theorem homologyIso_naturality {X Y : SSet.{1}} (f : X ⟶ Y) (n : ℕ) :
    (coeffFunctor p).map (SSet.homologyMap f (sourceCoeff p) n) ≫
        (homologyIso p Y n).hom =
      (homologyIso p X n).hom ≫ SSet.homologyMap f (targetCoeff p) n := by
  have hc := congrArg (fun h ↦ HomologicalComplex.homologyMap h n)
    (chainIso_naturality p f)
  simp only [HomologicalComplex.homologyMap_comp] at hc
  simp only [homologyIso, Iso.trans_hom, HomologicalComplex.homologyMapIso_hom,
    SSet.homologyMap, ← Category.assoc]
  rw [liftedHomologyIso_naturality, Category.assoc, hc]
  simp only [Category.assoc]

end StableAdams.SuspendedPowerMapDegree.PLocalCoefficient
