module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.Special
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.IsGroupCompletion
public import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.SourceComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PicardComparison
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma
open StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition StableAdams.GammaSpaceHomotopyTheory.GroupCompletionFunctor StableAdams.GammaSpaceHomotopyTheory.GroupCompletionStableEquivalence
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture

variable (A : RigSObj.{1}) (X : SmashPow.PtSSet.{1}) (hR : IsSectioned X (RF.obj A))
  (hB : (rfZeroRigidBarGamma A X hR).IsSpecial) (hC : (mayZero X).IsSpecial)

local notation "B" => srcSp (rfZeroRigidBarGamma A X hR) hB
local notation "C" => srcSp (mayZero X) hC

/-- The literal classifier regarded as a morphism of special Γ-spaces. -/
def rfZeroRigidBarMayClassifier_special : B ⟶ C :=
  ObjectProperty.homMk (rfZeroRigidBarMayClassifier A X hR)

/-- The original classifier on the two actual Segal group completions. -/
def rfZeroRigidBarMayClassifier_groupCompletion : Lsp.obj B ⟶ Lsp.obj C :=
  Lsp.map (rfZeroRigidBarMayClassifier_special A X hR hB hC)

/-- The full Γ-map and its group-completed map commute with the actual units. -/
theorem rfZeroRigidBarMayClassifier_groupCompletion_unit :
    rfZeroRigidBarMayClassifier A X hR ≫ (etaSp.app C).hom =
      (etaSp.app B).hom ≫ (rfZeroRigidBarMayClassifier_groupCompletion A X hR hB hC).hom :=
  congrArg (fun f => f.hom) (etaSp_naturality' (rfZeroRigidBarMayClassifier_special A X hR hB hC))

/-- The stable comparison from a special Γ-space to its actual Segal completion. -/
def classicalJSegalCompletionIso (G : SpecialGamma.{1}) :
    Ho.obj (nablaFunctor.obj G.obj) ≅ Ho.obj (nablaFunctor.obj (Lsp.obj G).obj) :=
  Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences
    (nablaFunctor.map (etaSp.app G).hom) (nabla_unit_stable G)

/-- Stabilization of the full group-completed classifier agrees with the stabilization
of the original classifier after conjugating by the specified unit isomorphisms. -/
theorem rfZeroRigidBarMayClassifier_groupCompletion_stable :
    Ho.map (nablaFunctor.map (rfZeroRigidBarMayClassifier_groupCompletion A X hR hB hC).hom) =
      (classicalJSegalCompletionIso B).inv ≫
        Ho.map (nablaFunctor.map (rfZeroRigidBarMayClassifier A X hR)) ≫
        (classicalJSegalCompletionIso C).hom := by
  apply (cancel_epi (classicalJSegalCompletionIso B).hom).1
  rw [Iso.hom_inv_id_assoc]
  change Ho.map (nablaFunctor.map (etaSp.app B).hom) ≫
      Ho.map (nablaFunctor.map (rfZeroRigidBarMayClassifier_groupCompletion A X hR hB hC).hom) =
    Ho.map (nablaFunctor.map (rfZeroRigidBarMayClassifier A X hR)) ≫
      Ho.map (nablaFunctor.map (etaSp.app C).hom)
  rw [← Ho.map_comp, ← Ho.map_comp, ← nablaFunctor.map_comp, ← nablaFunctor.map_comp,
    rfZeroRigidBarMayClassifier_groupCompletion_unit A X hR hB hC]

section Classical

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "ClassicalRow" => componentwisePLocalization p (StableAdams.ArithmeticFractureSquare.SerreLocal.AGL analyticBaseVertex)
local notation "Sphere" => singularLocalTwoSphere p
local notation "sectioned" =>
  isSectioned_reedyFibrant_localizedBGL p q hpq (isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq)
local notation "ClassicalBar" => rfZeroRigidBarGamma ClassicalRow Sphere sectioned

local notation "hBar" => classicalJCorrectedZero_isSpecial p q hpq
local notation "hMay" => classicalJMayZero_isSpecial p

local notation "ClassicalSpecial" => srcSp ClassicalBar hBar
local notation "MaySpecial" => srcSp (mayZero Sphere) hMay

/-- The stable classical J composite is the stabilization of the full
group-completed classifier with its specified source and target comparisons. -/
theorem classicalRowJ_eq_groupCompletion :
    (kuIsoLocalizedBGL p).hom ≫ stableMayClassifier ClassicalRow Sphere sectioned ≫ mayToEvenPicardHo p =
      (kuIsoLocalizedBGL p).hom ≫ (zeroSectionToZeroRigidBarIso ClassicalRow Sphere sectioned).hom ≫
        (classicalJSegalCompletionIso ClassicalSpecial).hom ≫
        Ho.map (nablaFunctor.map
          (rfZeroRigidBarMayClassifier_groupCompletion ClassicalRow Sphere sectioned hBar hMay).hom) ≫
        (classicalJSegalCompletionIso MaySpecial).inv ≫ mayToEvenPicardHo p := by
  rw [rfZeroRigidBarMayClassifier_groupCompletion_stable]
  simp only [stableMayClassifier, Category.assoc, Iso.hom_inv_id_assoc]
  rfl

end Classical

end StableAdams.PLocalStableAdamsConjecture
