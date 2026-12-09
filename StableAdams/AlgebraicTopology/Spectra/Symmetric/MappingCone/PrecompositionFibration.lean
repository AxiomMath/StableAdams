module

public import Mathlib.CategoryTheory.Monoidal.PushoutProduct
public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.PushoutProductAxiom
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty HomotopicalAlgebra
open MonoidalCategory.Arrow
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab
attribute [-instance] CategoryTheory.catToReflQuiver
attribute [-instance] Limits.instHasColimitsOfShapeOfHasCountableColimitsOfCountableCategory
  Limits.hasFiniteColimits_of_hasCountableColimits
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace StableAdams.IntervalObjectMappingCone

section Generic
variable {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]
  [ModelCategory C]
variable (hpp : ∀ {A B K L : C} (f : A ⟶ B) (g : K ⟶ L),
    cofibrations C f → cofibrations C g →
      cofibrations C ((pushoutProduct.obj (Arrow.mk f)).obj (Arrow.mk g)).hom ∧
      (trivialCofibrations C f ∨ trivialCofibrations C g →
        trivialCofibrations C ((pushoutProduct.obj (Arrow.mk f)).obj (Arrow.mk g)).hom))

include hpp

theorem closed_pre_fibration {A B : C} (i : A ⟶ B) [Cofibration i]
    (Z : C) [IsFibrant Z] : Fibration ((pre i).app Z) := by
  rw [HomotopicalAlgebra.fibration_iff, ← trivialCofibrations_rlp]
  intro K L j hj
  let sq := Functor.PullbackObjObj.ofIsTerminal internalHom i (terminal.from Z) terminalIsTerminal
  have hh := (hpp i j Cofibration.mem hj.1).2 (Or.inr hj)
  have ht : HasLiftingProperty
      ((pushoutProduct.obj (Arrow.mk i)).obj (Arrow.mk j)).hom (terminal.from Z) := by
    have : Cofibration ((pushoutProduct.obj (Arrow.mk i)).obj (Arrow.mk j)).hom := ⟨hh.1⟩
    have : WeakEquivalence ((pushoutProduct.obj (Arrow.mk i)).obj (Arrow.mk j)).hom := ⟨hh.2⟩
    infer_instance
  exact (internalHomAdjunction₂.hasLiftingProperty_iff
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor C) i j) sq).1 ht

end Generic

theorem stable_pre_fibration {A B : SymmetricSpectrum} (i : A ⟶ B)
    (hi : genI.rlp.llp i)
    (Z : SymmetricSpectrum) (hZ : J.rlp (terminal.from Z)) : J.rlp ((pre i).app Z) := by
  letI := stableModelStructure
  have : Cofibration i := ⟨hi⟩
  have : IsFibrant Z := ⟨hZ⟩
  exact (closed_pre_fibration stable_pushoutProduct_axiom.1 i Z).mem

end StableAdams.IntervalObjectMappingCone
