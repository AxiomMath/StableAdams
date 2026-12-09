module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.Cofibrant
public import StableAdams.CategoryTheory.Monoidal.IntervalObject.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.IntervalSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.Cofibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.PushoutStableEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
  StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.ConnectiveComplexKTheory.SymStab
  StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open scoped ZeroObject StableAdams.IntervalObjectMappingCone
attribute [-instance] CategoryTheory.catToReflQuiver
attribute [-instance] Limits.instHasColimitsOfShapeOfHasCountableColimitsOfCountableCategory
  Limits.hasFiniteColimits_of_hasCountableColimits
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace StableAdams.IntervalObjectMappingCone

theorem pushout_point_cof {A B C X : SymmetricSpectrum}
    {a : A ⟶ B} {b : A ⟶ C} {f : B ⟶ X} {g : C ⟶ X}
    (sq : IsPushout a b f g) (ha : genI.rlp.llp a) (hC : IsCof C) : IsCof X := by
  have hg : genI.rlp.llp g := genI.rlp.llp.of_isPushout sq.flip ha
  change genI.rlp.llp (initial.to X)
  rw [show initial.to X = initial.to C ≫ g from initial.hom_ext _ _]
  exact genI.rlp.llp.comp_mem _ _ hC hg

def cofiberAugmentation {A B : SymmetricSpectrum} (h : A ⟶ B) :
    attachedCone intervalSpectrum (intervalEnd 0) (intervalEnd 1) h ⟶
      pushout h (0 : A ⟶ (0 : SymmetricSpectrum)) :=
  pushout.desc (pushout.inl _ _) (0 : cone intervalSpectrum (intervalEnd 1) A ⟶ _) (by
    simpa using (pushout.condition (f := h) (g := (0 : A ⟶ (0 : SymmetricSpectrum)))))

@[simp, reassoc] theorem cofiberAugmentation_base {A B : SymmetricSpectrum} (h : A ⟶ B) :
    attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) h ≫
      cofiberAugmentation h = pushout.inl _ _ := pushout.inl_desc _ _ _

theorem cofiberAugmentation_weak {A B : SymmetricSpectrum} (h : A ⟶ B)
    (hA : IsCof A) (hB : IsCof B) (hh : genI.rlp.llp h) : WOmega (cofiberAugmentation h) := by
  exact pushout_weak_of_cofibrant
    (IsPushout.of_hasPushout h (coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) A)).flip
    (IsPushout.of_hasPushout h (0 : A ⟶ (0 : SymmetricSpectrum))).flip hh hh
    (𝟙 A) (0 : cone intervalSpectrum (intervalEnd 1) A ⟶ (0 : SymmetricSpectrum))
    (𝟙 B) (cofiberAugmentation h)
    (by simp only [comp_zero, Category.id_comp])
    (by simp only [Category.comp_id, Category.id_comp])
    (by simpa only [cofiberAugmentation, zero_comp] using (pushout.inr_desc (pushout.inl h (0 : A ⟶ (0 : SymmetricSpectrum)))
      (0 : cone intervalSpectrum (intervalEnd 1) A ⟶ pushout h (0 : A ⟶ (0 : SymmetricSpectrum)))
      (by simpa using (pushout.condition (f := h) (g := (0 : A ⟶ (0 : SymmetricSpectrum)))))))
    (by simpa only [attachedBase, Category.id_comp] using cofiberAugmentation_base h)
    hA (cone_cof A hA) hB (attached_cof h hA hB)
    hA zero_cof hB
    (pushout_point_cof (IsPushout.of_hasPushout h (0 : A ⟶ (0 : SymmetricSpectrum))) hh zero_cof)
    (WOmega.id_mem _) (cone_weak_zero A hA) (WOmega.id_mem _)

end StableAdams.IntervalObjectMappingCone
