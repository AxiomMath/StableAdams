module

public import StableAdams.CategoryTheory.Monoidal.IntervalObject.ConeMap
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.Cofibrant
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.IntervalSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MonoidAxiom.Stable
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.Cofibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.IntervalEndInclusion
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.PushoutStableEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.IntervalTensorCofibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.CofibrantDetection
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

theorem coneMap_weak {A A' : SymmetricSpectrum} (f : A ⟶ A')
    (hA : IsCof A) (hA' : IsCof A') (hf : WOmega f) :
    WOmega (coneMap intervalSpectrum (intervalEnd 1) f) := by
  exact pushout_weak_of_cofibrant
    (IsPushout.of_hasPushout (tensorPoint (intervalEnd 1) A)
      (0 : A ⟶ (0 : SymmetricSpectrum))).flip
    (IsPushout.of_hasPushout (tensorPoint (intervalEnd 1) A')
      (0 : A' ⟶ (0 : SymmetricSpectrum))).flip
    (endpoint_one_cof_weak A hA).1 (endpoint_one_cof_weak A' hA').1
    f (𝟙 (0 : SymmetricSpectrum)) (f ▷ intervalSpectrum)
    (coneMap intervalSpectrum (intervalEnd 1) f)
    (by simp) (tensorPoint_natural intervalSpectrum f (intervalEnd 1))
    ((isZero_zero SymmetricSpectrum).eq_of_src _ _)
    (coneMap_path intervalSpectrum (intervalEnd 1) f)
    hA zero_cof (intervalTensor_cof A hA) (cone_cof A hA)
    hA' zero_cof (intervalTensor_cof A' hA') (cone_cof A' hA')
    hf (WOmega.id_mem _) 
    (whiskerRight_WOmega_of_cof (StableAdams.SymmetricMonoidalLocalization.StableMonoid.free_genI_cof 0 Iplus)
      f hA hA' hf)

theorem attachedMap_weak {A B A' B' : SymmetricSpectrum}
    (h : A ⟶ B) (h' : A' ⟶ B') (f : A ⟶ A') (g : B ⟶ B')
    (w : h ≫ g = f ≫ h') (hA : IsCof A) (hB : IsCof B)
    (hA' : IsCof A') (hB' : IsCof B') (hf : WOmega f) (hg : WOmega g) :
    WOmega (attachedMap intervalSpectrum (intervalEnd 0) (intervalEnd 1) h h' f g w) :=
  pushout_weak_of_cofibrant
    (IsPushout.of_hasPushout h (coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) A))
    (IsPushout.of_hasPushout h' (coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) A'))
    (coneBase_cof A hA) (coneBase_cof A' hA')
    f g (coneMap intervalSpectrum (intervalEnd 1) f)
    (attachedMap intervalSpectrum (intervalEnd 0) (intervalEnd 1) h h' f g w)
    w (coneMap_base intervalSpectrum (intervalEnd 0) (intervalEnd 1) f)
    (attachedMap_base _ _ _ _ _ _ _ _) (attachedMap_cone _ _ _ _ _ _ _ _)
    hA hB (cone_cof A hA) (attached_cof h hA hB)
    hA' hB' (cone_cof A' hA') (attached_cof h' hA' hB')
    hf hg (coneMap_weak f hA hA' hf)

end StableAdams.IntervalObjectMappingCone
