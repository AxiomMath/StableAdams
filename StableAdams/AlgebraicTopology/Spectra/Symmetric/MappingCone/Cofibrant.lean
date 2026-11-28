module

public import StableAdams.CategoryTheory.Monoidal.IntervalObject.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.IntervalSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.ConeCylinderIso
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.ProjectiveCornerMap
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory MorphismProperty
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.ConnectiveComplexKTheory.SymStab
open scoped ZeroObject StableAdams.IntervalObjectMappingCone
attribute [-instance] CategoryTheory.catToReflQuiver
attribute [-instance] Limits.instHasColimitsOfShapeOfHasCountableColimitsOfCountableCategory
  Limits.hasFiniteColimits_of_hasCountableColimits
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace StableAdams.IntervalObjectMappingCone

theorem zero_cof : genI.rlp.llp (initial.to (0 : SymmetricSpectrum)) := by
  have : IsIso (initial.to (0 : SymmetricSpectrum)) :=
    isIso_of_isInitial initialIsInitial (isZero_zero SymmetricSpectrum).isInitial _
  exact llp_of_isIso _ _

theorem coneBase_cof (A : SymmetricSpectrum) (hA : genI.rlp.llp (initial.to A)) :
    genI.rlp.llp (coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) A) := by
  have e : coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) A =
      cylIncl (0 : A ⟶ (0 : SymmetricSpectrum)) ≫ (asIso (coneStdMap A)).inv := by
    rw [Iso.eq_comp_inv]
    exact coneStdMap_base A
  rw [e]
  exact genI.rlp.llp.comp_mem _ _ (cylIncl_cof _ hA zero_cof) (llp_of_isIso _ _)

theorem cone_cof (A : SymmetricSpectrum) (hA : genI.rlp.llp (initial.to A)) :
    genI.rlp.llp (initial.to (cone intervalSpectrum (intervalEnd 1) A)) := by
  rw [show initial.to _ = initial.to A ≫
    coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) A from initial.hom_ext _ _]
  exact genI.rlp.llp.comp_mem _ _ hA (coneBase_cof A hA)

theorem cone_levelW_zero (A : SymmetricSpectrum) (hA : genI.rlp.llp (initial.to A)) :
    levelW (0 : cone intervalSpectrum (intervalEnd 1) A ⟶ (0 : SymmetricSpectrum)) := by
  have e : (0 : cone intervalSpectrum (intervalEnd 1) A ⟶ (0 : SymmetricSpectrum)) =
      coneStdMap A ≫ cylRetr (0 : A ⟶ (0 : SymmetricSpectrum)) :=
    (isZero_zero SymmetricSpectrum).eq_of_tgt _ _
  rw [e]
  exact levelW.comp_mem _ _ (levelW.of_isIso (coneStdMap A)) (cylRetr_levelW _ hA)

theorem cone_weak_zero (A : SymmetricSpectrum) (hA : genI.rlp.llp (initial.to A)) :
    WOmega (0 : cone intervalSpectrum (intervalEnd 1) A ⟶ (0 : SymmetricSpectrum)) :=
  levelW_le_WOmega _ (cone_levelW_zero A hA)

theorem cylinderBase_cof {A B : SymmetricSpectrum} (a b : A ⟶ B)
    (hA : genI.rlp.llp (initial.to A)) :
    genI.rlp.llp (cylinderBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) a b) :=
  genI.rlp.llp.pushout_inl _ _ (endpointPair_cof A hA)

theorem cylinder_cof {A B : SymmetricSpectrum} (a b : A ⟶ B)
    (hA : genI.rlp.llp (initial.to A)) (hB : genI.rlp.llp (initial.to B)) :
    genI.rlp.llp (initial.to (cylinder intervalSpectrum (intervalEnd 0) (intervalEnd 1) a b)) := by
  rw [show initial.to _ = initial.to B ≫
    cylinderBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) a b from initial.hom_ext _ _]
  exact genI.rlp.llp.comp_mem _ _ hB (cylinderBase_cof a b hA)

theorem attachedBase_cof {A B : SymmetricSpectrum} (h : A ⟶ B)
    (hA : genI.rlp.llp (initial.to A)) :
    genI.rlp.llp (attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) h) :=
  genI.rlp.llp.pushout_inl _ _ (coneBase_cof A hA)

theorem attached_cof {A B : SymmetricSpectrum} (h : A ⟶ B)
    (hA : genI.rlp.llp (initial.to A)) (hB : genI.rlp.llp (initial.to B)) :
    genI.rlp.llp (initial.to (attachedCone intervalSpectrum (intervalEnd 0) (intervalEnd 1) h)) := by
  rw [show initial.to _ = initial.to B ≫
    attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) h from initial.hom_ext _ _]
  exact genI.rlp.llp.comp_mem _ _ hB (attachedBase_cof h hA)

end StableAdams.IntervalObjectMappingCone
