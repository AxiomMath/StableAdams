module

import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.Factorization
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamily
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.LocalizationComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamily
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.CategoricalEquivalence

@[expose] public section

open CategoryTheory Simplicial Opposite SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift
open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.PathObjectSimplicialCategory
open StableAdams.SmashingLocalization StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.FreeChain StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.ConnectiveComplexKTheory.SymStab (centralModelStructure WJp)

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

private theorem coreMap_weak_of_JInverse {S T : SSet.{u}} [S.Quasicategory] [T.Quasicategory]
    (f : S ⟶ T) (h : CET.T2 f) : SSetW.IsWeakEquivalence (coreMap f) := by
  obtain ⟨g, ⟨h₀⟩, ⟨h₁⟩⟩ := h
  have hS := CET.simpHom_of_J (CET.coreJHom h₀)
  have hT := CET.simpHom_of_J (CET.coreJHom h₁)
  rw [CET.coreMap_comp, CET.coreMap_id] at hS hT
  exact (simplicial_homotopy_equivalence_weak _ _ hS hT).1

open private Y from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.Factorization
open private O kan qcat from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamily
attribute [local instance] symSimplicial

private abbrev centralNerve (p : ℕ) := hcNerve.{1,1} (O p)
private abbrev centralLL (p : ℕ) := LocalizedFunctorJHomotopy.LL.{0,1} (WJp p)

/-- The exact lifted central coherent core maps to the actual maximal core
of the localization by the original comparison. -/
def nativeCentralLiftedCorePsi (p : ℕ) : (core (centralNerve p) : SSet.{1}) ⟶
    (core (centralLL p) : SSet.{1}) :=
  letI := centralModelStructure p
  letI := qcat p
  letI := LocalizationSourceMap.llQuasicategory (WJp p)
  coreMap (PsiD (centralSMD p))

set_option maxHeartbeats 1000000 in
theorem nativeCentralLiftedCorePsi_ι (p : ℕ) :
    letI := centralModelStructure p
    nativeCentralLiftedCorePsi p ≫ (core (centralLL p)).ι =
      (core (centralNerve p)).ι ≫ (CoherentNerveUniverseLift.ulNerveIso.{0,1} (McfS SymmetricSpectrum)).hom ≫
        nativeCentralPsi p := by
  let := centralModelStructure p
  change (core (centralNerve p)).ι ≫ PsiD (centralSMD p) =
    (core (centralNerve p)).ι ≫ (CoherentNerveUniverseLift.ulNerveIso.{0,1} (McfS SymmetricSpectrum)).hom ≫
      ((CoherentNerveUniverseLift.ulNerveIso.{0,1} (McfS SymmetricSpectrum)).inv ≫ PsiD (centralSMD p))
  let e := CoherentNerveUniverseLift.ulNerveIso.{0,1} (McfS SymmetricSpectrum)
  exact congrArg (fun f : centralNerve p ⟶ centralLL p => (core (centralNerve p)).ι ≫ f)
    (e.hom_inv_id_assoc (PsiD (centralSMD p))).symm

theorem nativeCentralLiftedCorePsi_weak (p : ℕ) :
    SSetW.IsWeakEquivalence (nativeCentralLiftedCorePsi p) := by
  let := centralModelStructure p
  let := qcat p
  let := LocalizationSourceMap.llQuasicategory (WJp p)
  exact coreMap_weak_of_JInverse _ (psiD_catEquiv (centralSMD p)).1

variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

end StableAdams.EvenPicardSpectrum.MayRectification
