module

public import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationTelescope.CGWH
public import StableAdams.AlgebraicTopology.Spectra.CWSkeleton.PointedSingularIso
public import StableAdams.AlgebraicTopology.Localization.Spectra.SuspensionSpectrum
public import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationTelescope.SingularCocone
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.IsoCriterion
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Limits Simplicial Opposite Topology
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization
open StableAdams.RetractiveCofiber.OrdinarySpanFibre StableAdams.ConnectiveComplexKTheory.CWTransport
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.ConnectiveComplexKTheory.SingularSmash StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison
open StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab

namespace StableAdams.LocalizationTelescopeStages.UnitTransport

def nativeSingIso (A : PtCGWH.{0}) :
    singular.obj (forget.obj A) ≅ singFunctor.obj A := sTSing A

theorem nativeSingIso_natural {A B : PtCGWH.{0}} (f : A ⟶ B) :
    singular.map (forget.map f) ≫ (nativeSingIso B).hom =
      (nativeSingIso A).hom ≫ singFunctor.map f := by
  apply Under.UnderMorphism.ext
  ext n x
  rfl

theorem nativeSingIso_hom_right (A : PtCGWH.{0}) :
    (nativeSingIso A).hom.right = 𝟙 (TopCat.toSSet.obj A.X.obj) := rfl

abbrev rawSigma (p : ℕ) : PtCat.{0} ⥤ HP p := singular ⋙ fzC ⋙ obPF p

theorem nativeSing_WJp (p : ℕ) {A B : PtCGWH.{0}} (f : A ⟶ B)
    (hf : WJp p ((freeSpectrum 0).map (singular.map (forget.map f)))) :
    WJp p ((freeSpectrum 0).map (singFunctor.map f)) := by
  have h := (WJp p).comp_mem _ _ hf
    (MorphismProperty.of_isIso (WJp p) ((freeSpectrum 0).map (nativeSingIso B).hom))
  have e := congrArg (freeSpectrum 0).map (nativeSingIso_natural f)
  simp only [Functor.map_comp] at e
  rw [e] at h
  exact (WJp p).of_precomp _ _
    (MorphismProperty.of_isIso (WJp p) ((freeSpectrum 0).map (nativeSingIso A).hom)) h

theorem nativeSigma_isIso (p : ℕ) {A B : PtCGWH.{0}} (f : A ⟶ B)
    (hf : WJp p ((freeSpectrum 0).map (singular.map (forget.map f)))) :
    IsIso ((sigmaP p).map f) :=
  StableAdams.PLocalPicardGroup.SuspHomology.sigmaP_map_isIso_of_WJp p f (nativeSing_WJp p f hf)

end StableAdams.LocalizationTelescopeStages.UnitTransport
