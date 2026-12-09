module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.EvenPicard
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.DetectsStableEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.EvenPicardSpectrum StableAdams.EvenPicardSpectrum.MayRectification
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.MayGamma
open StableAdams.RankOneFiberDegree StableAdams.RankOneFiberDegree.CoconeGluing StableAdams.PrincipalizationUnitCorrection
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture

variable (p : ℕ) [Fact p.Prime]

private abbrev spaceHo := SSetW.weakEquivalences.{1}.Q
private abbrev rectified := sphereMayOperatorBarGamma p
private abbrev literal := mayZeroSectionGamma (singularLocalTwoSphere p)
private abbrev even := evenPicardSpectrum p
private abbrev augmentation := mayOperatorBarAugmentation (singularLocalTwoSphere p)

/-- The unary Segal unit in the derived zero space of the same spectrum. -/
def placSegalZeroUnit (B : GammaSpace.{1}) :=
  spaceHo.map (PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp B)) ≫
    (derivedZeroSpaceFacIso.app B.nabla).inv

private abbrev evenUnit :=
  Localization.isoOfHom spaceHo SSetW.weakEquivalences
    (PtSSet.toSSet.map ((Spectrum.qUnitNat.app (even p)).f 0))
    (TwoSidedGrothendieckInvariance.isLevelWeak_qUnit_of_isOmegaSpectrum (evenPicard_kanOmega p).1 0)

private theorem zero_map_to_even {E : Spectrum.{1}} (f : E ⟶ (even p)) :
    spaceHo.map (PtSSet.toSSet.map ((Spectrum.qUnitNat.app E).f 0)) ≫
      (derivedZeroSpaceFacIso.app E).inv ≫
      derivedZeroSpace.map (Ho.map f) ≫ (evenPicardZeroSpaceIso p).hom =
    spaceHo.map (PtSSet.toSSet.map (f.f 0)) := by
  have h := congrArg (fun t => t.f 0) (Spectrum.qUnitNat.naturality f)
  simp only [Functor.id_map, Spectrum.comp_f] at h
  have hQ := congrArg (fun t => spaceHo.map (PtSSet.toSSet.map t)) h
  simp only [Functor.map_comp] at hQ
  rw [derivedZeroSpace_map]
  change _ ≫ (derivedZeroSpaceFacIso.app E).inv ≫
    ((derivedZeroSpaceFacIso.app E).hom ≫
      spaceHo.map (PtSSet.toSSet.map ((Spectrum.qFunctor.map f).f 0)) ≫
      (derivedZeroSpaceFacIso.app (even p)).inv) ≫
    ((derivedZeroSpaceFacIso.app (even p)).hom ≫ (evenUnit p).inv) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← hQ]
  rw [Category.assoc]
  change _ ≫ (evenUnit p).hom ≫ (evenUnit p).inv = _
  rw [Iso.hom_inv_id, Category.comp_id]

private theorem mayToEvenPicardHo_left :
    Ho.map (sphereMayOperatorBarToZeroSection p) ≫ mayToEvenPicardHo p = Ho.map (rectifiedMayToEvenPicard p) := by
  let e := Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences
    (sphereMayOperatorBarToZeroSection p) (sphereMayOperatorBarToZeroSection_weak p)
  change e.hom ≫ e.inv ≫ Ho.map (rectifiedMayToEvenPicard p) = _
  exact Iso.hom_inv_id_assoc e _

/-- On the rectified unary classifier, the derived May roof after the specified
even Picard comparison is exactly its original degree-zero right leg. -/
theorem placMayRoof_zero_rectified :
    placSegalZeroUnit (rectified p) ≫ derivedZeroSpace.map (Ho.map (sphereMayOperatorBarToZeroSection p)) ≫
      derivedZeroSpace.map (mayToEvenPicardHo p) ≫ (evenPicardZeroSpaceIso p).hom =
    spaceHo.map (PtSSet.toSSet.map
      ((rectified p).nablaZeroIso.inv ≫ (rectifiedMayToEvenPicard p).f 0)) := by
  rw [← Category.assoc (derivedZeroSpace.map (Ho.map (sphereMayOperatorBarToZeroSection p))),
    ← Functor.map_comp, mayToEvenPicardHo_left]
  simp only [placSegalZeroUnit, SegalGroupCompletionComparison.srcCmp, Functor.map_comp, Category.assoc]
  exact congrArg (spaceHo.map (PtSSet.toSSet.map (rectified p).nablaZeroIso.inv) ≫ ·)
    (zero_map_to_even p (rectifiedMayToEvenPicard p))

/-- The unary component of the paper's literal May group-completion
map. The inverse is the specified weak equivalence from the augmented
rectification, and the outgoing arrow is the original right leg at level zero. -/
def placLiteralMayToEvenZero :
    spaceHo.obj (PtSSet.toSSet.obj ((literal p).obj.obj (FinPt.of 1))) ⟶ spaceHo.obj (evenPicardSpace p) :=
  (Localization.isoOfHom spaceHo SSetW.weakEquivalences
    (PtSSet.toSSet.map ((augmentation p).hom.app (FinPt.of 1)))
    (mayOperatorBarAugmentation_levelWeak (singularLocalTwoSphere p) (FinPt.of 1))).inv ≫
  spaceHo.map (PtSSet.toSSet.map ((rectified p).nablaZeroIso.inv ≫ (rectifiedMayToEvenPicard p).f 0))

theorem placSegalZeroUnit_natural {B C : GammaSpace.{1}} (f : B ⟶ C) :
    spaceHo.map (PtSSet.toSSet.map (f.hom.app (FinPt.of 1))) ≫ placSegalZeroUnit C =
      placSegalZeroUnit B ≫ derivedZeroSpace.map (Ho.map (GammaSpace.nablaMap f)) := by
  have h := congrArg (fun t => spaceHo.map (PtSSet.toSSet.map t)) (SegalGroupCompletionComparison.srcCmp_natural f)
  simp only [Functor.map_comp] at h
  rw [derivedZeroSpace_map]
  change _ ≫ (spaceHo.map (PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp C)) ≫
    (derivedZeroSpaceFacIso.app C.nabla).inv) =
    (spaceHo.map (PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp B)) ≫
      (derivedZeroSpaceFacIso.app B.nabla).inv) ≫
    ((derivedZeroSpaceFacIso.app B.nabla).hom ≫
      spaceHo.map (PtSSet.toSSet.map ((Spectrum.qFunctor.map (GammaSpace.nablaMap f)).f 0)) ≫
       (derivedZeroSpaceFacIso.app C.nabla).inv)
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (derivedZeroSpaceFacIso.app C.nabla).inv) h

/-- The literal May unary unit followed by the stable roof is the specific
map from effective spherical fibrations into the even Picard space. -/
theorem placMayRoof_zero_literal :
    placSegalZeroUnit (literal p) ≫ derivedZeroSpace.map (mayToEvenPicardHo p) ≫ (evenPicardZeroSpaceIso p).hom =
      placLiteralMayToEvenZero p := by
  let e := Localization.isoOfHom spaceHo SSetW.weakEquivalences
    (PtSSet.toSSet.map ((augmentation p).hom.app (FinPt.of 1)))
    (mayOperatorBarAugmentation_levelWeak (singularLocalTwoSphere p) (FinPt.of 1))
  apply (cancel_epi e.hom).1
  change e.hom ≫ placSegalZeroUnit (literal p) ≫
    derivedZeroSpace.map (mayToEvenPicardHo p) ≫ (evenPicardZeroSpaceIso p).hom =
      e.hom ≫ e.inv ≫
        spaceHo.map (PtSSet.toSSet.map ((rectified p).nablaZeroIso.inv ≫
          (rectifiedMayToEvenPicard p).f 0))
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← Category.assoc]
  have natural : e.hom ≫ placSegalZeroUnit (literal p) =
      placSegalZeroUnit (rectified p) ≫ derivedZeroSpace.map (Ho.map (sphereMayOperatorBarToZeroSection p)) :=
    placSegalZeroUnit_natural (augmentation p)
  rw [natural]
  simpa only [Category.assoc] using placMayRoof_zero_rectified p

end StableAdams.PLocalStableAdamsConjecture
