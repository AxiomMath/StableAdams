module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.BaseEvaluation
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.SegalComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.LocalizedBGL
public import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.SourceComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ReedyReplacement
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PicardComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.FrameReturn.Classifier
import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.LevelOneSegalComparison
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.DetectsStableEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.MayGamma
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.PrincipalizationUnitCorrection
open StableAdams.RankOneFiberDegree StableAdams.RankOneFiberDegree.CoconeGluing
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture

private abbrev zeroSSet : Spectrum.{1} ⥤ SSet.{1} :=
  Spectrum.qFunctor ⋙ Spectrum.level 0 ⋙ PtSSet.toSSet

private abbrev spaceWeak : MorphismProperty SSet.{1} := SSetW.weakEquivalences

private theorem zeroSSet_inverts :
    (RelativeCategoryHammocks.stableWeakEquivalences.{1}).IsInvertedBy (zeroSSet ⋙ spaceWeak.Q) :=
  fun _ _ f hf => Localization.inverts spaceWeak.Q spaceWeak _
    ((TwoSidedGrothendieckInvariance.isStableWeak_iff_isLevelWeak_qMap f).1 hf 0)

/-- The derived zero space of the actual sequential spectrum model. -/
def derivedZeroSpace : RelativeCategoryHammocks.stableWeakEquivalences.{1}.Localization ⥤ spaceWeak.Localization :=
  Localization.lift (zeroSSet ⋙ spaceWeak.Q) zeroSSet_inverts Ho

/-- The comparison at an actual spectrum and its specified replacement. -/
def derivedZeroSpaceFacIso : Ho ⋙ derivedZeroSpace ≅ zeroSSet ⋙ spaceWeak.Q :=
  Localization.fac (zeroSSet ⋙ spaceWeak.Q) zeroSSet_inverts Ho

/-- Read an actual spectrum map at the zero level of its replacement. -/
theorem derivedZeroSpace_map {E F : Spectrum.{1}} (f : E ⟶ F) :
    derivedZeroSpace.map (Ho.map f) =
      derivedZeroSpaceFacIso.hom.app E ≫ spaceWeak.Q.map (zeroSSet.map f) ≫
        derivedZeroSpaceFacIso.inv.app F := by
  have h := derivedZeroSpaceFacIso.hom.naturality f
  change (Ho ⋙ derivedZeroSpace).map f =
    derivedZeroSpaceFacIso.hom.app E ≫ spaceWeak.Q.map (zeroSSet.map f) ≫
      (derivedZeroSpaceFacIso.app F).inv
  rw [← Category.assoc]
  exact (Iso.eq_comp_inv (derivedZeroSpaceFacIso.app F)).2 h

@[reassoc]
private theorem zeroSquare_transport {E F : Spectrum.{1}} {K : SSet.{1}}
    (f : E ⟶ F) (a : K ⟶ zeroSSet.obj E) (b : K ⟶ zeroSSet.obj F)
    (h : a ≫ zeroSSet.map f = b) :
    spaceWeak.Q.map a ≫ derivedZeroSpaceFacIso.inv.app E ≫ derivedZeroSpace.map (Ho.map f) =
      spaceWeak.Q.map b ≫ derivedZeroSpaceFacIso.inv.app F := by
  have hn := derivedZeroSpaceFacIso.inv.naturality f
  simp only [Functor.comp_map] at hn
  rw [← hn]
  rw [← Category.assoc, ← Functor.map_comp]
  exact congrArg (fun g => spaceWeak.Q.map g ≫ derivedZeroSpaceFacIso.inv.app F) h

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "Bcl" => componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet)) analyticBaseVertex)
local notation "X" => singularLocalTwoSphere p
local notation "hR" =>
  isSectioned_reedyFibrant_localizedBGL p q hpq (isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq)
local notation "Bar" => rfZeroRigidBarGamma Bcl X hR
local notation "May" => mayZero X
local notation "ClassicalMap" =>
  (kuIsoLocalizedBGL p).hom ≫ stableMayClassifier Bcl X hR ≫ mayToEvenPicardHo p

private theorem classical_source_cancel
    (j : Ho.obj (kuLocalRankPullback p : Spectrum.{1}) ⟶ Ho.obj (evenPicardSpectrum p))
    (hj : j = ClassicalMap) :
    (zeroSectionToZeroRigidBarIso Bcl X hR).inv ≫ (kuIsoLocalizedBGL p).inv ≫ j =
      Ho.map (nablaFunctor.map (rfZeroRigidBarMayClassifier Bcl X hR)) ≫ mayToEvenPicardHo p := by
  simp only [hj, stableMayClassifier, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- The actual classical frame base in the derived zero space of the named source. -/
def frameBarToKuZeroSpace (grade : Vec 1) :=
  spaceWeak.Q.map (framePole Bcl X grade (zeroRS 1) ≫
      rfZeroRigidBarGradeInclusion Bcl X hR grade ≫
      PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp Bar)) ≫
    derivedZeroSpaceFacIso.inv.app (nablaFunctor.obj Bar) ≫
    derivedZeroSpace.map ((zeroSectionToZeroRigidBarIso Bcl X hR).inv ≫ (kuIsoLocalizedBGL p).inv)

/-- The classical frame classifier after the Segal comparison and May roof. -/
def gradewiseUnstableJ (grade : Vec 1) :=
  spaceWeak.Q.map (frameBaseJ Bcl X grade ≫
      zeroCoefficientTargetInclusion (mayRigSObjK (selfEqFixedSmash X)) 1 grade ≫
      PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp May)) ≫
    derivedZeroSpaceFacIso.inv.app (nablaFunctor.obj May) ≫
    derivedZeroSpace.map (mayToEvenPicardHo p)

/-- The zero-space action of the named stable J map on each actual
classical frame base, with the source anchor and May roof specified. -/
theorem classicalRowJ_zero_segalFrameBase
    (j : Ho.obj (kuLocalRankPullback p : Spectrum.{1}) ⟶ Ho.obj (evenPicardSpectrum p))
    (hj : j = ClassicalMap) (grade : Vec 1) :
    frameBarToKuZeroSpace p q hpq grade ≫ derivedZeroSpace.map j =
      gradewiseUnstableJ p grade := by
  simp only [frameBarToKuZeroSpace, gradewiseUnstableJ, Category.assoc]
  rw [← derivedZeroSpace.map_comp, Category.assoc (zeroSectionToZeroRigidBarIso Bcl X hR).inv,
    classical_source_cancel p q hpq j hj, derivedZeroSpace.map_comp]
  exact zeroSquare_transport_assoc (nablaFunctor.map (rfZeroRigidBarMayClassifier Bcl X hR)) _ _
    (by
      have h := classicalUnaryJ_segalFrameBase Bcl X hR grade
      rw [← Category.assoc, ← Category.assoc] at h
      exact h) _

/-- The source of the gradewise comparison is independent of the auxiliary prime. -/
theorem frameBarToKuZeroSpace_independent (r : ℕ) [Fact r.Prime] (hpr : p ≠ r) (grade : Vec 1) :
    frameBarToKuZeroSpace p q hpq grade = frameBarToKuZeroSpace p r hpr grade := rfl

end StableAdams.PLocalStableAdamsConjecture
