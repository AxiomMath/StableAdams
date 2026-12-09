module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.BaseEvaluation
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.SegalComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.LocalizedBGL
public import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.SourceComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.CompactifiedGL
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ReedyReplacement
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PicardComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.FrameReturn.Classifier
public import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.LevelOne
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

local notation "Bex" => componentwisePLocalization p StableAdams.ArithmeticFractureSquare.Coherent.compactifiedGLRigidSections
local notation "X" => singularLocalTwoSphere p
local notation "hR" => isSectioned_reedyFibrant_compactifiedGL p q hpq
local notation "Bar" => rfZeroRigidBarGamma Bex X hR
local notation "May" => mayZero X
local notation "Zcl" => reedyZeroSection Bex
local notation "ClassicalMap" =>
  (kuIsoCompactifiedBGL p).hom ≫ stableMayClassifier Bex X hR ≫ mayToEvenPicardHo p

/-- The rank-`grade` base: the `grade` component of the level-one space of the `Γ`-space
`reedyZeroSection Bex` whose spectrum is the source of `J`, where `Bex` is the `p`-localization of
`BGL^top(ℂ, S)` of Example 3.14. It is a model of `(BGL_n(ℂ))_(p)`. -/
abbrev rankBase (grade : Vec 1) : SSet.{1} := ((RF.obj Bex).X.sec 1 grade).obj (zeroRS 1)

/-- The two-sided bar model of the rank-`grade` sectioned fibration of the `p`-localization of
Example 3.14: the
diagram `support ↦ B(X^support, G, P)` of Theorem A.3, with total space at the full support and base
at the zero support. -/
abbrev rankBar (grade : Vec 1) : RS 1 ⥤ SSet.{1} := rigidDiagram (RF.obj Bex) X grade

/-- The standard map from the rank-`grade` base to `Ω^∞ ku_(p)`: its inclusion in the level-one space
of the `Γ`-space, the group-completion map into `Ω^∞` of its spectrum, and the source comparison. -/
def rankBaseToKuZeroSpace (grade : Vec 1) :
    spaceWeak.Q.obj (rankBase p grade) ⟶
      derivedZeroSpace.obj (Ho.obj (kuLocalRankPullback p : Spectrum.{1})) :=
  spaceWeak.Q.map (zeroCoefficientTargetInclusion (RF.obj Bex) 1 grade ≫
      PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp Zcl)) ≫
    derivedZeroSpaceFacIso.inv.app (nablaFunctor.obj Zcl) ≫
    derivedZeroSpace.map (kuIsoCompactifiedBGL p).inv

/-- The base of the bar model is the rank-`grade` base, in the homotopy category of spaces: the bar
evaluation, which is a weak equivalence, followed by the inverse of the unit `K ⟶ Sing |K|`. -/
def rankBarBaseIso (grade : Vec 1) :
    spaceWeak.Q.obj ((rankBar p grade).obj (zeroRS 1)) ≅ spaceWeak.Q.obj (rankBase p grade) :=
  Localization.isoOfHom spaceWeak.Q spaceWeak (rigidEvalAug (RF.obj Bex) X grade (zeroRS 1))
      (rf_rigidEval_weak Bex X grade hR (zeroRS 1)) ≪≫
    (Localization.isoOfHom spaceWeak.Q spaceWeak (sSetTopAdj.unit.app (rankBase p grade))
      (KanQuillen.isWeakEquivalence_unit _)).symm

/-- The classifying map of the bar model on its base, followed by the map from the classifying space
of self-equivalences of the `grade`-fold smash power of the `p`-local 2-sphere to
`Ω^∞ pic^ev S_(p)`. -/
def rankClassifierToPicard (grade : Vec 1) :
    spaceWeak.Q.obj ((rankBar p grade).obj (zeroRS 1)) ⟶
      derivedZeroSpace.obj (Ho.obj (evenPicardSpectrum p)) :=
  spaceWeak.Q.map (frameJ Bex X grade (zeroRS 1) ≫
      zeroCoefficientTargetInclusion (mayRigSObjK (selfEqFixedSmash X)) 1 grade ≫
      PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp May)) ≫
    derivedZeroSpaceFacIso.inv.app (nablaFunctor.obj May) ≫
    derivedZeroSpace.map (mayToEvenPicardHo p)

private theorem classifier_transport (grade : Vec 1) :
    spaceWeak.Q.map (rfZeroRigidBarGradeInclusion Bex X hR grade ≫
        PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp Bar)) ≫
      derivedZeroSpaceFacIso.inv.app (nablaFunctor.obj Bar) ≫
      derivedZeroSpace.map (Ho.map (nablaFunctor.map (rfZeroRigidBarMayClassifier Bex X hR)) ≫
        mayToEvenPicardHo p) =
    rankClassifierToPicard p grade := by
  rw [derivedZeroSpace.map_comp]
  exact zeroSquare_transport_assoc (nablaFunctor.map (rfZeroRigidBarMayClassifier Bex X hR)) _ _
    (by
      have h := classicalUnaryJ_segalGrade Bex X hR grade
      rw [← Category.assoc] at h
      exact h) _

private theorem evaluation_grade (grade : Vec 1) :
    rfZeroRigidBarGradeInclusion Bex X hR grade ≫
        PtSSet.toSSet.map ((rfZeroRigidBarGammaEval Bex X hR).hom.app (FinPt.of 1)) =
      rigidEvalAug (RF.obj Bex) X grade (zeroRS 1) ≫
        (SSet.toTop ⋙ TopCat.toSSet).map (zeroCoefficientTargetInclusion (RF.obj Bex) 1 grade) := by
  have underlying :
      PtSSet.toSSet.map ((rfZeroRigidBarGammaEval Bex X hR).hom.app (FinPt.of 1)) =
        (zeroRigidBarEvaluation (RF.obj Bex) X hR).app (FinPt.of 1) :=
    StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel.toSSet_map_liftHom _ _
  rw [underlying]
  rfl

private theorem unit_grade (grade : Vec 1) :
    zeroCoefficientTargetInclusion (RF.obj Bex) 1 grade ≫
        PtSSet.toSSet.map ((GammaSpaceConnectedCover.uB Zcl).hom.app (FinPt.of 1)) =
      sSetTopAdj.unit.app (rankBase p grade) ≫
        (SSet.toTop ⋙ TopCat.toSSet).map (zeroCoefficientTargetInclusion (RF.obj Bex) 1 grade) := by
  have h : PtSSet.toSSet.map ((GammaSpaceConnectedCover.uB Zcl).hom.app (FinPt.of 1)) =
      sSetTopAdj.unit.app (PtSSet.toSSet.obj ((reedyZeroSection Bex).obj.obj (FinPt.of 1))) :=
    OmegaSpectrumReplacement.toSSet_map_uK _
  rw [h]
  exact sSetTopAdj.unit.naturality (zeroCoefficientTargetInclusion (RF.obj Bex) 1 grade)

/-- The bar evaluation carries the standard map of the rank-`grade` base to the group-completion map
of the rank-`grade` summand of the corrected bar. -/
private theorem source_transport (grade : Vec 1) :
    (rankBarBaseIso p q hpq grade).hom ≫
        spaceWeak.Q.map (zeroCoefficientTargetInclusion (RF.obj Bex) 1 grade ≫
          PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp Zcl)) ≫
        derivedZeroSpaceFacIso.inv.app (nablaFunctor.obj Zcl) ≫
        derivedZeroSpace.map (zeroSectionToZeroRigidBarIso Bex X hR).hom =
      spaceWeak.Q.map (rfZeroRigidBarGradeInclusion Bex X hR grade ≫
          PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp Bar)) ≫
        derivedZeroSpaceFacIso.inv.app (nablaFunctor.obj Bar) := by
  let Sg := GammaSpaceConnectedCover.SgB Zcl
  let common := spaceWeak.Q.map (rigidEvalAug (RF.obj Bex) X grade (zeroRS 1) ≫
      (SSet.toTop ⋙ TopCat.toSSet).map (zeroCoefficientTargetInclusion (RF.obj Bex) 1 grade) ≫
      PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp Sg)) ≫
    derivedZeroSpaceFacIso.inv.app (nablaFunctor.obj Sg)
  have hEval : spaceWeak.Q.map (rfZeroRigidBarGradeInclusion Bex X hR grade ≫
        PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp Bar)) ≫
      derivedZeroSpaceFacIso.inv.app (nablaFunctor.obj Bar) ≫
      derivedZeroSpace.map (rfEvalIso Bex X hR).hom = common :=
    zeroSquare_transport (nablaFunctor.map (rfZeroRigidBarGammaEval Bex X hR)) _ _
      ((Category.assoc _ _ _).trans
        ((congrArg (rfZeroRigidBarGradeInclusion Bex X hR grade ≫ ·)
            (srcCmp_natural_underlying (rfZeroRigidBarGammaEval Bex X hR))).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp Sg))
                (evaluation_grade p q hpq grade)).trans (Category.assoc _ _ _)))))
  have hUnit : spaceWeak.Q.map (zeroCoefficientTargetInclusion (RF.obj Bex) 1 grade ≫
        PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp Zcl)) ≫
      derivedZeroSpaceFacIso.inv.app (nablaFunctor.obj Zcl) ≫
      derivedZeroSpace.map (rfUnitIso Bex).hom =
    spaceWeak.Q.map (sSetTopAdj.unit.app (rankBase p grade) ≫
        (SSet.toTop ⋙ TopCat.toSSet).map (zeroCoefficientTargetInclusion (RF.obj Bex) 1 grade) ≫
        PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp Sg)) ≫
      derivedZeroSpaceFacIso.inv.app (nablaFunctor.obj Sg) :=
    zeroSquare_transport (nablaFunctor.map (GammaSpaceConnectedCover.uB Zcl)) _ _
      ((Category.assoc _ _ _).trans
        ((congrArg (zeroCoefficientTargetInclusion (RF.obj Bex) 1 grade ≫ ·)
            (srcCmp_natural_underlying (GammaSpaceConnectedCover.uB Zcl))).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp Sg))
                (unit_grade p grade)).trans (Category.assoc _ _ _)))))
  have hIso : (zeroSectionToZeroRigidBarIso Bex X hR).hom =
      (rfUnitIso Bex).hom ≫ (rfEvalIso Bex X hR).inv := rfl
  rw [← cancel_mono (derivedZeroSpace.map (rfEvalIso Bex X hR).hom)]
  simp only [Category.assoc]
  rw [hEval, hIso, ← derivedZeroSpace.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    hUnit]
  simp only [rankBarBaseIso, Iso.trans_hom, Iso.symm_hom, Localization.isoOfHom_hom, Category.assoc,
    Localization.isoOfHom_inv_hom_id_assoc, common, Functor.map_comp]

/-- **`Ω^∞ J` on the rank-`grade` base.** Restricted along the standard map of the rank-`grade` base
to `Ω^∞ ku_(p)`, the zero space of the named stable `J` map is the classifying map of the bar model
of the rank-`grade` fibration, read on the base through the bar evaluation. -/
theorem rankBaseToKuZeroSpace_stableJ
    (j : Ho.obj (kuLocalRankPullback p : Spectrum.{1}) ⟶ Ho.obj (evenPicardSpectrum p))
    (hj : j = ClassicalMap) (grade : Vec 1) :
    rankBaseToKuZeroSpace p grade ≫ derivedZeroSpace.map j =
      (rankBarBaseIso p q hpq grade).inv ≫ rankClassifierToPicard p grade := by
  rw [Iso.eq_inv_comp, ← classifier_transport p q hpq grade, ← Category.assoc, ← Category.assoc,
    ← source_transport p q hpq grade]
  simp only [rankBaseToKuZeroSpace, hj, stableMayClassifier, Category.assoc, ← derivedZeroSpace.map_comp,
    Iso.inv_hom_id_assoc]
  rfl

end StableAdams.PLocalStableAdamsConjecture
