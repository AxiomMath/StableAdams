module

public import Mathlib.Data.Nat.Notation
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.DerivedCoequalizer
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.DerivedStableGroup
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Generator.ParallelPair
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.HomotopyCategoryMap
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace
open StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ClassicalAdams
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalIntegerRank
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.SequentialMappingCone.OrderedStableSuspension
open StableAdams.SequentialDerivedCoequalizer StableAdams.FreeSequentialSpectra

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace StableAdams.PLocalStableAdamsConjecture

private theorem derivedCylinderGroupIso_hom {B : GammaSpace.{1}} (f : B ⟶ B) (d : ℤ) :
    stableHomotopyGroupHoMap d (endomorphismDerivedIso f Ho).hom =
      (endomorphismDerivedStableIso f d).hom := by
  let X := adamsPair (GammaSpace.nablaMap f)
  let A := augmentedCylinder.app X
  let c := endomorphismComparison f
  let Q := collapsedCylinder.app X
  let i := endomorphismDerivedIso f Ho
  have hA : IsIso (stableHomotopyGroupMap A d) := augmentedCylinder_weak X d
  have hc : IsIso (stableHomotopyGroupMap c d) := (stableFunctor d).map_isIso c
  have h : Ho.map A ≫ Ho.map c ≫ i.hom = Ho.map Q := by
    let j := Ho.mapIso (asIso c)
    change Ho.map A ≫ j.hom ≫ j.inv ≫ (derivedIso X Ho).hom = Ho.map Q
    rw [j.hom_inv_id_assoc]
    exact augmentation_derivedIso X Ho
  have hs : stableHomotopyGroupHoMap d (Ho.map A ≫ Ho.map c ≫ i.hom) =
      stableHomotopyGroupMap A d ≫ stableHomotopyGroupMap c d ≫ stableHomotopyGroupHoMap d i.hom :=
    (stableHomotopyGroupHoMap_comp d (Ho.map A) (Ho.map c ≫ i.hom)).trans
      (congrArg₂ (· ≫ ·) (stableHomotopyGroupHoMap_ofSpectrumMap d A)
        ((stableHomotopyGroupHoMap_comp d (Ho.map c) i.hom).trans
          (congrArg (· ≫ stableHomotopyGroupHoMap d i.hom) (stableHomotopyGroupHoMap_ofSpectrumMap d c))))
  apply (cancel_epi (stableHomotopyGroupMap c d)).1
  apply (cancel_epi (stableHomotopyGroupMap A d)).1
  calc
    _ = stableHomotopyGroupHoMap d (Ho.map A ≫ Ho.map c ≫ i.hom) := hs.symm
    _ = stableHomotopyGroupMap Q d := (congrArg (stableHomotopyGroupHoMap d) h).trans (stableHomotopyGroupHoMap_ofSpectrumMap d Q)
    _ = _ := (endomorphismDerivedStableIso_roof f d).symm

private theorem derivedCylinderGroupIso_inv {B : GammaSpace.{1}} (f : B ⟶ B) (d : ℤ) :
    stableHomotopyGroupHoMap d (endomorphismDerivedIso f Ho).inv =
      (endomorphismDerivedStableIso f d).inv := by
  let i := endomorphismDerivedIso f Ho
  let j := endomorphismDerivedStableIso f d
  apply (cancel_mono j.hom).1
  calc
    stableHomotopyGroupHoMap d i.inv ≫ j.hom =
        stableHomotopyGroupHoMap d (i.inv ≫ i.hom) :=
      (congrArg (stableHomotopyGroupHoMap d i.inv ≫ ·) (derivedCylinderGroupIso_hom f d).symm).trans
        (stableHomotopyGroupHoMap_comp d i.inv i.hom).symm
    _ = stableHomotopyGroupHoMap d (Ho.map (𝟙 (StableAdams.SequentialDerivedCoequalizer.derivedFunctor.obj (adamsPair
        (GammaSpace.nablaMap f)) : Spectrum.{1}))) :=
      congrArg (stableHomotopyGroupHoMap d) (i.inv_hom_id.trans (Ho.map_id _).symm)
    _ = 𝟙 _ := (stableHomotopyGroupHoMap_ofSpectrumMap d _).trans (stableHomotopyGroupMap_id d)
    _ = j.inv ≫ j.hom := j.inv_hom_id.symm

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

private abbrev markedGrade : GradedGamma.{1} :=
  RankOneFractureZero.base p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)

private abbrev markedGradeAdams : (markedGrade p q).E ⟶ (markedGrade p q).E :=
  (RankOneFractureZero.adams p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q)
    (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).f

end StableAdams.PLocalStableAdamsConjecture
