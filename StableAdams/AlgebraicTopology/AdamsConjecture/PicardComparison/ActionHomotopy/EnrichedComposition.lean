module

import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.LabelChainRestriction
import all StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.CotensorCrossing.CrossingHom
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.ColoredInterval
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.CotensorCrossing.SourceArrow
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.ColoredInterval

@[expose] public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Simplicial Opposite SimplicialCategory
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SmashingLocalization
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.SymSp StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification
attribute [local instance] symSimplicial
open private LabelMap from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
open private smallChain from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.LabelChainRestriction
open private simplexAt from StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.CotensorCrossing.CrossingHom

variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
variable {m n : ℕ} {label : LabelMap X m} (laws : NativeMayRawRankLabelLaws X m label)
variable (s : (selfEqRankSing X (m+1)) _⦋n⦌)
open private chosen P from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.ColoredInterval
variable (F : (P n)ᵒᵖ ⥤ SimplexCategory) (colour : P n →o Fin 2)
variable {A B : PtSSet.{0}}

private abbrev EHom (a b : NativeCofSpectrum) := a ⟶[SSet.{0}] b
private abbrev PathHom (a b : Binerve.T.{0} n) := a ⟶[SSet.{0}] b

private theorem nativeFullComp (A B C : NativeCofSpectrum) :
    eComp SSet.{0} (C := NativeCofSpectrum) A B C =
    eComp SSet.{0} (C := SymmetricSpectrum) A.obj B.obj C.obj := rfl

set_option maxHeartbeats 500000 in
private theorem freeComp (A B C : PtSSet.{0}) :
    eComp SSet.{0} (C := NativeCofSpectrum) (asCofSpectrum A) (asCofSpectrum B) (asCofSpectrum C) =
    eComp SSet.{0} (C := SymmetricSpectrum) ((Lfree 0).obj A) ((Lfree 0).obj B) ((Lfree 0).obj C) := by
  exact nativeFullComp (asCofSpectrum A) (asCofSpectrum B) (asCofSpectrum C)

end StableAdams.EvenPicardSpectrum.MayRectification
