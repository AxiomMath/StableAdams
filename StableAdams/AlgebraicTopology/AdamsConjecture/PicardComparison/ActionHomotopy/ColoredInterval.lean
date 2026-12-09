module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.ColoredSuffixHom
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.LabelChainRestriction
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.CotensorCrossing.CrossingHom
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.LabelChainRestriction
import all StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.OperatorRestriction
import all StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.CotensorCrossing.CrossingHom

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
open private map_heq from StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.OperatorRestriction
open private simplexAt from StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.CotensorCrossing.CrossingHom

variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
variable {m n : ℕ} {label : LabelMap X m} (laws : NativeMayRawRankLabelLaws X m label)
variable (s : (selfEqRankSing X (m+1)) _⦋n⦌)
private abbrev chosen := PtTop.sing (commonRealPointed X m)
private abbrev P (n : ℕ) := ULift.{0} (Fin (n+1))
variable (F : (P n)ᵒᵖ ⥤ SimplexCategory) (colour : P n →o Fin 2)
variable {A B : PtSSet.{0}}

def nativeMayMixedRankInterval (a b : Binerve.T.{0} n) (r : Fin (n+1)) (ha : a.as.down ≤ r) (hb : r ≤ b.as.down)
    (f : smash (plus.obj (simplexAt F a.as)) A ⟶ chosen (m := m) X) :=
  mayCotensorMixedSuffixHom (smallChain X laws s) (A := asCofSpectrum (ptCotensor (simplexAt F a.as) A))
    a b r ha hb (mayCotensorLabelCrossing F colour a.as b.as f)

end StableAdams.EvenPicardSpectrum.MayRectification
