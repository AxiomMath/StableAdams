module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.ColoredInterval
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.ColoredInterval
import all StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.CotensorCrossing.CrossingHom
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.LabelChainRestriction
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.CotensorCrossing.CrossingHomRestriction
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.CotensorCrossing.CrossingHomVerticalEdge
import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.SuffixHomLast

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SmashingLocalization StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.SymSp

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
set_option backward.isDefEq.respectTransparency false
open private LabelMap from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
open private chosen P from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.ColoredInterval
open private simplexAt from StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.CotensorCrossing.CrossingHom
open private smallChain from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.LabelChainRestriction
attribute [local instance] symSimplicial
variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
variable {m n : ℕ} {label : LabelMap X m} (laws : NativeMayRawRankLabelLaws X m label)

theorem nativeMayMixedRankInterval_last (s : (selfEqRankSing X (m+1)) _⦋n⦌)
    (F : (P n)ᵒᵖ ⥤ SimplexCategory) (colour : P n →o Fin 2) (a b : Binerve.T.{0} n) (hab : a.as ≤ b.as)
    {A : PtSSet.{0}} (f : smash (plus.obj (simplexAt F a.as)) A ⟶ chosen (m := m) X) :
    nativeMayMixedRankInterval X laws s F colour a b b.as.down hab le_rfl f =
      mayCotensorLabelCrossing F colour a.as b.as f :=
  mayCotensorMixedSuffixHom_last (smallChain X laws s) (A := asCofSpectrum (ptCotensor (simplexAt F a.as) A)) a b hab _

private abbrev down : P 1 →o Fin 2 := ⟨ULift.down,fun _ _ h => h⟩
private abbrev left : Binerve.T.{0} 1 := ⟨⟨0⟩⟩
private abbrev right : Binerve.T.{0} 1 := ⟨⟨1⟩⟩

private theorem lifted_vertical (F : (Fin 2)ᵒᵖ ⥤ SimplexCategory) (A : PtSSet.{0}) :
    mayCotensorLabelCrossing (down.monotone.functor.op ⋙ F) ((OrderHom.id : Fin 2 →o Fin 2).comp down)
      left.as right.as (ignoreFamilyParameter (SSet.stdSimplex.obj (F.obj (op 0))) A) =
      toUnit _ ≫ eHomEquiv SSet.{0} ((Lfree 0).map (cotensorAtVertex (SimplexCategory.const ⦋0⦌ (F.obj (op 0)) 0) A)) := by
  let f := ignoreFamilyParameter (SSet.stdSimplex.obj (F.obj (op 0))) A
  have e := mayCotensorLabelCrossing_thickening F (OrderHom.id : Fin 2 →o Fin 2) down
    (a := left.as) (b := right.as) (by decide) (by decide) f
  refine e.symm.trans ?_
  change (SimplicialThickening.functor down).map left right ≫
    mayCotensorLabelCrossing F (OrderHom.id : Fin 2 →o Fin 2) 0 1 (ignoreFamilyParameter _ A) = _
  rw [MayCotensorLabelCrossing.mayCotensorLabelCrossing_of_one_atVertical, ← Category.assoc]
  congr 1

theorem nativeMayMixedRankInterval_vertical (s : (selfEqRankSing X (m+1)) _⦋1⦌) (F : (Fin 2)ᵒᵖ ⥤ SimplexCategory) :
    nativeMayMixedRankInterval X laws s (down.monotone.functor.op ⋙ F) ((OrderHom.id : Fin 2 →o Fin 2).comp down)
      left right 1 (by decide) le_rfl (ignoreFamilyParameter (SSet.stdSimplex.obj (F.obj (op 0))) (chosen (m := m) X)) =
      toUnit _ ≫ eHomEquiv SSet.{0} ((Lfree 0).map
        (cotensorAtVertex (SimplexCategory.const ⦋0⦌ (F.obj (op 0)) 0) (chosen (m := m) X))) := by
  rw [nativeMayMixedRankInterval_last]
  exact lifted_vertical F _

end StableAdams.EvenPicardSpectrum.MayRectification
