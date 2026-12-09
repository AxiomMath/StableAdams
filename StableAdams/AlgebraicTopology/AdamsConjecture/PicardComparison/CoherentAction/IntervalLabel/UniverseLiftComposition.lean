module

import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.LabelChainRestriction
public import Mathlib.Basic.Opposite
public import Mathlib.Data.Nat.Notation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.SourceIntervalSubdivision
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.LabelChainRestriction
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Multiplicativity

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification
open private LabelMap labelSing from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
attribute [local instance] symSimplicial
variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
variable (m : ℕ) {n q : ℕ}
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X (m+1))) n)


private abbrev readLabel (label : LabelMap X m) (g : C(simplexParameter q, SM X (m+1))) :=
  (label.app (op ⦋q⦌) (labelSing X m q g)).down

private abbrev compLabel := lcomp (O := NativeCofSpectrum) (a := nativeMayRawRankActionObject X m)
  (b := nativeMayRawRankActionObject X m) (c := nativeMayRawRankActionObject X m) q

open private smallChain from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.LabelChainRestriction

private theorem lower_comp {C : Type 1} [Category.{0} C] [SimplicialCategory C]
    (A : ULiftEnr C) (d : ℕ) (f g : (A ⟶[SSet.{1}] A).obj (op ⦋d⦌)) :
    (lcomp d f g).down = lcomp (O := C) (a := A) (b := A) (c := A) d f.down g.down := rfl

end StableAdams.EvenPicardSpectrum.MayRectification
