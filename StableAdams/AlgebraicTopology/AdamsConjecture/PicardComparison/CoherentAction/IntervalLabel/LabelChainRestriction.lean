module

import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
import all StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.OperatorRestriction
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.UniverseLowering

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SmashingLocalization StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.FreeChain StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification
open private LabelMap labelSing labelTop simplexParameterMap singLabel_restriction from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
open private thick from StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.OperatorRestriction
attribute [local instance] symSimplicial
variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

private abbrev smallChain {m n : ℕ} {label : LabelMap X m} (laws : NativeMayRawRankLabelLaws X m label)
    (s : (selfEqRankSing X (m+1)) _⦋n⦌) :=
  nativeMayRawRankLabelChain laws s ⋙ nativeMayLowerLevel NativeCofSpectrum n

theorem nativeMayRawInterval_restricted {m n p : ℕ} {label : LabelMap X m}
    (laws : NativeMayRawRankLabelLaws X m label) (s : (selfEqRankSing X (m+1)) _⦋n⦌)
    {i j : Fin (n+1)} (h : i ≤ j) (τ : ⦋p⦌ ⟶ ⦋n⦌) :
    (lvlMap τ).map ((smallChain X laws s).map (homOfLE h)) =
      (label.app (op ⦋p⦌) (labelSing X m p ((nativeMayRankIntervalLabel X s (homOfLE h)).comp (simplexParameterMap τ)))).down := by
  let u := nativeMayRankIntervalLabel X s (homOfLE h)
  have e := label.naturality_apply τ.op (labelSing X m n u)
  exact (congrArg ULift.down e).symm.trans
    (congrArg (fun v => (label.app (op ⦋p⦌) v).down) (singLabel_restriction (X := X) τ u).symm)

end StableAdams.EvenPicardSpectrum.MayRectification
