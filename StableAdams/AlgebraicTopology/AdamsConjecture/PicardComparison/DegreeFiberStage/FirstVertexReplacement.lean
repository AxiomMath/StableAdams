module

public import Mathlib.Data.Nat.Notation
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Replacement.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.HomotopyGroupMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.OperatorBarMap
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory Simplicial Opposite MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification
universe u

variable (p : ℕ) [Fact p.Prime] (k : ℕ)
local notation "X" => singularLocalTwoSphere p
private abbrev K := selfEqRankSing X k
private abbrev comparison := firstVertexMap (K p k) ≫ ℓq.app (K p k)
private abbrev mark := SSet.yonedaEquiv.symm (selfEqRankBarSubdivisionVertex p k)

end StableAdams.EvenPicardSpectrum.MayRectification
