module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SphereBarToPicard.RankOneComponent
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.Pi1Coordinate
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.EvenPicardUnitCoordinate
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SphereBarToPicard.RankOneComponent

@[expose] public section

/-!
# Ordinary fundamental groups of the literal May Q zero space in the unit coordinate
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.EvenPicardSpectrum StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace StableAdams.MappingTorusLoopClass

set_option autoImplicit false

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open private sphereBar from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
open private literalOmega rankOneSet inclusion_onPiOne_bijective from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SphereBarToPicard.RankOneComponent

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable (p : ℕ) [Fact p.Prime]

local notation "T" => mayZeroSectionSpectrum p
local notation "Units" => (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ

/-- At any actual point of literal May Q, the ordinary fundamental group is
the group of units of the localized integers. -/
def placLiteralMayOmegaPiOneUnits (b : literalOmega p) :
    FundamentalGroup _ b ≃* Units :=
  (placQZeroTrace T b).trans (mayZeroSectionSpectrumQCoordEquiv p).toMultiplicative

/-- The ordinary unit coordinate reads the ordered trace at the same point. -/
theorem placLiteralMayOmegaPiOneUnits_apply
    (b : literalOmega p) (u : FundamentalGroup _ b) :
    placLiteralMayOmegaPiOneUnits p b u =
      Additive.toMul (mayZeroSectionSpectrumQCoordEquiv p
        (Multiplicative.toAdd (placQZeroTrace T b u))) := rfl

/-- At an actual image of the Q unit, this coordinate reads the ordered
replacement trace and the specified stable May unit coordinate. -/
theorem placLiteralMayOmegaPiOneUnits_atReplacementPoint
    (b : realizedZero T) (u : FundamentalGroup _ (replacementPoint T b)) :
    placLiteralMayOmegaPiOneUnits p (replacementPoint T b) u =
      Additive.toMul (mayZeroSectionSpectrumQCoordEquiv p
        (Multiplicative.toAdd (replacementTraceEquiv T b u))) := rfl

/-- The same unit coordinate on the actual rank-one subspace. -/
def placLiteralMayRankOneOmegaPiOneUnits (b : rankOneSet p) :
    FundamentalGroup _ b ≃* Units :=
  let i : C(rankOneSet p, literalOmega p) := ⟨Subtype.val, continuous_subtype_val⟩
  (MulEquiv.ofBijective (FundamentalGroup.map i b) (inclusion_onPiOne_bijective p b)).trans
    (placLiteralMayOmegaPiOneUnits p b.val)

/-- The lower arrow gives the literal sphere bar the same unit coordinate. -/
def placRankOneSphereBarPiOneUnits (x : SSet.toTop.obj (sphereBar p)) :
    FundamentalGroup _ x ≃* Units :=
  (placRankOneSphereBarToLiteralOmegaRankOne_piOneEquiv p x).trans
    (placLiteralMayRankOneOmegaPiOneUnits p (placRankOneSphereBarToLiteralOmegaRankOne p x))

/-- This coordinate evaluates the actual based lower-arrow image in the full Q space. -/
theorem placRankOneSphereBarPiOneUnits_apply
    (x : SSet.toTop.obj (sphereBar p)) (u : FundamentalGroup _ x) :
    placRankOneSphereBarPiOneUnits p x u =
      placLiteralMayOmegaPiOneUnits p
        ((SSet.toTop.map (placRankOneSphereBarToLiteralOmegaSimplicial p)).hom x)
        (FundamentalGroup.map (SSet.toTop.map (placRankOneSphereBarToLiteralOmegaSimplicial p)).hom x u) := by
  let f := placRankOneSphereBarToLiteralOmegaRankOne p
  let i : C(rankOneSet p, literalOmega p) := ⟨Subtype.val, continuous_subtype_val⟩
  change placLiteralMayOmegaPiOneUnits p (f x).val
    (FundamentalGroup.map i (f x) (FundamentalGroup.map f x u)) = _
  exact congrArg (placLiteralMayOmegaPiOneUnits p (f x).val)
    (DFunLike.congr_fun (FundamentalGroup.map_comp i f x) u).symm

end StableAdams.PLocalStableAdamsConjecture
