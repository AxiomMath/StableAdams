module

public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PicardTarget
public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.HomotopyCategoryComparison
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.SectionedFibrationClassification StableAdams.PicardFundamentalGroup StableAdams.PicardGammaSpace

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

variable {p : ℕ} [Fact p.Prime]

abbrev UnitMark (p : ℕ) [Fact p.Prime] :=
  InvertibleComponents.vertex (qP (StableAdams.EvenPicardSpectrum.presentation p) (StableAdams.EvenPicardSpectrum.monoidalPresentation p)) 1

abbrev unitCoreVertex (uU : UnitMark p) : (picardCore p) _⦋0⦌ :=
  coreVertex (StableAdams.EvenPicardSpectrum.presentation p) (StableAdams.EvenPicardSpectrum.monoidalPresentation p) uU

def targetQReadout (y : (targetZero p) _⦋0⦌) {uU : UnitMark p}
    (hU : InvertibleComponents.Unit
      (qP (StableAdams.EvenPicardSpectrum.presentation p) (StableAdams.EvenPicardSpectrum.monoidalPresentation p)) uU)
    (h : (StableAdams.EvenPicardSpectrum.projectionZero p).app _ y = (coreToZero p).app _ (unitCoreVertex uU)) :
    FundamentalGroup (SSet.toTop.obj (targetZero p)) (vertex y) ≃* (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ :=
  (targetUnitReadout y (unitCoreVertex uU) h).trans
    (Units.mapEquiv (StableAdams.PicardCoreUnitCoordinate.origUnitEndCoord p hU))

theorem targetQReadout_positive_edge (y : (targetZero p) _⦋0⦌) {uU : UnitMark p}
    (hU : InvertibleComponents.Unit
      (qP (StableAdams.EvenPicardSpectrum.presentation p) (StableAdams.EvenPicardSpectrum.monoidalPresentation p)) uU)
    (h : (StableAdams.EvenPicardSpectrum.projectionZero p).app _ y = (coreToZero p).app _ (unitCoreVertex uU))
    (s : (Core.LMap y y) _⦋0⦌) (σ : (Core.LMap (unitCoreVertex uU) (unitCoreVertex uU)) _⦋0⦌)
    (hs : vertexCast h (edgeLoop _ (pushLoop (StableAdams.EvenPicardSpectrum.projectionZero p) y s)) =
      edgeLoop _ (pushLoop (coreToZero p) (unitCoreVertex uU) σ)) :
    targetQReadout y hU h (edgeLoop y s) = StableAdams.PicardCoreUnitCoordinate.origUnitLoopCoord p hU (SSet.π₀.mk σ) := by
  rw [targetQReadout, MulEquiv.trans_apply, targetUnitReadout_positive_edge _ y h s σ hs]
  apply Units.ext
  rw [Units.coe_mapEquiv, unitLoopUnits_mk_val]
  change _ = (StableAdams.PicardCoreUnitCoordinate.origUnitAutCoord p hU
    (unitLoopCoordinate (StableAdams.PicardCoreUnitCoordinate.Pp p) (StableAdams.PicardCoreUnitCoordinate.hmP p) _ (SSet.π₀.mk σ)) :
      StableAdams.ArithmeticFractureSquare.PLocal.R p)
  rw [StableAdams.PicardCoreUnitCoordinate.origUnitAutCoord_val, unitLoopCoordinate_mk_hom]

end StableAdams.PLocalStableAdamsConjecture
