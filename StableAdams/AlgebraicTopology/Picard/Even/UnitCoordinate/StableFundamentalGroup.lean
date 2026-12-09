module

public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.UnitVertexIsUnit
public import StableAdams.AlgebraicTopology.Picard.UnitComponent.StableLoopCoordinate
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.SectionedFibrationClassification StableAdams.PicardGammaSpace StableAdams.PicardFundamentalGroup StableAdams.MappingTorusLoopClass

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture
set_option maxRecDepth 4096

variable (p : ℕ) [Fact p.Prime]

/-- The coordinate used in the conclusion of Theorem 5.12 identifies the whole first
stable homotopy group of the even Picard spectrum with the local units. -/
def placEvenStableQCoordEquiv :
    (evenPicardSpectrum p).stableHomotopyGroup 1 ≃+ Additive (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ :=
  let pres := StableAdams.EvenPicardSpectrum.presentation p
  let mon := StableAdams.EvenPicardSpectrum.monoidalPresentation p
  let hv := unit_mayUnitVertex p
  let project := AddEquiv.ofBijective (stableHomotopyGroupMap (evenPicardToPicard p) 1).hom
    (StableAdams.EvenPicardSpectrum.evenProjection_positive p 1 le_rfl)
  let stable := stableFundamentalGroupAt (PicardSpectrum.spectrum_omega pres mon) ((picardSpectrum p).rb 0)
  let transport := FundamentalGroup.fundamentalGroupMulEquivOfPath (picard_unit_mark_path pres mon hv)
  let edge := picardLoopEdgeEquiv pres mon (unitCoreVertex (mayUnitVertex p))
  (project.trans stable.symm).trans
    ((transport.symm.trans edge.symm).trans (StableAdams.PicardCoreUnitCoordinate.origUnitLoopCoord p hv)).toAdditive

theorem placEvenStableQCoordEquiv_apply (x : (evenPicardSpectrum p).stableHomotopyGroup 1) :
    Additive.toMul (placEvenStableQCoordEquiv p x) =
      picardPiOneUnitCoordinate (unit_mayUnitVertex p) (stableHomotopyGroupMap (evenPicardToPicard p) 1 x) := rfl

end StableAdams.PLocalStableAdamsConjecture
