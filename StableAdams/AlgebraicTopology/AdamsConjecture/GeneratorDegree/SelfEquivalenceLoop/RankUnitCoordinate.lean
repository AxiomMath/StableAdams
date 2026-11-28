module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.LocalSphere.Pi1UnitsMulEquiv
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HurewiczReduction.FundamentalGroupStabilization
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.DegreeOneStabilization
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HurewiczReduction.FundamentalGroupStabilization
import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! The marked unit coordinate on the first homology of literal May grades. -/

open CategoryTheory Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.CBar
open StableAdams.LocalizedTwoSphere.PositiveBar StableAdams.EvenPicardSpectrum StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.McDuffSegalGroupCompletion.HurewiczOne
open TauCeti (singularChains)
open scoped Topology.Homotopy

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.EvenPicardSpectrum.MayRectification

open private groupChart from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HurewiczReduction.FundamentalGroupStabilization
open private connected from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.DegreeOneStabilization

variable (p : ℕ) [Fact p.Prime] (m : ℕ)

private abbrev X := singularLocalTwoSphere p
private abbrev grade := mayZeroSectionGammaGradeFamily (X p) (unaryNatGrade (m+1))
private abbrev gradeSpace := SSet.toTop.obj (grade p m)
private abbrev mark := originalMayLiteralPositiveGradeMark p m
private abbrev chart := mayZeroSectionGammaRankMonoidBarIso (X p) (m+1)
private abbrev barMark := positiveBasepoint (SM (X p) (m+1)) kcont_mul_seq

private def groupChartMul :=
  MulEquiv.ofBijective (basedHomotopyGroupHom (N := Fin 1) (RestrictedEndRoofComparison.rz (chart p m).hom)
    (x := barMark p m) (y := mark p m) rfl) (groupChart p m).bijective

/-- The literal positive-grade chart preserves the group law in the unit
coordinate on its marked fundamental group. -/
def originalMayLiteralPositiveGradePiOneUnitsMulEquiv :
    HomotopyGroup (Fin 1) (gradeSpace p m) (mark p m) ≃* (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ :=
  (groupChartMul p m).symm.trans (originalMayPositiveBarPiOneUnitsMulEquiv p m)

theorem originalMayLiteralPositiveGradePiOneUnitsMulEquiv_apply
    (a : HomotopyGroup (Fin 1) (gradeSpace p m) (mark p m)) :
    originalMayLiteralPositiveGradePiOneUnitsMulEquiv p m a =
      originalMayLiteralPositiveGradePiOneUnits p m a := rfl

end StableAdams.EvenPicardSpectrum.MayRectification
