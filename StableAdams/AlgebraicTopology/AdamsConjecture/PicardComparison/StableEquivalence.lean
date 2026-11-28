module

import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.Prism
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.PrismOfCylinder
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.Prism
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.Cylinder
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingAtSubdivisionVertex

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.CohNerve StableAdams.SmashingLocalization
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

open private X from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.Prism
open private t onMark from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.PrismOfCylinder

attribute [local instance] symSimplicial

private theorem markedColour :
    stdSimplex.asOrderHom (DerPB.ι1 : (Δ[1] : SSet.{1}) _⦋1⦌) = OrderHom.id := by
  change (stdSimplex.objEquiv.{1} ((stdSimplex.objEquiv.{1} (n := ⦋1⦌)).symm (𝟙 ⦋1⦌))).toOrderHom = _
  rw [Equiv.apply_symm_apply]
  rfl

variable (p : ℕ) [Fact p.Prime]

private abbrev gapHom (m : ℕ) (colour : Fin 2 →o Fin 2) :=
  nativeMayMixedRankGapHom (X p) m (originalMayStrictLaws p) (nativeMayRawRankAction_laws (X p) m)
    (onMark p m) colour t0 t1

set_option maxHeartbeats 600000 in
/-- The actual mixed May cylinder has the prescribed cotensor evaluation
at the marked vertex of every positive-rank subdivision. -/
theorem originalMayMarkedRawMixedPrism (m : ℕ) : OriginalMayMarkedRawMixedPrism p m := by
  apply originalMayMarkedRawMixedPrism_of_cylinder p m
    (nativeMayRawRankMixedCylinder (X p) (originalMayStrictLaws p) m)
  have h := nativeMayRawRankMixedCylinder_crossing (X p) (originalMayStrictLaws p) m
    (onMark p m) t (ULift.up 0) (ULift.up 1) rfl (by decide)
  have e := h.trans (congrArg (gapHom p m) markedColour)
  exact (congrArg (fun f => f.app (op ⦋0⦌) p01) e).heq.trans
    (originalMayMarkedMixedRankGapHom_atPath p m)

/-- Kitchloo's right-leg recognition for the original May comparison. -/
theorem rectifiedMayToEvenPicard_weak :
    Spectrum.IsStableWeakEquivalence (rectifiedMayToEvenPicard p) :=
  rectifiedMayToEvenPicard_weak_of_markedRawMixedPrisms p
    (fun q => originalMayMarkedRawMixedPrism p ((q + 3) / 2))

end StableAdams.EvenPicardSpectrum.MayRectification
