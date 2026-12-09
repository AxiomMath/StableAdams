module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.RankComponent
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.LiftHomologyRange
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.McDuffSegalGroupCompletion

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]

/-- The based map in positive degree `i + 1` of the actual subdivided
May-to-original-core comparison. -/
abbrev originalMaySubdivisionStageHomotopyMap (k i : ℕ)
    (x : SSet.toTop.obj (nativeMaySubdivisionGrade p k)) :=
  homotopyGroupMap (Fin (i+1)) (SSet.toTop.map (originalMaySubdivisionCoreStage p k)).hom x

theorem originalMaySubdivisionCoreStage_range (k q : ℕ)
    (x : SSet.toTop.obj (nativeMaySubdivisionGrade p k))
    (lower : ∀ i < q, Function.Bijective (originalMaySubdivisionStageHomotopyMap p k i x))
    (top : Function.Surjective (originalMaySubdivisionStageHomotopyMap p k q x)) :
    IsIso (SSet.homologyMap (originalMayStrictEvenUnaryFiberMap p k) liftedIntegerCoefficient q) :=
  originalMayCoreStageLift_homology_isIso_of_realized_range p k _ _ _
    (nativeMaySubdivisionGradeInclude_weak p k) q x lower top

end StableAdams.EvenPicardSpectrum.MayRectification
