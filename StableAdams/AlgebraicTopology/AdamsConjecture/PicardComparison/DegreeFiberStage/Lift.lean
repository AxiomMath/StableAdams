module

public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.McDuffSegalGroupCompletion

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (k : ℕ)

private abbrev invertibleCore :=
  StableAdams.PicardGammaSpace.InvertibleFiberCore.invertibleCore (presentation p) (monoidalPresentation p)

private abbrev stageDegree (j : ℕ) : ℤ := 2 * (j : ℤ)

variable {S : SSet.{1}} (source : S ⟶ originalMayUnaryFiber p k)
  (geometric : S ⟶ invertibleCore p)
  (square : geometric ≫ originalPicardCoreToUnary p =
    source ≫ originalMayAmbientDegreeFiberMap p k ≫
      ambientPicardUnaryDegreeFiberInclusion p (stageDegree k))

/-- A comparison to the original localized core that agrees with the
actual rank-`k` May map in the normalized unary space factors through
the degree-`2k` original core. -/
def originalMayCoreStageLift : S ⟶ originalPicardCoreDegreeFiber p (stageDegree k) :=
  pullback.lift geometric (source ≫ originalMayAmbientDegreeFiberMap p k)
    (square.trans (Category.assoc _ _ _).symm)

@[reassoc]
theorem originalMayCoreStageLift_toCore :
    originalMayCoreStageLift p k source geometric square ≫
      originalPicardCoreDegreeFiberInclusion p (stageDegree k) = geometric :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem originalMayCoreStageLift_toAmbient :
    originalMayCoreStageLift p k source geometric square ≫
      originalPicardCoreDegreeFiberToAmbient p (stageDegree k) =
        source ≫ originalMayAmbientDegreeFiberMap p k :=
  pullback.lift_snd _ _ _

theorem originalMayCoreStageLift_homology_isIso_iff (hs : SSetW.IsWeakEquivalence source)
    (q : ℕ) :
    IsIso (SSet.homologyMap (originalMayCoreStageLift p k source geometric square)
        liftedIntegerCoefficient q) ↔
      IsIso (SSet.homologyMap (originalMayStrictEvenUnaryFiberMap p k) liftedIntegerCoefficient q) := by
  let a := originalPicardCoreDegreeFiberToAmbient p (stageDegree k)
  let f := originalMayStrictEvenUnaryFiberMap p k
  let g := originalMayCoreStageLift p k source geometric square
  let e := (strictEvenRankUnaryFiber_ambientIso p (ULift.up (Int.ofNat k))).hom
  let C := liftedIntegerCoefficient
  have ha := isIso_homologyMap_of_weak (ULift.{1} ℤ) a
    (originalPicardCoreDegreeFiberToAmbient_weak p (stageDegree k)) q
  have hₑ := isIso_homologyMap_of_weak (ULift.{1} ℤ) e
    (SSetW.isWeakEquivalence_of_isIso e) q
  have hₛ := isIso_homologyMap_of_weak (ULift.{1} ℤ) source hs q
  have equation : g ≫ a = source ≫ f ≫ e :=
    originalMayCoreStageLift_toAmbient p k source geometric square
  change IsIso (SSet.homologyMap g C q) ↔ IsIso (SSet.homologyMap f C q)
  rw [← isIso_comp_right_iff _ (SSet.homologyMap a C q), ← SSet.homologyMap_comp, equation]
  rw [SSet.homologyMap_comp, SSet.homologyMap_comp, isIso_comp_left_iff, isIso_comp_right_iff]

end StableAdams.EvenPicardSpectrum.MayRectification
