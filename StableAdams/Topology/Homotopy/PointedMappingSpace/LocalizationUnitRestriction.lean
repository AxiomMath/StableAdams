module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.LocalizedSphereEquiv
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.RestrictionTrivialFibration
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.SphereDegree
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.TransportedSphereUnitHomology

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar

variable (p : ℕ) [Fact p.Prime] (m : ℕ)

private abbrev rankSphere (m : ℕ) :=
  pointedSphere.{1} (2 * (m + 1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (m + 1))))

/-- Restriction of a marked mapping family first along the specified positive-rank
comparison and then along the localization unit of the Euclidean sphere. -/
def originalMayPositiveMappingRestriction {Z : Type*} [TopologicalSpace Z] (z : Z) :=
  (precompStar.{1} (eta (SP p) (rankSphere m)) (eta_base (SP p) (rankSphere m)) z).comp
    (precompStar.{1} (originalJStrictSpherePositiveEquiv p m).toFun
      (originalJStrictSpherePositiveEquiv p m).map_base z)

theorem originalMayPositiveMappingRestriction_weak {Z : Type*} [TopologicalSpace Z]
    (z : Z) (hz : IsSLocalHigh (SP p) z) :
    Serre.IsCubicalWeakEquivalence (originalMayPositiveMappingRestriction p m z) := by
  obtain ⟨hc⟩ := LocalizedSmashUnit.euclideanSphere_cw (2 * (m + 1))
  let : CWComplex (Set.univ : Set (rankSphere m).carrier) := hc
  let : T2Space (rankSphere m).carrier := by
    change T2Space (ULift.{1} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (m+1) + 1))) 1))
    infer_instance
  let : IsGeneratedBy tests.{1} (rankSphere m).carrier :=
    StrictLocalizationUniversality.isGeneratedBy_of_cwComplex _
  exact Serre.IsCubicalWeakEquivalence.comp
    (StrictLocalizationUniversality.isTrivialSerreFibration_precompStar_eta
      (SP p) z (rankSphere m) hz).2
    (Serre.isCubicalWeakEquivalence_of_homotopyEquiv
      (LocalizedSmashUnit.precompBasedEquiv (originalJStrictSpherePositiveEquiv p m) z))

end StableAdams.SectionedFibrationClassification.CBar
