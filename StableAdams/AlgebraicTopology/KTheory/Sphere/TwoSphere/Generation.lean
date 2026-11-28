module

public import StableAdams.AlgebraicTopology.KTheory.BottClass.PointEvaluation
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.LoopProjectionFrames
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.Sphere.TwoSphere.DiagonalPowerClass
import StableAdams.AlgebraicTopology.KTheory.Sphere.TwoSphere.GenerationOfLoopProjection
import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.PowerLoopAdditivity
import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.ZeroRank
import StableAdams.Topology.Algebra.UnitaryGroup.Loop.NormalForm
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# The Bott class generates pointed reduced projection-cycle K₀ of S²

Every finite projection family's class is recovered from its genuine
hemisphere transition loop. The unconditional all-size unitary normal form,
explicit diagonal stabilization, and the canonical Bott normalization then
put every such class in the integer span of the chosen Bott class.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open KTheory HemisphereStable
open KTheory.SUUnitaryLoopNormalForm

private def generationEquatorPoint : Equator :=
  circleToEquator (complexCircleToCircleOne 1)

/-- Every actual finite loop projector on the literal Euclidean S² has a
pointed reduced class in the integer span of the chosen Bott projection. -/
theorem loopSphereProjection_reducedPart_eq_zsmul_bott
    (N : ℕ) (U : C(CircleOne, UnitaryMatrices N)) :
    ∃ k : ℤ,
      KZeroSpace.reducedPart bottNorth
        (loopSphereProjection (unitaryAdjointLoop U)).toKZero =
        k • bottReducedKZero bottNorth := by
  by_cases hN : N = 0
  · subst N
    exact ⟨0, by simpa using loopSphereProjection_zeroRank_reduced_zero U⟩
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, N = 1 + n :=
      ⟨N - 1, by omega⟩
    subst N
    let k : ℤ := ScalarWinding.winding
      (circleOneLoopToComplexCircle (unitaryLoopDeterminant U))
    refine ⟨k, ?_⟩
    have hhom : U.Homotopic
        (unitaryDiagonalLoop n (circleOnePowerLoop k)) :=
      unitaryLoop_homotopic_diagonalPower n U
    have heq := loopSphereProjection_toKZero_eq_of_homotopic hhom
    have hr := congrArg (KZeroSpace.reducedPart bottNorth) heq
    rw [loopSphereProjection_diagonalPower_reducedPart_eq_zsmul_bott] at hr
    exact hr

/-- Every pointed reduced K₀ class of the literal metric two-sphere is an
integer multiple of the chosen Bott class. -/
theorem bottReduced_cyclic (a : ReducedKZeroSpace SphereTwo bottNorth) :
    ∃ k : ℤ, a = k • bottReducedKZero bottNorth := by
  apply bottReduced_cyclic_of_loopSphereProjectors generationEquatorPoint
  intro N U
  exact loopSphereProjection_reducedPart_eq_zsmul_bott N U

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
