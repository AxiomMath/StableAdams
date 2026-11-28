module

public import StableAdams.AlgebraicTopology.KTheory.BottClass.PointEvaluation
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.LoopProjectionFrames
public import StableAdams.Topology.Algebra.UnitaryGroup.DeterminantSection
public import StableAdams.Topology.Algebra.UnitaryGroup.Loop.DeterminantWinding
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.Sphere.TwoSphere.TransitionPowerClass
import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.DiagonalStabilization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Every finite diagonal power loop has the chosen Bott class

This importer combines actual hemisphere frame stabilization with the
checked canonical rank-one Bott normalization on the literal S².
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

/-- In every finite positive unitary size, the actual diagonal power
rotation projector has exactly its exponent times the chosen Bott class. -/
theorem loopSphereProjection_diagonalPower_reducedPart_eq_zsmul_bott
    (n : ℕ) (k : ℤ) :
    KZeroSpace.reducedPart bottNorth
      (loopSphereProjection
        (unitaryAdjointLoop
          (unitaryDiagonalLoop n (circleOnePowerLoop k)))).toKZero =
      k • bottReducedKZero bottNorth := by
  rw [loopSphereProjection_diagonalPower_reducedPart,
    BottLineTensorTransition.transitionPowerClass_eq_zsmul_bott]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
