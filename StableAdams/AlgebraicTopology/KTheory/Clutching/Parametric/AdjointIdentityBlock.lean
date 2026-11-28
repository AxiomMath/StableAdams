module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjectionFrames
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.IdentityBlock
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Identity-block stabilization for adjointed parametric clutch loops

The actual normalized hemisphere clutch model uses the adjoint of its full
transition.  The rank contribution of an identity block is unchanged by this
adjoint and is therefore the same explicit full-family term as for a direct
unitary loop.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] {m n : ℕ}

/-- Adding a constant identity block to a full transition contributes one
constant full-family summand to its *adjoined* parametric clutch projection. -/
theorem parametricLoopSphereProjection_adjoint_blockFull_toKZero
    (U : C(X × CircleOne, UnitaryMatrices m))
    (V : C(X × CircleOne, UnitaryMatrices (m + n)))
    (hV : ∀ p : X × CircleOne,
      (V p).1 = blockSum (U p).1
        (1 : Matrix (Fin n) (Fin n) ℂ)) :
    (parametricLoopSphereProjection (parametricUnitaryAdjointLoop V)).toKZero =
      (parametricLoopSphereProjection (parametricUnitaryAdjointLoop U)).toKZero +
        (fullFamily (X × SphereTwo) n).toKZero := by
  apply parametricLoopSphereProjection_blockFull_toKZero
    (parametricUnitaryAdjointLoop U) (parametricUnitaryAdjointLoop V)
  intro p
  change (V p).1ᴴ =
    blockSum (U p).1ᴴ (1 : Matrix (Fin n) (Fin n) ℂ)
  rw [hV p]
  simpa only [Matrix.star_eq_conjTranspose, star_one] using
    (star_blockSum (U p).1 (1 : Matrix (Fin n) (Fin n) ℂ))

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
