module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.TransitionLoop
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Spectral index of a genuine parametric hemisphere transition

The full matrix loop given by the two common-slice hemisphere frames
is an input to the representative-independent finite Riesz spectral index.
The resulting index is tied to the chosen frames; identifying it with a
Bott product, and proving choice independence, require further comparison.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator

variable {n : ℕ}
local instance : TopologicalSpace (Matrix (Fin n) (Fin n) ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix (Fin n) (Fin n) ℂ)).toUniformSpace.toTopologicalSpace

/-- The genuine spectral K₀ index of a specified pair of upper and lower
parameterized hemisphere frames. -/
def parametricTransitionSpectralIndex
    {X : Type} [TopologicalSpace X] [T35Space X] [CompactSpace X]
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (eU : ProjectionIso
      (Q.pullback (parametricUpperInclusion X))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper))))
    (eL : ProjectionIso
      (Q.pullback (parametricLowerInclusion X))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower)))) :
    KZeroSpace X :=
  matrixLoopSpectralIndex X (parametricFullTransitionMatrix Q z eU eL)
    (parametricFullTransitionMatrix_isUnit Q z eU eL)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
