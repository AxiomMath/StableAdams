module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.NormalizedFrames
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.OfFrames
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.FrameIndependence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A frame-independent spectral index for a finite sphere projection family

Normalize both hemisphere frames at a selected equator point. The index
of their full matrix transition is independent of that normalized choice,
so it defines a class of the original finite projection family. This is a
class on projection families; descent to projection-cycle K₀ and comparison
with the actual Bott external product remain separate steps.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator

variable {X : Type} [TopologicalSpace X] [T35Space X] [CompactSpace X]
variable {n : ℕ}

/-- The transition spectral index of a finite projection on `X × S²`,
using normalized upper and lower frames at the selected equator point. -/
def canonicalParametricTransitionIndex
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator) :
    KZeroSpace X :=
  let e := Classical.choice (nonempty_normalizedParametricFrames Q z)
  parametricTransitionSpectralIndex Q z e.upper e.lower

/-- Any normalized frame pair computes the canonical index. -/
theorem canonicalParametricTransitionIndex_eq
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e : NormalizedParametricFrames Q z) :
    canonicalParametricTransitionIndex Q z =
      parametricTransitionSpectralIndex Q z e.upper e.lower := by
  unfold canonicalParametricTransitionIndex
  exact parametricTransitionSpectralIndex_eq_of_normalized_frames Q z
    (Classical.choice (nonempty_normalizedParametricFrames Q z)) e

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
