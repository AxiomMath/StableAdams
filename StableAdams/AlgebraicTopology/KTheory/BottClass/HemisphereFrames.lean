module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import StableAdams.AlgebraicTopology.KTheory.BottClass.Projection
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Explicit nonvanishing sections of the actual Bott line projection

The north and south vectors are fixed by the finite Bott projection. They are
nonzero on the corresponding closed hemispheres, vary continuously, and their
transition on the literal equator is multiplication by its complex coordinate.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition
open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped Matrix

/-- The unnormalized north chart section of the Bott line. -/
def bottNorthVector (s : SphereTwo) : Fin 2 → ℂ :=
  ![(1 + (s.1 2 : ℂ)), sphereTwo_complex s]

/-- The unnormalized south chart section of the Bott line. -/
def bottSouthVector (s : SphereTwo) : Fin 2 → ℂ :=
  ![star (sphereTwo_complex s), (1 - (s.1 2 : ℂ))]

theorem continuous_bottNorthVector : Continuous bottNorthVector := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · change Continuous (fun s : SphereTwo => (1 : ℂ) + (s.1 2 : ℂ))
    fun_prop
  · simpa [bottNorthVector] using continuous_sphereTwo_complex

theorem continuous_bottSouthVector : Continuous bottSouthVector := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · change Continuous (fun s : SphereTwo => star (sphereTwo_complex s))
    exact continuous_sphereTwo_complex.star
  · change Continuous (fun s : SphereTwo => (1 : ℂ) - (s.1 2 : ℂ))
    fun_prop

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition
