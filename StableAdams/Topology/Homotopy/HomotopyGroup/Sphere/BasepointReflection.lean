module

public import StableAdams.Topology.Homotopy.HomotopyGroup.InducedMap
public import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.ChordHomotopy
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section



/-!
# Basepoint transport on unit spheres

Any two points of the unit sphere of a real inner product space are related by a
linear isometry of the ambient space (a hyperplane reflection), hence the homotopy
groups of the sphere at different basepoints are isomorphic.

Main declarations:

* `StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.unitSphereHomeomorphOfLinearIsometryEquiv`: a linear isometry
  equivalence restricts to a homeomorphism of unit spheres;
* `StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.basepointReflection b x`: the reflection of the ambient space in the
  hyperplane `(ℝ ∙ (b - x))ᗮ`, which swaps `b` and `x`;
* `StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.rotateToBasepointHomeomorph b x`: the induced self-homeomorphism of the
  unit sphere, sending `b` to `x`;
* `StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.basepointMulEquiv`: the induced isomorphism
  `HomotopyGroup N (UnitSphere E) b ≃* HomotopyGroup N (UnitSphere E) x`.

## Orientation warning

The basepoint transport here is implemented by a SINGLE hyperplane reflection, which
is orientation-REVERSING on the ambient space (and on the sphere, in the relevant
dimension range).  Downstream arguments valued in `ℤ/2` are insensitive to this, but
any future use tracking a `ℤ`-degree must instead compose two reflections (or
otherwise use an orientation-preserving rotation).
-/

noncomputable section

open scoped Topology unitInterval RealInnerProductSpace
open Metric

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A linear isometry equivalence of real inner product spaces restricts to a
homeomorphism of unit spheres. -/
def unitSphereHomeomorphOfLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) :
    UnitSphere E ≃ₜ UnitSphere F :=
  e.toHomeomorph.subtype fun v => by
    simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.coe_toHomeomorph,
      LinearIsometryEquiv.norm_map]

@[simp]
theorem unitSphereHomeomorphOfLinearIsometryEquiv_apply_coe (e : E ≃ₗᵢ[ℝ] F)
    (v : UnitSphere E) :
    (unitSphereHomeomorphOfLinearIsometryEquiv e v : F) = e v :=
  rfl

/-- The reflection of the ambient space in the hyperplane `(ℝ ∙ (b - x))ᗮ`.  It is a
linear isometry equivalence swapping `b` and `x`.  In the degenerate case `b = x` the
hyperplane is the whole space and the reflection is the identity. -/
def basepointReflection (b x : UnitSphere E) : E ≃ₗᵢ[ℝ] E :=
  Submodule.reflection (ℝ ∙ ((b : E) - (x : E)))ᗮ

/-- The basepoint reflection sends the first point to the second. -/
theorem basepointReflection_apply_fst (b x : UnitSphere E) :
    basepointReflection b x (b : E) = (x : E) :=
  Submodule.reflection_sub (by rw [UnitSphere.norm_coe, UnitSphere.norm_coe])

/-- The self-homeomorphism of the unit sphere induced by the reflection swapping
`b` and `x`.  WARNING: orientation-reversing; see the module docstring. -/
def rotateToBasepointHomeomorph (b x : UnitSphere E) : UnitSphere E ≃ₜ UnitSphere E :=
  unitSphereHomeomorphOfLinearIsometryEquiv (basepointReflection b x)

theorem rotateToBasepointHomeomorph_fst (b x : UnitSphere E) :
    rotateToBasepointHomeomorph b x b = x :=
  Subtype.ext (basepointReflection_apply_fst b x)

/-- Transport of homotopy groups of the unit sphere along a change of basepoint. -/
def basepointMulEquiv {N : Type*} [DecidableEq N] [Nonempty N] (b x : UnitSphere E) :
    HomotopyGroup N (UnitSphere E) b ≃* HomotopyGroup N (UnitSphere E) x :=
  homotopyGroupMulEquiv (rotateToBasepointHomeomorph b x)
    (rotateToBasepointHomeomorph_fst b x)

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
