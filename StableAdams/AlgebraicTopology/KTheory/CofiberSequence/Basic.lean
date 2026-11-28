module

public import StableAdams.Topology.Homotopy.MappingCone.Collapse
public import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Lemmas
import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Functoriality

@[expose] public section

/-!
# Projection-cycle K₀ pullback along a genuine mapping cone

The base inclusion and collapse of the topological mapping cone induce
contravariant maps on the actual complex projection-cycle `KZeroSpace`.
Their composite is a constant pullback.  A relative suspension class
therefore maps into the kernel of restriction to the base.

The proved inclusion is one half of cofiber exactness; no converse
extension theorem is asserted here.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Restriction from the actual mapping cone to its target copy. -/
def restriction (f : C(X, Y)) :
    KZeroSpace (Space f) →+ KZeroSpace Y :=
  KZeroSpace.map (base f)

/-- Pullback along the actual collapse of the mapping-cone base. -/
def suspensionPullback (f : C(X, Y)) [Nonempty X] :
    KZeroSpace (Suspension X) →+ KZeroSpace (Space f) :=
  KZeroSpace.map (collapse f)

/-- K₀ pullback along a constant map is constant extension of point
evaluation.  This is an equality in the genuine projection-cycle model. -/
theorem KZeroSpace.map_const {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (b : B) (a : KZeroSpace B) :
    KZeroSpace.map (ContinuousMap.const A b) a =
      KZeroSpace.constant A (KZeroSpace.pointEval b a) := by
  have hcoeff : pullbackCoeffHom (ContinuousMap.const A b) =
      (constantCoeffHom A).comp (pointEvalCoeffHom b) := by
    ext g
    rfl
  change KZero.map (pullbackCoeffHom (ContinuousMap.const A b)) a =
    KZero.map (constantCoeffHom A) (KZero.map (pointEvalCoeffHom b) a)
  rw [hcoeff, KZero.map_comp]
  rfl

/-- On the target copy of `Y`, the cone-collapse map is literally constant. -/
theorem collapse_comp_base (f : C(X, Y)) [Nonempty X] (x : X) :
    (collapse f).comp (base f) =
      ContinuousMap.const Y (Suspension.mk 0 x) := by
  apply ContinuousMap.ext
  intro y
  exact collapse_base f y x

/-- Restricting a class pulled back from the suspension gives the constant
class determined by its value at the lower pole. -/
theorem restriction_suspensionPullback (f : C(X, Y)) [Nonempty X]
    (x : X) (a : KZeroSpace (Suspension X)) :
    restriction f (suspensionPullback f a) =
      KZeroSpace.constant Y
        (KZeroSpace.pointEval (Suspension.mk 0 x) a) := by
  change KZeroSpace.map (base f) (KZeroSpace.map (collapse f) a) = _
  rw [← AddMonoidHom.comp_apply, ← KZeroSpace.map_comp,
    collapse_comp_base f x, KZeroSpace.map_const]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
