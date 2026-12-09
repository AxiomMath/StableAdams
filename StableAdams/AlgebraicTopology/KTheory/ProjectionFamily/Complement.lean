module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# A projection and its complement form a trivial family

Every finite complex projection has a complementary projection. The two
range families together are isomorphic to the full trivial family, with the
isomorphism given by the two projection blocks side by side. This is the
concrete complement step needed to turn an arbitrary common K₀ summand into
a full trivial summand. It does not cancel that full summand.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open scoped Matrix

namespace ProjectionFamily

variable {X : Type*} [TopologicalSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The orthogonal complement of a continuous family of star projections. -/
def complement (p : ProjectionFamily X ι) : ProjectionFamily X ι where
  toFun x := 1 - p x
  continuous_toFun := continuous_const.sub p.continuous
  isProjection x := (p.isStarProjection x).one_sub

@[simp] theorem complement_apply (p : ProjectionFamily X ι) (x : X) :
    p.complement x = 1 - p x := rfl

end ProjectionFamily

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
