module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentPointsSpec
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Spec A` over `Spec ℂ` is affine

For every complex algebra `A`, the scheme underlying `specOver A` is affine.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

instance (A : Type) [CommRing A] [Algebra ℂ A] : IsAffine (specOver A).left :=
  inferInstanceAs (IsAffine (Spec (.of A)))

end Artin

end StableAdams.EtaleHomotopyType
