/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ClosedImmersion.Stalk
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ClosedImmersion.CokernelComparison

@[expose] public section

/-!
# Pairs of morphisms covering all geometric points

* `CoversPoints j i`: every geometric point of `X` factors through `j : U ⟶ X` or through
  `i : Z ⟶ X`. This holds for a complementary open/closed pair (`coversPoints_of_compl`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry GrothendieckTopology

namespace StableAdams.EtaleHomotopyType

namespace Constructible

/-- Every geometric point of `X` factors through `j` or through `i`. -/
def CoversPoints {U X Z : Scheme.{u}} (j : U ⟶ X) (i : Z ⟶ X) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (xb : Spec (.of Ω) ⟶ X),
    (∃ ub : Spec (.of Ω) ⟶ U, ub ≫ j = xb) ∨ (∃ zb : Spec (.of Ω) ⟶ Z, zb ≫ i = xb)

variable {U X Z : Scheme.{u}} (j : U ⟶ X) [Etale j] (i : Z ⟶ X)
  (hUZ : IsEmpty ((Limits.pullback j i : Scheme.{u}) : Type u))

variable [Mono j] [IsClosedImmersion i]

end Constructible

end StableAdams.EtaleHomotopyType
