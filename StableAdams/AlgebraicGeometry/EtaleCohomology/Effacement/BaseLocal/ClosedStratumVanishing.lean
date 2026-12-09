/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.AffineScheme
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Spec B` over `Spec ℂ` through `Spec A`

* `algOver B`: for a `ℂ`-algebra `A` and an `A`-algebra `B`, the scheme `Spec B` over `Spec ℂ`, with
  structure map through `Spec A`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

namespace StableAdams.EtaleHomotopyType.HigherKilling

open StableAdams.AlgebraicPermutativeCategories

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- `Spec B` over `Spec ℂ` through `Spec A`, for an `A`-algebra `B`. -/
def algOver (B : Type) [CommRing B] [Algebra A B] : Over SpecC :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ specStr A)

variable {p : ℕ} [Fact p.Prime]

end StableAdams.EtaleHomotopyType.HigherKilling
