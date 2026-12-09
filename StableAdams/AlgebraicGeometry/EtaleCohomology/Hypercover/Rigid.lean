module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.EtaleHypercovering
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The terms of a rigid hypercovering are étale

`rigidEtaleAll`: for a rigid hypercovering `R` of a scheme `X`, all terms of `R.W` are étale over
`X`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial Abelian AlgebraicGeometry
open StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}} (R : RigidHypercover Ω X)

/-- All terms of a rigid hypercovering are étale over `X`. -/
lemma rigidEtaleAll : ∀ k : SimplexCategoryᵒᵖ, Etale (R.W.obj k).hom :=
  fun k => R.etale_obj k.unop.len k.unop.len le_rfl

variable (hΩ₀ : ∀ z : X, Nonempty (X.residueField z ⟶ CommRingCat.of Ω))
  (hΩ : ∀ (n : ℕ) (z : matchingObj R.W n),
    Nonempty ((matchingObj R.W n).residueField z ⟶ CommRingCat.of Ω))

variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

end SheafCech

end StableAdams.EtaleHomotopyType
