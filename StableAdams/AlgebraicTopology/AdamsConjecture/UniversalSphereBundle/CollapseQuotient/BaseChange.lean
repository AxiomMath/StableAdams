module

public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplicial sets are adhesive

The category of simplicial sets is adhesive, as a category of presheaves of types.
-/

open CategoryTheory Limits Simplicial

noncomputable section

universe v u

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

instance : Adhesive SSet.{u} := inferInstanceAs (Adhesive (SimplexCategoryᵒᵖ ⥤ Type u))

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n))

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
