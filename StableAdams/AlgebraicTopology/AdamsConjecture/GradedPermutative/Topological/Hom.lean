module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.Topological.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# Morphisms of graded topological permutative data

A
`GradedTopData.Hom D E` is the pointwise form of a functor of graded permutative categories
(`StableAdams.AlgebraicPermutativeCategories.GradedPermCat.Hom`): continuous based maps `Xⁱ → Yⁱ`, continuous group homomorphisms
`G_i → H_i`, compatible with the actions, the tensors on objects and labels, and the symmetry lifts.
`GradedTopData.Hom.toContPermFunctor` is the induced continuous
permutative functor of the assembled categories.
-/

namespace StableAdams.AlgebraicPermutativeCategories

/-- Pointwise morphisms of graded topological permutative data. -/
structure GradedTopData.Hom (D E : GradedTopData) where
  fX : ∀ i, D.X i → E.X i
  fG : ∀ i, D.G i →* E.G i
  continuous_fX : ∀ i, Continuous (fX i)
  continuous_fG : ∀ i, Continuous (fG i)
  fX_pt : ∀ i, fX i (D.pt i) = E.pt i
  fX_act : ∀ i (x : D.X i) (g : D.G i), fX i (D.act i x g) = E.act i (fX i x) (fG i g)
  fX_tX : ∀ i j (x : D.X i) (y : D.X j), fX (i + j) (D.tX i j x y) = E.tX i j (fX i x) (fX j y)
  fG_tG : ∀ i j (g : D.G i) (h : D.G j), fG (i + j) (D.tG i j g h) = E.tG i j (fG i g) (fG j h)
  fG_sig : ∀ i j (x : D.X i) (y : D.X j), fG (i + j) (D.sig i j x y) = E.sig i j (fX i x) (fX j y)

end StableAdams.AlgebraicPermutativeCategories
