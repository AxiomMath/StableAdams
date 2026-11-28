/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Spaces
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The constant sheaf on the complex points of an algebra

For a field `k` and a complex algebra `A`, `kX k A` is Mathlib's constant abelian sheaf `k` on the
opens of `AffPt A`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
 StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable (k : Type) [Field k] {A : Type} [CommRing A] [Algebra ℂ A] {d : ℕ}

/-- The constant sheaf `k` on the analytic point space. -/
abbrev kX (A : Type) [CommRing A] [Algebra ℂ A] : Sheaf (Opens.grothendieckTopology (TopCat.of (AffPt A)))
    AddCommGrpCat.{0} :=
  (constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt A))) AddCommGrpCat.{0}).obj (AddCommGrpCat.of k)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
