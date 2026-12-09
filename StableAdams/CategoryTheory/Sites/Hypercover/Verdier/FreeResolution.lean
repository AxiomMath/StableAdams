module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import StableAdams.CategoryTheory.Sites.Hypercover.Verdier.Stalk
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Mathlib.Algebra.Category.Grp.FilteredColimits

@[expose] public section

/-!
# Stalk functors on abelian presheaves

For a point `Φ` of a site `(C, J)`, the stalk functor `Φ.presheafFiber` on presheaves of abelian
groups is additive and preserves homology (instances).
-/

noncomputable section

universe v u

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

/-! ### Stalk functors at a point -/

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (K : SimplicialObject (Cᵒᵖ ⥤ Type v))

variable {J}

section point

variable (Φ : GrothendieckTopology.Point.{v} J)

variable {K}

instance : (Φ.presheafFiber (A := AddCommGrpCat.{v})).Additive :=
  Functor.additive_of_preserves_binary_products _

instance : (Φ.presheafFiber (A := AddCommGrpCat.{v})).PreservesHomology := by
  have : PreservesFiniteLimits (Φ.presheafFiber (A := AddCommGrpCat.{v})) := inferInstance
  have : PreservesFiniteColimits (Φ.presheafFiber (A := AddCommGrpCat.{v})) := inferInstance
  infer_instance

end point

variable {K} [HasSheafify J AddCommGrpCat.{v}] [GrothendieckTopology.HasEnoughPoints.{v} J]

end SheafCech

end StableAdams.EtaleHomotopyType
