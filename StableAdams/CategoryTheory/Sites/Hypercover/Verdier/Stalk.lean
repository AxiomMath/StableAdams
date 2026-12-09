module

public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Sites.Point.Basic

@[expose] public section

/-!
# Sections of a simplicial presheaf

For a simplicial presheaf of sets `K` on `C` and `U : C`, `Kat K U` is the simplicial set of
sections of `K` over `U`.
-/

noncomputable section

universe v u

open CategoryTheory Limits Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (Φ : J.Point)

/-! ### Sections -/

variable (K : SimplicialObject (Cᵒᵖ ⥤ Type v))

/-- The simplicial set of sections of `K` over `U`. -/
abbrev Kat (U : C) : SimplicialObject (Type v) :=
  ((SimplicialObject.whiskering _ _).obj ((evaluation Cᵒᵖ (Type v)).obj (op U))).obj K

variable {K}

end SheafCech

end StableAdams.EtaleHomotopyType
