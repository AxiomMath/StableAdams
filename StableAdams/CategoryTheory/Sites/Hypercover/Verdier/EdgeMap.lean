module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.Tactic.Continuity.Init
public import StableAdams.CategoryTheory.Sites.Hypercover.Verdier.FreeResolution
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Injective
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Algebra.Homology.SingleHomology
public import StableAdams.CategoryTheory.Sites.Hypercover.Verdier.LocalKilling
public import StableAdams.CategoryTheory.Sites.Hypercover.Verdier.Refinement

@[expose] public section

/-!
# The terminal simplicial presheaf

`ptK` is the terminal simplicial presheaf of sets on `C`: the constant simplicial object at the
constant presheaf `PUnit`.
-/

noncomputable section

universe w' v u

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology Abelian

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v}]

/-- The terminal simplicial presheaf. -/
abbrev ptK : SimplicialObject (Cᵒᵖ ⥤ Type v) :=
  (SimplicialObject.const _).obj ((Functor.const Cᵒᵖ).obj PUnit)

variable {J}

end SheafCech

end StableAdams.EtaleHomotopyType
