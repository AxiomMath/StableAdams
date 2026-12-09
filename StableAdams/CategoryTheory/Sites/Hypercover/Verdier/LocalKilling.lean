module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Sites.Abelian

@[expose] public section

/-!
# The sheafified free abelian sheaf on a presheaf of sets

Let `(C, J)` be a site such that abelian sheaves have sheafification, and let `P` be a presheaf
of sets on `C`. Then `freeSh J P` is the sheafification `a(ℤ[P])` of the free abelian presheaf
`ℤ[P]`, `etaF J P : ℤ[P] ⟶ a(ℤ[P])` is the sheafification unit, and `genP J P : P ⟶ a(ℤ[P])` is
the corresponding map of presheaves of sets under the free–forgetful adjunction `adjP`.
-/

noncomputable section

universe w' v u

open CategoryTheory Limits Opposite

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v}]

/-- The sheafified free abelian sheaf `a(ℤ[P])`. -/
abbrev freeSh (P : Cᵒᵖ ⥤ Type v) : Sheaf J AddCommGrpCat.{v} :=
  (presheafToSheaf J AddCommGrpCat.{v}).obj (P ⋙ AddCommGrpCat.free)

/-- The unit `ℤ[P] ⟶ a(ℤ[P])`. -/
abbrev etaF (P : Cᵒᵖ ⥤ Type v) : P ⋙ AddCommGrpCat.free ⟶ (freeSh J P).obj :=
  (sheafificationAdjunction J AddCommGrpCat.{v}).unit.app (P ⋙ AddCommGrpCat.free)

/-- The free–forgetful adjunction on presheaves. -/
abbrev adjP : (Functor.whiskeringRight Cᵒᵖ _ _).obj AddCommGrpCat.free ⊣
    (Functor.whiskeringRight Cᵒᵖ _ _).obj (forget AddCommGrpCat.{v}) :=
  Adjunction.whiskerRight Cᵒᵖ AddCommGrpCat.adj

/-- The generators `P ⟶ a(ℤ[P])` as a map of presheaves of sets. -/
abbrev genP (P : Cᵒᵖ ⥤ Type v) : P ⟶ (freeSh J P).obj ⋙ forget AddCommGrpCat.{v} :=
  (adjP.homEquiv _ _) (etaF J P)

variable {J} {P : Cᵒᵖ ⥤ Type v} {E : Sheaf J AddCommGrpCat.{v}} (π : E ⟶ freeSh J P)

variable [J.HasSheafCompose (forget AddCommGrpCat.{v})] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

variable [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})] [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]

end SheafCech

end StableAdams.EtaleHomotopyType
