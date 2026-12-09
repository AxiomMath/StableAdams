module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.CategoryTheory.Pro.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Strict maps of diagrams as pro-morphisms

`strictP α`: a natural map `α : F ⟶ G` of `J`-diagrams of simplicial sets, regarded as a morphism of
the pro-objects `⟨J, F⟩ ⟶ ⟨J, G⟩` (`Pro.strict` along the identity of `J`).
-/

noncomputable section

universe u w₁ w₂

open CategoryTheory Opposite Simplicial SSet

namespace StableAdams.EtaleHomotopyType

namespace ConstCoh

open Pro

variable (k : Type u) [Field k] (n : ℕ)

variable {k n}

/-! ### Strict maps of cofiltered diagrams -/

section strict

variable {J : Type w₁} [Category.{w₂} J] {F G : J ⥤ SSet.{u}} (α : F ⟶ G)

/-- The pro-morphism of a strict map. -/
abbrev strictP : (⟨J, F⟩ : Obj.{w₁, w₂} SSet.{u}) ⟶ ⟨J, G⟩ := Pro.strict (𝟭 J) α

end strict

end ConstCoh

end StableAdams.EtaleHomotopyType
