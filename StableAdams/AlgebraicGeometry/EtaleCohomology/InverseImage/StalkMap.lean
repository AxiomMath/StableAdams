/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.InverseImage.Square
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ClosedImmersion.LongExactSequence

@[expose] public section

/-!
# Transposes of compositions with a left conjugate

Let `adj₁ : L₁ ⊣ R₁` and `adj₂ : L₂ ⊣ R₂` be adjunctions and `α : R₁ ⟶ R₂`, with left conjugate
`α' : L₂ ⟶ L₁`. `conjugateEquiv_symm_homEquiv` states that the transpose of `α' ≫ g` under `adj₂`
is the transpose of `g` under `adj₁` followed by `α`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry GrothendieckTopology

namespace StableAdams.EtaleHomotopyType

namespace Constructible

/-- Transposes of compositions with a left conjugate. -/
lemma conjugateEquiv_symm_homEquiv {C D : Type*} [Category C] [Category D] {L₁ L₂ : C ⥤ D}
    {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : R₁ ⟶ R₂) (c : C) (d : D)
    (g : L₁.obj c ⟶ d) :
    adj₂.homEquiv c d (((conjugateEquiv adj₁ adj₂).symm α).app c ≫ g) =
      adj₁.homEquiv c d g ≫ α.app d := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    ← unit_conjugateEquiv_symm, Category.assoc, Category.assoc, α.naturality]

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (xb : Spec (.of Ω) ⟶ X)

end Constructible

end StableAdams.EtaleHomotopyType
