module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Monoidal
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# Doctrinal-adjunction identities for `F₀ ⊣ ev₀`

* `doctrinal_hμ` (generic): for an adjunction `L ⊣ R` between monoidal categories with `L` oplax and `R` lax, if
  `δ_L` is adjoint to `(η ⊗ η) ≫ μ_R`, then for all `x : L A ⟶ X`, `y : L B ⟶ Y` the tensor of the adjoints followed
  by `μ_R` is adjoint to `δ_L ≫ (x ⊗ y)`;
* `doctrinal_hμ_comp` (generic): the identity is stable under composing adjunctions;
* `F0_hμ`: the identity for `F₀ ⊣ ev₀` (from `adj0_homEquiv_Φ_inv`).
-/

open CategoryTheory MonoidalCategory

namespace StableAdams.SmashingLocalization

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

section Gen

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]

/-- **The doctrinal tensorator identity from its value on `δ`.** -/
lemma doctrinal_hμ {L : C ⥤ D} {R : D ⥤ C} [L.OplaxMonoidal] [R.LaxMonoidal] (adj : L ⊣ R)
    (hP : ∀ A B : C, adj.homEquiv _ _ (Functor.OplaxMonoidal.δ L A B) =
      (adj.unit.app A ⊗ₘ adj.unit.app B) ≫ Functor.LaxMonoidal.μ R _ _)
    {A B : C} {X Y : D} (x : L.obj A ⟶ X) (y : L.obj B ⟶ Y) :
    (adj.homEquiv _ _ x ⊗ₘ adj.homEquiv _ _ y) ≫ Functor.LaxMonoidal.μ R X Y =
      adj.homEquiv _ _ (Functor.OplaxMonoidal.δ L A B ≫ (x ⊗ₘ y)) := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, ← tensorHom_comp_tensorHom, Category.assoc,
    Functor.LaxMonoidal.μ_natural, ← Category.assoc, ← hP, Adjunction.homEquiv_naturality_right]

/-- **The doctrinal tensorator identity is stable under composition of adjunctions.** -/
lemma doctrinal_hμ_comp {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ : E ⥤ D} [L₁.Monoidal] [R₁.LaxMonoidal]
    [L₂.Monoidal] [R₂.LaxMonoidal] (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (h₁ : ∀ {A B : C} {X Y : D} (x : L₁.obj A ⟶ X) (y : L₁.obj B ⟶ Y),
      (adj₁.homEquiv _ _ x ⊗ₘ adj₁.homEquiv _ _ y) ≫ Functor.LaxMonoidal.μ R₁ X Y =
        adj₁.homEquiv _ _ (Functor.OplaxMonoidal.δ L₁ A B ≫ (x ⊗ₘ y)))
    (h₂ : ∀ {A B : D} {X Y : E} (x : L₂.obj A ⟶ X) (y : L₂.obj B ⟶ Y),
      (adj₂.homEquiv _ _ x ⊗ₘ adj₂.homEquiv _ _ y) ≫ Functor.LaxMonoidal.μ R₂ X Y =
        adj₂.homEquiv _ _ (Functor.OplaxMonoidal.δ L₂ A B ≫ (x ⊗ₘ y)))
    {A B : C} {X Y : E} (x : (L₁ ⋙ L₂).obj A ⟶ X) (y : (L₁ ⋙ L₂).obj B ⟶ Y) :
    ((adj₁.comp adj₂).homEquiv _ _ x ⊗ₘ (adj₁.comp adj₂).homEquiv _ _ y) ≫ Functor.LaxMonoidal.μ (R₂ ⋙ R₁) X Y =
      (adj₁.comp adj₂).homEquiv _ _ (Functor.OplaxMonoidal.δ (L₁ ⋙ L₂) A B ≫ (x ⊗ₘ y)) := by
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
    Functor.LaxMonoidal.comp_μ, reassoc_of% h₁, ← Adjunction.homEquiv_naturality_right, Category.assoc, h₂,
    Functor.OplaxMonoidal.comp_δ, Category.assoc, Adjunction.homEquiv_naturality_left]

/-- **The doctrinal unit identity is stable under composition of adjunctions.** -/
lemma doctrinal_hε_comp {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ : E ⥤ D} [L₁.Monoidal] [R₁.LaxMonoidal]
    [L₂.Monoidal] [R₂.LaxMonoidal] (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (h₁ : adj₁.homEquiv _ _ (Functor.OplaxMonoidal.η L₁) = Functor.LaxMonoidal.ε R₁)
    (h₂ : adj₂.homEquiv _ _ (Functor.OplaxMonoidal.η L₂) = Functor.LaxMonoidal.ε R₂) :
    (adj₁.comp adj₂).homEquiv _ _ (Functor.OplaxMonoidal.η (L₁ ⋙ L₂)) = Functor.LaxMonoidal.ε (R₂ ⋙ R₁) := by
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply, Functor.OplaxMonoidal.comp_η,
    Adjunction.homEquiv_naturality_left, h₂, Adjunction.homEquiv_naturality_right, h₁, Functor.LaxMonoidal.comp_ε]

end Gen

/-- **`F₀ ⊣ ev₀` doctrinal tensorator identity.** -/
lemma F0_hμ {A B : PointedSSet.{0}} {X Y : SymmetricSpectrum} (x : (freeSpectrum 0).obj A ⟶ X)
    (y : (freeSpectrum 0).obj B ⟶ Y) :
    (adj0.homEquiv _ _ x ⊗ₘ adj0.homEquiv _ _ y) ≫ Functor.LaxMonoidal.μ ev0 X Y =
      adj0.homEquiv _ _ (Functor.OplaxMonoidal.δ (freeSpectrum 0) A B ≫ (x ⊗ₘ y)) :=
  doctrinal_hμ adj0 (fun A B => (congrArg (adj0.homEquiv _ _) (freeZero_δ A B)).trans (adj0_homEquiv_Φ_inv A B)) x y

/-- **`F₀ ⊣ ev₀` doctrinal unit identity.** -/
lemma F0_hε : adj0.homEquiv _ _ (Functor.OplaxMonoidal.η (freeSpectrum 0)) = Functor.LaxMonoidal.ε ev0 :=
  (congrArg (adj0.homEquiv _ _) freeZero_η).trans adj0_homEquiv_freeZeroUnitIso

end StableAdams.SmashingLocalization
