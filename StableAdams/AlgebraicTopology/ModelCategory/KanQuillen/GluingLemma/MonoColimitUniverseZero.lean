module

public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.LatchingObject
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.GluingLemma.DirectColimitUniverseZero
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.GluingLemma.PushoutUniverseZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplicial mono-colimit weak gluing, assembled

The gluing statements are proved from the Kan–Quillen and Reedy model structures.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace StableAdams.SectionedFibrationClassification

open MonoGlue Reedy StableAdams.GammaSpaceHomotopyTheory

/-- **Simplicial mono-colimit weak gluing** (universe `0`). (1) A map of spans weak at their three
objects induces a weak map of pushouts if one corresponding leg is mono in both spans. (2) Arbitrary
coproducts of weak maps are weak. (3) A levelwise weak map of sequential diagrams of monomorphisms
induces a weak map of colimits. (4) A levelwise weak map of diagrams on a direct (Reedy, all inverse
maps identities) category induces a weak map of colimits when both diagrams have mono latching maps. -/
theorem simplicial_mono_colimit_weak_gluing :
    (∀ {W X Y Z S T : SSet.{0}} (f₁ : S ⟶ W) (f₂ : S ⟶ X) (g₁ : T ⟶ Y) (g₂ : T ⟶ Z) [Mono f₁] [Mono g₁]
      (i₁ : W ⟶ Y) (i₂ : X ⟶ Z) (i₃ : S ⟶ T) (eq₁ : f₁ ≫ i₁ = i₃ ≫ g₁) (eq₂ : f₂ ≫ i₂ = i₃ ≫ g₂),
      SSetW.IsWeakEquivalence i₁ → SSetW.IsWeakEquivalence i₂ → SSetW.IsWeakEquivalence i₃ →
      SSetW.IsWeakEquivalence (pushout.map f₁ f₂ g₁ g₂ i₁ i₂ i₃ eq₁ eq₂)) ∧
    (∀ (J : Type) {X Y : J → SSet.{0}} (f : ∀ j, X j ⟶ Y j), (∀ j, SSetW.IsWeakEquivalence (f j)) →
      SSetW.IsWeakEquivalence (Limits.Sigma.map f)) ∧
    (∀ {X Y : ℕ ⥤ SSet.{0}}, (∀ n, Mono (X.map (homOfLE (Nat.le_succ n)))) →
      (∀ n, Mono (Y.map (homOfLE (Nat.le_succ n)))) → ∀ f : X ⟶ Y,
      (∀ n, SSetW.IsWeakEquivalence (f.app n)) → SSetW.IsWeakEquivalence (colimMap f)) ∧
    (∀ {R : Type} [SmallCategory R] {W₁ W₂ : MorphismProperty R} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
      (r : ReedyStructure W₁ W₂ ℕ), (∀ ⦃a b : R⦄ (g : a ⟶ b), W₁ g → MorphismProperty.identities R g) →
      ∀ {X Y : R ⥤ SSet.{0}}, (∀ x, Mono (latchMap r X x)) → (∀ x, Mono (latchMap r Y x)) →
      ∀ f : X ⟶ Y, (∀ x, SSetW.IsWeakEquivalence (f.app x)) → SSetW.IsWeakEquivalence (colimMap f)) :=
  ⟨fun f₁ f₂ g₁ g₂ _ _ i₁ i₂ i₃ eq₁ eq₂ h₁ h₂ h₃ => pushout_weq f₁ f₂ g₁ g₂ i₁ i₂ i₃ eq₁ eq₂ h₁ h₂ h₃,
    fun J _ _ f hf => coproduct_weq J f hf,
    fun hX hY f hf => seq_colim_weq hX hY f hf,
    fun r hW₁ X Y hX hY f hf => direct_colim_weq r hW₁ (X := (X : ReedyDiagram r SSet.{0})) (Y := Y) hX hY f hf⟩

end StableAdams.SectionedFibrationClassification
