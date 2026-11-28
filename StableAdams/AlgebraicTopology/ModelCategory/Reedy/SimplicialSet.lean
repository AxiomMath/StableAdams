module

public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.ModelStructure
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Reedy model structure on diagrams of simplicial sets

For a small ordinary Reedy category `R` with `ℕ`-degrees, `R ⥤ sSet` carries the Reedy model
structure over the Kan–Quillen model structure `StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory`: weak equivalences
objectwise Kan–Quillen weak equivalences, cofibrations the maps whose relative latching maps
`F_r ⊔_{L_r F} L_r G → G_r` are monomorphisms, fibrations the maps whose relative matching maps
`F_r → G_r ×_{M_r G} M_r F` are Kan fibrations, with functorial factorizations.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe u

namespace Reedy

open StableAdams.GammaSpaceHomotopyTheory SSet.modelCategoryQuillen

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {R : Type u} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)

attribute [local instance] hasPushouts_of_small hasPullbacks_of_small

/-- **The Reedy model structure on `R ⥤ sSet`.** -/
noncomputable instance reedySSetModelCategory : ModelCategory (ReedyDiagram r SSet.{u}) :=
  reedyModelCategory r SSet.{u}

lemma reedySSet_weakEquivalence_iff {F G : ReedyDiagram r SSet.{u}} (f : F ⟶ G) :
    WeakEquivalence f ↔ ∀ x : R, SSetW.IsWeakEquivalence (f.app x) := by
  rw [HomotopicalAlgebra.weakEquivalence_iff]
  exact forall_congr' fun x => Iff.rfl

lemma reedySSet_cofibration_iff {F G : ReedyDiagram r SSet.{u}} (f : F ⟶ G) :
    Cofibration f ↔ ∀ x : R, Mono (relLatch r (F := F) (G := G) f x) := by
  rw [HomotopicalAlgebra.cofibration_iff]
  exact forall_congr' fun x => (HomotopicalAlgebra.cofibration_iff _).symm.trans
    (SSet.modelCategoryQuillen.cofibration_iff _)

lemma reedySSet_fibration_iff {F G : ReedyDiagram r SSet.{u}} (f : F ⟶ G) :
    Fibration f ↔ ∀ x : R, J.rlp (relMatch r (F := F) (G := G) f x) := by
  rw [HomotopicalAlgebra.fibration_iff]
  exact forall_congr' fun x => by rw [← SSet.modelCategoryQuillen.fibration_iff, HomotopicalAlgebra.fibration_iff]

end Reedy

end StableAdams.SectionedFibrationClassification
