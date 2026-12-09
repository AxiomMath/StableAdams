module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.Functoriality
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Reedy model structure on diagrams of simplicial sets

For a small category `R` with an ordinary Reedy structure `r` of degree `ℕ`, the ordinary
Reedy model structure `StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy.reedyModelCategory` applied to the
Kan–Quillen model structure `StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory`:

* weak equivalences are the objectwise weak equivalences `SSetW.IsWeakEquivalence`;
* cofibrations are the maps all of whose relative latching maps are monomorphisms;
* fibrations are the maps all of whose relative matching maps are Kan fibrations (`J.rlp`);
* both factorizations are functorial.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe w u

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory

namespace Diagonal

open ReedyFunctorialFactorization Reedy SSet.modelCategoryQuillen KanQuillen

attribute [local instance] KanQuillen.modelCategory

variable {R : Type w} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)
  [HasColimitsOfSize.{w, w} SSet.{u}] [HasLimitsOfSize.{w, w} SSet.{u}]

/-- **The Reedy model structure on `R ⥤ SSet`** (Kan–Quillen structure objectwise). -/
@[instance_reducible]
noncomputable def reedySSetModelCategory : ModelCategory (ReedyDiagram r SSet.{u}) :=
  reedyModelCategory r SSet.{u}

attribute [local instance] reedySSetModelCategory

variable {r}

lemma reedySSet_weakEquivalence_iff {F G : ReedyDiagram r SSet.{u}} (f : F ⟶ G) :
    WeakEquivalence f ↔ ∀ x, SSetW.IsWeakEquivalence (f.app x) :=
  HomotopicalAlgebra.weakEquivalence_iff f

lemma reedySSet_cofibration_iff {F G : ReedyDiagram r SSet.{u}} (f : F ⟶ G) :
    Cofibration f ↔ ∀ x, Mono (relLatch r f x) :=
  (HomotopicalAlgebra.cofibration_iff f).trans (forall_congr' fun _ => monomorphisms.iff _)

lemma reedySSet_fibration_iff {F G : ReedyDiagram r SSet.{u}} (f : F ⟶ G) :
    Fibration f ↔ ∀ x, J.rlp (relMatch r f x) :=
  HomotopicalAlgebra.fibration_iff f

lemma reedySSet_fibration_iff' {F G : ReedyDiagram r SSet.{u}} (f : F ⟶ G) :
    Fibration f ↔ ∀ x, Fibration (relMatch r f x) :=
  (reedySSet_fibration_iff f).trans
    (forall_congr' fun _ => (SSet.modelCategoryQuillen.fibration_iff _).symm)

variable (r)

/-- **Functorial Reedy factorizations** for diagrams of simplicial sets. -/
noncomputable def reedySSetFunctorialFactorizations :
    FunctorialFactorizationData (cofibrations (ReedyDiagram r SSet.{u}))
        (trivialFibrations (ReedyDiagram r SSet.{u})) ×
      FunctorialFactorizationData (trivialCofibrations (ReedyDiagram r SSet.{u}))
        (fibrations (ReedyDiagram r SSet.{u})) :=
  reedyFunctorialFactorizations r
    (hasFunctorialFactorization_cofibrations_trivialFibrations.nonempty_functorialFactorizationData.some)
    (hasFunctorialFactorization_trivialCofibrations_fibrations.nonempty_functorialFactorizationData.some)

instance : HasFunctorialFactorization (cofibrations (ReedyDiagram r SSet.{u}))
    (trivialFibrations (ReedyDiagram r SSet.{u})) :=
  ⟨⟨(reedySSetFunctorialFactorizations r).1⟩⟩

instance : HasFunctorialFactorization (trivialCofibrations (ReedyDiagram r SSet.{u}))
    (fibrations (ReedyDiagram r SSet.{u})) :=
  ⟨⟨(reedySSetFunctorialFactorizations r).2⟩⟩

end Diagonal

end StableAdams.GammaSpaceHomotopyTheory
