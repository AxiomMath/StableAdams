


module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.LatchingObject
import Batteries.Tactic.Lint.Basic
import Batteries.Tactic.Lint.Misc
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.Factorization
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.RelativeLatchingFunctor
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.TrivialClasses

@[expose] public section

/-!
# The ordinary Reedy model structure

For a small category `R` with an ordinary Reedy structure of degree `ℕ` and a model category `C`
with small (co)limits, the diagram category `R ⥤ C` is a model category with objectwise weak
equivalences, cofibrations detected by relative latching maps and fibrations detected by relative
matching maps. It is built with the weak-factorization-system constructor: both Reedy pairs have
lifting (Reedy lifting and the trivial-class identification), factorizations (degree-by-degree
Reedy factorization) and retract closure (functoriality of relative arrows).

The diagram category carrying these classes is the type synonym `ReedyDiagram r C`.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization

namespace Reedy

universe u v' u'

variable {R : Type u} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)
  (C : Type u') [Category.{v'} C] [HasColimitsOfSize.{u, u} C] [HasLimitsOfSize.{u, u} C]

/-- Diagrams `R → C` equipped with the Reedy classes. -/
@[nolint unusedArguments]
def ReedyDiagram (_r : ReedyStructure W₁ W₂ ℕ) (C : Type u') [Category.{v'} C] := R ⥤ C

instance : Category (ReedyDiagram r C) := inferInstanceAs (Category (R ⥤ C))

variable [ModelCategory C]

instance : CategoryWithWeakEquivalences (ReedyDiagram r C) := ⟨reedyW (R := R) C⟩
instance : CategoryWithCofibrations (ReedyDiagram r C) := ⟨reedyCof r C⟩
instance : CategoryWithFibrations (ReedyDiagram r C) := ⟨reedyFib r C⟩

instance : HasFiniteLimits (ReedyDiagram r C) := inferInstanceAs (HasFiniteLimits (R ⥤ C))
instance : HasFiniteColimits (ReedyDiagram r C) := inferInstanceAs (HasFiniteColimits (R ⥤ C))

lemma weakEquivalences_reedyDiagram :
    weakEquivalences (ReedyDiagram r C) = reedyW (R := R) C := rfl
lemma cofibrations_reedyDiagram : cofibrations (ReedyDiagram r C) = reedyCof r C := rfl
lemma fibrations_reedyDiagram : fibrations (ReedyDiagram r C) = reedyFib r C := rfl

instance : (weakEquivalences (ReedyDiagram r C)).HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg := fun x => (weakEquivalences C).comp_mem _ _ (hf x) (hg x)
  of_postcomp f g hg hfg := fun x =>
    (weakEquivalences C).of_postcomp (f.app x) (g.app x) (hg x) (hfg x)
  of_precomp f g hf hfg := fun x =>
    (weakEquivalences C).of_precomp (f.app x) (g.app x) (hf x) (hfg x)

instance : (cofibrations (ReedyDiagram r C)).IsStableUnderRetracts :=
  reedyCof_isStableUnderRetracts (r := r) (C := C)
instance : (fibrations (ReedyDiagram r C)).IsStableUnderRetracts :=
  reedyFib_isStableUnderRetracts (r := r) (C := C)
instance : (weakEquivalences (ReedyDiagram r C)).IsStableUnderRetracts :=
  reedyW_isStableUnderRetracts (R := R) (C := C)

instance : HasFactorization (cofibrations (ReedyDiagram r C)) (trivialFibrations (ReedyDiagram r C)) where
  nonempty_mapFactorizationData {F G} f := by
    obtain ⟨H, i, p, fac, hi, hp⟩ := exists_reedyFactorization r (cofibrations C) (trivialFibrations C)
      (factorizationData (cofibrations C) (trivialFibrations C)) (F := F) (G := G) f
    exact ⟨{ Z := H, i := i, p := p, fac := fac, hi := hi, hp := (reedyTrivFib_iff r p).2 hp }⟩

instance : HasFactorization (trivialCofibrations (ReedyDiagram r C)) (fibrations (ReedyDiagram r C)) where
  nonempty_mapFactorizationData {F G} f := by
    obtain ⟨H, i, p, fac, hi, hp⟩ := exists_reedyFactorization r (trivialCofibrations C) (fibrations C)
      (factorizationData (trivialCofibrations C) (fibrations C)) (F := F) (G := G) f
    exact ⟨{ Z := H, i := i, p := p, fac := fac, hi := (reedyTrivCof_iff r i).2 hi, hp := hp }⟩

instance : IsWeakFactorizationSystem (cofibrations (ReedyDiagram r C))
    (trivialFibrations (ReedyDiagram r C)) :=
  IsWeakFactorizationSystem.mk' _ _ fun {_ _ _ _} i p hi hp =>
    hasLiftingProperty_reedyCof_reedyTrivFib r (F := _) (G := _) i p hi hp

instance : IsWeakFactorizationSystem (trivialCofibrations (ReedyDiagram r C))
    (fibrations (ReedyDiagram r C)) :=
  IsWeakFactorizationSystem.mk' _ _ fun {_ _ _ _} i p hi hp =>
    hasLiftingProperty_reedyTrivCof_reedyFib r (F := _) (G := _) i p hi hp

/-- **The ordinary Reedy model structure** on `R ⥤ C`: objectwise weak equivalences, cofibrations
detected by relative latching maps, fibrations detected by relative matching maps. -/
instance reedyModelCategory : ModelCategory (ReedyDiagram r C) := ModelCategory.mk' _

end Reedy

end StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization
