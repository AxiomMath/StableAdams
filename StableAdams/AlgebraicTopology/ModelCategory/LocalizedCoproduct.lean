module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.StableFibrationComparison
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.Cofibrant
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coproducts of cofibrant objects

* `isCofibrant_sigma`: in any model category, coproducts of cofibrant objects are cofibrant;
* `isCofibrant_of_isCof`: for symmetric spectra with the model structure `stableModelStructure`,
  the projectively cofibrant spectra `IsCof` are cofibrant objects.
-/

open CategoryTheory Limits HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification.CWedge.Model

section Generic

variable {C : Type*} [Category C] [ModelCategory C]

/-- **Coproducts of cofibrant objects are cofibrant.** -/
lemma isCofibrant_sigma {ι : Type*} (X : ι → C) [HasCoproduct X] [∀ i, IsCofibrant (X i)] :
    IsCofibrant (∐ X) := by
  rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp]
  intro A B p hp
  have : Fibration p := (fibration_iff p).2 hp.1
  have : WeakEquivalence p := (weakEquivalence_iff p).2 hp.2
  have hsq : ∀ i (b : ∐ X ⟶ B), CommSq (initial.to A) (initial.to (X i)) p (Sigma.ι X i ≫ b) :=
    fun i b => ⟨initial.hom_ext _ _⟩
  refine ⟨fun {t b} sq => ⟨⟨CommSq.LiftStruct.mk (Sigma.desc (fun i => (hsq i b).lift)) (initial.hom_ext _ _)
    (Sigma.hom_ext _ _ (fun i => ?_))⟩⟩⟩
  rw [← Category.assoc, Sigma.ι_desc, (hsq i b).fac_right]

variable {H : Type*} [Category H] (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]

end Generic

section Symmetric

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
  StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

attribute [local instance] stableModelStructure

theorem isCofibrant_of_isCof {X : SymmetricSpectrum} (h : IsCof X) : IsCofibrant X := by
  rw [isCofibrant_iff, cofibration_iff]
  exact h

end Symmetric

end StableAdams.SectionedFibrationClassification.CWedge.Model
