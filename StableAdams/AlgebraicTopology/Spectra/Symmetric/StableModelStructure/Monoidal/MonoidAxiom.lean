module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MonoidAxiom.Stable
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.StableFibrationComparison
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.PushoutProductAxiom
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The stable model structure is a monoidal model category satisfying the monoid axiom

`StableAdams.SymmetricMonoidalLocalization.StableMonoid` proves the monoid axiom for the class
`monoidJ` of maps isomorphic to `X ◁ g` with `g` a `J`-cofibration and `X` arbitrary
(`smashClass_J`). The trivial cofibrations of `stableModelStructure` are exactly the
`J`-cofibrations, so this is the monoid axiom *of the model structure itself*:

* **`stable_monoid_axiom`**: transfinite compositions of cobase changes of maps `X ◁ g`, `g` a
  trivial cofibration and `X` arbitrary, are weak equivalences;
* **`stable_monoidal_model`**: the pushout-product axiom with cofibrant unit together with the
  monoid axiom, for `stableModelStructure`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonoidalCategory.Arrow

universe w

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SymmetricMonoidalLocalization.StableMonoid

noncomputable section

/-- The maps isomorphic to `X ◁ g` for an arbitrary `X` and `g` in a class `P`. -/
def smashClass (P : MorphismProperty SymmetricSpectrum) : MorphismProperty SymmetricSpectrum :=
  fun _ _ h => ∃ (X A B : SymmetricSpectrum) (g : A ⟶ B), P g ∧
    Nonempty (CategoryTheory.Arrow.mk h ≅ CategoryTheory.Arrow.mk (X ◁ g))

lemma smashClass_J : smashClass J.rlp.llp = monoidJ := rfl

/-- **The monoid axiom for the stable model structure.** -/
theorem stable_monoid_axiom :
    letI := stableModelStructure
    ((smashClass (trivialCofibrations SymmetricSpectrum)).pushouts).transfiniteCompositions.{w} ≤
      weakEquivalences SymmetricSpectrum := by
  let _ := stableModelStructure
  have hTC : trivialCofibrations SymmetricSpectrum = J.rlp.llp := llp_rlp_genJ_eq'.symm
  rw [hTC, smashClass_J]
  exact monoid_axiom_J.{w}

/-- **The stable model is a monoidal model category satisfying the monoid axiom.** -/
theorem stable_monoidal_model :
    letI := stableModelStructure
    ((∀ {A B K L : SymmetricSpectrum} (f : A ⟶ B) (g : K ⟶ L),
      cofibrations SymmetricSpectrum f → cofibrations SymmetricSpectrum g →
        cofibrations SymmetricSpectrum
          ((pushoutProduct.obj (CategoryTheory.Arrow.mk f)).obj (CategoryTheory.Arrow.mk g)).hom ∧
        (trivialCofibrations SymmetricSpectrum f ∨ trivialCofibrations SymmetricSpectrum g →
          trivialCofibrations SymmetricSpectrum
            ((pushoutProduct.obj (CategoryTheory.Arrow.mk f)).obj
              (CategoryTheory.Arrow.mk g)).hom)) ∧
      IsCofibrant (𝟙_ SymmetricSpectrum)) ∧
    ((smashClass (trivialCofibrations SymmetricSpectrum)).pushouts).transfiniteCompositions.{w} ≤
      weakEquivalences SymmetricSpectrum :=
  ⟨stable_pushoutProduct_axiom, stable_monoid_axiom.{w}⟩

end

end StableAdams.ConnectiveComplexKTheory.SymStab
