module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.StableFibrationComparison
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.StablePushoutProduct
import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.FreeCofibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The pushout-product axiom for the stable and central model structures

The stable trivial cofibrations of `stableModelStructure` are exactly the `J`-cofibrations
(`llp_rlp_genJ_eq'`), and those of `centralModelStructure p` the `J_p`-cofibrations
(`llp_rlp_genJp_eq'`). Hence the pushout-product statements for `J` and `J_p` give:

* **`stable_pushoutProduct_axiom`**: for `stableModelStructure`, the smash pushout product of two
  cofibrations is a cofibration, a trivial cofibration if either factor is, and `𝕊` is cofibrant;
* **`central_pushoutProduct_axiom`**: the same for `centralModelStructure p`.

The monoid axiom (smashing stable trivial cofibrations with arbitrary objects and closing under pushouts
and transfinite composition) is not claimed here; see `stable_monoid_axiom`.
-/

open CategoryTheory MonoidalCategory Limits MorphismProperty HomotopicalAlgebra MonoidalCategory.Arrow

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

/-- The unit is projectively cofibrant (the cofibrations of the stable and central structures). -/
theorem unit_cof : genI.rlp.llp (initial.to (𝟙_ SymmetricSpectrum)) := by
  let _ := projLevelModel
  have h := unit_isCofibrant
  rw [isCofibrant_iff, HomotopicalAlgebra.cofibration_iff] at h
  exact h

/-- **The stable model structure satisfies the pushout-product axiom** for `∧ = ⊗_𝕊`. -/
theorem stable_pushoutProduct_axiom :
    letI := stableModelStructure
    (∀ {A B K L : SymmetricSpectrum} (f : A ⟶ B) (g : K ⟶ L),
      cofibrations SymmetricSpectrum f → cofibrations SymmetricSpectrum g →
        cofibrations SymmetricSpectrum
          ((pushoutProduct.obj (CategoryTheory.Arrow.mk f)).obj (CategoryTheory.Arrow.mk g)).hom ∧
        (trivialCofibrations SymmetricSpectrum f ∨ trivialCofibrations SymmetricSpectrum g →
          trivialCofibrations SymmetricSpectrum
            ((pushoutProduct.obj (CategoryTheory.Arrow.mk f)).obj
              (CategoryTheory.Arrow.mk g)).hom)) ∧
    IsCofibrant (𝟙_ SymmetricSpectrum) := by
  let _ := stableModelStructure
  have hTC : trivialCofibrations SymmetricSpectrum = J.rlp.llp := llp_rlp_genJ_eq'.symm
  refine ⟨fun f g hf hg => ⟨pp_llp_genI f g hf hg, fun h => ?_⟩, ?_⟩
  · rw [hTC] at h ⊢
    rcases h with h | h
    · exact pp_llp_genJ_left f g h hg
    · exact pp_llp_genJ f g hf h
  · rw [isCofibrant_iff, HomotopicalAlgebra.cofibration_iff]
    exact unit_cof

/-- **The central model structure satisfies the pushout-product axiom** for `∧ = ⊗_𝕊`. -/
theorem central_pushoutProduct_axiom (p : ℕ) :
    letI := centralModelStructure p
    (∀ {A B K L : SymmetricSpectrum} (f : A ⟶ B) (g : K ⟶ L),
      cofibrations SymmetricSpectrum f → cofibrations SymmetricSpectrum g →
        cofibrations SymmetricSpectrum
          ((pushoutProduct.obj (CategoryTheory.Arrow.mk f)).obj (CategoryTheory.Arrow.mk g)).hom ∧
        (trivialCofibrations SymmetricSpectrum f ∨ trivialCofibrations SymmetricSpectrum g →
          trivialCofibrations SymmetricSpectrum
            ((pushoutProduct.obj (CategoryTheory.Arrow.mk f)).obj
              (CategoryTheory.Arrow.mk g)).hom)) ∧
    IsCofibrant (𝟙_ SymmetricSpectrum) := by
  let _ := centralModelStructure p
  have hTC : trivialCofibrations SymmetricSpectrum = (Jp p).rlp.llp := (llp_rlp_genJp_eq' p).symm
  refine ⟨fun f g hf hg => ⟨pp_llp_genI f g hf hg, fun h => ?_⟩, ?_⟩
  · rw [hTC] at h ⊢
    rcases h with h | h
    · exact pp_llp_genJp_left p f g h hg
    · exact pp_llp_genJp p f g hf h
  · rw [isCofibrant_iff, HomotopicalAlgebra.cofibration_iff]
    exact unit_cof

end

end StableAdams.ConnectiveComplexKTheory.SymStab
