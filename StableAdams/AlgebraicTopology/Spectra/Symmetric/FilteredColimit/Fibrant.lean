module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Filtered colimits of fibrant symmetric spectra

For a small filtered category `K`:

* `rlp_terminal_colimit_of_fp`: for a class `P` of maps with finitely presentable sources,
  filtered colimits of `P`-injective objects (`X ⟶ *`) are `P`-injective;
* **`colimit_levelKan_omega`**: a filtered colimit of level-Kan `Ω`-spectra is a level-Kan
  `Ω`-spectrum.

The generators `J` have finitely presentable sources and targets (`genJ_isFinitelyPresentable`).
-/

open CategoryTheory Limits MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {K : Type} [SmallCategory K] [IsFiltered K]

local instance : IsCardinalFiltered K Cardinal.aleph0.{0} :=
  (isCardinalFiltered_aleph0_iff K).2 inferInstance

/-- Filtered colimits of `P`-injective objects, for `P` with finitely presentable sources. -/
theorem rlp_terminal_colimit_of_fp (P : MorphismProperty SymmetricSpectrum)
    (hP : ∀ {X Y : SymmetricSpectrum} {f : X ⟶ Y}, P f → IsFinitelyPresentable.{0} X)
    (D : K ⥤ SymmetricSpectrum) (hD : ∀ k, P.rlp (terminal.from (D.obj k))) :
    P.rlp (terminal.from (colimit D)) := by
  intro X Y i hi
  have : IsFinitelyPresentable.{0} X := hP hi
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨k, t', ht'⟩ := IsCardinalPresentable.exists_hom_of_isColimit
    Cardinal.aleph0 (colimit.isColimit D) t
  change t' ≫ colimit.ι D k = t at ht'
  have sq₂ : CommSq t' i (terminal.from (D.obj k)) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
  have := (hD k _ hi).sq_hasLift sq₂
  refine ⟨⟨{ l := sq₂.lift ≫ colimit.ι D k, fac_left := ?_, fac_right := terminal.hom_ext _ _ }⟩⟩
  rw [← Category.assoc, sq₂.fac_left, ht']

/-- **A filtered colimit of level-Kan `Ω`-spectra is a level-Kan `Ω`-spectrum.** -/
theorem colimit_levelKan_omega (D : K ⥤ SymmetricSpectrum)
    (hD : ∀ k, IsLevelKan (D.obj k) ∧ IsOmegaSpectrum (D.obj k)) :
    IsLevelKan (colimit D) ∧ IsOmegaSpectrum (colimit D) :=
  (rlp_genJ_terminal_iff_omega _).1 (rlp_terminal_colimit_of_fp J
    (fun hf => (genJ_isFinitelyPresentable hf).1) D fun k => (rlp_genJ_terminal_iff_omega _).2 (hD k))

end

end StableAdams.ConnectiveComplexKTheory.SymStab
