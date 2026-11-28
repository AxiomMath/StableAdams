module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.Generators
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LevelwiseLimits
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Generators.TrivialCofibrations

@[expose] public section

open CategoryTheory Limits Opposite Simplicial
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.SymSp

namespace StableAdams.FiniteCellSpectra

attribute [local instance] Cardinal.fact_isRegular_aleph0

inductive FiniteStage : SymmetricSpectrum → Type 1 where
| nil : FiniteStage (⊥_ SymmetricSpectrum)
| cell {E : SymmetricSpectrum} (s : FiniteStage E) (p : ℕ × ℕ) (a : (Arrow.mk (arrI p)).left ⟶ E) : FiniteStage (pushout (arrI p) a)
| iso {E F : SymmetricSpectrum} (s : FiniteStage E) (e : E ≅ F) : FiniteStage F

theorem initial_isFinitelyPresentable :
    IsFinitelyPresentable.{0} (⊥_ SymmetricSpectrum) := by
  refine IsCardinalPresentable.mk fun J _ _ F c hc => ?_
  have := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{0}
  refine ⟨fun g => ?_, fun j f g h => ?_⟩
  · exact ⟨Classical.choice (IsFiltered.nonempty (C := J)), initial.to _, initial.hom_ext _ _⟩
  · exact ⟨j, 𝟙 j, initial.hom_ext _ _⟩

theorem FiniteStage.isFinitelyPresentable {E : SymmetricSpectrum} (s : FiniteStage E) :
    IsFinitelyPresentable.{0} E := by
  induction s with
| nil => exact initial_isFinitelyPresentable
| cell s p a ih =>
    have := ih
    have := (genI_isFinitelyPresentable (MorphismProperty.ofHoms.mk p)).1
    have := (genI_isFinitelyPresentable (MorphismProperty.ofHoms.mk p)).2
    exact isFinitelyPresentable_of_isPushout (IsPushout.of_hasPushout (arrI p) a)
| iso s e ih =>
    have := ih
    exact isCardinalPresentable_of_iso e _

section Filtered

variable {J : Type} [SmallCategory J] [IsFiltered J]
  {D : J ⥤ SymmetricSpectrum} {c : Cocone D} (hc : IsColimit c)

local instance : IsCardinalFiltered J Cardinal.aleph0.{0} :=
  (isCardinalFiltered_aleph0_iff J).2 inferInstance

include hc

theorem FiniteStage.factor {E : SymmetricSpectrum} (s : FiniteStage E) (f : E ⟶ c.pt) :
    ∃ (j : J) (g : E ⟶ D.obj j), g ≫ c.ι.app j = f := by
  have := s.isFinitelyPresentable
  exact IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0 hc f

theorem attaching_map_factor (p : ℕ × ℕ)
    (f : (freeSpectrum p.1).obj (plus.obj (∂Δ[p.2] : SSet)) ⟶ c.pt) :
    ∃ (j : J) (g : (freeSpectrum p.1).obj (plus.obj (∂Δ[p.2] : SSet)) ⟶ D.obj j),
      g ≫ c.ι.app j = f := by
  have := (genI_isFinitelyPresentable (MorphismProperty.ofHoms.mk p)).1
  exact IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0 hc f

end Filtered
end StableAdams.FiniteCellSpectra
