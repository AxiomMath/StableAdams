module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalence
import Mathlib.CategoryTheory.Limits.Preserves.Over
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.FilteredColimit.WeakEquivalence
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Filtered colimits preserve level weak equivalences

For every small filtered `J` and `f : D ⟶ D'` in `J ⥤ SymmetricSpectrum`, componentwise level
weak (no level-Kan, cofibrancy or sequential hypothesis):

* **`levelW_colimMap_filtered_gen`**: `colimMap f` is level weak (levelwise, by the generic
  `KQFiltered.isWeakEquivalence_colimMap_filtered` and `map_colimMap_eq`);
* `colimMap_WJp_filtered_gen`: `colimMap f` is a `p`-local stable equivalence.
-/

open CategoryTheory Limits MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

/-- Identification of `F.map (colimMap g)` through a colimit-preserving functor, for an arbitrary index
category (generic). -/
lemma map_colimMap_eq {K : Type*} [Category K] {C : Type*} [Category C] {E : Type*} [Category E]
    (F : C ⥤ E) {Y Y' : K ⥤ C} [HasColimit Y] [HasColimit Y'] [PreservesColimit Y F]
    [PreservesColimit Y' F] [HasColimit (Y ⋙ F)] [HasColimit (Y' ⋙ F)] (g : Y ⟶ Y') :
    F.map (colimMap g) = (preservesColimitIso F Y).hom ≫ colimMap (Functor.whiskerRight g F) ≫
      (preservesColimitIso F Y').inv := by
  rw [← Iso.inv_comp_eq]
  apply colimit.hom_ext
  intro j
  rw [ι_preservesColimitIso_inv_assoc, ← F.map_comp, ι_colimMap, ι_colimMap_assoc,
    ι_preservesColimitIso_inv, F.map_comp]
  rfl

variable {J : Type} [SmallCategory J] [IsFiltered J] {D D' : J ⥤ SymmetricSpectrum} (f : D ⟶ D')

/-- **Filtered colimits preserve level weak equivalences of symmetric spectra.** -/
theorem levelW_colimMap_filtered_gen (hf : ∀ j, levelW (f.app j)) : levelW (colimMap f) := fun n => by
  have hc := StableAdams.ConnectiveComplexKTheory.KQFiltered.isWeakEquivalence_colimMap_filtered
    (Functor.whiskerRight f (levF n)) (fun j => hf j n)
  change StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((levF n).map (colimMap f))
  rw [map_colimMap_eq]
  exact (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _).comp
    (hc.comp (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _))

theorem colimMap_WJp_filtered_gen (p : ℕ) (hf : ∀ j, levelW (f.app j)) : WJp p (colimMap f) :=
  levelW_le_WJp p _ (levelW_colimMap_filtered_gen f hf)

end StableAdams.ConnectiveComplexKTheory.SymStab
