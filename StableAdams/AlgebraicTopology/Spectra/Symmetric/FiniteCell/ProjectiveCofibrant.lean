module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FiniteCell.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

namespace StableAdams.FiniteCellSpectra
noncomputable section

theorem FiniteStage.projectiveCofibrant {E : SymmetricSpectrum} (s : FiniteStage E) :
    genI.rlp.llp (initial.to E) := by
  induction s with
  | nil =>
    have h : initial.to (⊥_ SymmetricSpectrum) = 𝟙 _ := initial.hom_ext _ _
    rw [h]
    exact MorphismProperty.llp_of_isIso _ _
  | cell s p a ih =>
    have h : genI.rlp.llp (pushout.inr (arrI p) a) :=
      genI.rlp.llp.pushout_inr _ _
        (MorphismProperty.le_llp_rlp genI _ (MorphismProperty.ofHoms.mk p))
    convert genI.rlp.llp.comp_mem _ _ ih h using 1
    exact initial.hom_ext _ _
  | iso s e ih =>
    convert genI.rlp.llp.comp_mem _ _ ih
      (MorphismProperty.llp_of_isIso _ e.hom) using 1
    exact initial.hom_ext _ _

end
end StableAdams.FiniteCellSpectra
