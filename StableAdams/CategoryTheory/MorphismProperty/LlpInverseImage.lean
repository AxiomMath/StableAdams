module

public import Mathlib.CategoryTheory.SmallObject.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Inverse images of left lifting classes along colimit-preserving functors

If `F : C ⥤ D` preserves colimits and `W` is a class of maps of `D`, then
`W.llp.inverseImage F` is stable under retracts, cobase change, coproducts and transfinite
compositions. Consequently, for a family `S` admitting the small object argument,
`S ≤ W.llp.inverseImage F` implies `S.rlp.llp ≤ W.llp.inverseImage F` (`llp_rlp_le`): every
`S`-cofibration is sent by `F` into `W.llp`.
-/

open CategoryTheory Limits MorphismProperty

namespace StableAdams.SectionedFibrationClassification.SymSp.LlpInv

universe w v v' u u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
  (W : MorphismProperty D)

instance isStableUnderRetracts : (W.llp.inverseImage F).IsStableUnderRetracts where
  of_retract h hf := W.llp.of_retract (h.map F) hf

instance isStableUnderCobaseChange [PreservesColimitsOfShape WalkingSpan F] :
    (W.llp.inverseImage F).IsStableUnderCobaseChange where
  of_isPushout h hf := W.llp.of_isPushout (h.map F) hf

lemma isStableUnderColimitsOfShape (J : Type*) [Category J] [PreservesColimitsOfShape J F]
    [W.llp.IsStableUnderColimitsOfShape J] :
    (W.llp.inverseImage F).IsStableUnderColimitsOfShape J := by
  constructor
  intro X₁ X₂ c₁ c₂ h₁ h₂ f hf φ hφ
  exact MorphismProperty.IsStableUnderColimitsOfShape.condition (W := W.llp)
    (X₁ ⋙ F) (X₂ ⋙ F) _ _ (isColimitOfPreserves F h₁) (isColimitOfPreserves F h₂)
    (Functor.whiskerRight f F) (fun j => hf j) (F.map φ) (fun j => by
      change F.map (c₁.ι.app j) ≫ F.map φ = F.map (f.app j) ≫ F.map (c₂.ι.app j)
      rw [← F.map_comp, ← F.map_comp, hφ])

instance isStableUnderCoproducts [PreservesColimitsOfSize.{w, w} F] :
    IsStableUnderCoproducts.{w} (W.llp.inverseImage F) where
  isStableUnderCoproductsOfShape J := isStableUnderColimitsOfShape F W (Discrete J)

instance isStableUnderTransfiniteComposition [PreservesColimitsOfSize.{w, w} F] :
    IsStableUnderTransfiniteComposition.{w} (W.llp.inverseImage F) where
  isStableUnderTransfiniteCompositionOfShape J _ _ _ _ := by
    rw [isStableUnderTransfiniteCompositionOfShape_iff]
    intro X Y f hf
    have : PreservesWellOrderContinuousOfShape J F := ⟨fun _ _ => inferInstance⟩
    exact W.llp.transfiniteCompositionsOfShape_le J _ hf.some.map.mem

/-- **`S`-cofibrations are sent into `W.llp`** by a colimit-preserving functor, as soon as the
generators are. -/
theorem llp_rlp_le [PreservesColimitsOfSize.{w, w} F] [PreservesColimitsOfShape WalkingSpan F]
    (S : MorphismProperty C)
    [HasSmallObjectArgument.{w} S] (hS : S ≤ W.llp.inverseImage F) :
    S.rlp.llp ≤ W.llp.inverseImage F := by
  rw [llp_rlp_of_hasSmallObjectArgument]
  refine (retracts_monotone ?_).trans (retracts_le _)
  refine (transfiniteCompositions_le_iff.{w}).2 ?_
  refine (pushouts_monotone ?_).trans (MorphismProperty.pushouts_le (P := W.llp.inverseImage F))
  exact (coproducts_le_iff.{w}).2 hS

end StableAdams.SectionedFibrationClassification.SymSp.LlpInv
