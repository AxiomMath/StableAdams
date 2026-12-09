module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.SetLike
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# A colimit of functors preserving `J`-colimits preserves `J`-colimits (generic)

`colimit F ≅ F.flip ⋙ colim` (`colimitIsoFlipCompColim`); `F.flip` preserves `J`-colimits by evaluation,
and `colim` is a left adjoint.
-/

open CategoryTheory Limits

namespace StableAdams.ConnectiveComplexKTheory.KQFiltered

theorem preservesColimitsOfShape_colimit {K : Type*} [Category K] {C : Type*} [Category C]
    {D : Type*} [Category D] [HasColimitsOfShape K D] (F : K ⥤ C ⥤ D) (J : Type*) [Category J]
    (h : ∀ k, PreservesColimitsOfShape J (F.obj k)) : PreservesColimitsOfShape J (colimit F) := by
  have : PreservesColimitsOfShape J F.flip :=
    preservesColimitsOfShape_of_evaluation F.flip J fun k => h k
  exact preservesColimitsOfShape_of_natIso (colimitIsoFlipCompColim F).symm

end StableAdams.ConnectiveComplexKTheory.KQFiltered
