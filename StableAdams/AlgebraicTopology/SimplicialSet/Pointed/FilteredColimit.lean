module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Limits
public import Mathlib.CategoryTheory.Limits.Filtered
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Filtered colimits of pointed simplicial sets

For the actual degreewise pointed
colimits in `PtSSet = SimplicialObject Pointed`:

* `pointed_colim_preservesLimitsOfShape`, `ptSSet_colim_preservesLimitsOfShape`: for every small
  filtered `K` and finite `J`, `colim : (K ⥤ PtSSet) ⥤ PtSSet` preserves `J`-limits, i.e. filtered
  colimits commute with finite limits;
* the underlying simplicial set functor `PtSSet.toSSet` preserves filtered colimits.
-/

open CategoryTheory Limits Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel

open PointedLim

/-! ### The forgetful functor of pointed types -/

/-- `forget Pointed` is the underlying functor of `Under PUnit` along `toUnder`. -/
def forgetIsoForgetUnder : forget Pointed.{u} ≅ forgetUnder.{u} :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

instance : PreservesLimits forgetUnder.{u} := inferInstance

instance : PreservesLimits (forget Pointed.{u}) :=
  preservesLimits_of_natIso forgetIsoForgetUnder.symm

instance (K : Type) [SmallCategory K] [IsFiltered K] :
    PreservesColimitsOfShape K forgetUnder.{u} := by
  have : IsConnected K := IsFiltered.isConnected K
  infer_instance

instance (K : Type) [SmallCategory K] [IsFiltered K] :
    PreservesColimitsOfShape K (forget Pointed.{u}) :=
  preservesColimitsOfShape_of_natIso forgetIsoForgetUnder.symm

instance : (forget Pointed.{u}).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    have hb : Function.Bijective f.toFun := (isIso_iff_bijective _).1 hf
    obtain ⟨g, hg1, hg2⟩ := Function.bijective_iff_has_inverse.1 hb
    refine ⟨⟨⟨g, ?_⟩, ?_, ?_⟩⟩
    · rw [← f.map_point]; exact hg1 _
    · ext x; exact hg1 x
    · ext y; exact hg2 y

/-! ### Filtered colimits commute with finite limits -/

attribute [local instance] reflectsLimitsOfShape_of_reflectsIsomorphisms

instance pointed_colim_preservesLimitsOfShape (K : Type) [SmallCategory K] [IsFiltered K]
    (J : Type) [SmallCategory J] [FinCategory J] :
    PreservesLimitsOfShape J (colim : (K ⥤ Pointed.{u}) ⥤ _) :=
  filtered_colim_preservesFiniteLimits

instance ptSSet_colim_preservesLimitsOfShape (K : Type) [SmallCategory K] [IsFiltered K]
    (J : Type) [SmallCategory J] [FinCategory J] :
    PreservesLimitsOfShape J (colim : (K ⥤ PtSSet.{u}) ⥤ _) :=
  inferInstanceAs (PreservesLimitsOfShape J (colim : (K ⥤ SimplexCategoryᵒᵖ ⥤ Pointed.{u}) ⥤ _))

/-! ### Underlying simplicial sets -/

instance (K : Type) [SmallCategory K] [IsFiltered K] :
    PreservesColimitsOfShape K PtSSet.toSSet.{u} := by
  change PreservesColimitsOfShape K ((Functor.whiskeringRight _ _ _).obj PtSSet.forgetPt)
  have : PreservesColimitsOfShape K PtSSet.forgetPt.{u} :=
    preservesColimitsOfShape_of_natIso (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl) :
      forget Pointed.{u} ≅ PtSSet.forgetPt)
  infer_instance

end StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel
