module

public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import StableAdams.AlgebraicTopology.GammaSpace.Basic
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Small limits and colimits of reduced Γ-diagrams

Record `bf-strict-reduced-gamma-model` (first sentence of its proof): limits and colimits of
reduced pointed diagrams are pointwise. A pointed simplicial set all of whose levels are
subsingletons is both initial and terminal (the zero object); limits and colimits of zero objects
are zero objects, including the empty cases. Hence reduction is closed under all small limits and
colimits, the inclusion `GammaSpace ⥤ (𝓕 ⥤ PtSSet)` creates them, and they are computed
objectwise.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

universe w w' u

namespace StableAdams.SectionedFibrationClassification.BFGamma

/-- A pointed simplicial set with subsingleton levels is initial. -/
def isInitialOfSubsingleton (X : PtSSet.{u}) (h : ∀ K, Subsingleton (X.obj K)) : IsInitial X :=
  IsInitial.ofUniqueHom
    (fun Y => { app := fun K => ⟨fun _ => (Y.obj K).point, rfl⟩
                naturality := fun K L θ => Pointed.Hom.ext (funext fun _ =>
                  ((Y.map θ).map_point).symm) })
    (fun Y f => NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x => by
      have : x = (X.obj K).point := Subsingleton.elim _ _
      subst this
      exact (f.app K).map_point)))

/-- A pointed simplicial set with subsingleton levels is terminal. -/
def isTerminalOfSubsingleton (X : PtSSet.{u}) (h : ∀ K, Subsingleton (X.obj K)) :
    IsTerminal X :=
  IsTerminal.ofUniqueHom
    (fun Y => { app := fun K => ⟨fun _ => (X.obj K).point, rfl⟩
                naturality := fun K L θ => Pointed.Hom.ext (funext fun _ =>
                  Subsingleton.elim _ _) })
    (fun Y f => NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun _ =>
      Subsingleton.elim _ _)))

lemma subsingleton_of_isInitial {X : PtSSet.{u}} (h : IsInitial X) (K : SimplexCategoryᵒᵖ) :
    Subsingleton (X.obj K) := by
  have := PointedSimplicialSetModel.PointedModel.isInitialPtPt.{u}
  have : Subsingleton ((PointedSimplicialSetModel.PointedModel.ptPt.{u}).obj K) := inferInstanceAs (Subsingleton PUnit)
  exact subsingleton_of_iso (h.uniqueUpToIso PointedSimplicialSetModel.PointedModel.isInitialPtPt) K

lemma subsingleton_of_isTerminal {X : PtSSet.{u}} (h : IsTerminal X) (K : SimplexCategoryᵒᵖ) :
    Subsingleton (X.obj K) := by
  have : Subsingleton ((PointedSimplicialSetModel.PointedModel.ptPt.{u}).obj K) := inferInstanceAs (Subsingleton PUnit)
  exact subsingleton_of_iso (h.uniqueUpToIso isTerminalPtPt) K

/-- A colimit of initial objects is initial. -/
def isInitialOfIsColimit {C : Type*} [Category C] {J : Type*} [Category J] {F : J ⥤ C}
    {c : Cocone F} (hc : IsColimit c) (h : ∀ j, IsInitial (F.obj j)) : IsInitial c.pt :=
  IsInitial.ofUniqueHom
    (fun Y => hc.desc ⟨Y, { app := fun j => (h j).to Y
                            naturality := fun _ _ _ => (h _).hom_ext _ _ }⟩)
    (fun Y m => hc.hom_ext fun j => (h j).hom_ext _ _)

/-- A limit of terminal objects is terminal. -/
def isTerminalOfIsLimit {C : Type*} [Category C] {J : Type*} [Category J] {F : J ⥤ C}
    {c : Cone F} (hc : IsLimit c) (h : ∀ j, IsTerminal (F.obj j)) : IsTerminal c.pt :=
  IsTerminal.ofUniqueHom
    (fun Y => hc.lift ⟨Y, { app := fun j => (h j).from Y
                            naturality := fun _ _ _ => (h _).hom_ext _ _ }⟩)
    (fun Y m => hc.hom_ext fun j => (h j).hom_ext _ _)

instance isReduced_isClosedUnderColimitsOfShape (J : Type w) [Category.{w'} J] :
    (StableAdams.GammaSpaceHomotopyTheory.IsReduced.{u}).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p⟩ K
    have hc := isColimitOfPreserves ((evaluation FinPt PtSSet.{u}).obj (FinPt.of 0)) p.isColimit
    exact subsingleton_of_isInitial (isInitialOfIsColimit hc fun j =>
      isInitialOfSubsingleton _ (p.prop_diag_obj j)) K

instance isReduced_isClosedUnderLimitsOfShape (J : Type w) [Category.{w'} J] :
    (StableAdams.GammaSpaceHomotopyTheory.IsReduced.{u}).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨p⟩ K
    have hc := isLimitOfPreserves ((evaluation FinPt PtSSet.{u}).obj (FinPt.of 0)) p.isLimit
    exact subsingleton_of_isTerminal (isTerminalOfIsLimit hc fun j =>
      isTerminalOfSubsingleton _ (p.prop_diag_obj j)) K

/-- **All small colimits** of reduced Γ-diagrams (in the stipulated universe). -/
instance gammaSpace_hasColimits : HasColimits GammaSpace.{u} where
  has_colimits_of_shape _ _ := inferInstance

/-- **All small limits** of reduced Γ-diagrams. -/
instance gammaSpace_hasLimits : HasLimits GammaSpace.{u} where
  has_limits_of_shape _ _ := inferInstance

/-- Colimits are computed in `𝓕 ⥤ PtSSet` (hence objectwise). -/
instance gammaSpace_ι_preservesColimits : PreservesColimits (StableAdams.GammaSpaceHomotopyTheory.IsReduced.{u}).ι where
  preservesColimitsOfShape := inferInstance

/-- Limits are computed in `𝓕 ⥤ PtSSet` (hence objectwise). -/
instance gammaSpace_ι_preservesLimits : PreservesLimits (StableAdams.GammaSpaceHomotopyTheory.IsReduced.{u}).ι where
  preservesLimitsOfShape := inferInstance

end StableAdams.SectionedFibrationClassification.BFGamma
