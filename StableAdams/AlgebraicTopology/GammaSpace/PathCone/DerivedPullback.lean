module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.ModelStructure
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.TrivialClassIdentification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Objectwise evaluation of BF fibrations

In the reduced Γ BF model:

* `evalS S : GammaSpace ⥤ PtSSet`: evaluation of reduced Γ-diagrams at `S` (`evalS_map`);
* `fibration_app`: a BF fibration is an objectwise fibration of pointed simplicial sets.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory Opposite Simplicial MonoidalCategory HomotopicalAlgebra
  MorphismProperty

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.BFReal

open StableAdams.SectionedFibrationClassification.BFGamma PtSSet

attribute [local instance] bfModel

/-! ### Pointwise evaluation -/

/-- Evaluation of reduced Γ-diagrams at `S`. -/
abbrev evalS (S : FinPt) : GammaSpace.{u} ⥤ PtSSet.{u} :=
  (IsReduced.{u}).ι ⋙ (evaluation FinPt PtSSet.{u}).obj S

lemma evalS_map {A B : GammaSpace.{u}} (φ : A ⟶ B) (S : FinPt) : (evalS S).map φ = φ.hom.app S := rfl

/-! ### The pointed model, objectwise -/

section Pointed

attribute [local instance] PointedSimplicialSetModel.PointedModel.modelCategory

/-- BF fibrations are objectwise fibrations of pointed simplicial sets. -/
lemma fibration_app {A B : GammaSpace.{u}} (φ : A ⟶ B) [Fibration φ] (S : FinPt) :
    Fibration (φ.hom.app S) :=
  (fibration_iff _).2 (bf_gamma_trivial_relative_class_identification.2.2.2 φ
    ((fibration_iff φ).1 inferInstance) S)

variable {X Y Z : GammaSpace.{u}} [IsFibrant X] [IsFibrant Y] [IsFibrant Z] (f : X ⟶ Z)
  (g : Y ⟶ Z) (S : FinPt)

instance : ProperModelDerivedPullback.IsRightProper PtSSet.{u} := PointedSimplicialSetModel.PointedModel.isRightProper

end Pointed

end StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.BFReal
