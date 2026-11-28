module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import StableAdams.AlgebraicTopology.ModelCategory.ParallelPair
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.ModelStructure
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.LocalizationAxioms
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty StableAdams.GammaSpaceHomotopyTheory
open WalkingParallelPair WalkingParallelPairHom
open StableAdams.ArithmeticFractureSquare.ParallelPairModel
open scoped StableAdams.ArithmeticFractureSquare.ParallelPairModel

universe u v
noncomputable section

namespace StableAdams.HomotopyCoequalizerCylinder

section General

variable {C : Type u} [Category.{v} C] [ModelCategory C]

theorem cofibrant_pairArrow (X : WalkingParallelPair ⥤ C) [IsCofibrant X] :
    Cofibration (pairArrow X) := by
  let A := ⊥_ (WalkingParallelPair ⥤ C)
  let i : A ⟶ X := initial.to X
  have h0 : IsInitial (A.obj zero) :=
    IsInitial.isInitialObj ((evaluation WalkingParallelPair C).obj zero) _ initialIsInitial
  have h1 : IsInitial (A.obj one) :=
    IsInitial.isInitialObj ((evaluation WalkingParallelPair C).obj one) _ initialIsInitial
  have hh : IsInitial (A.obj zero ⨿ A.obj zero) :=
    IsInitial.ofUniqueHom (fun Y ↦ coprod.desc (h0.to Y) (h0.to Y)) (fun Y f ↦ by
      apply coprod.hom_ext <;> exact h0.hom_ext _ _)
  haveI : IsIso (pairArrow A) := isIso_of_isInitial hh h1 _
  haveI : Cofibration i := inferInstanceAs (Cofibration (initial.to X))
  haveI : Cofibration (relArrow i) := (pairCofibration_iff i).1 inferInstance |>.2
  haveI : IsIso (pushout.inr (pairArrow A)
      (coprod.map (i.app zero) (i.app zero))) := inferInstance
  rw [← inr_relArrow i]
  infer_instance

end General

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel

abbrev Stable : Type (u + 1) := TwoSidedNerveBarComparison.QLocalModel.QLoc StablePushoutMayerVietoris.stableData.{u}
attribute [local instance] SequentialStableModelStructure.stableModelCategory

end StableAdams.HomotopyCoequalizerCylinder
