module

public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.ForgettingNaturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.DiagramPostcomposition
import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.Functoriality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Input naturality of coefficient forgetting on rigid values

* `ptMap`: the map of a coefficient space to the point;
* **`forget_post`**, **`forgetNat_post`**: coefficient forgetting `J^±` is natural in the input
  sectioned fibration, `J^±_B ∘ B(f) = J^±_A`.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.ConnectiveComplexKTheory.ForwardMay
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.BlockQuotientDescent StableAdams.PrincipalizationUnitCorrection StableAdams.PrincipalizationPushforward
open StableAdams.MaySectionCocycle StableAdams.SectionedFibrationClassification.CBar.KCK

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

section Gamma

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) (hA : StableAdams.SectionedSmashFibration.SectionedGammaSpace.IsSectioned X A)
  {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)

/-- The point coefficient map. -/
def ptMap (Y : Type u) [TopologicalSpace Y] : C(Y, PUnit.{u + 1}) := ⟨fun _ => PUnit.unit, continuous_const⟩

end Gamma

section Input

variable {X : SmashPow.PtSSet.{u}} {A B : Sectioned X} (f : A ⟶ B) {m : ℕ} (I : Vec m)

/-- **Coefficient forgetting is natural in the input sectioned fibration.** -/
theorem forget_post (U : RS m) :
    KCorrK.comp (forgetRig X I (β' := pointAction (LabCoordT (PB X) (mayGrade I))) (ptMap (PE (factors X I) (sections B.underlying.X m I))) (fun _ _ => rfl) U)
        (rigPost f I U) =
      forgetRig X I (β' := pointAction (LabCoordT (PB X) (mayGrade I))) (ptMap (PE (factors X I) (sections A.underlying.X m I))) (fun _ _ => rfl) U :=
  kcorrK_ext rfl rfl rfl

theorem forgetNat_post :
    rigidPostNat f I ≫ actualForgetNat X I B.underlying = actualForgetNat X I A.underlying := by
  ext S : 2
  change (rigPost f I S).functor.singNerveMap ≫
      (forgetRig X I (β' := pointAction (LabCoordT (PB X) (mayGrade I))) (ptMap (PE (factors X I) (sections B.underlying.X m I))) (fun _ _ => rfl) S).functor.singNerveMap =
    (forgetRig X I (β' := pointAction (LabCoordT (PB X) (mayGrade I))) (ptMap (PE (factors X I) (sections A.underlying.X m I))) (fun _ _ => rfl) S).functor.singNerveMap
  rw [← KCorrK.singNerveMap_comp_corr, forget_post]

end Input

end StableAdams.SectionedFibrationClassification.CBar
