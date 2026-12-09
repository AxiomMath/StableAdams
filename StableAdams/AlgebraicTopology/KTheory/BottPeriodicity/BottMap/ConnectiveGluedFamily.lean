module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.FramedFamilyLeftImage
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.Stage
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Spectrum
public import Mathlib.Tactic.Linter.Style
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.UnitZigzag
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The level-zero unit of `kuGeom` on the framed stages

* `unitK`: the unit at level `0`, the composite `sUnitSpec₀ ≫ sGamma.nablaZeroIso ≫ oneSingIso`
  landing in `B_sing S⁻¹𝒰` (`unitK_app` on simplices);
* **`yOf_unit`**: `yOf m ≫ unitK = B frStage ≫ B(frForget ⋙ telValF)` (`unitOne_square`,
  `frStageSig_zigzag`).
-/

noncomputable section

open CategoryTheory Simplicial MonoidalCategory MonoidalClosed Limits StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory
open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.GammaSpaceHomotopyTheory ContArrowFunctor

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.BottAct

/-- The unit at level `0`, landing in `B_sing S⁻¹𝒰`. -/
def unitK : PtSSet.toSSet.obj (kuGeom.E 0) ⟶ sContPermCat.toContArrowCat.singNerve :=
  PtSSet.toSSet.map (sUnitSpec.f 0) ≫ PtSSet.toSSet.map sGamma.nablaZeroIso.hom ≫ (GammaSpaceRigidSections.oneSingIso sContPermCat).hom

theorem unitK_app {Δ : SimplexCategoryᵒᵖ} (y : (kuGeom.E 0).obj Δ) :
    unitK.app Δ y = (GammaSpaceRigidSections.oneSingIso sContPermCat).hom.app Δ (((sUnitSpec.f 0).app Δ).toFun y) := rfl

variable (m : ℕ)

theorem yOf_unit : yOf m ≫ unitK = (frStage 0 m).singNerveMap ≫ (frForget.comp telValF).singNerveMap := by
  ext Δ τ
  show (GammaSpaceRigidSections.oneSingIso sContPermCat).hom.app Δ (((sUnitSpec.f 0).app Δ).toFun ((yOf m).app Δ τ)) = _
  have h1 := congrArg (fun f => f.app Δ ((yOf m).app Δ τ)) unitOne_square
  have h2 := congrArg (fun f => f.app Δ (⟨m, τ⟩ : WSig.obj Δ)) (frStageSig_zigzag 0)
  refine h1.symm.trans (Eq.trans ?_ h2.symm)
  change (stageF 0).singNerveMap.app Δ (sigmaU.app Δ (kgeomOneIso.hom.app Δ ((yOf m).app Δ τ))) =
    (stageF 0).singNerveMap.app Δ (sigmaU.app Δ ⟨m, (actionProj (frameAction m)).singNerveMap.app Δ τ⟩)
  rw [kgeomOne_yOf]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.BottAct
