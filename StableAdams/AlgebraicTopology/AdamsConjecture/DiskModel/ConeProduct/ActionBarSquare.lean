module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.ComparisonFunctor
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.NaturalityModelMaps
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The label and object squares of `τ̃` against `N ⊂ GL`

For every section `(I, S)`:

* `mjHom_tau_fst`: on singleton labels realized label map `mjHom τ̃` is `fGAn τ̃` (`kiPt_kiHomPt`, `kcMap`);
* **`labD_mjHom`**, **`obDR_oIRealS`**: `labD ∘ mjHom τ̃ = (N ⊂ GL) ∘ labE` and `obDR ∘ oIRealS τ̃ = obER`
  (`Zigzag.oIFiber_oIHom_all`: on singleton coordinates `oIRealS` is the realized literal `τ̃`, so
  `h_D ∘ τ̃ = h_E` coordinatewise);
* `contArrowFunctor_ext` (generic); `tauFun I S`: the realized literal `τ̃` functor of rigid action categories
  (`realHomS`, whose nerve map realizes to `tauΦ`).
-/

open CategoryTheory Opposite AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ConnectiveComplexKTheory StableAdams.PolarDeformationRetraction StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.GammaBar
  StableAdams.ConnectiveComplexKTheory.Graded

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

variable {n : ℕ} (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n)

/-- On singleton labels the realized label map of `τ̃` is `fGAn τ̃`. -/
theorem mjHom_tau_fst (m : MPE I) (t : {t : Fin (n + 1) // t ≠ 0}) :
    (show ∀ s, PD.G (gradeOf (vecI I) s) from
      (show _ × _ from mjHom (sphereTauHom SpecC) enBlock dglBlock enGroupConds dglGroupConds (I := vecI I) m).1) t =
      fGAn (sphereTauHom SpecC) ((show ∀ s, PE.G (gradeOf (vecI I) s) from (show _ × _ from m).1) t) := by
  obtain ⟨g, rfl⟩ := (ptLabHomeo enBlock enGroupConds (vecI I)).surjective m
  rw [mjHom_ptLab, ptLabHomeo_apply, ptLabHomeo_apply, kiPt_kiHomPt]
  rfl

/-- **The label square**: `labD ∘ mjHom τ̃ = (N ⊂ GL) ∘ labE`. -/
theorem labD_mjHom (m : MPE I) :
    labD I S (mjHom (sphereTauHom SpecC) enBlock dglBlock enGroupConds dglGroupConds (I := vecI I) m) =
      (rigidFam n (Iv I) (Sv S)).piHom (labE I S m) := by
  funext t
  exact (congrArg (glG (Iv I t)) (mjHom_tau_fst I m (eSucc n t))).trans (nG_val _ _).symm

/-- **The object square**: `obDR ∘ oIRealS τ̃ = obER` (`h_D ∘ τ̃ = h_E` coordinatewise). -/
theorem obDR_oIRealS (y : OIQS enBlock enGroupConds (vecI I) (up (nz S.carrier))) :
    obDR I S (oIRealS (sphereTauHom SpecC) enBlock dglBlock enGroupConds dglGroupConds (up (nz S.carrier)) y) =
      obER I S y := by
  funext t
  apply Subtype.ext
  show sphD (Iv I t) ((show ∀ s, dglBlock.Xr (gradeOf (vecI I) s) from
      (dglBlock.oIFiber dglGroupConds (vecI I) (Zigzag.oIReal (sphereTauHom SpecC)
        (show OIS0 enBlock enGroupConds (vecI I) (up (nz S.carrier)) from y).1)).1) (eSucc n t)) = _
  rw [Zigzag.oIFiber_oIHom_all]
  rfl

/-- Generic: continuous internal functors with the same object and arrow maps are equal. -/
theorem contArrowFunctor_ext {A B : ContArrowCat.{0}} {Φ Ψ : ContArrowFunctor A B} (h₁ : Φ.obMap = Ψ.obMap)
    (h₂ : Φ.morMap = Ψ.morMap) : Φ = Ψ := by
  cases Φ; cases Ψ; subst h₁; subst h₂; rfl

/-- The realized literal `τ̃` on the rigid action categories at `(I, S)` (the functor whose nerve map gives `tauΦ`). -/
abbrev tauFun : ContArrowFunctor (actER I S).actionCat (actDR I S).actionCat :=
  realHomS (sphereTauHom SpecC) enBlock dglBlock enGroupConds dglGroupConds (I := vecI I)
    (fun _ _ => realizedEN_vui _) (fun _ _ => realizedDGL_vui _)
    StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed.realizedEN_pointedLabels
    StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed.realizedDGL_pointedLabels
    (StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset.whY_realizedEN n _)
    (StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset.whM_realizedEN n _)
    (StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset.whY_realizedDGL n _)
    (StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset.whM_realizedDGL n _) (up (nz S.carrier))

end StableAdams.ArithmeticFractureSquare.DiskSphere
