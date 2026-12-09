module

public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Restriction
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.Label
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.TerminalFiberArrow
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.PrincipalizationUnitCorrection
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedFibrationClassification.CBar
open StableAdams.RankOneFiberDegree

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1}) (J : Vec 1) (g : GK (rankOneFactors X J))

theorem mayF4FiberRanks_singleton (j : Fin 1) :
    mayOperatorBarFiberRanks X (mayF4BarEdge X J g) 1 j = [J.1 j.succ] := by
  have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  change [(mayOperatorBarGradeAt X (mayF4BarEdge X J g) 1).1 (Fin.succ (0 : Fin 1))] = _
  exact congrArg (fun I : Vec 1 ↦ [I.1 (Fin.succ (0 : Fin 1))]) (mayF4BarGrade X J g)

variable [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

theorem mayF4NativeFiberArrow_singleton (j : Fin 1) :
    HEq (mayOperatorBarFiberArrow X (SimplexCategory.δ 0) (mayF4BarEdge X J g) j)
      (maySingularPowerOperatorOfSimplex X (SimplexCategory.δ (n := 0) 0) [J.1 j.succ]
        (ContinuousMap.const _ (labOf X J g ⟨j.succ, Fin.succ_ne_zero j⟩))) := by
  have h := mayF4FiberRanks_singleton X J g j
  have hf : ∀ (is : List ℕ) (e : is = [J.1 j.succ]),
      HEq (maySingularPowerOperatorOfSimplex X (SimplexCategory.δ (n := 0) 0) is
        ((congrArg List.sum e).symm ▸
          (show C(simplexParameter 1, SM X [J.1 j.succ].sum) from
            ContinuousMap.const _ (labOf X J g ⟨j.succ, Fin.succ_ne_zero j⟩))))
        (maySingularPowerOperatorOfSimplex X (SimplexCategory.δ (n := 0) 0) [J.1 j.succ]
          (ContinuousMap.const _ (labOf X J g ⟨j.succ, Fin.succ_ne_zero j⟩))) := by
    intro is e
    subst is
    rfl
  exact (heq_of_eq (mayF4NativeFiberArrow_label X J g j)).trans (hf _ h)

omit [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)] in
theorem nativeTerminalLabel_constant {n : ℕ} (a : SM X n) :
    (ContinuousMap.const (simplexParameter 1) a).comp
        ⟨_, stdSimplex.continuous_map (SimplexCategory.δ (n := 0) 0).toOrderHom⟩ =
      ContinuousMap.const (simplexParameter 0) a := rfl

private abbrev A (n : ℕ) := commonRealPointed X n

end StableAdams.EvenPicardSpectrum.MayRectification
