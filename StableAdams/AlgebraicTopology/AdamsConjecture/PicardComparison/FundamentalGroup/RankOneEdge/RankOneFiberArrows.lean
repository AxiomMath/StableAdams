module

public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Restriction
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.InitialFiberArrow
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.FiberRanks
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedFibrationClassification.CBar

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]
  (J : Vec 1) (g : GK (rankOneFactors X J))

private abbrev j : Fin 1 := 0

omit [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)] in
def mayF4RankOneLabel (h : J.1 (j.succ) = 1) : SM X 1 :=
  h ▸ labOf X J g ⟨j.succ, Fin.succ_ne_zero j⟩

private theorem nativeOperator_transport {k l : ℕ} (h : k = l)
    (v : ⦋0⦌ ⟶ ⦋1⦌) (a : SM X k) :
    HEq (maySingularPowerOperatorOfSimplex X v [k] (ContinuousMap.const (simplexParameter 1) a))
      (maySingularPowerOperatorOfSimplex X v [l] (ContinuousMap.const (simplexParameter 1) (h ▸ a : SM X l))) := by
  subst l
  rfl

theorem mayF4RankOneTerminalArrow (h : J.1 j.succ = 1) :
    HEq (mayOperatorBarFiberArrow X (SimplexCategory.δ (n := 0) 0) (mayF4BarEdge X J g) j)
      (maySingularPowerOperatorOfSimplex X (SimplexCategory.δ (n := 0) 0) [1]
        (ContinuousMap.const (simplexParameter 1) (mayF4RankOneLabel X J g h))) :=
  (mayF4NativeFiberArrow_singleton X J g j).trans
    (nativeOperator_transport X h (SimplexCategory.δ (n := 0) 0) _)

theorem mayF4RankOneInitialArrow (h : J.1 j.succ = 1) :
    HEq (mayOperatorBarFiberArrow X (SimplexCategory.δ (n := 0) 1) (mayF4BarEdge X J g) j)
      (maySingularPowerOperatorOfSimplex X (SimplexCategory.δ (n := 0) 1) [1]
        (ContinuousMap.const (simplexParameter 1) 1)) := by
  have hr : ∀ {k l : ℕ} (e : k = l), (e ▸ (1 : SM X k) : SM X l) = 1 := by
    intro k l e
    subst l
    rfl
  refine (mayF4NativeFiberArrow_initial X J g j).trans ((nativeOperator_transport X h
    (SimplexCategory.δ (n := 0) 1) 1).trans ?_)
  exact heq_of_eq (congrArg (fun a : SM X 1 ↦ maySingularPowerOperatorOfSimplex X
    (SimplexCategory.δ (n := 0) 1) [1] (ContinuousMap.const (simplexParameter 1) a)) (hr h))

end StableAdams.EvenPicardSpectrum.MayRectification
