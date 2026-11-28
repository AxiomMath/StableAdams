module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Basic
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.SectionDiagram
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.EvaluationWeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.Label
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.PrincipalizationUnitCorrection
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedFibrationClassification.CBar
open StableAdams.RankOneFiberDegree

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
  (J : Vec 1) (g : GK (rankOneFactors X J))

private abbrev s := mayF4BarEdge X J g

theorem mayF4FiberSum (j : Fin 1) :
    (mayOperatorBarFiberRanks X (s X J g) 1 j).sum = J.1 j.succ :=
  (mayOperatorBarFiberRanks_sum X (s X J g) 1 j).trans
    ((mu_single' ⟨j.succ, Fin.succ_ne_zero j⟩).trans
      (congrArg (fun I : Vec 1 ↦ I.1 j.succ) (mayF4BarGrade X J g)))

def mayF4ClockLabel (j : Fin 1) :
    C(simplexParameter 1, SM X (mayOperatorBarFiberRanks X (s X J g) 1 j).sum) :=
  (mayF4FiberSum X J g j).symm ▸
    ContinuousMap.const _ (labOf X J g ⟨j.succ, Fin.succ_ne_zero j⟩)

private theorem label_cast_apply {a b : ℕ} (e : a = b) (f : C(simplexParameter 1, SM X a))
    (t : simplexParameter 1) :
    HEq (((e ▸ f : C(simplexParameter 1, SM X b))) t) (f t) := by
  cases e
  rfl

theorem mayF4ClockLabel_eq (j : Fin 1) :
    ((mayOperatorBarFiberRanks_sum X (s X J g) 1 j).symm ▸
      mayOperatorBarFiberLabel X (s X J g) 1 j :
        C(simplexParameter 1, SM X (mayOperatorBarFiberRanks X (s X J g) 1 j).sum)) =
      mayF4ClockLabel X J g j := by
  apply ContinuousMap.ext
  intro t
  apply eq_of_heq
  refine (label_cast_apply X _ _ t).trans ((mayF4BarFiberLabel X J g j t).trans ?_)
  exact (label_cast_apply X _ (ContinuousMap.const _
    (labOf X J g ⟨j.succ, Fin.succ_ne_zero j⟩)) t).symm

theorem mayF4NativeFiberArrow_label (j : Fin 1) :
    mayOperatorBarFiberArrow X (SimplexCategory.δ 0) (s X J g) j =
      maySingularPowerOperatorOfSimplex X (SimplexCategory.δ 0)
        (mayOperatorBarFiberRanks X (s X J g) 1 j) (mayF4ClockLabel X J g j) := by
  unfold mayOperatorBarFiberArrow
  exact congrArg (maySingularPowerOperatorOfSimplex X (SimplexCategory.δ 0) _)
    (mayF4ClockLabel_eq X J g j)

theorem mayF4NativeGrothArrow :
    mayOperatorBarGrothArrow X (terminalVertexArrow (s X J g)) =
      mayOperatorBarGrothArrowAt X (SimplexCategory.δ 0) (s X J g) := by
  unfold mayOperatorBarGrothArrow
  exact Category.comp_id _

end StableAdams.EvenPicardSpectrum.MayRectification
