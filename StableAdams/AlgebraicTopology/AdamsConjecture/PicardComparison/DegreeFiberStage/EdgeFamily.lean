module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.OperatorBarMap
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.SubdivisionLoop
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.FundamentalGroup.LabelEdge
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1}) (k : ℕ)
private abbrev label (g : SM X k) := SSet.yonedaEquiv (selfEqRankMonoidLabelEdge X k g)

theorem selfEqRankFamily_labelEdge_terminal (g : SM X k) :
    selfEqRankFamily X k (label X k g) 1 = ContinuousMap.const (simplexParameter 1) g := by
  ext t : 1
  let A := selfEqRankMonoidAction X k
  exact congrArg (fun v : StableAdams.SectionedFibrationClassification.KSpace (PUnit.{2} × (Fin 1 → SM X k)) => v.2 0)
    ((A.levelHomeomorph 1).apply_symm_apply (PUnit.unit, fun _ => g))

variable [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

private abbrev nativeEdge {m : ℕ} (g : SM X (m+1)) :=
  selfEqRankBarSimplex X (m+1) (label X (m+1) g)

abbrev selfEqRankLabelChartedFace {m : ℕ} (g : SM X (m+1)) (θ : ⦋0⦌ ⟶ ⦋1⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X (nativeEdge X g) (θ.toOrderHom 0))).n) :=
  (mayOperatorBarGrothArrowAt X θ (nativeEdge X g)).fiber j ≫
    (sgl (mayOperatorBarTuple X ((mayOperatorBar X).map θ.op (nativeEdge X g))).X j).hom ≫
    (powerSlotSpectrumCotensorIso X 0
      ((mayOperatorBarGrade X ((mayOperatorBar X).map θ.op (nativeEdge X g))).1 j.succ)).hom

theorem selfEqRankFamily_labelEdge_nativePositiveTerminal {m : ℕ} (g : SM X (m+1)) :
    Arrow.mk (selfEqRankLabelChartedFace X g (SimplexCategory.δ 0) (0 : Fin 1)) =
      Arrow.mk (nativePositiveTerminal X g) := by
  refine (selfEqRankGrothArrowAt_fiber X (SimplexCategory.δ 0) (label X (m+1) g) (0 : Fin 1)).trans ?_
  change Arrow.mk (maySingularPowerOperatorOfSimplex X _ [m+1] (selfEqRankFamily X (m+1) _ 1)) = _
  exact congrArg (fun h : C(simplexParameter 1, SM X (m+1)) => Arrow.mk (maySingularPowerOperatorOfSimplex X (SimplexCategory.δ 0) [m+1] h)) (selfEqRankFamily_labelEdge_terminal X (m+1) g)

theorem selfEqRankFamily_labelEdge_nativePositiveInitial {m : ℕ} (g : SM X (m+1)) :
    Arrow.mk (selfEqRankLabelChartedFace X g (SimplexCategory.δ 1) (0 : Fin 1)) =
      Arrow.mk (nativePositiveInitial X m) := by
  refine (selfEqRankGrothArrowAt_fiber X (SimplexCategory.δ 1) (label X (m+1) g) (0 : Fin 1)).trans ?_
  change Arrow.mk (maySingularPowerOperatorOfSimplex X _ [m+1] (selfEqRankFamily X (m+1) _ 0)) = _
  apply congrArg (fun h : C(simplexParameter 1, SM X (m+1)) => Arrow.mk (maySingularPowerOperatorOfSimplex X (SimplexCategory.δ 1) [m+1] h))
  exact ContinuousMap.ext (selfEqRankFamily_zero X (m+1) _)

end StableAdams.EvenPicardSpectrum.MayRectification
