module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.RankOneFiberArrows
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.ArrowFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.FaceRanks
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.Label
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.ArrowFiberEvaluation
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.SingletonChart
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]
  (J : Vec 1) (g : GK (rankOneFactors X J))

private abbrev s := mayF4BarEdge X J g
private abbrev j : Fin 1 := 0

def mayF4RetaggedEvaluation (v : ⦋0⦌ ⟶ ⦋1⦌)
    (i : Fin (ULift.down (mayOperatorBarTagAt X (s X J g) (v.toOrderHom 0))).n) :=
  let t := (mayOperatorBar X).map v.op (s X J g)
  let T := mayOperatorBarTuple X t
  let m := (mayOperatorBarGrade X t).1 i.succ
  mayOperatorBarRetaggedArrow X v (s X J g) i ≫ (sgl T.X i).hom ≫
    (powerSlotSpectrumCotensorIso X 0 m).hom

private theorem mayF4RetaggedEvaluation_eq (v : ⦋0⦌ ⟶ ⦋1⦌)
    (i : Fin (ULift.down (mayOperatorBarTagAt X (s X J g) (v.toOrderHom 0))).n)
    (a : SM X 1)
    (hl : let d := mayOperatorBarSkip X (s X J g) (v.toOrderHom 0)
      fibL (fun k ↦ d.down.1 k.succ) i.succ = [j])
    (hr : (mayOperatorBarGrade X (s X J g)).1 j.succ = 1)
    (hm : (mayOperatorBarGrade X ((mayOperatorBar X).map v.op (s X J g))).1 i.succ = 1)
    (hf : HEq (mayOperatorBarFiberArrow X v (s X J g) i)
      (maySingularPowerOperatorOfSimplex X v [1] (ContinuousMap.const (simplexParameter 1) a))) :
    Arrow.mk (mayF4RetaggedEvaluation X J g v i) =
      Arrow.mk (maySingularPowerOperatorOfSimplex X v [1] (ContinuousMap.const (simplexParameter 1) a)) := by
  let d := mayOperatorBarSkip X (s X J g) (v.toOrderHom 0)
  let l : List (Fin 1) := fibL (fun k ↦ d.down.1 k.succ) i.succ
  let rank : Fin 1 → ℕ := fun k ↦ (mayOperatorBarGrade X (s X J g)).1 k.succ
  change l = [j] at hl
  exact (congrArg Arrow.mk (nativeMayRetaggedArrow_fiberEvaluation X v (s X J g) i)).trans
    (nativeFiberChart_eq_arrow X 1 0 rank l hr hl _ hm
      (mayOperatorBarFiberRank_target X v (s X J g) i) _ _ hf)

theorem mayF4RankOneRetagged_terminal (h : J.1 j.succ = 1) :
    Arrow.mk (mayF4RetaggedEvaluation X J g (SimplexCategory.δ (n := 0) 0) j) =
      Arrow.mk (maySingularPowerOperatorOfSimplex X (SimplexCategory.δ (n := 0) 0) [1]
        (ContinuousMap.const (simplexParameter 1) (mayF4RankOneLabel X J g h))) := by
  let v := SimplexCategory.δ (n := 0) 0
  have hr := (congrArg (fun I : Vec 1 ↦ I.1 j.succ)
    (show mayOperatorBarGrade X (s X J g) = J from mayF4BarGrade X J g)).trans h
  have hm := (congrArg (fun I : Vec 1 ↦ I.1 j.succ) (mayF4FaceGrade_terminal X J g)).trans h
  exact mayF4RetaggedEvaluation_eq X J g v j _ rfl hr hm (mayF4RankOneTerminalArrow X J g h)

theorem mayF4RankOneRetagged_initial (h : J.1 j.succ = 1) :
    Arrow.mk (mayF4RetaggedEvaluation X J g (SimplexCategory.δ (n := 0) 1) j) =
      Arrow.mk (maySingularPowerOperatorOfSimplex X (SimplexCategory.δ (n := 0) 1) [1]
        (ContinuousMap.const (simplexParameter 1) 1)) := by
  let v := SimplexCategory.δ (n := 0) 1
  have hr := (congrArg (fun I : Vec 1 ↦ I.1 j.succ)
    (show mayOperatorBarGrade X (s X J g) = J from mayF4BarGrade X J g)).trans h
  have hm := (congrArg (fun I : Vec 1 ↦ I.1 j.succ) (mayF4FaceGrade_initial X J g)).trans h
  exact mayF4RetaggedEvaluation_eq X J g v j _ rfl hr hm (mayF4RankOneInitialArrow X J g h)

end StableAdams.EvenPicardSpectrum.MayRectification
