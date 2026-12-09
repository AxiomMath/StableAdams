module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.RankOneFiberArrows
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.ChartedFiberArrows
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.FaceRanks
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (J : Vec 1)
  (g : GK (rankOneFactors (singularLocalTwoSphere p) J))

private abbrev X (p : ℕ) [Fact p.Prime] := singularLocalTwoSphere p
private abbrev dt (i : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ i
private abbrev s := mayF4BarEdge (X p) J g
private abbrev e (i : Fin 2) := (mayOperatorBarGrothArrowAt (X p) (dt i) (s p J g)).fiber
private abbrev initialGrade : Vec 1 :=
  mayOperatorBarGrade (X p) ((mayOperatorBar (X p)).δ 1 (s p J g))

private abbrev terminalGrade : Vec 1 :=
  mayOperatorBarGrade (X p) ((mayOperatorBar (X p)).δ 0 (s p J g))

private def targetChart (p : ℕ) [Fact p.Prime] (R : Vec 1) :=
  sgl (fun i : Fin 1 ↦ powerSlotSpectrum (X p) 0 (R.1 i.succ)) 0 ≪≫
    powerSlotSpectrumCotensorIso (X p) 0 (R.1 (0 : Fin 1).succ)

abbrev originalF4InitialTargetChart := targetChart p (initialGrade p J g)
abbrev originalF4TerminalTargetChart := targetChart p (terminalGrade p J g)

private theorem targetChart_congr (A B : Vec 1) (h : A = B) : HEq (targetChart p A) (targetChart p B) := by
  subst B
  rfl

set_option maxHeartbeats 1000000 in
theorem originalF4TargetChart_eq :
    HEq (originalF4InitialTargetChart p J g) (originalF4TerminalTargetChart p J g) := by
  have same : initialGrade p J g = terminalGrade p J g :=
    (mayF4FaceGrade_initial (X p) J g).trans (mayF4FaceGrade_terminal (X p) J g).symm
  exact targetChart_congr p _ _ same

set_option maxHeartbeats 1000000 in
theorem originalF4InitialGroth_evaluation (hr : J.1 (0 : Fin 1).succ = 1) :
    Arrow.mk ((fib1 (C := CofSp)).map (e p J g 1) ≫ (originalF4InitialTargetChart p J g).hom) =
      Arrow.mk (maySingularPowerOperatorOfSimplex (X p) (dt 1) [1]
        (ContinuousMap.const (simplexParameter 1) 1)) := by
  exact mayF4RankOneRetagged_initial (X p) J g hr

set_option maxHeartbeats 1000000 in
theorem originalF4TerminalGroth_evaluation (hr : J.1 (0 : Fin 1).succ = 1) :
    Arrow.mk ((fib1 (C := CofSp)).map (e p J g 0) ≫ (originalF4TerminalTargetChart p J g).hom) =
      Arrow.mk (maySingularPowerOperatorOfSimplex (X p) (dt 0) [1]
        (ContinuousMap.const (simplexParameter 1) (mayF4RankOneLabel (X p) J g hr))) := by
  exact mayF4RankOneRetagged_terminal (X p) J g hr

end StableAdams.EvenPicardSpectrum.MayRectification
