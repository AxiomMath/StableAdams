module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.HomotopyGroupMap
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.LocalSphere.Pi1Units
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.McDuffSegalGroupCompletion StableAdams.ArithmeticFractureSquare

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]
private abbrev X := singularLocalTwoSphere p

def originalMayCoreHomotopyOfLabel (k n : ℕ) :
    HomotopyGroup (Fin (n+1)) (SM (X p) k) (1 : SM (X p) k) →*
      HomotopyGroup (Fin (n+2)) |originalPicardCoreDegreeFiber p (2*(k : ℤ))| (selfEqRankBarCoreMark p k) :=
  (selfEqRankBarCoreHomotopyMap p k (n+1)).comp
    (selfEqRankMonoidBarHomotopyGroupMulEquiv (X p) k n).toMonoidHom

def originalMayCoreLoopOfUnit (m : ℕ) :
    (PLocal.R p)ˣ → HomotopyGroup (Fin 1) |originalPicardCoreDegreeFiber p (2*((m+1 : ℕ) : ℤ))|
      (selfEqRankBarCoreMark p (m+1)) :=
  selfEqRankBarCoreHomotopyMap p (m+1) 0 ∘ (originalMayPositiveBarPiOneUnits p m).symm

theorem originalMayCoreHomotopyOfLabel_bijective_iff (k n : ℕ) :
    Function.Bijective (originalMayCoreHomotopyOfLabel p k n) ↔
      Function.Bijective (selfEqRankBarCoreHomotopyMap p k (n+1)) :=
  Function.Bijective.of_comp_iff (selfEqRankBarCoreHomotopyMap p k (n+1)) (selfEqRankMonoidBarHomotopyGroupMulEquiv (X p) k n).bijective

theorem originalMayCoreLoopOfUnit_bijective_iff (m : ℕ) :
    Function.Bijective (originalMayCoreLoopOfUnit p m) ↔ Function.Bijective (selfEqRankBarCoreHomotopyMap p (m+1) 0) :=
  Function.Bijective.of_comp_iff _ (originalMayPositiveBarPiOneUnits p m).symm.bijective

end StableAdams.EvenPicardSpectrum.MayRectification
