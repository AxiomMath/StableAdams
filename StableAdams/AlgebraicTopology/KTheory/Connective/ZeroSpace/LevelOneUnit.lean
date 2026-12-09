module

public import StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
import Batteries.Tactic.OpenPrivate

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj
open StableAdams.AlgebraicPermutativeCategories.RankLocal StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.PLocalStableAdamsConjecture

open private liftSSet simplicialHo integerSS virt liftVirt buLocal liftWeakIso
  sigmaBUToProduct virtualCmp_weak from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU

private abbrev liftedHo := liftSSet ⋙ simplicialHo

variable (p : ℕ) [Fact p.Prime]

/-- The Segal comparison from the virtual unary space to the derived zero of its lifted spectrum. -/
def kuRankLocalVirtualUnaryUnit :=
  simplicialHo.map (PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp (liftVirt p))) ≫
    (simplicialHo.mapIso ((Spectrum.qFunctor ⋙ Spectrum.level 0 ⋙ PtSSet.toSSet).mapIso
      (nablaULIso (virt p)))).inv ≫ (derivedZeroSpaceFacIso.app (kuRankLocalVirtual p)).inv

end StableAdams.PLocalStableAdamsConjecture
