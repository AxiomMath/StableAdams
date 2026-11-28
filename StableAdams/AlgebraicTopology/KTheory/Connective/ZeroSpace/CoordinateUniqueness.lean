module

import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
public import StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.LevelOneUnit
import Batteries.Tactic.OpenPrivate

@[expose] public section

/-!
# Joint uniqueness of the virtual-rank and BU coordinates

The source of classical J in Kitchloo, Theorem 5.12, is a product.
A pair of homotopies on its two factors combines to a homotopy into the product.
This gives uniqueness of the identification from full unary coordinate equations.
-/

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory Simplicial
open HomotopicalAlgebra
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.ArithmeticFractureSquare.Coherent

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture
universe u

open private liftSSet simplicialHo integerSS buLocal virt liftVirt virtualCmp_weak
  from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU

variable (p : ℕ) [Fact p.Prime]

/-- The unary Segal comparison followed by transport to the exact underlined source. -/
abbrev kuLocalRankPullbackUnaryUnit :=
  kuRankLocalVirtualUnaryUnit p ≫ (derivedZeroSpace.mapIso (kuRankLocalVirtualIso p)).inv

theorem kuLocalRankPullbackUnaryUnit_isIso : IsIso (kuLocalRankPullbackUnaryUnit p) := by
  let unit := Localization.isoOfHom simplicialHo SSetW.weakEquivalences _ (virtualCmp_weak p)
  let liftComparison := simplicialHo.mapIso
    ((Spectrum.qFunctor ⋙ Spectrum.level 0 ⋙ PtSSet.toSSet).mapIso (nablaULIso (virt p)))
  exact Iso.isIso_hom
    ((unit ≪≫ (liftComparison.symm ≪≫ (derivedZeroSpaceFacIso.app (kuRankLocalVirtual p)).symm)) ≪≫
      (derivedZeroSpace.mapIso (kuRankLocalVirtualIso p)).symm)

end StableAdams.PLocalStableAdamsConjecture
