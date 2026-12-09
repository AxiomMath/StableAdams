module

public import StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.LevelOneUnit
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.LevelOneUnit

@[expose] public section

open CategoryTheory MonoidalCategory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj
open StableAdams.AlgebraicPermutativeCategories.RankLocal StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.PLocalStableAdamsConjecture

open private liftSSet simplicialHo integerSS virt liftVirt buLocal liftWeakIso
  sigmaBUToProduct virtualCmp_weak from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
open private liftedHo from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.LevelOneUnit

variable (p : ℕ) [Fact p.Prime]

private abbrev framed (w : Vec ℤ (FinPt.of 1)) := (pUFunctor p).obj (rfib rho2 (w.1 1))

/-- Include the actual framed virtual rank fibre by its functor to the group-completion
category and the corrected rank fibre, then take the specified unary Segal unit. -/
def placKuFramedFiberUnit (w : Vec ℤ (FinPt.of 1)) :=
  liftedHo.map (sigmaι (framed p) w) ≫
    (liftWeakIso (zz3 p) (zz3_weak p)).hom ≫
    (liftWeakIso (zz2 p) (zz2_weak p)).inv ≫
    (liftWeakIso (zz1 p) (zz1_weak p)).hom ≫
    (simplicialHo.mapIso (liftSSet.mapIso (fibSigmaIso (locRankV sRank (pUFunctor p)) (FinPt.of 1)))).inv ≫
    kuRankLocalVirtualUnaryUnit p ≫ (derivedZeroSpace.mapIso (kuRankLocalVirtualIso p)).inv

/-- On each signed framed fibre the product map pairs its constant virtual rank with
the localized framed telescope map to stable BU. -/
theorem kuZeroSpaceIso_framedFiber_product (w : Vec ℤ (FinPt.of 1)) :
    placKuFramedFiberUnit p w ≫ (kuZeroSpaceIso p).hom =
      liftedHo.map (CartesianMonoidalCategory.lift
        (SSet.const (X := framed p w) (Y := integerSS) (vecOneEquiv w))
        ((pUFunctor p).map (rfibMap frTelMap frTelMap_rank (w.1 1) ≫ (rho3BUIso (w.1 1)).hom))) := by
  let unit := Localization.isoOfHom simplicialHo SSetW.weakEquivalences _ (virtualCmp_weak p)
  simp only [placKuFramedFiberUnit, kuZeroSpaceIso, kuRankLocalVirtualUnaryUnit, kuRankLocalVirtualZeroIso,
    Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  change _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ unit.hom ≫ unit.inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc]
  simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  change liftedHo.map (sigmaι (framed p) w) ≫ liftedHo.map (zz4 p) ≫
    liftedHo.map (sigmaBUToProduct p).hom = _
  simp only [← Functor.map_comp]
  rfl

end StableAdams.PLocalStableAdamsConjecture
