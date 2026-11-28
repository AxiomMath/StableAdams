module

public import StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.CoordinateUniqueness
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.LevelOneUnit
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.FramedFiberCoordinate
public import StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.FramedFiberCoordinate

@[expose] public section

/-!
# The product coordinate on the whole signed framed unary source

The source of classical J in Kitchloo, Theorem 5.12, is read here
on a single simplicial coproduct of the localized framed telescope fibres. The
strict coordinate pair uses the signed rank and the framed telescope map to BU.
-/

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.AlgebraicPermutativeCategories.RankLocal
open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture

open private liftSSet simplicialHo integerSS buLocal liftVirt liftWeakIso
  sigmaBUToProduct virtualCmp_weak from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
open private liftedHo from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.LevelOneUnit
open private framed from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.FramedFiberCoordinate

variable (p : ℕ) [Fact p.Prime]

/-- The degreewise coproduct of the localized framed telescope fibres of every signed rank. -/
abbrev localizedFramedTelescope : SSet.{0} := SigmaSS (framed p)

/-- The comparison from the whole framed unary model to the derived zero space of
the actual underlined ku spectrum. -/
def framedTelescopeZeroSpaceIso :
    liftedHo.obj (localizedFramedTelescope p) ≅ derivedZeroSpace.obj (Ho.obj (kuLocalRankPullback p : Spectrum.{1})) :=
  letI := kuLocalRankPullbackUnaryUnit_isIso p
  liftWeakIso (zz3 p) (zz3_weak p) ≪≫
    (liftWeakIso (zz2 p) (zz2_weak p)).symm ≪≫
    liftWeakIso (zz1 p) (zz1_weak p) ≪≫
    (simplicialHo.mapIso (liftSSet.mapIso
      (fibSigmaIso (locRankV sRank (pUFunctor p)) (FinPt.of 1)))).symm ≪≫
    asIso (kuLocalRankPullbackUnaryUnit p)

/-- On every simplex of the whole framed model, pair its signed integer rank with
its image in localized BU under the framed telescope map. -/
def framedTelescopeToIntTimesBU : localizedFramedTelescope p ⟶ integerSS ⊗ buLocal p where
  app n := TypeCat.ofHom fun s => (vecOneEquiv s.1,
    ((pUFunctor p).map (rfibMap frTelMap frTelMap_rank (s.1.1 1) ≫
      (rho3BUIso (s.1.1 1)).hom)).app n s.2)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun s => by
    change (vecOneEquiv s.1, _) = (vecOneEquiv s.1, _)
    exact congrArg (Prod.mk (vecOneEquiv s.1)) <|
      ConcreteCategory.congr_hom
        (((pUFunctor p).map (rfibMap frTelMap frTelMap_rank (s.1.1 1) ≫
          (rho3BUIso (s.1.1 1)).hom)).naturality θ) s.2

/-- The global zero-space identification is the signed rank and BU pair on the
whole framed unary source. -/
theorem kuZeroSpaceIso_framedUnary_product :
    (framedTelescopeZeroSpaceIso p).hom ≫ (kuZeroSpaceIso p).hom =
      liftedHo.map (framedTelescopeToIntTimesBU p) := by
  let unit := Localization.isoOfHom simplicialHo SSetW.weakEquivalences _ (virtualCmp_weak p)
  simp only [framedTelescopeZeroSpaceIso, kuLocalRankPullbackUnaryUnit, kuZeroSpaceIso,
    kuRankLocalVirtualUnaryUnit, kuRankLocalVirtualZeroIso, Iso.trans_hom, Iso.symm_hom, asIso_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  change _ ≫ _ ≫ _ ≫ _ ≫ unit.hom ≫ unit.inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc]
  simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  change liftedHo.map (zz4 p) ≫ liftedHo.map (sigmaBUToProduct p).hom = _
  rw [← Functor.map_comp]
  rfl

end StableAdams.PLocalStableAdamsConjecture
