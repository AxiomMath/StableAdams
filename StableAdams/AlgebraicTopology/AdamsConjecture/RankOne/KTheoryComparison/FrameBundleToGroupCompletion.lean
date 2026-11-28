module

public import StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.PositiveFramedStage
public import StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.FramedFiberCoordinate
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpaceSurjective
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpaceSurjective
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.PositiveFramedStage
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.FramedFiberCoordinate
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.LevelOneUnit
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj
open StableAdams.AlgebraicPermutativeCategories.RankLocal StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv StableAdams.SectionedFibrationClassification
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.BottAct
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1900000
open private L vi toVirtFib fibForget from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpaceSurjective
open private framedPositiveStage stageToSInv rankSInvIso from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.PositiveFramedStage
open private framed from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.FramedFiberCoordinate
open private liftedHo from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.LevelOneUnit
open private liftWeakIso liftSSet simplicialHo from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU

variable (p : ℕ) [Fact p.Prime]
private abbrev w (m : ℕ) := vi m
private abbrev frameToVirt (m : ℕ) := placFrameAtKGeomFibre m ≫ toVirtFib m
private abbrev l (m : ℕ) := (L p).map (frameToVirt m) ≫ sigmaι (fun z => (L p).obj (fib sRank (FinPt.of 1) z)) (w m)
private abbrev r (m : ℕ) := (L p).map (framedPositiveStage m) ≫ sigmaι (framed p) (w m)

private theorem sigma_natural {ι : Type} {A B : ι → SSet.{0}} (f : ∀ i, A i ⟶ B i) (i : ι) :
    sigmaι A i ≫ sigmaMapSS f = f i ≫ sigmaι B i := rfl

private theorem frameSquare (m : ℕ) : l p m ≫ zz2 p = r p m ≫ zz3 p := by
  have H : frameToVirt m ≫ (fibRho1Iso (w m)).hom = framedPositiveStage m ≫ stageToSInv m :=
    placFramedPositiveStageToVirtual_fibre m
  simp only [l,r,Category.assoc,zz2,zz3,sigma_natural]
  have h := congrArg (fun f => (L p).map f ≫ sigmaι (fun z : Vec ℤ (FinPt.of 1) =>
    (L p).obj (rfib rho1 (z.1 1))) (w m)) H
  simp only [frameToVirt,Functor.map_comp,Category.assoc] at h ⊢
  exact h

def placFrame_virtualUnary (m : ℕ) := (L p).map (frameToVirt m) ≫ facV sRank (L p) (FinPt.of 1) (w m) ≫
  fibForget (locRankV sRank (L p)) (w m)

theorem placFrame_virtualEntrance (m : ℕ) :
    liftedHo.map (placFrame_virtualUnary p m) ≫ kuRankLocalVirtualUnaryUnit p =
      liftedHo.map ((L p).map (framedPositiveStage m)) ≫ placKuFramedFiberUnit p (w m) ≫
        (derivedZeroSpace.mapIso (kuRankLocalVirtualIso p)).hom := by
  let z := liftWeakIso (zz2 p) (zz2_weak p)
  have H : liftedHo.map (l p m) = liftedHo.map (r p m) ≫ liftedHo.map (zz3 p) ≫ z.inv := by
    rw [← Category.assoc]
    apply (Iso.eq_comp_inv z).2
    change liftedHo.map (l p m) ≫ liftedHo.map (zz2 p) = _
    rw [← liftedHo.map_comp,frameSquare,liftedHo.map_comp]
  have hd : placFrame_virtualUnary p m =
      l p m ≫ zz1 p ≫ (fibSigmaIso (locRankV sRank (L p)) (FinPt.of 1)).inv := rfl
  rw [hd,Functor.map_comp,H,Functor.map_comp]
  simp only [r,placKuFramedFiberUnit,Functor.map_comp,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rfl

end StableAdams.PLocalStableAdamsConjecture
