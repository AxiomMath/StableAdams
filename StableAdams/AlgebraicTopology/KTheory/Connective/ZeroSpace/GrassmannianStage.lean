module

public import StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.FramedFiberCoordinate
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.LevelOneUnit
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.Stage
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.Special
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.FramedFamilyRightImage
import StableAdams.AlgebraicTopology.KTheory.Connective.HomotopyGroup.ZigzagStageAdditivity

@[expose] public section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
open StableAdams.AlgebraicPermutativeCategories.RankLocal StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.FrSum StableAdams.PolarDeformationRetraction

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.PLocalStableAdamsConjecture

open private liftSSet integerSS buLocal from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
open private liftedHo from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.LevelOneUnit

private def restrictRank {K L : SSet.{0}} (f : K ⟶ L) (ρ : L ⟶ cst ℤ) (z : ℤ)
    (h : ∀ U x, ρ.app U (f.app U x) = z) : K ⟶ rfib ρ z where
  app U := TypeCat.ofHom fun e => ⟨f.app U e, h U e⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun e => Subtype.ext (NatTrans.naturality_apply f g e)

set_option maxHeartbeats 1200000 in
private theorem stageRank (k n : ℕ) (d : ℕ) (e : (frameAction n).actionCat.singNerve _⦋d⦌) :
    rho2.app (op ⦋d⦌) ((frStage k n).singNerveMap.app (op ⦋d⦌) e) = (n : ℤ) - (k : ℤ) := by
  let t : Simp d := Classical.arbitrary _
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app frTelMap_rank (op ⦋d⦌))
    ((frStage k n).singNerveMap.app _ e)
  calc
    _ = rho3.app _ (frTelMap.app _ ((frStage k n).singNerveMap.app _ e)) := h.symm
    _ = _ := rho3_eval _ t
    _ = vrank (stgT k ⟨n, qInf (x0 e t)⟩) := congrArg vrank (frTel_stage_apply k e t)
    _ = _ := vrank_stgT _ _

/-- Include the n-frame action nerve at telescope stage k, of signed rank n-k. -/
def placFrameStageFiber (k n : ℕ) :
    (frameAction n).actionCat.singNerve ⟶ rfib rho2 ((n : ℤ) - (k : ℤ)) :=
  restrictRank (frStage k n).singNerveMap rho2 _ (fun ⟨⟨d⟩⟩ => stageRank k n d)

variable (p : ℕ) [Fact p.Prime]

open private liftWeakIso from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU

/-- Enter the underlined ku zero space from the localized finite Grassmannian in virtual rank n-k. -/
def placKuGrassmannianStage (k n : ℕ) :=
  (liftWeakIso ((pUFunctor p).map (rightLeg n)) (weak_pU_map p _ (isWeakEquivalence_rightLeg' n))).inv ≫
    liftedHo.map ((pUFunctor p).map (placFrameStageFiber k n)) ≫
      placKuFramedFiberUnit p (vecOneEquiv.symm ((n : ℤ) - (k : ℤ)))

end StableAdams.PLocalStableAdamsConjecture
