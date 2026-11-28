module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.PairGammaCylinder
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.PicardGammaSpace StableAdams.PicardCoreUnitCoordinate
open StableAdams.PicardFundamentalGroup StableAdams.AlgebraicPermutativeCategories.PicardCore
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

private abbrev Qp (p : ℕ) := (WCW (WJp p)).Q
private abbrev q (p : ℕ) := qP (Pp p) (hmP p)
private abbrev Y (p : ℕ) := specY (WJp p)
private abbrev localize (p : ℕ) :=
  (ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)).app (CoCart.pt 1)

set_option maxHeartbeats 1000000 in
theorem nativePairSecondFibreEdge_ambient (p : ℕ) (D U V : CofSp)
    (evU : (Qp p).obj (U ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (evV : (Qp p).obj (V ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (a : U ⟶ V) (ha : WCW (WJp p) a) :
    (((CommaRect.Eb (q p) (CoCart.pt 1)).ι ≫
        InvertiblePresentation.inclusion (Pp p) (hmP p)).app (op ⦋1⦌))
      ((nativePairCoreEdge p D a ha).map
        (nativePairGammaTgt p D U V evU evV (FinPt.proj 2 1))).edge =
    (fiberIncl (Y p) (CoCart.pt 1)).app (op ⦋1⦌)
      ((localize p).app (op ⦋1⦌) (ComposableArrows.mk₁ ((pushA pr1).map
        (pairRightMap D U V a)))) := by
  let e := nativePairCoreEdge p D a ha
  let t := nativePairGammaTgt p D U V evU evV (FinPt.proj 2 1)
  let i := (CommaRect.Eb (q p) (CoCart.pt 1)).ι ≫
    InvertiblePresentation.inclusion (Pp p) (hmP p)
  let j := fiberIncl (Y p) (CoCart.pt 1)
  have ht : t ≫ i = nativePairCoreInclusion p D U V ≫ (Y p).map pr1 ≫ j :=
    nativePairGammaTgt_read p D U V evU evV (FinPt.proj 2 1)
  have h := congrArg (fun m : nativePairCore p D U V ⟶ RN (Y p) ↦
    m.app (op ⦋1⦌) e.edge) ht
  change (t ≫ i).app (op ⦋1⦌) e.edge = _
  refine h.trans ?_
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, e, nativePairCore_read]
  exact congrArg (j.app (op ⦋1⦌)) (literalPairEdge_push p D a pr1)

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
