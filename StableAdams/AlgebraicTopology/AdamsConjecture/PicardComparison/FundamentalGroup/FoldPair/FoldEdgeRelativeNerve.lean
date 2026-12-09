module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.FoldEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.PairGammaCylinder
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
Kitchloo, Theorem 5.11 and its proof.

The fold analogue of `nativePairSecondFibreEdge_ambient`: the folded Γ-fibre edge of the native pair
is, in the ambient relative nerve, the localized edge of the folded pair map.
-/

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
theorem nativePairFoldFibreEdge_ambient (p : ℕ) (D U V : CofSp)
    (evU : (Qp p).obj (U ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (evV : (Qp p).obj (V ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (a : U ⟶ V) (ha : WCW (WJp p) a) :
    (((CommaRect.Eb (q p) (CoCart.pt 1)).ι ≫
        InvertiblePresentation.inclusion (Pp p) (hmP p)).app (op ⦋1⦌))
      ((nativePairCoreEdge p D a ha).map
        (nativePairGammaTgt p D U V evU evV (FinPt.fold 2))).edge =
    (fiberIncl (Y p) (CoCart.pt 1)).app (op ⦋1⦌)
      ((localize p).app (op ⦋1⦌) (ComposableArrows.mk₁ ((pushA fold2).map
        (pairRightMap D U V a)))) := by
  let e := nativePairCoreEdge p D a ha
  let t := nativePairGammaTgt p D U V evU evV (FinPt.fold 2)
  let i := (CommaRect.Eb (q p) (CoCart.pt 1)).ι ≫
    InvertiblePresentation.inclusion (Pp p) (hmP p)
  let j := fiberIncl (Y p) (CoCart.pt 1)
  have ht : t ≫ i = nativePairCoreInclusion p D U V ≫ (Y p).map fold2 ≫ j :=
    nativePairGammaTgt_read p D U V evU evV (FinPt.fold 2)
  have h := congrArg (fun m : nativePairCore p D U V ⟶ RN (Y p) ↦
    m.app (op ⦋1⦌) e.edge) ht
  change (t ≫ i).app (op ⦋1⦌) e.edge = _
  refine h.trans ?_
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, e]
  exact congrArg (j.app (op ⦋1⦌)) (literalPairEdge_push p D a fold2)

/-- The folded fibre edge `foldedFibreEdge` read through `fibreIso` is the localized edge of the
folded pair map. -/
theorem foldedFibreEdge_fibreIso (p : ℕ) (D : CofSp) {U V : CofSp} (a : U ⟶ V) :
    (fibreIso p).hom.app (op ⦋1⦌) (foldedFibreEdge p D a).edge =
      (localize p).app (op ⦋1⦌) (ComposableArrows.mk₁ ((pushA fold2).map (pairRightMap D U V a))) := by
  change (fibreIso p).hom.app (op ⦋1⦌) ((fibreIso p).inv.app (op ⦋1⦌) _) = _
  have h := congrArg (fun m : (Y p).obj (CoCart.pt 1) ⟶ (Y p).obj (CoCart.pt 1) ↦
    m.app (op ⦋1⦌) ((localize p).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((pushA fold2).map (pairRightMap D U V a))))) (fibreIso p).inv_hom_id
  exact h

/-- Identity B of the fold bridge: the folded Γ-fibre edge of the native pair and the folded fibre
edge of the fold witness have the same image in the ambient relative nerve. -/
theorem nativePairFoldFibreEdge_eq_foldedFibreEdge (p : ℕ) (D U V : CofSp)
    (evU : (Qp p).obj (U ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (evV : (Qp p).obj (V ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (a : U ⟶ V) (ha : WCW (WJp p) a) :
    (((CommaRect.Eb (q p) (CoCart.pt 1)).ι ≫
        InvertiblePresentation.inclusion (Pp p) (hmP p)).app (op ⦋1⦌))
      ((nativePairCoreEdge p D a ha).map
        (nativePairGammaTgt p D U V evU evV (FinPt.fold 2))).edge =
    (fiberIncl (Y p) (CoCart.pt 1)).app (op ⦋1⦌)
      ((fibreIso p).hom.app (op ⦋1⦌) (foldedFibreEdge p D a).edge) :=
  (nativePairFoldFibreEdge_ambient p D U V evU evV a ha).trans
    (congrArg ((fiberIncl (Y p) (CoCart.pt 1)).app (op ⦋1⦌)) (foldedFibreEdge_fibreIso p D a).symm)

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
