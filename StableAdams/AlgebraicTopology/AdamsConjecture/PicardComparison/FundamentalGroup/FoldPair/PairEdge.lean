module

public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.LaxConeAlgebra
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.PairCoordinates
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.RelNerve StableAdams.AlgebraicPermutativeCategories.PicardCore
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

private abbrev localize (p : ℕ) := ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)

def literalPairEdge (p : ℕ) (D : CofSp) {U V : CofSp} (f : U ⟶ V) :
    ((specY (WJp p)).obj (CoCart.pt 2)).Edge
      (lvn p 2 (pairFam D U)) (lvn p 2 (pairFam D V)) :=
  (nerve.edgeMk (pairRightMap D U V f)).map ((localize p).app (CoCart.pt 2))

theorem literalPairEdge_isEquiv (p : ℕ) (D : CofSp) {U V : CofSp} (f : U ⟶ V)
    (hf : WCW (WJp p) f) : IsEquivEdge (literalPairEdge p D f) := by
  change IsEquivEdge ((nerve.edgeMk (pairRightMap D U V f)).map
    (ell (WSD (n := 2) (WCW (WJp p)))))
  exact StableAdams.GammaSpaceHomotopyTheory.LocalizationSourceMap.ell_isEquivEdge (W := WSD (n := 2) (WCW (WJp p)))
    (pairRightMap D U V f) (pairRightMap_WSD p D U V f hf)

set_option maxHeartbeats 1000000 in
theorem literalPairEdge_push (p : ℕ) (D : CofSp) {U V : CofSp} (f : U ⟶ V)
    (α : CoCart.pt.{1} 2 ⟶ CoCart.pt 1) :
    ((specY (WJp p)).map α).app (op ⦋1⦌) (literalPairEdge p D f).edge =
      ((localize p).app (CoCart.pt 1)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((pushA α).map (pairRightMap D U V f))) := by
  let a := pairRightMap D U V f
  let s : (nerve (SObj CofSp 2)) _⦋1⦌ := ComposableArrows.mk₁ a
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app ((localize p).naturality α)
    (op ⦋1⦌)) s
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  change ((specY (WJp p)).map α).app (op ⦋1⦌) (((localize p).app
    (CoCart.pt 2)).app (op ⦋1⦌) s) = _
  refine h.symm.trans (congrArg (((localize p).app (CoCart.pt 1)).app (op ⦋1⦌)) ?_)
  change (nerveMap (pushA α)).app (op ⦋1⦌) (ComposableArrows.mk₁ a) =
    ComposableArrows.mk₁ ((pushA α).map a)
  exact nerveMap_app_mk₁ _ _

set_option maxHeartbeats 1000000 in
theorem literalPairEdge_first_eq (p : ℕ) (D : CofSp) {U V : CofSp} (a b : U ⟶ V) :
    ((specY (WJp p)).map pr0).app (op ⦋1⦌) (literalPairEdge p D a).edge =
      ((specY (WJp p)).map pr0).app (op ⦋1⦌) (literalPairEdge p D b).edge := by
  have h : (pushA pr0).map (pairRightMap D U V a) = (pushA pr0).map (pairRightMap D U V b) := by
    apply SObj.hom_ext
    intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    change (fib1 (C := CofSp)).map ((pushA pr0).map (pairRightMap D U V a)) =
      (fib1 (C := CofSp)).map ((pushA pr0).map (pairRightMap D U V b))
    exact (pairRightMap_firstCoord D U V a).trans (pairRightMap_firstCoord D U V b).symm
  rw [literalPairEdge_push, literalPairEdge_push, h]

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
