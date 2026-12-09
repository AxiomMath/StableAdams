module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.RectifiedEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.InitialSubdivisionEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.FiberImage
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.FiberInclusion
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.PicardCoreFactorization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.PicardGammaSpace StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree
open StableAdams.SectionedFibrationClassification.CBar

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev d₁ := op ⦋1⦌
private abbrev one := FinPt.of 1

variable (X : PtSSet.{1}) (J : Vec 1) (g : GK (rankOneFactors X J))

private theorem mayF4InitialSubdivision_base :
    ((mayOperatorBarFirstProjection X).app d₁ (mayF4InitialSubdivisionEdge X J g)).obj (Fin.last 1) =
      CoCart.pt 1 := by
  change ((nerveMap (firstTag (mayOperatorBarTag X))).app d₁
    (mayF4InitialSubdivisionEdge X J g)).obj (Fin.last 1) = _
  rw [nerveMap_firstTag]
  change ((mayOperatorBarTag X).app d₁
    ((firstVertexMap (mayOperatorBar X)).app d₁ (mayF4InitialSubdivisionEdge X J g))).obj (Fin.last 1) = _
  rw [mayF4InitialSubdivision_first]
  rfl

def mayF4RectifiedInitialEdge : ((PicardGamma.gamma (mayOperatorBarFirstProjection X)).obj.obj one).obj d₁ :=
  ((GammaNormalize.quotientMap (PicardGamma.diagram (mayOperatorBarFirstProjection X))).app one).app
    d₁ (CommaRect.ofPair (mayOperatorBarFirstProjection X) (mayF4InitialSubdivisionEdge X J g)
      (eqToHom (mayF4InitialSubdivision_base X J g)))

theorem mapOfTotal_rectifiedEdgeOfPair (p : ℕ) [Fact p.Prime] {Z : SSet.{1}}
    (q : Z ⟶ CoCart.NFin.{1})
    (F : Over.mk q ⟶ Over.mk (picardCoreProjection p))
    (s : Z.obj d₁) (b : ((q.app d₁ s).obj (Fin.last 1)) ⟶ CoCart.pt 1) :
    (PtSSet.toSSet.map ((mapOfTotal p q F).hom.app one)).app d₁
      (((GammaNormalize.quotientMap (PicardGamma.diagram q)).app one).app d₁ (CommaRect.ofPair q s b)) =
    ((GammaNormalize.quotientMap (PicardGamma.diagram (picardCoreProjection p))).app one).app d₁
      (CommaRect.ofPair (picardCoreProjection p) (F.left.app d₁ s)
        (eqToHom (congrArg (fun c ↦ (c.app d₁ s).obj (Fin.last 1)) (Over.w F)) ≫ b)) := by
  let a := CommaRect.ofPair q s b
  have h := NatTrans.congr_app (mapOfTotal_quotient p q F one) d₁
  refine (ConcreteCategory.congr_hom h a).trans ?_
  exact congrArg (((GammaNormalize.quotientMap (PicardGamma.diagram (picardCoreProjection p))).app one).app d₁)
    (CommaRect.LBf_ofPair F.left (Over.w F) s b)

theorem mapOfTotal_rectifiedFiberEdge (p : ℕ) [Fact p.Prime] {Z : SSet.{1}}
    (q : Z ⟶ CoCart.NFin.{1})
    (F : Over.mk q ⟶ Over.mk (picardCoreProjection p))
    (s : Z.obj d₁) (h : (q.app d₁ s).obj (Fin.last 1) = CoCart.pt 1)
    (t : (CommaRect.Eb (picardCoreProjection p) (CoCart.pt 1) : SSet.{1}).obj d₁)
    (ht : F.left.app d₁ s = t.val) :
    (PtSSet.toSSet.map ((mapOfTotal p q F).hom.app one)).app d₁
      (((GammaNormalize.quotientMap (PicardGamma.diagram q)).app one).app d₁
        (CommaRect.ofPair q s (eqToHom h))) =
    ((GammaNormalize.quotientMap (PicardGamma.diagram (picardCoreProjection p))).app one).app d₁
      ((CommaRect.incl (picardCoreProjection p) (CoCart.pt 1)).app d₁ t) := by
  refine (mapOfTotal_rectifiedEdgeOfPair p q F s (eqToHom h)).trans ?_
  let q' := picardCoreProjection p
  let r := F.left.app d₁ s
  let norm := ((GammaNormalize.quotientMap (PicardGamma.diagram q')).app one).app d₁
  have k : (q'.app d₁ r).obj (Fin.last 1) = (q.app d₁ s).obj (Fin.last 1) :=
    congrArg (fun c ↦ (c.app d₁ s).obj (Fin.last 1)) (Over.w F)
  have he := congrArg (fun b : (q'.app d₁ r).obj (Fin.last 1) ⟶ CoCart.pt 1 ↦
    norm (CommaRect.ofPair q' r b)) (eqToHom_trans k h)
  exact he.trans (congrArg norm (ofPair_eq_fibreInclude q' (CoCart.pt 1) t r ht (k.trans h)))

section

variable (p : ℕ) [Fact p.Prime] (I : Vec 1)
  (f : GK (rankOneFactors (singularLocalTwoSphere p) I))
  (h : MayOperatorBarGrothLaws (singularLocalTwoSphere p))

private abbrev Xp (p : ℕ) [Fact p.Prime] := singularLocalTwoSphere p
private abbrev outputMap := PtSSet.toSSet.map ((sphereMayOperatorBarToPicard p h).hom.app one)
private abbrev outputFibre := ((GammaNormalize.quotientMap
  (PicardGamma.diagram (picardCoreProjection p))).app one).app d₁

set_option maxHeartbeats 1000000 in
theorem originalMayRightLeg_initial :
    (outputMap p h).app d₁ (mayF4RectifiedInitialEdge (Xp p) I f) =
      outputFibre p ((CommaRect.incl (picardCoreProjection p) (CoCart.pt 1)).app d₁
        (mayF4RightFibreInitial p I f h)) := by
  unfold outputMap outputFibre sphereMayOperatorBarToPicard mayF4RectifiedInitialEdge
  exact mapOfTotal_rectifiedFiberEdge p (mayOperatorBarFirstProjection (Xp p))
    (sphereMayOperatorBarPicardOver p h) (mayF4InitialSubdivisionEdge (Xp p) I f)
    (mayF4InitialSubdivision_base (Xp p) I f) (mayF4RightFibreInitial p I f h) rfl

set_option maxHeartbeats 1000000 in
theorem originalMayRightLeg_terminal :
    (outputMap p h).app d₁ (mayF4RectifiedEdge (Xp p) I f) =
      outputFibre p ((CommaRect.incl (picardCoreProjection p) (CoCart.pt 1)).app d₁
        (mayF4RightFibreTerminal p I f h)) := by
  unfold outputMap outputFibre sphereMayOperatorBarToPicard mayF4RectifiedEdge mayF4SubdivisionPair
  exact mapOfTotal_rectifiedFiberEdge p (mayOperatorBarFirstProjection (Xp p))
    (sphereMayOperatorBarPicardOver p h) (mayF4SubdivisionEdge (Xp p) I f) _
    (mayF4RightFibreTerminal p I f h) rfl

end

end StableAdams.EvenPicardSpectrum.MayRectification
