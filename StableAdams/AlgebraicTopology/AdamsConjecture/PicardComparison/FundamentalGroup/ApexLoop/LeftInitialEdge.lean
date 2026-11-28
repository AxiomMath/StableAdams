module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.MayGammaSpaceEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.RectifiedEdgeImage
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.CounitFiberEdge
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.ParallelEdges
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.Augmentation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
Kitchloo, Theorem 5.11 and its proof (the generator calculation).

Left-leg image of the initial rectified edge: its augmentation is the degenerate edge at the source
vertex of the original May simplex, and the original May simplex is a loop.
-/

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.PicardGammaSpace
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev d₁ := op ⦋1⦌
private abbrev one := FinPt.of 1

/-- A simplicial map commutes with `σ 0 ∘ δ 1` on edges. -/
theorem app_sigma_delta {S T : SSet.{1}} (f : S ⟶ T) (x : S _⦋1⦌) :
    f.app d₁ (S.σ 0 (S.δ 1 x)) = T.σ 0 (T.δ 1 (f.app d₁ x)) :=
  (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.σ (n := 0) 0).op) (S.δ 1 x)).trans
    (congrArg (T.σ 0)
      (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (n := 0) 1).op) x))

theorem app_delta {S T : SSet.{1}} (f : S ⟶ T) (i : Fin 2) (x : S _⦋1⦌) :
    f.app (op ⦋0⦌) (S.δ i x) = T.δ i (f.app d₁ x) :=
  ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (n := 0) i).op) x

variable (X : PtSSet.{1}) (J : Vec 1) (g : GK (rankOneFactors X J))

private abbrev fib := (mayOperatorBarDiagram X).obj (CoCart.pt 1)

/-- The degenerate edge at the source of the unary constant simplex, in the fibre over `pt 1`. -/
def mayF4UnarySourceDegenerate : (fib X) _⦋1⦌ :=
  (fib X).σ 0 ((fib X).δ 1 (mayUnaryConstantSimplex X (mayF4UnaryArrow X J g)))

theorem mayF4InitialSubdivision_beta :
    ((firstVertexMap (mayOperatorBar X)) ≫ OpRec.beta (mayOperatorBarDiagram X)).app
        d₁ (mayF4InitialSubdivisionEdge X J g) =
      (RelNerve.fiberIncl (mayOperatorBarDiagram X) (CoCart.pt 1)).app d₁
        (mayF4UnarySourceDegenerate X J g) := by
  have ht := mayF4Subdivision_beta X J g
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, mayF4Subdivision_first] at ht
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, mayF4InitialSubdivision_first]
  refine (app_sigma_delta (OpRec.beta (mayOperatorBarDiagram X)) _).trans ?_
  rw [ht]
  exact (app_sigma_delta (RelNerve.fiberIncl (mayOperatorBarDiagram X) (CoCart.pt 1)) _).symm

private theorem mayF4InitialSubdivision_base' :
    ((mayOperatorBarFirstProjection X).app d₁ (mayF4InitialSubdivisionEdge X J g)).obj (Fin.last 1) =
      CoCart.pt 1 := by
  change ((nerveMap (firstTag (mayOperatorBarTag X))).app d₁
    (mayF4InitialSubdivisionEdge X J g)).obj (Fin.last 1) = _
  rw [nerveMap_firstTag]
  change ((mayOperatorBarTag X).app d₁
    ((firstVertexMap (mayOperatorBar X)).app d₁ (mayF4InitialSubdivisionEdge X J g))).obj (Fin.last 1) = _
  rw [mayF4InitialSubdivision_first]
  rfl

/-- The comma pair whose normalized class is `mayF4RectifiedInitialEdge`. -/
def mayF4InitialSubdivisionPair : (PicardGamma.diagram (mayOperatorBarFirstProjection X)).obj one _⦋1⦌ :=
  CommaRect.ofPair (mayOperatorBarFirstProjection X) (mayF4InitialSubdivisionEdge X J g)
    (eqToHom (mayF4InitialSubdivision_base' X J g))

theorem mayF4RectifiedInitialEdge_eq :
    mayF4RectifiedInitialEdge X J g =
      ((GammaNormalize.quotientMap (PicardGamma.diagram (mayOperatorBarFirstProjection X))).app one).app
        d₁ (mayF4InitialSubdivisionPair X J g) := rfl

theorem mayF4_rawAugmentation_initial :
    let A := inversePairLabelMay X
    let a := mayOperatorBarFirstOver X ≫ operatorBarToTotal A
    ((PicardOverBase.rawFunctor.map a ≫ counitOnFinitePointed A).app one).app
      d₁ (mayF4InitialSubdivisionPair X J g) = mayF4UnarySourceDegenerate X J g := by
  intro A a
  let Y := rectifiedTotalDiagram A
  let b := CoCart.pt 1
  let x := mayF4UnarySourceDegenerate X J g
  let c := mayF4InitialSubdivisionEdge X J g
  let h := mayF4InitialSubdivision_base' X J g
  change (CommaRect.counitApp Y b).app d₁
    ((CommaRect.LBf a.left (Over.w a) b).app d₁
      (CommaRect.ofPair (mayOperatorBarFirstProjection X) c (eqToHom h))) = x
  have hβ : a.left.app d₁ c = (RelNerve.fiberIncl Y b).app d₁ x :=
    mayF4InitialSubdivision_beta X J g
  exact counit_LBf_fiber a.left (Over.w a) b c x h hβ

theorem mayF4NormalizedAugmentation_initialEdge :
    GammaHom.ap (augmentationOfSpan (inversePairLabelMay X) (mayOperatorBarFirstProjection X)
      (mayOperatorBarFirstOver X ≫ operatorBarToTotal (inversePairLabelMay X))) 1 d₁
        (mayF4RectifiedInitialEdge X J g) = mayF4UnarySourceDegenerate X J g := by
  let A := inversePairLabelMay X
  let a := mayOperatorBarFirstOver X ≫ operatorBarToTotal A
  let raw := PicardOverBase.rawFunctor.map a ≫ counitOnFinitePointed A
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (quotient_normalizeTo raw one) d₁)
    (mayF4InitialSubdivisionPair X J g)
  change GammaHom.ap (augmentationOfSpan A (mayOperatorBarFirstProjection X) a) 1 d₁
      (mayF4RectifiedInitialEdge X J g) = _ at h
  exact h.trans (mayF4_rawAugmentation_initial X J g)

private abbrev L := PtSSet.toSSet.obj ((StableAdams.EvenPicardSpectrum.mayZeroSectionGamma X).obj.obj one)

/-- A Γ-space map commutes with `σ 0 ∘ δ 1` on edges of the first space. -/
theorem GammaHom.ap_sigma_delta {A B : GammaSpace.{1}} (f : A ⟶ B)
    (x : (PtSSet.toSSet.obj (A.obj.obj one)) _⦋1⦌) :
    GammaHom.ap f 1 d₁ ((PtSSet.toSSet.obj (A.obj.obj one)).σ 0
        ((PtSSet.toSSet.obj (A.obj.obj one)).δ 1 x)) =
      (PtSSet.toSSet.obj (B.obj.obj one)).σ 0
        ((PtSSet.toSSet.obj (B.obj.obj one)).δ 1 (GammaHom.ap f 1 d₁ x)) :=
  app_sigma_delta (PtSSet.toSSet.map (f.hom.app one)) x

set_option maxHeartbeats 1000000 in
theorem mayF4Augmentation_initialEdge :
    (((mayOperatorBarAugmentation X).hom.app one).app d₁).toFun (mayF4RectifiedInitialEdge X J g) =
      (L X).σ 0 ((L X).δ 1 (mayF4OriginalZeroSimplex X J g)) := by
  have h2 : GammaHom.ap (forgetLabelPairs X ≫ (mayZeroSectionLabelIso X).inv) 1 d₁
      (mayUnaryConstantSimplex X (mayF4UnaryArrow X J g)) = mayF4OriginalZeroSimplex X J g :=
    (GammaHom.ap_comp (forgetLabelPairs X) (mayZeroSectionLabelIso X).inv 1 d₁ _).trans
      ((congrArg (GammaHom.ap (mayZeroSectionLabelIso X).inv 1 d₁) (mayF4MarkedProjection X J g)).trans
        (GammaHom.inv_hom_apply (mayZeroSectionLabelIso X) 1 d₁ _))
  refine (congrArg (fun f => GammaHom.ap f 1 d₁ (mayF4RectifiedInitialEdge X J g))
      (mayOperatorBarAugmentation_eq_comp X)).trans ?_
  refine (GammaHom.ap_comp _ (forgetLabelPairs X ≫ (mayZeroSectionLabelIso X).inv) 1 d₁ _).trans ?_
  refine (congrArg (GammaHom.ap (forgetLabelPairs X ≫ (mayZeroSectionLabelIso X).inv) 1 d₁)
    (mayF4NormalizedAugmentation_initialEdge X J g)).trans ?_
  refine (GammaHom.ap_sigma_delta (forgetLabelPairs X ≫ (mayZeroSectionLabelIso X).inv)
    (mayUnaryConstantSimplex X (mayF4UnaryArrow X J g))).trans ?_
  exact congrArg (fun z => (L X).σ 0 ((L X).δ 1 z)) h2

/-- The same statement through `PtSSet.toSSet.map`. -/
theorem mayF4Augmentation_initialEdge' :
    (PtSSet.toSSet.map ((mayOperatorBarAugmentation X).hom.app one)).app d₁
        (mayF4RectifiedInitialEdge X J g) =
      (L X).σ 0 ((L X).δ 1 (mayF4OriginalZeroSimplex X J g)) :=
  mayF4Augmentation_initialEdge X J g

/-- The original May simplex of a rank-one frame is a loop. -/
theorem mayF4OriginalZeroSimplex_loop :
    (L X).δ 1 (mayF4OriginalZeroSimplex X J g) = (L X).δ 0 (mayF4OriginalZeroSimplex X J g) := by
  let f := PtSSet.toSSet.map ((mayOperatorBarAugmentation X).hom.app one)
  have ht : f.app d₁ (mayF4RectifiedEdge X J g) = mayF4OriginalZeroSimplex X J g :=
    mayF4Augmentation_edge X J g
  have hi := mayF4Augmentation_initialEdge' X J g
  have h0 : (L X).δ 0 ((L X).σ 0 ((L X).δ 1 (mayF4OriginalZeroSimplex X J g))) =
      (L X).δ 0 (mayF4OriginalZeroSimplex X J g) :=
    (congrArg ((L X).δ 0) hi).symm.trans <|
      (app_delta f 0 (mayF4RectifiedInitialEdge X J g)).symm.trans <|
        (congrArg (f.app (op ⦋0⦌)) (mayF4Rectified_target_eq X J g)).trans <|
          (app_delta f 0 (mayF4RectifiedEdge X J g)).trans (congrArg ((L X).δ 0) ht)
  refine Eq.trans ?_ h0
  exact (ConcreteCategory.congr_hom ((L X).δ_comp_σ_self (i := (0 : Fin 1)))
    ((L X).δ 1 (mayF4OriginalZeroSimplex X J g))).symm

end StableAdams.EvenPicardSpectrum.MayRectification
