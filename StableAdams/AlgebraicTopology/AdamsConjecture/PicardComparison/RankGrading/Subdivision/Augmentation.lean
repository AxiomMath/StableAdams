module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.Subdivision.Fiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.GammaCylinder
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.FiberInclusion
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.CounitHomotopyEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.PicardGammaSpace

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

theorem counit_LBf_fiber_simplex {n : ℕ} {K : SSet.{1}} {π : K ⟶ CoCart.NFin.{1}}
    {Y : CoCart.FinS.{1} ⥤ SSet.{1}} (a : K ⟶ RelNerve.RN Y)
    (ha : a ≫ RelNerve.proj Y = π) (b : CoCart.FinS.{1}) (c : K _⦋n⦌)
    (x : (Y.obj b) _⦋n⦌) (h : (π.app (op ⦋n⦌) c).obj (Fin.last n) = b)
    (hβ : a.app (op ⦋n⦌) c = (RelNerve.fiberIncl Y b).app (op ⦋n⦌) x) :
    (CommaRect.counitApp Y b).app (op ⦋n⦌)
      ((CommaRect.LBf a ha b).app (op ⦋n⦌) (CommaRect.ofPair π c (eqToHom h))) = x := by
  refine (congrArg (fun y ↦ (CommaRect.counitApp Y b).app (op ⦋n⦌) y)
    (CommaRect.LBf_ofPair a ha c (eqToHom h))).trans ?_
  have hpair :
      CommaRect.ofPair (RelNerve.proj Y) (a.app (op ⦋n⦌) c)
        (eqToHom (congrArg (fun y : ComposableArrows _ n ↦ y.obj (Fin.last n))
          (congrArg (fun F ↦ F.app (op ⦋n⦌) c) ha)) ≫ eqToHom h) =
        CommaRect.secFun Y b x := by
    apply CommaRect.ofPair_eq_of Y b hβ
    rw [eqToHom_trans]
    exact (Category.comp_id _).symm
  refine (congrArg (fun y ↦ (CommaRect.counitApp Y b).app (op ⦋n⦌) y) hpair).trans ?_
  have hsec := congrArg (fun f : Y.obj b ⟶ Y.obj b ↦ f.app (op ⦋n⦌) x)
    (CommaRect.secC_counit Y b)
  change (CommaRect.counitApp Y b).app (op ⦋n⦌) (CommaRect.secFun Y b x) = x at hsec
  exact hsec


private theorem augmentation_on_fibre {Z K : SSet.{1}} (A : GammaSpace.{1})
    (π : Z ⟶ CoCart.NFin) (a : Over.mk π ⟶ Over.mk (rectifiedProjection A)) (m : ℕ)
    (F : K ⟶ (CommaRect.Eb π (CoCart.pt m)).toSSet)
    (f : K ⟶ (rectifiedTotalDiagram A).obj (CoCart.pt m))
    (hβ : F ≫ (CommaRect.Eb π (CoCart.pt m)).ι ≫ a.left =
      f ≫ RelNerve.fiberIncl (rectifiedTotalDiagram A) (CoCart.pt m)) :
    (F ≫ gammaFibreInclude π m) ≫ PtSSet.toSSet.map
      ((augmentationOfSpan A π a).hom.app (FinPt.of m)) = f := by
  ext U s
  let t := F.app U s
  let x := f.app U s
  have hbase := ConcreteCategory.congr_hom (NatTrans.congr_app
    (ContrFiber.fib_ι_q π (CommaRect.bv (CoCart.pt m))) U) t
  have h : (π.app U t.val).obj (Fin.last U.unop.len) = CoCart.pt m :=
    congrArg (fun z : ComposableArrows _ U.unop.len => z.obj (Fin.last _)) hbase
  let raw := PicardOverBase.rawFunctor.map a ≫ counitOnFinitePointed A
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app
    (quotient_normalizeTo raw (FinPt.of m)) U) ((CommaRect.incl π (CoCart.pt m)).app U t)
  refine he.trans ?_
  change (CommaRect.counitApp (rectifiedTotalDiagram A) (CoCart.pt m)).app U
    ((CommaRect.LBf a.left (Over.w a) (CoCart.pt m)).app U
       ((CommaRect.incl π (CoCart.pt m)).app U t)) = x
  rw [← ofPair_eq_fibreInclude π (CoCart.pt m) t t.val rfl h]
  exact counit_LBf_fiber_simplex a.left (Over.w a) (CoCart.pt m) t.val x h
    (ConcreteCategory.congr_hom (NatTrans.congr_app hβ U) s)
variable (X : PtSSet.{1}) (m : ℕ)
private abbrev A := inversePairLabelMay X
private abbrev q := mayOperatorBarFirstProjection X
private abbrev a := mayOperatorBarFirstOver X ≫ operatorBarToTotal (A X)
private abbrev Y := rectifiedTotalDiagram (A X)
private abbrev b := CoCart.pt m

def nativeMaySubdivisionInclude := nativeMaySubdivisionFibre X m ≫ gammaFibreInclude (q X) m

theorem nativeMaySubdivisionAugmentation :
    nativeMaySubdivisionInclude X m ≫ PtSSet.toSSet.map
      ((augmentationOfSpan (A X) (q X) (a X)).hom.app (FinPt.of m)) =
        firstVertexMap ((Y X).obj (b m)) :=
  augmentation_on_fibre _ _ _ _ _ _ (nativeMaySubdivisionFibre_beta X m)

theorem nativeMaySubdivisionInclude_weak :
    SSetW.IsWeakEquivalence (nativeMaySubdivisionInclude X m) := by
  let n := FinPt.of m
  have h := mayOperatorBarAugmentation_levelWeak X n
  change SSetW.IsWeakEquivalence (PtSSet.toSSet.map
    ((augmentationOfSpan (A X) (q X) (a X) ≫ forgetLabelPairs X ≫
      (mayZeroSectionLabelIso X).inv).hom.app n)) at h
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app, Functor.map_comp, Functor.map_comp] at h
  have haug := SSetW.IsWeakEquivalence.of_comp_left
    ((forgetLabelPairs_levelWeak X n).comp (SSetW.isWeakEquivalence_of_isIso
      (PtSSet.toSSet.map ((mayZeroSectionLabelIso X).inv.hom.app n)))) h
  exact SSetW.IsWeakEquivalence.of_comp_left haug
    ((nativeMaySubdivisionAugmentation X m).symm ▸ firstVertexMap_weak _)

end StableAdams.EvenPicardSpectrum.MayRectification
