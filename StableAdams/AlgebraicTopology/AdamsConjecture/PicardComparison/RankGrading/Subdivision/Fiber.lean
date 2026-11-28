module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.Zigzag.Augmentation
import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.FirstTagComma
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.PicardGammaSpace StableAdams.SectionedFibrationClassification
open StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1}) (m : ℕ)
private abbrev Y := rectifiedTotalDiagram (inversePairLabelMay X)
private abbrev b := CoCart.pt m
abbrev nativeMayLabelSubdivision := nerve (simplexCategoryOf ((Y X).obj (b m)))

private abbrev raw := OpRec.ιF (OpRec.ofFunctor (Y X)) (b m)
private abbrev liftSub := nerveMap (simplexCategoryMap (raw X m))
private abbrev first := firstVertexMap ((Y X).obj (b m))

private theorem liftSub_first :
    liftSub X m ≫ firstVertexMap (mayOperatorBar X) = first X m ≫ raw X m :=
  firstVertexMap_natural (raw X m)

private theorem liftSub_beta :
    liftSub X m ≫ firstVertexMap (mayOperatorBar X) ≫ OpRec.beta (Y X) =
      first X m ≫ fiberIncl (Y X) (b m) := by
  rw [← Category.assoc, liftSub_first]
  exact (Category.assoc (first X m) (raw X m) (OpRec.beta (Y X))).trans
    (congrArg (first X m ≫ ·) (OpRec.ιF_beta (Y X) (b m)))

private theorem liftSub_over :
    liftSub X m ≫ mayOperatorBarFirstProjection X = SSet.const (CommaRect.bv (b m)) := by
  change liftSub X m ≫ nerveMap (firstTag (mayOperatorBarTag X)) = _
  rw [nerveMap_firstTag]
  change liftSub X m ≫ firstVertexMap (mayOperatorBar X) ≫ OpRec.tproj (OpRec.ofFunctor (Y X)) = _
  rw [← OpRec.beta_proj, ← Category.assoc (firstVertexMap _), ← Category.assoc, liftSub_beta]
  refine (Category.assoc (first X m) (fiberIncl (Y X) (b m)) (proj (Y X))).trans ?_
  exact (congrArg (first X m ≫ ·) (fiberIncl_mem (Y := Y X) (b m))).trans (by
    ext U s
    apply CategoryTheory.Functor.ext (fun _ => rfl))

/-- Subdivided simplices of the actual inverse-pair labels enter the strict May fibre over their arity. -/
def nativeMaySubdivisionFibre : nativeMayLabelSubdivision X m ⟶
    (CommaRect.Eb (mayOperatorBarFirstProjection X) (b m)).toSSet :=
  ContrFiber.fibLift _ _ (liftSub X m) (liftSub_over X m)

theorem nativeMaySubdivisionFibre_beta :
    nativeMaySubdivisionFibre X m ≫ (CommaRect.Eb (mayOperatorBarFirstProjection X) (b m)).ι ≫
      firstVertexMap (mayOperatorBar X) ≫ OpRec.beta (Y X) = first X m ≫ fiberIncl (Y X) (b m) :=
  (Category.assoc _ _ _).symm.trans (liftSub_beta X m)

end StableAdams.EvenPicardSpectrum.MayRectification
