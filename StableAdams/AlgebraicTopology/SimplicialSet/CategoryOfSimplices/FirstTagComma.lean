module

public import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.FirstVertexMap
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.CostructuredArrowPullback
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CommaRect
open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA
open StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

theorem firstVertexMap_natural {K L : SSet.{u}} (f : K ⟶ L) :
    nerveMap (simplexCategoryMap f) ≫ firstVertexMap L = firstVertexMap K ≫ f := by
  have h : nerveMap (simplexCategoryMap f) ≫ (simplexNerveDown L).hom ≫ SpecialCommaU.elToB L =
      (simplexNerveDown K).hom ≫ SpecialCommaU.elToB K ≫ IndexBarU.Bmap f := by
    ext U x
    rfl
  simp only [firstVertexMap, ← Category.assoc] at ⊢ h
  rw [h]
  simp only [Category.assoc, IndexBarU.ev_naturality]

variable {K : SSet.{u}} {B : Type u} [SmallCategory B] (π : K ⟶ nerve B) (b : B)

def firstCommaMap :
    nerve (simplexCategoryOf (LB π b)) ⟶ LB (nerveMap (firstTag π)) b :=
  pullback.lift
    (nerveMap (simplexCategoryMap (pullback.fst π (fgt b))))
    (firstVertexMap (LB π b) ≫ pullback.snd π (fgt b)) (by
      rw [nerveMap_firstTag, ← Category.assoc, firstVertexMap_natural,
        Category.assoc, pullback.condition, Category.assoc])

def firstCommaFunctor : simplexCategoryOf (LB π b) ⥤ CostructuredArrow (firstTag π) b :=
  (nerveFunctor.{u, u}.preimage
    (show nerveFunctor.obj (Cat.of (simplexCategoryOf (LB π b))) ⟶
        nerveFunctor.obj (Cat.of (CostructuredArrow (firstTag π) b))
      from firstCommaMap π b ≫ (CostructuredArrowNerve.LBCAIso (firstTag π) b).hom)).toFunctor

theorem nerveMap_firstCommaFunctor :
    nerveMap (firstCommaFunctor π b) =
      firstCommaMap π b ≫ (CostructuredArrowNerve.LBCAIso (firstTag π) b).hom :=
  nerveFunctor.{u, u}.map_preimage
    (show nerveFunctor.obj (Cat.of (simplexCategoryOf (LB π b))) ⟶
        nerveFunctor.obj (Cat.of (CostructuredArrow (firstTag π) b))
      from firstCommaMap π b ≫ (CostructuredArrowNerve.LBCAIso (firstTag π) b).hom)

theorem firstCommaMap_fac :
    firstCommaMap π b ≫ LBf (firstVertexMap K) (nerveMap_firstTag π).symm b =
      firstVertexMap (LB π b) := by
  apply pullback.hom_ext
  · rw [Category.assoc, LBf_fst, ← Category.assoc, firstCommaMap, pullback.lift_fst]
    exact firstVertexMap_natural _
  · rw [Category.assoc, LBf_snd]
    exact pullback.lift_snd _ _ _

/-- The remaining geometric proof of weakness is finality of the actual comma functors. -/
theorem firstVertexMap_WL_of_final
    (h : ∀ (b : B) (x : CostructuredArrow (firstTag (K := K) (B := B) π) b),
      WContr.{u} (nerve.{u, u} (StructuredArrow x (firstCommaFunctor (K := K) (B := B) π b)))) :
    IsWL.{u} (nerveMap (firstTag (K := K) (B := B) π)) π
      (firstVertexMap K) (nerveMap_firstTag (K := K) (B := B) π).symm := by
  intro b
  have hn := theoremA (firstCommaFunctor π b) (h b)
  rw [nerveMap_firstCommaFunctor] at hn
  have hm := SSetW.IsWeakEquivalence.of_comp_left
    (SSetW.isWeakEquivalence_of_isIso (CostructuredArrowNerve.LBCAIso (firstTag π) b).hom) hn
  exact SSetW.IsWeakEquivalence.of_comp_right hm
    ((firstCommaMap_fac π b).symm ▸ firstVertexMap_weak (LB π b))

end StableAdams.EvenPicardSpectrum.MayRectification
