module

public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.RelativeCoreLift
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.Zigzag.RectifiedTotal
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PrefixSlice StableAdams.SectionedFibrationClassification.RelNerve StableAdams.PicardGammaSpace
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.AlgebraicPermutativeCategories.PicardCore
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev Y (p : ℕ) := specY (WJp p)
private abbrev Y₁ (p : ℕ) := (Y p).obj (CoCart.pt 1)
private abbrev q (p : ℕ) := proj (Y p)
private abbrev hm (p : ℕ) := specJp_isSymMonPresentation p
private abbrev v := CommaRect.bv (CoCart.pt.{1} 1)
private abbrev i₁ (p : ℕ) := fiberIncl (Y p) (CoCart.pt 1)

private theorem nativeUnaryInclusion_over (p : ℕ) :
    i₁ p ≫ q p = SSet.const v := by
  rw [fiberIncl_mem]; rfl

theorem nativeUnaryEdge_coCartesian (p : ℕ) [Fact p.Prime] (e : Δ[1] ⟶ Y₁ p)
    (he : StableAdams.SectionedFibrationClassification.QCat.IsEquivEdge (SSet.Edge.mk' (SSet.yonedaEquiv e))) :
    IsCoCartesian (q p) (e ≫ i₁ p) := by
  letI := (hm p).1.1
  letI : (ContrFiber.fib (q p) v : SSet.{1}).Quasicategory :=
    Span.fib_quasicategory (q p) v
  let j : Y₁ p ⟶ (ContrFiber.fib (q p) v : SSet.{1}) :=
    ContrFiber.fibLift (q p) v (i₁ p) (nativeUnaryInclusion_over p)
  let a : (Δ[1] : SSet.{1}) ⟶ (ContrFiber.fib (q p) v : SSet.{1}) := e ≫ j
  have ha : CTest.EqE a := CTest.eqE_comp e j he
  have h := (RelativeCore.fiber_edge_iff (q p) v a).2 ha
  have hcomp : a ≫ (ContrFiber.fib (q p) v).ι = e ≫ i₁ p :=
    (Category.assoc _ _ _).trans
      (congrArg (e ≫ ·) (ContrFiber.fibLift_ι (q p) v (i₁ p) (nativeUnaryInclusion_over p)))
  exact hcomp ▸ h

section

variable (p : ℕ) [Fact p.Prime] {Z : SSet.{1}} (T : Z ⟶ Y₁ p)
  (hT : ∀ e : (Δ[1] : SSet.{1}) ⟶ Z,
    StableAdams.SectionedFibrationClassification.QCat.IsEquivEdge (SSet.Edge.mk' (SSet.yonedaEquiv (e ≫ T))))

include hT in
private theorem nativeUnaryMap_coCartesian (e : Δ[1] ⟶ Z) :
    IsCoCartesian (q p) (e ≫ (T ≫ i₁ p)) :=
  ((Category.assoc e T (i₁ p)) ▸ nativeUnaryEdge_coCartesian p (e ≫ T) (hT e))

private theorem nativeUnaryMap_over :
    (T ≫ i₁ p) ≫ q p = SSet.const (CommaRect.bv (CoCart.pt 1)) := by
  rw [Category.assoc, nativeUnaryInclusion_over, SSet.comp_const]

def nativeUnaryRetain
    (hV : ∀ z : Z _⦋0⦌, vertexPredicate (q p) (hm p)
      ((relativeLift (q p) (T ≫ i₁ p) (nativeUnaryMap_coCartesian p T hT)).app _ z)) :
    Z ⟶ (CommaRect.Eb (picardCoreProjection p) (CoCart.pt 1) : SSet.{1}) :=
  ContrFiber.fibLift (picardCoreProjection p) (CommaRect.bv (CoCart.pt 1))
    (picardLift (q p) (hm p) (T ≫ i₁ p) (nativeUnaryMap_coCartesian p T hT) hV) (by
      change _ ≫ InvertiblePresentation.projection (q p) (hm p) = _
      rw [← InvertiblePresentation.inclusion_over (q p) (hm p), ← Category.assoc,
        picardLift_inclusion]
      exact nativeUnaryMap_over p T)

theorem nativeUnaryRetain_inclusion
    (hV : ∀ z : Z _⦋0⦌, vertexPredicate (q p) (hm p)
      ((relativeLift (q p) (T ≫ i₁ p) (nativeUnaryMap_coCartesian p T hT)).app _ z)) :
    nativeUnaryRetain p T hT hV ≫
        (CommaRect.Eb (picardCoreProjection p) (CoCart.pt 1)).ι ≫
          InvertiblePresentation.inclusion (q p) (hm p) = T ≫ i₁ p := by
  rw [← Category.assoc, nativeUnaryRetain, ContrFiber.fibLift_ι, picardLift_inclusion]

end

end StableAdams.EvenPicardSpectrum.MayRectification
