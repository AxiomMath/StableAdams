module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.Zigzag.RectifiedTotal
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.TriangleLift
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.SectionedFibrationClassification.QCat StableAdams.PicardGammaSpace
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]

private abbrev Y := specY (WJp p)
private abbrev Y₁ := (Y p).obj (CoCart.pt 1)
private abbrev V := (CommaRect.Eb (picardCoreProjection p) (CoCart.pt 1) : SSet.{1})
private abbrev k := fiberIncl (Y p) (CoCart.pt 1)
private abbrev inc := (CommaRect.Eb (picardCoreProjection p) (CoCart.pt 1)).ι ≫
  InvertiblePresentation.inclusion (proj (Y p)) (specJp_isSymMonPresentation p)
private abbrev vertex₂ (j : Fin 3) : (Δ[2] : SSet.{1}) _⦋0⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋2⦌ j)

private theorem face_image_eq {A B C : SSet.{1}} (f : A ⟶ C) (g : B ⟶ C)
    (t : A _⦋2⦌) (s : B _⦋2⦌) (ht : f.app _ t = g.app _ s) (i : Fin 3) :
    f.app _ (A.δ i t) = g.app _ (B.δ i s) := by
  let δ := (SimplexCategory.δ i : ⦋1⦌ ⟶ ⦋2⦌).op
  exact (NatTrans.naturality_apply f δ t).trans
    ((congrArg (C.map δ) ht).trans (NatTrans.naturality_apply g δ s).symm)

private theorem retainedFace_ambient (σ : (Y₁ p) _⦋2⦌)
    (T : (Δ[2] : SSet.{1}) ⟶ V p)
    (hT : T ≫ inc p = SSet.yonedaEquiv.symm σ ≫ k p) (i : Fin 3) :
    (inc p).app _ ((V p).δ i (SSet.yonedaEquiv T)) = (k p).app _ ((Y₁ p).δ i σ) := by
  have hσ : (inc p).app _ (SSet.yonedaEquiv T) = (k p).app _ σ := by
    rw [← SSet.yonedaEquiv_comp, hT, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact face_image_eq (inc p) (k p) (SSet.yonedaEquiv T) σ hσ i

theorem retainNativeUnaryRectangle (σ τ : (Y₁ p) _⦋2⦌)
    (hσ₂ : IsEquivEdge (SSet.Edge.mk' ((Y₁ p).δ 2 σ)))
    (hσ₀ : IsEquivEdge (SSet.Edge.mk' ((Y₁ p).δ 0 σ)))
    (hτ₂ : IsEquivEdge (SSet.Edge.mk' ((Y₁ p).δ 2 τ)))
    (hτ₀ : IsEquivEdge (SSet.Edge.mk' ((Y₁ p).δ 0 τ)))
    (hdiag : (Y₁ p).δ 1 σ = (Y₁ p).δ 1 τ)
    (a b a' b' : (V p) _⦋0⦌)
    (hcσ : ∀ j : Fin 3, (inc p).app _ (![a, b, b'] j) =
      (k p).app _ ((SSet.yonedaEquiv.symm σ).app _ (vertex₂ j)))
    (hcτ : ∀ j : Fin 3, (inc p).app _ (![a, a', b'] j) =
      (k p).app _ ((SSet.yonedaEquiv.symm τ).app _ (vertex₂ j)))
    (e : (V p).Edge a b) (f : (V p).Edge a' b')
    (he : (inc p).app _ e.edge = (k p).app _ ((Y₁ p).δ 2 σ))
    (hf : (inc p).app _ f.edge = (k p).app _ ((Y₁ p).δ 0 τ)) :
    ∃ T S : (Δ[2] : SSet.{1}) ⟶ V p,
      T ≫ inc p = SSet.yonedaEquiv.symm σ ≫ k p ∧
      S ≫ inc p = SSet.yonedaEquiv.symm τ ≫ k p ∧
      (∀ j : Fin 3, T.app _ (vertex₂ j) = ![a, b, b'] j) ∧
      (∀ j : Fin 3, S.app _ (vertex₂ j) = ![a, a', b'] j) ∧
      (V p).δ 2 (SSet.yonedaEquiv T) = e.edge ∧
      (V p).δ 0 (SSet.yonedaEquiv S) = f.edge ∧
      (V p).δ 1 (SSet.yonedaEquiv T) = (V p).δ 1 (SSet.yonedaEquiv S) := by
  obtain ⟨T, hT, hTv⟩ := retainNativeUnaryTriangle p σ hσ₂ hσ₀ ![a, b, b'] hcσ
  obtain ⟨S, hS, hSv⟩ := retainNativeUnaryTriangle p τ hτ₂ hτ₀ ![a, a', b'] hcτ
  refine ⟨T, S, hT, hS, hTv, hSv,
    retainNativeUnaryTriangle_face p σ T hT 2 e.edge he,
    retainNativeUnaryTriangle_face p τ S hS 0 f.edge hf, ?_⟩
  apply retainNativeUnaryTriangle_face p σ T hT 1
  exact (retainedFace_ambient p τ S hS 1).trans (congrArg ((k p).app _) hdiag.symm)

end StableAdams.EvenPicardSpectrum.MayRectification
