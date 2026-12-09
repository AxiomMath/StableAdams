module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.LocalizedRectangles
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.RectangleEquivalences
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.RectangleLift
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.SectionedFibrationClassification.QCat StableAdams.PicardGammaSpace
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

open StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

private abbrev vertex (j : Fin 3) : (Δ[2] : SSet.{1}) _⦋0⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋2⦌ j)

private theorem corner {K : SSet.{1}} (t : K _⦋2⦌) (j : Fin 3) (m : Fin 2) (n : Fin 3)
    (h : SimplexCategory.const ⦋0⦌ ⦋2⦌ j =
      (SimplexCategory.δ m : ⦋0⦌ ⟶ ⦋1⦌) ≫ SimplexCategory.δ n) :
    (SSet.yonedaEquiv.symm t).app _ (vertex j) = K.δ m (K.δ n t) := by
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, h, op_comp, Functor.map_comp_apply]
  rfl

private theorem endpoints {A B C : SSet.{1}} (f : A ⟶ C) (k : B ⟶ C)
    {a b : A _⦋0⦌} (e : A.Edge a b) (d : B _⦋1⦌) (he : f.app _ e.edge = k.app _ d) :
    f.app _ a = k.app _ (B.δ 1 d) ∧ f.app _ b = k.app _ (B.δ 0 d) := by
  constructor
  · exact ((e.map f).src_eq.symm.trans (congrArg (C.δ 1) he)).trans
      (NatTrans.naturality_apply k (SimplexCategory.δ 1).op d).symm
  · exact ((e.map f).tgt_eq.symm.trans (congrArg (C.δ 0) he)).trans
      (NatTrans.naturality_apply k (SimplexCategory.δ 0).op d).symm

private theorem rectangleMarks {A B C : SSet.{1}} (f : A ⟶ C) (k : B ⟶ C)
    {a b a' b' : A _⦋0⦌} (e : A.Edge a b) (g : A.Edge a' b') (σ τ : B _⦋2⦌)
    (he : f.app _ e.edge = k.app _ (B.δ 2 σ)) (hg : f.app _ g.edge = k.app _ (B.δ 0 τ))
    (hd : B.δ 1 σ = B.δ 1 τ) :
    (∀ j : Fin 3, f.app _ (![a,b,b'] j) = k.app _ ((SSet.yonedaEquiv.symm σ).app _ (vertex j))) ∧
    (∀ j : Fin 3, f.app _ (![a,a',b'] j) = k.app _ ((SSet.yonedaEquiv.symm τ).app _ (vertex j))) := by
  obtain ⟨ea, eb⟩ := endpoints f k e _ he
  obtain ⟨ga, gb⟩ := endpoints f k g _ hg
  have top : (SSet.yonedaEquiv.symm σ).app _ (vertex 2) =
      (SSet.yonedaEquiv.symm τ).app _ (vertex 2) := by
    rw [corner σ 2 0 1 (by decide), corner τ 2 0 1 (by decide), hd]
  have bot : (SSet.yonedaEquiv.symm σ).app _ (vertex 0) =
      (SSet.yonedaEquiv.symm τ).app _ (vertex 0) := by
    rw [corner σ 0 1 1 (by decide), corner τ 0 1 1 (by decide), hd]
  have eaσ := ea.trans (congrArg (k.app _) (corner σ 0 1 2 (by decide)).symm)
  have ebσ := eb.trans (congrArg (k.app _) (corner σ 1 0 2 (by decide)).symm)
  have gaτ := ga.trans (congrArg (k.app _) (corner τ 1 1 0 (by decide)).symm)
  have gbτ := gb.trans (congrArg (k.app _) (corner τ 2 0 0 (by decide)).symm)
  constructor
  · intro j
    fin_cases j
    · exact eaσ
    · exact ebσ
    · exact gbτ.trans (congrArg (k.app _) top.symm)
  · intro j
    fin_cases j
    · exact eaσ.trans (congrArg (k.app _) bot)
    · exact gaτ
    · exact gbτ

private abbrev Y (p : ℕ) := specY (WJp p)
private abbrev Y₁ (p : ℕ) := (Y p).obj (CoCart.pt 1)
private abbrev V (p : ℕ) [Fact p.Prime] := (CommaRect.Eb (picardCoreProjection p) (CoCart.pt 1) : SSet.{1})
private abbrev k (p : ℕ) := fiberIncl (Y p) (CoCart.pt 1)
private abbrev inc (p : ℕ) [Fact p.Prime] := (CommaRect.Eb (picardCoreProjection p) (CoCart.pt 1)).ι ≫
  InvertiblePresentation.inclusion (proj (Y p)) (specJp_isSymMonPresentation p)

private theorem readFace {A B C : SSet.{1}} (f : A ⟶ C) (g : B ⟶ C)
    (T : (Δ[2] : SSet.{1}) ⟶ A) (σ : B _⦋2⦌) (ht : T ≫ f = SSet.yonedaEquiv.symm σ ≫ g)
    (j : Fin 3) : f.app _ (A.δ j (SSet.yonedaEquiv T)) = g.app _ (B.δ j σ) := by
  have h : f.app _ (SSet.yonedaEquiv T) = g.app _ σ := by
    rw [← SSet.yonedaEquiv_comp, ht, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  let d := (SimplexCategory.δ j : ⦋1⦌ ⟶ ⦋2⦌).op
  exact (NatTrans.naturality_apply f d _).trans
    ((congrArg (C.map d) h).trans (NatTrans.naturality_apply g d σ).symm)

theorem retainLocalizedRectangle (p : ℕ) [Fact p.Prime]
    {a b a' b' : (V p) _⦋0⦌} (e : (V p).Edge a b) (g : (V p).Edge a' b')
    (u v r s : (Y₁ p) _⦋1⦌) (rect : LocalizedRectangleFaces u v r s)
    (hv : IsEquivEdge (SSet.Edge.mk' v)) (hr : IsEquivEdge (SSet.Edge.mk' r))
    (hs : IsEquivEdge (SSet.Edge.mk' s))
    (he : (inc p).app _ e.edge = (k p).app _ u) (hg : (inc p).app _ g.edge = (k p).app _ v) :
    ∃ r' s' : (V p) _⦋1⦌, (inc p).app _ r' = (k p).app _ r ∧
      (inc p).app _ s' = (k p).app _ s ∧ LocalizedRectangleFaces e.edge g.edge r' s' := by
  obtain ⟨σ, τ, h₂, h₀, hd, j₂, j₀⟩ := rect
  subst u v r s
  obtain ⟨mσ, mτ⟩ := rectangleMarks (inc p) (k p) e g σ τ he hg hd
  obtain ⟨T, S, hT, hS, _, _, et, gs, diag⟩ := retainNativeUnaryRectangle p σ τ
    (nativeFirstRectangle_remainingVertical_isEquiv p σ τ hs hr hv hd) hs hr hv hd
    a b a' b' mσ mτ e g he hg
  exact ⟨_, _, readFace (inc p) (k p) S τ hS 2, readFace (inc p) (k p) T σ hT 0,
    SSet.yonedaEquiv T, SSet.yonedaEquiv S, et, rfl, diag, rfl, gs⟩

end StableAdams.EvenPicardSpectrum.MayRectification
