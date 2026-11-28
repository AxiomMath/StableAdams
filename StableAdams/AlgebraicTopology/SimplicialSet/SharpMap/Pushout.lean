module

public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.GluingLemma.Pushout
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial HomotopicalAlgebra
open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.SharpRetractive

theorem mono_cmp {X Y B A : SSet.{u}} (f : X ⟶ Y) [Mono f]
    (pY : Y ⟶ B) (pX : X ⟶ B) (hf : f ≫ pY = pX) (a : A ⟶ B) :
    Mono (cmp f pY pX hf a) := by
  refine ⟨fun g h e => ?_⟩
  apply pullback.hom_ext
  · have ee := congrArg (· ≫ pullback.fst pY a) e
    simp only [Category.assoc, cmp_fst] at ee
    exact (cancel_mono f).1 ee
  · have ee := congrArg (· ≫ pullback.snd pY a) e
    simpa only [Category.assoc, cmp_snd] using ee

theorem isPushout_baseChange {S W X Q B : SSet.{u}}
    {i : S ⟶ W} {j : S ⟶ X} [Mono i] {a : W ⟶ Q} {b : X ⟶ Q}
    (H : IsPushout i j a b) (pQ : Q ⟶ B)
    {pS : S ⟶ B} {pW : W ⟶ B} {pX : X ⟶ B}
    (ha : a ≫ pQ = pW) (hb : b ≫ pQ = pX)
    (hi : i ≫ pW = pS) (hj : j ≫ pX = pS) {A : SSet.{u}} (f : A ⟶ B) :
    IsPushout (cmp i pW pS hi f) (cmp j pX pS hj f)
      (cmp a pQ pW ha f) (cmp b pQ pX hb f) := by
  have hW := (isPullback_cmp i pW pS hi f).flip
  have hX := (isPullback_cmp j pX pS hj f).flip
  have hA := (isPullback_cmp a pQ pW ha f).flip
  have hB := (isPullback_cmp b pQ pX hb f).flip
  refine ((Adhesive.van_kampen H) _ _ _ _ (pullback.fst pS f)
    (pullback.fst pW f) (pullback.fst pX f) (pullback.fst pQ f)
    hW hX hA.toCommSq hB.toCommSq ⟨?_⟩).2 ⟨hA, hB⟩
  apply pullback.hom_ext
  · simp only [Category.assoc, cmp_fst, cmp_fst_assoc]
    rw [H.w]
  · simp only [Category.assoc, cmp_snd]

theorem weak_of_pushout {W X Y Z S T Q Q' : SSet.{u}}
    {f₁ : S ⟶ W} {f₂ : S ⟶ X} {g₁ : T ⟶ Y} {g₂ : T ⟶ Z}
    [Mono f₁] [Mono g₁] {a : W ⟶ Q} {b : X ⟶ Q}
    {c : Y ⟶ Q'} {d : Z ⟶ Q'} (H : IsPushout f₁ f₂ a b)
    (H' : IsPushout g₁ g₂ c d)
    (i₁ : W ⟶ Y) (i₂ : X ⟶ Z) (i₃ : S ⟶ T)
    (e₁ : f₁ ≫ i₁ = i₃ ≫ g₁) (e₂ : f₂ ≫ i₂ = i₃ ≫ g₂)
    (h₁ : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence i₁)
    (h₂ : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence i₂)
    (h₃ : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence i₃)
    (m : Q ⟶ Q') (ha : a ≫ m = i₁ ≫ c) (hb : b ≫ m = i₂ ≫ d) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence m := by
  have e : m = H.isoPushout.hom ≫ pushout.map f₁ f₂ g₁ g₂ i₁ i₂ i₃ e₁ e₂ ≫
      H'.isoPushout.inv := by
    refine H.hom_ext ?_ ?_
    · rw [ha, IsPushout.inl_isoPushout_hom_assoc, pushout.inl_desc_assoc,
        Category.assoc, IsPushout.inl_isoPushout_inv]
    · rw [hb, IsPushout.inr_isoPushout_hom_assoc, pushout.inr_desc_assoc,
        Category.assoc, IsPushout.inr_isoPushout_inv]
  rw [e]
  exact (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _).comp
    ((StableAdams.SectionedFibrationClassification.Univ.MonoGlueU.pushout_weq f₁ f₂ g₁ g₂ i₁ i₂ i₃ e₁ e₂ h₁ h₂ h₃).comp
      (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _))

theorem isSharp_of_pushout {S W X Q B : SSet.{u}}
    {i : S ⟶ W} {j : S ⟶ X} [Mono i] {a : W ⟶ Q} {b : X ⟶ Q}
    (H : IsPushout i j a b) (pQ : Q ⟶ B)
    {pS : S ⟶ B} {pW : W ⟶ B} {pX : X ⟶ B}
    (ha : a ≫ pQ = pW) (hb : b ≫ pQ = pX)
    (hi : i ≫ pW = pS) (hj : j ≫ pX = pS)
    (hS : IsSharp pS) (hW : IsSharp pW) (hX : IsSharp pX) : IsSharp pQ := by
  intro A A' f f' t ht hw
  have H₁ := isPushout_baseChange H pQ ha hb hi hj f
  have H₂ := isPushout_baseChange H pQ ha hb hi hj f'
  have := mono_cmp i pW pS hi f
  have := mono_cmp i pW pS hi f'
  exact weak_of_pushout H₁ H₂
    (sharpMap pW f f' t ht) (sharpMap pX f f' t ht) (sharpMap pS f f' t ht)
    (cmp_sharpMap i pW pS hi f f' t ht) (cmp_sharpMap j pX pS hj f f' t ht)
    (hW f f' t ht hw) (hX f f' t ht hw) (hS f f' t ht hw)
    (sharpMap pQ f f' t ht)
    (cmp_sharpMap a pQ pW ha f f' t ht) (cmp_sharpMap b pQ pX hb f f' t ht)

end StableAdams.ArithmeticFractureSquare.SharpRetractive
