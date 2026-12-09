module

public import Mathlib.Tactic.Continuity
public import StableAdams.CategoryTheory.Monoidal.Braided.ShuffleCoherence
import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory
open StableAdams.SectionedFibrationClassification.Shuffle

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u v w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {ι : Type w} {κ : Type w'}

omit [SymmetricCategory C] in
theorem nativeTensorFam_map (X : κ → C) (f : ι → κ) (l : List ι) :
    tensorFam X (l.map f) = tensorFam (X ∘ f) l := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (X (f i) ⊗ ·) ih

private theorem headSwap_heq (a b : C) {P Q : C} (h : P = Q) :
    HEq ((α_ a b P).inv ≫ (β_ a b).hom ▷ P ≫ (α_ b a P).hom)
        ((α_ a b Q).inv ≫ (β_ a b).hom ▷ Q ≫ (α_ b a Q).hom) := by
  subst Q
  rfl

private theorem whisker_heq (a : C) {A B A' B' : C} (hA : A = A') (hB : B = B')
    {f : A ⟶ B} {g : A' ⟶ B'} (h : HEq f g) : HEq (a ◁ f) (a ◁ g) := by
  subst A' B'
  rw [eq_of_heq h]

theorem nativeSwapFam_map (X : κ → C) (f : ι → κ) :
    ∀ (i : ℕ) (l : List ι), HEq (swapFam X i (l.map f)) (swapFam (X ∘ f) i l)
  | 0, [] => HEq.rfl
  | 0, [_] => HEq.rfl
  | 0, a :: b :: l => headSwap_heq (X (f a)) (X (f b)) (nativeTensorFam_map X f l)
  | _ + 1, [] => HEq.rfl
  | i + 1, a :: l =>
    whisker_heq (X (f a)) (nativeTensorFam_map X f l)
      (((congrArg (tensorFam X) ((swapAt_map f i l))).trans (nativeTensorFam_map X f (swapAt i l))))
      (nativeSwapFam_map X f i l)

private theorem comp_heq {a b c a' b' c' : C} (ha : a = a') (hb : b = b') (hc : c = c')
    {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst a' b' c'
  rw [eq_of_heq hf, eq_of_heq hg]

private theorem id_heq {A B : C} (h : A = B) : HEq (𝟙 A) (𝟙 B) := by
  subst B
  rfl

private theorem word_arg_heq (X : κ → C) (w : List ℕ) {l r : List κ} (e : l = r) :
    HEq (wordFam X w l) (wordFam X w r) := by
  subst r
  rfl

theorem nativeWordFam_map (X : κ → C) (f : ι → κ) (w : List ℕ) (l : List ι) :
    HEq (wordFam X w (l.map f)) (wordFam (X ∘ f) w l) := by
  induction w generalizing l with
  | nil =>
    have h := nativeTensorFam_map X f l
    change HEq (𝟙 (tensorFam X (l.map f))) (𝟙 (tensorFam (X ∘ f) l))
    exact id_heq h
  | cons i w ih =>
    let s := swapAt i l
    have hs : swapAt i (l.map f) = s.map f := swapAt_map f i l
    have hh : HEq (wordFam X w (swapAt i (l.map f))) (wordFam (X ∘ f) w s) :=
      (word_arg_heq X w hs).trans (ih s)
    exact comp_heq (nativeTensorFam_map X f l)
      ((congrArg (tensorFam X) hs).trans (nativeTensorFam_map X f s))
      ((congrArg (tensorFam X) ((act_map f (i :: w) l))).trans (nativeTensorFam_map X f (act (i :: w) l)))
      (nativeSwapFam_map X f i l) hh

end StableAdams.EvenPicardSpectrum.MayRectification
