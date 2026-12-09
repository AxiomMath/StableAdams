module

public import Mathlib.Tactic.Continuity
public import StableAdams.CategoryTheory.Monoidal.Permutative.ShuffleArrow
import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.CategoryTheory.Monoidal.OperatorCategory.TensorFamilyReindex
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle StableAdams.SectionedFibrationClassification.PermCat

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u v w

private theorem arrVal_eq_of_heq {P : PermCat.{u}} {A B A' B' : P.Ob}
    (hA : A = A') (hB : B = B') {f : A ⟶ B} {g : A' ⟶ B'} (h : HEq f g) :
    (f : ArrowCat.Hom _ _ _).val = (g : ArrowCat.Hom _ _ _).val := by
  subst A' B'
  exact congrArg (fun q : A ⟶ B ↦ (q : ArrowCat.Hom _ _ _).val) (eq_of_heq h)

theorem wordVal_reindex {P : PermCat.{u}} {ι : Type v} {κ : Type w}
    (x : κ → P.Ob) (f : ι → κ) (w : List ℕ) (l : List ι) :
    wordVal x w (l.map f) = wordVal (x ∘ f) w l := by
  have hA := nativeTensorFam_map x f l
  have hB := (congrArg (tensorFam x) (act_map f w l)).trans (nativeTensorFam_map x f (act w l))
  exact arrVal_eq_of_heq hA hB (nativeWordFam_map x f w l)

end StableAdams.EvenPicardSpectrum.MayRectification
