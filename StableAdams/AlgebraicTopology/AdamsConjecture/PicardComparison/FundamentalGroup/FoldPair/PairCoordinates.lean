module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.Basic
import StableAdams.CategoryTheory.Monoidal.OperatorCategory.PushforwardMapFamily
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory
open StableAdams.SectionedFibrationClassification.Shuffle StableAdams.AlgebraicPermutativeCategories.PicardCore
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

section Coordinates

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]

private def pairLabel (D U : C) : SObj C 2 := ⟨2, ![1, 2], ![D, U]⟩

private def rightEntry (D U V : C) (f : U ⟶ V)
    (i : Fin 2) : (pairLabel D U).X i ⟶ (pairLabel D V).X i := by
  refine Fin.cases (motive := fun i ↦ (pairLabel D U).X i ⟶ (pairLabel D V).X i) (𝟙 D) ?_ i
  intro j
  have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  exact f

private def rightPair (D U V : C) (f : U ⟶ V) : pairLabel D U ⟶ pairLabel D V :=
  fun i ↦ mapFam (rightEntry D U V f) (blks (pairLabel D U) i)

private abbrev proj0 : SObj C 2 ⥤ SObj C 1 := push pr0.{1}.down.1 pr0.{1}.down.2
private abbrev proj1 : SObj C 2 ⥤ SObj C 1 := push pr1.{1}.down.1 pr1.{1}.down.2

private theorem firstCoord (D U V : C) (f : U ⟶ V) :
    (fib1 (C := C)).map (proj0.map (rightPair D U V f)) = 𝟙 (D ⊗ 𝟙_ C) := by
  refine (StableAdams.EvenPicardSpectrum.MayRectification.push_common_slotMap
    (pairLabel D U).π (pairLabel D U).X (pairLabel D V).X (rightEntry D U V f)
    pr0.{1}.down.1 pr0.{1}.down.2 (0 : Fin 1)).trans ?_
  change 𝟙 D ⊗ₘ 𝟙 (𝟙_ C) = 𝟙 (D ⊗ 𝟙_ C)
  simp only [tensorHom_id, id_whiskerRight]

private theorem secondCoord (D U V : C) (f : U ⟶ V) :
    (fib1 (C := C)).map (proj1.map (rightPair D U V f)) = f ▷ 𝟙_ C := by
  refine (StableAdams.EvenPicardSpectrum.MayRectification.push_common_slotMap
    (pairLabel D U).π (pairLabel D U).X (pairLabel D V).X (rightEntry D U V f)
    pr1.{1}.down.1 pr1.{1}.down.2 (0 : Fin 1)).trans ?_
  change f ⊗ₘ 𝟙 (𝟙_ C) = f ▷ 𝟙_ C
  exact tensorHom_id f _

private theorem rightPair_weak (W : MorphismProperty C)
    (tensor : ∀ {A B X Y : C} (a : A ⟶ B) (b : X ⟶ Y), W a → W b → W (a ⊗ₘ b))
    (D U V : C) (f : U ⟶ V) (hd : W (𝟙 D)) (hf : W f) (hu : W (𝟙 (𝟙_ C))) :
    WSD W (rightPair D U V f) := by
  intro i
  fin_cases i
  · change W (𝟙 D ⊗ₘ 𝟙 (𝟙_ C))
    exact tensor _ _ hd hu
  · change W (f ⊗ₘ 𝟙 (𝟙_ C))
    exact tensor _ _ hf hu

end Coordinates

set_option maxHeartbeats 1000000 in
theorem pairRightMap_firstCoord (D U V : CofSp) (f : U ⟶ V) :
    (fib1 (C := CofSp)).map ((pushA pr0).map (pairRightMap D U V f)) = 𝟙 (D ⊗ 𝟙_ CofSp) :=
  firstCoord D U V f

set_option maxHeartbeats 1000000 in
theorem pairRightMap_secondCoord (D U V : CofSp) (f : U ⟶ V) :
    (fib1 (C := CofSp)).map ((pushA pr1).map (pairRightMap D U V f)) = f ▷ 𝟙_ CofSp :=
  secondCoord D U V f

set_option maxHeartbeats 1000000 in
theorem pairRightMap_WSD (p : ℕ) (D U V : CofSp) (f : U ⟶ V) (hf : WCW (WJp p) f) :
    WSD (WCW (WJp p)) (pairRightMap D U V f) :=
  rightPair_weak (WCW (WJp p)) (fun a b ↦ WCW_tensor (WJp p) a b)
    D U V f (WCW_iso _ _ (by infer_instance)) hf (WCW_iso _ _ (by infer_instance))

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
