module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.Swap
import StableAdams.CategoryTheory.Monoidal.OperatorCategory.TensorFamilyReindex
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {ι : Type}

def nativeIndexedSwap (A : ι → PtSSet.{0}) (i : ℕ) (l : List ι) :
    orderedTensor (l.map A) ⟶ orderedTensor ((swapAt i l).map A) :=
  pointedOrderedSwap i (l.map A) ≫ eqToHom (congrArg orderedTensor (swapAt_map A i l))

def nativeIndexedWord (A : ι → PtSSet.{0}) (w : List ℕ) :
    (l : List ι) → orderedTensor (l.map A) ⟶ orderedTensor ((act w l).map A) :=
  List.rec (motive := fun w ↦ (l : List ι) → orderedTensor (l.map A) ⟶ orderedTensor ((act w l).map A))
    (fun _ ↦ 𝟙 _) (fun i _ h l ↦ nativeIndexedSwap A i l ≫ h (swapAt i l)) w

theorem orderedSpectrum_map_index (A : ι → PtSSet.{0}) (l : List ι) :
    orderedSpectrum (l.map A) = tensorFam (asCofSpectrum ∘ A) l :=
  (orderedSpectrum_eq_tensorFam _).trans (nativeTensorFam_map asCofSpectrum A l)

private theorem orderedSpectrumIso_cast {l r : List PtSSet.{0}} (h : l = r) :
    eqToHom (congrArg orderedSpectrum h) ≫ (orderedSpectrumIso r).hom =
      (orderedSpectrumIso l).hom ≫ eqToHom (congrArg (asCofSpectrum ∘ orderedTensor) h) := by
  subst r
  simp

private theorem suspensionMap_comp_index {A B C : PtSSet.{0}} (f : A ⟶ B) (g : B ⟶ C) :
    asCofSpectrumMap (f ≫ g) = asCofSpectrumMap f ≫ asCofSpectrumMap g :=
  (StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed ⋙ symmetricSuspension).map_comp f g

private theorem suspensionMap_cast {A B : PtSSet.{0}} (h : A = B) :
    asCofSpectrumMap (eqToHom h) = eqToHom (congrArg asCofSpectrum h) :=
  eqToHom_map (StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed ⋙ symmetricSuspension) h

set_option maxHeartbeats 850000 in
theorem orderedSpectrumIso_indexedSwap (A : ι → PtSSet.{0}) (i : ℕ) (l : List ι) :
    eqToHom (orderedSpectrum_map_index A l) ≫ swapFam (asCofSpectrum ∘ A) i l ≫
      eqToHom (orderedSpectrum_map_index A (swapAt i l)).symm ≫
        (orderedSpectrumIso ((swapAt i l).map A)).hom =
      (orderedSpectrumIso (l.map A)).hom ≫ asCofSpectrumMap (nativeIndexedSwap A i l) := by
  let B := asCofSpectrum ∘ A
  let s := swapAt i (l.map A)
  let r := (swapAt i l).map A
  let hs : s = r := swapAt_map A i l
  have hm := (conj_eqToHom_iff_heq (swapFam asCofSpectrum i (l.map A)) (swapFam B i l)
    (nativeTensorFam_map asCofSpectrum A l)
    ((congrArg (tensorFam asCofSpectrum) hs).trans (nativeTensorFam_map asCofSpectrum A (swapAt i l)))).2
    (nativeSwapFam_map asCofSpectrum A i l)
  have he := orderedSpectrumIso_swap i (l.map A)
  have hc := orderedSpectrumIso_cast hs
  have ho : (orderedSpectrumIso (l.map A)).hom ≫ asCofSpectrumMap (nativeIndexedSwap A i l) =
      (orderedSpectrumIso (l.map A)).hom ≫ asCofSpectrumMap (pointedOrderedSwap i (l.map A)) ≫
        eqToHom (congrArg (asCofSpectrum ∘ orderedTensor) hs) := by
    unfold nativeIndexedSwap
    rw [suspensionMap_comp_index, suspensionMap_cast]
  rw [ho, ← reassoc_of% he, ← hc]
  simp only [hm, Category.assoc, eqToHom_trans_assoc]
  rfl

set_option maxHeartbeats 850000 in
theorem orderedSpectrumIso_indexedWord (A : ι → PtSSet.{0}) (w : List ℕ) (l : List ι) :
    eqToHom (orderedSpectrum_map_index A l) ≫ wordFam (asCofSpectrum ∘ A) w l ≫
      eqToHom (orderedSpectrum_map_index A (act w l)).symm ≫
        (orderedSpectrumIso ((act w l).map A)).hom =
      (orderedSpectrumIso (l.map A)).hom ≫ asCofSpectrumMap (nativeIndexedWord A w l) := by
  induction w generalizing l with
  | nil =>
    let e := orderedSpectrum_map_index A l
    let h := (orderedSpectrumIso (l.map A)).hom
    have hm : asCofSpectrumMap (𝟙 (orderedTensor (l.map A))) = 𝟙 _ :=
      (StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed ⋙ symmetricSuspension).map_id _
    change eqToHom e ≫ 𝟙 (tensorFam (asCofSpectrum ∘ A) l) ≫ eqToHom e.symm ≫ h =
      h ≫ asCofSpectrumMap (𝟙 (orderedTensor (l.map A)))
    simp only [hm, Category.id_comp, Category.comp_id,
      eqToHom_trans_assoc, eqToHom_refl]
  | cons i w ih =>
    let s := swapAt i l
    let r := act w s
    let B := asCofSpectrum ∘ A
    have h := ih s
    have hs := orderedSpectrumIso_indexedSwap A i l
    change eqToHom (orderedSpectrum_map_index A l) ≫
      (swapFam B i l ≫ wordFam B w s) ≫ eqToHom (orderedSpectrum_map_index A r).symm ≫
        (orderedSpectrumIso (r.map A)).hom =
      (orderedSpectrumIso (l.map A)).hom ≫ asCofSpectrumMap (nativeIndexedSwap A i l ≫ nativeIndexedWord A w s)
    simp only [Category.assoc, suspensionMap_comp_index]
    rw [← reassoc_of% hs, ← h]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl

end StableAdams.EvenPicardSpectrum.MayRectification
