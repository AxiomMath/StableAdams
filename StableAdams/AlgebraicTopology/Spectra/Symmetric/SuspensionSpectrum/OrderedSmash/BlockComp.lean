module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedBlock
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.Map
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedPermutationWord
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedFlatten
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedMap
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {ι κ : Type}

theorem indexedSpectrumChart_word (A : ι → PtSSet.{0}) (w : List ℕ) (l : List ι) :
    wordFam (asCofSpectrum ∘ A) w l ≫ indexedSpectrumChart A (act w l) =
      indexedSpectrumChart A l ≫ asCofSpectrumMap (nativeIndexedWord A w l) := by
  let a := eqToHom (orderedSpectrum_map_index A l)
  let a' := eqToHom (orderedSpectrum_map_index A l).symm
  let c := (orderedSpectrumIso (l.map A)).hom
  let f := asCofSpectrumMap (nativeIndexedWord A w l)
  have hw : a ≫ wordFam (asCofSpectrum ∘ A) w l ≫ indexedSpectrumChart A (act w l) = c ≫ f := by
    simpa only [indexedSpectrumChart, Category.assoc] using orderedSpectrumIso_indexedWord A w l
  have h := congrArg (a' ≫ ·) hw
  simpa only [indexedSpectrumChart, Category.assoc, a, a', eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp] using h

theorem indexedSpectrumChart_cast (A : ι → PtSSet.{0}) {l r : List ι} (e : l = r) :
    eqToHom (congrArg (tensorFam (asCofSpectrum ∘ A)) e) ≫ indexedSpectrumChart A r =
      indexedSpectrumChart A l ≫ asCofSpectrumMap (eqToHom (congrArg (fun k ↦ orderedTensor (k.map A)) e)) := by
  subst r
  let F := StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed ⋙ symmetricSuspension
  have h : asCofSpectrumMap (𝟙 (orderedTensor (l.map A))) = 𝟙 _ := F.map_id _
  simp only [eqToHom_refl, h, Category.id_comp, Category.comp_id]

private theorem block_chart_algebra {C : Type*} [Category C]
    {A B D E I J K L S T : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ T)
    (d : A ⟶ E) (e : E ⟶ I) (f : I ⟶ J) (g : J ⟶ K) (h : K ⟶ T)
    (v : A ⟶ S) (x : S ⟶ D) (y : I ⟶ L) (z : L ⟶ K) (s : S ⟶ L)
    (hw : a ≫ b = v ≫ x) (hm : f ≫ g = y ≫ z) (hl : d ≫ e ≫ y = v ≫ s)
    (hp : x ≫ c = s ≫ z ≫ h) :
    a ≫ b ≫ c = d ≫ e ≫ f ≫ g ≫ h := by
  calc
    _ = v ≫ x ≫ c := by rw [← Category.assoc a, hw, Category.assoc]
    _ = v ≫ s ≫ z ≫ h := by rw [hp]
    _ = d ≫ e ≫ y ≫ z ≫ h := by
      simpa only [Category.assoc] using congrArg (fun q ↦ q ≫ z ≫ h) hl.symm
    _ = d ≫ e ≫ f ≫ g ≫ h := by
      simpa only [Category.assoc] using congrArg (fun q ↦ d ≫ e ≫ q ≫ h) hm.symm

set_option maxHeartbeats 480000 in
theorem nativeSpectrumBlockComp (A : ι → PtSSet.{0}) (B : κ → List ι) (D : κ → PtSSet.{0})
    (J : List κ) (w : List ℕ) (f : ∀ j, indexedBlock A B j ⟶ D j)
    {Z : PtSSet.{0}} (v : orderedTensor ((act w (J.flatMap B)).map A) ⟶ Z)
    (g : orderedTensor (J.map D) ⟶ Z)
    (h : nativeIndexedWord A w (J.flatMap B) ≫ v =
      indexedPointedFlat A B J ≫ indexedPointedMap f J ≫ g) :
    let l := J.flatMap B
    wordFam (asCofSpectrum ∘ A) w l ≫ indexedSpectrumChart A (act w l) ≫ asCofSpectrumMap v =
      (flatIso (asCofSpectrum ∘ A) B J).hom ≫
        mapFam (fun j ↦ indexedSpectrumChart A (B j) ≫ asCofSpectrumMap (f j)) J ≫
          indexedSpectrumChart D J ≫ asCofSpectrumMap g := by
  intro l
  let F := StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed ⋙ symmetricSuspension
  let H := fun j ↦ indexedSpectrumChart A (B j)
  let K := fun j ↦ asCofSpectrumMap (f j)
  let R := fun j ↦ indexedBlock A B j
  have hh : F.map (nativeIndexedWord A w l) ≫ F.map v =
      F.map (indexedPointedFlat A B J) ≫ F.map (indexedPointedMap f J) ≫ F.map g := by
    rw [← F.map_comp, h, F.map_comp, F.map_comp]
  have hr := mapFam_comp H K J
  change wordFam (asCofSpectrum ∘ A) w l ≫ indexedSpectrumChart A (act w l) ≫ F.map v =
    (flatIso (asCofSpectrum ∘ A) B J).hom ≫ mapFam (fun j ↦ H j ≫ K j) J ≫
      indexedSpectrumChart D J ≫ F.map g
  rw [reassoc_of% hr]
  exact block_chart_algebra (C := CofSp)
    (wordFam (asCofSpectrum ∘ A) w l) (indexedSpectrumChart A (act w l)) (F.map v)
    (flatIso (asCofSpectrum ∘ A) B J).hom (mapFam H J) (mapFam K J) (indexedSpectrumChart D J) (F.map g)
    (indexedSpectrumChart A l) (F.map (nativeIndexedWord A w l))
    (indexedSpectrumChart R J) (F.map (indexedPointedMap f J)) (F.map (indexedPointedFlat A B J))
    (indexedSpectrumChart_word A w l) (indexedSpectrumChart_map f J)
    (nativeIndexedFlat_spectrum A B J) hh

set_option maxHeartbeats 520000 in
theorem nativeSpectrumBlockComp_perm [DecidableEq ι] (A : ι → PtSSet.{0}) (B : κ → List ι)
    (D : κ → PtSSet.{0}) (J : List κ) (w : List ℕ)
    {l' : List ι} (p : (J.flatMap B).Perm l') (hl : (J.flatMap B).Nodup)
    (e : act w (J.flatMap B) = l')
    (f : ∀ j, indexedBlock A B j ⟶ D j) {Z : PtSSet.{0}}
    (v : orderedTensor (l'.map A) ⟶ Z) (g : orderedTensor (J.map D) ⟶ Z)
    (h : nativeIndexedWord A w (J.flatMap B) ≫
        eqToHom (congrArg (fun k ↦ orderedTensor (k.map A)) e) ≫ v =
      indexedPointedFlat A B J ≫ indexedPointedMap f J ≫ g) :
    permMap (asCofSpectrum ∘ A) p ≫ indexedSpectrumChart A l' ≫ asCofSpectrumMap v =
      (flatIso (asCofSpectrum ∘ A) B J).hom ≫
        mapFam (fun j ↦ indexedSpectrumChart A (B j) ≫ asCofSpectrumMap (f j)) J ≫
          indexedSpectrumChart D J ≫ asCofSpectrumMap g := by
  let c := eqToHom (congrArg (fun k ↦ orderedTensor (k.map A)) e)
  let F := StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed ⋙ symmetricSuspension
  have hr := indexedSpectrumChart_cast A e
  have hw := permMap_eq (asCofSpectrum ∘ A) hl p w e
  have hc : F.map (c ≫ v) = asCofSpectrumMap c ≫ asCofSpectrumMap v := F.map_comp _ _
  rw [hw, Category.assoc, reassoc_of% hr, ← hc]
  exact nativeSpectrumBlockComp A B D J w f (c ≫ v) g h

end StableAdams.EvenPicardSpectrum.MayRectification
