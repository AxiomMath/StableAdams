module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.PreservesWeakEquivalence
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.Append
public import StableAdams.CategoryTheory.Monoidal.OperatorCategory.TensorFamilyReindex
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.Append
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedPermutationWord
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u v w w'

section Category

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {ι : Type w} {κ : Type w'}

omit [SymmetricCategory C] in
private theorem lambda_heq {A B : C} (h : A = B) : HEq (λ_ A).inv (λ_ B).inv := by
  subst B
  rfl

omit [SymmetricCategory C] in
private theorem whiskered_alpha_heq (A : C) {L R L' R' W W' : C}
    (hL : L = L') (hR : R = R') (hW : W = W') {f : W ⟶ L ⊗ R} {g : W' ⟶ L' ⊗ R'}
    (h : HEq f g) :
    HEq (A ◁ f ≫ (α_ A L R).inv) (A ◁ g ≫ (α_ A L' R').inv) := by
  subst L' R' W'
  rw [eq_of_heq h]

omit [SymmetricCategory C] in
theorem nativeAppIso_map (X : κ → C) (f : ι → κ) (l r : List ι) :
    HEq (appIso X (l.map f) (r.map f)).hom (appIso (X ∘ f) l r).hom := by
  induction l with
  | nil =>
    exact lambda_heq (nativeTensorFam_map X f r)
  | cons i l ih =>
    have hm : (l ++ r).map f = l.map f ++ r.map f := List.map_append
    have h := congrArg (tensorFam X) hm
    exact whiskered_alpha_heq (X (f i)) (nativeTensorFam_map X f l)
      (nativeTensorFam_map X f r) (h.symm.trans (nativeTensorFam_map X f (l ++ r))) ih

end Category

variable {ι : Type}

def indexedSpectrumChart (A : ι → PtSSet.{0}) (l : List ι) :
    tensorFam (asCofSpectrum ∘ A) l ⟶ asCofSpectrum (orderedTensor (l.map A)) :=
  eqToHom (orderedSpectrum_map_index A l).symm ≫ (orderedSpectrumIso (l.map A)).hom

def indexedPointedAppend (A : ι → PtSSet.{0}) (l r : List ι) :
    orderedTensor ((l ++ r).map A) ⟶ smash (orderedTensor (l.map A)) (orderedTensor (r.map A)) :=
  eqToHom (congrArg orderedTensor (show (l ++ r).map A = l.map A ++ r.map A from List.map_append)) ≫
    (orderedTensorAppend (r.map A) (l.map A)).hom

private theorem chart_cast_eq {l r : List PtSSet.{0}} (h : l = r) :
    eqToHom (congrArg orderedSpectrum h) ≫ (orderedSpectrumIso r).hom =
      (orderedSpectrumIso l).hom ≫ asCofSpectrumMap (eqToHom (congrArg orderedTensor h)) := by
  subst r
  have hm : asCofSpectrumMap (𝟙 (orderedTensor l)) = 𝟙 _ :=
    (StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed ⋙ symmetricSuspension).map_id _
  simp only [eqToHom_refl, Category.id_comp, hm, Category.comp_id]

private theorem tensor_cast {A B C D : CofSp} (h : A = B) (k : C = D) :
    eqToHom (congrArg₂ (· ⊗ ·) h k) = eqToHom h ⊗ₘ eqToHom k := by
  subst B D
  simp only [eqToHom_refl, id_tensorHom_id]

private theorem map_susp_comp {A B C : PtSSet.{0}} (f : A ⟶ B) (g : B ⟶ C) :
    asCofSpectrumMap (f ≫ g) = asCofSpectrumMap f ≫ asCofSpectrumMap g :=
  (StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed ⋙ symmetricSuspension).map_comp f g

set_option maxHeartbeats 850000 in
theorem indexedSpectrumIso_append (A : ι → PtSSet.{0}) (l r : List ι) :
    (appIso (asCofSpectrum ∘ A) l r).hom ≫
        (indexedSpectrumChart A l ⊗ₘ indexedSpectrumChart A r) ≫
        (asCofSpectrumSmash (orderedTensor (l.map A)) (orderedTensor (r.map A))).hom =
      indexedSpectrumChart A (l ++ r) ≫ asCofSpectrumMap (indexedPointedAppend A l r) := by
  let B := asCofSpectrum ∘ A
  let p := (l ++ r).map A
  let q := l.map A ++ r.map A
  let h : p = q := List.map_append
  let e := (congrArg orderedSpectrum h).symm.trans (orderedSpectrum_map_index A (l ++ r))
  let f := congrArg₂ (· ⊗ ·) (orderedSpectrum_map_index A l) (orderedSpectrum_map_index A r)
  have he : (orderedSpectrumAppend (r.map A) (l.map A)).hom =
      eqToHom e ≫ (appIso B l r).hom ≫ eqToHom f.symm :=
    (conj_eqToHom_iff_heq _ _ e f).2
      ((orderedSpectrumAppend_eq_appIso (l.map A) (r.map A)).trans (nativeAppIso_map asCofSpectrum A l r))
  have hcast : eqToHom f.symm =
      eqToHom (orderedSpectrum_map_index A l).symm ⊗ₘ
        eqToHom (orderedSpectrum_map_index A r).symm := by
    exact tensor_cast (orderedSpectrum_map_index A l).symm (orderedSpectrum_map_index A r).symm
  have hc := chart_cast_eq h
  dsimp only [indexedSpectrumChart, indexedPointedAppend]
  simp only [map_susp_comp, Category.assoc]
  rw [← reassoc_of% hc]
  change _ = eqToHom (orderedSpectrum_map_index A (l ++ r)).symm ≫
    eqToHom (congrArg orderedSpectrum h) ≫
      (orderedSpectrumIso q).hom ≫ asCofSpectrumMap (orderedTensorAppend (r.map A) (l.map A)).hom
  rw [eqToHom_trans_assoc]
  have hh : eqToHom e.symm ≫ (orderedSpectrumAppend (r.map A) (l.map A)).hom ≫
      ((orderedSpectrumIso (l.map A)).hom ⊗ₘ (orderedSpectrumIso (r.map A)).hom) ≫
      (asCofSpectrumSmash (orderedTensor (l.map A)) (orderedTensor (r.map A))).hom = _ :=
    congrArg (eqToHom e.symm ≫ ·) (orderedSpectrumIso_append (l.map A) (r.map A))
  simpa only [he, hcast, Category.assoc, tensorHom_comp_tensorHom_assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp] using hh

end StableAdams.EvenPicardSpectrum.MayRectification
