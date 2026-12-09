module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedAppend
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.InverseAssociator
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedPermutationWord
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {ι κ : Type}

abbrev indexedBlock (A : ι → PtSSet.{0}) (B : κ → List ι) (j : κ) : PtSSet.{0} :=
  orderedTensor ((B j).map A)

def indexedPointedFlat (A : ι → PtSSet.{0}) (B : κ → List ι) :
    (l : List κ) → orderedTensor ((l.flatMap B).map A) ⟶ orderedTensor (l.map (indexedBlock A B)) :=
  List.rec (motive := fun l ↦ orderedTensor ((l.flatMap B).map A) ⟶
      orderedTensor (l.map (indexedBlock A B)))
    (𝟙 _) (fun j l h ↦ indexedPointedAppend A (B j) (l.flatMap B) ≫ smashMap (𝟙 _) h)

private theorem asCof_map_comp {A B C : PtSSet.{0}} (f : A ⟶ B) (g : B ⟶ C) :
    asCofSpectrumMap (f ≫ g) = asCofSpectrumMap f ≫ asCofSpectrumMap g :=
  (StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed ⋙ symmetricSuspension).map_comp f g

theorem indexedSpectrumChart_nil (A : ι → PtSSet.{0}) :
    indexedSpectrumChart A [] = (orderedSpectrumIso []).hom :=
  Category.id_comp (orderedSpectrumIso []).hom

set_option maxHeartbeats 500000 in
theorem indexedSpectrumChart_cons (A : ι → PtSSet.{0}) (i : ι) (l : List ι) :
    indexedSpectrumChart A (i :: l) =
      asCofSpectrum (A i) ◁ indexedSpectrumChart A l ≫
        (asCofSpectrumSmash (A i) (orderedTensor (l.map A))).hom := by
  unfold indexedSpectrumChart
  have h : eqToHom (orderedSpectrum_map_index A (i :: l)).symm =
      asCofSpectrum (A i) ◁ eqToHom (orderedSpectrum_map_index A l).symm := by
    rw [whiskerLeft_eqToHom]
    rfl
  change eqToHom (orderedSpectrum_map_index A (i :: l)).symm ≫
    (asCofSpectrum (A i) ◁ (orderedSpectrumIso (l.map A)).hom ≫
      (asCofSpectrumSmash (A i) (orderedTensor (l.map A))).hom) = _
  rw [h, whiskerLeft_comp, Category.assoc] <;> rfl

private theorem flat_block_step {C : Type*} [Category C] [MonoidalCategory C]
    {A B P Q R S T D E F : C} (m : A ⟶ B ⊗ P) (v : P ⟶ Q) (i : B ⟶ R)
    (j : Q ⟶ S) (k : S ⟶ T) (l : P ⟶ D) (p : D ⟶ T) (t : R ⊗ D ⟶ E) (u : R ⊗ T ⟶ F)
    (f : E ⟶ F) (h : v ≫ j ≫ k = l ≫ p) (hp : R ◁ p ≫ u = t ≫ f) :
    m ≫ B ◁ v ≫ (i ⊗ₘ j) ≫ R ◁ k ≫ u = m ≫ (i ⊗ₘ l) ≫ t ≫ f := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    tensorHom_comp_whiskerLeft_assoc, Category.assoc v, h, ← tensorHom_comp_whiskerLeft_assoc, hp]

private theorem flat_block_full {C : Type*} [Category C] [MonoidalCategory C]
    {A B P Q R S T D E F U : C} (m : A ⟶ B ⊗ P) (v : P ⟶ Q) (i : B ⟶ R)
    (j : Q ⟶ S) (k : S ⟶ T) (l : P ⟶ D) (p : D ⟶ T) (t : R ⊗ D ⟶ E) (u : R ⊗ T ⟶ F)
    (f : E ⟶ F) (a : A ⟶ U) (b : U ⟶ E) (c : U ⟶ F)
    (h : v ≫ j ≫ k = l ≫ p) (hp : R ◁ p ≫ u = t ≫ f)
    (ha : m ≫ (i ⊗ₘ l) ≫ t = a ≫ b) (hc : c = b ≫ f) :
    (m ≫ B ◁ v) ≫ (i ⊗ₘ j) ≫ R ◁ k ≫ u = a ≫ c := by
  rw [Category.assoc, flat_block_step m v i j k l p t u f h hp, hc]
  simpa only [Category.assoc] using congrArg (fun g ↦ g ≫ f) ha

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 350000 in
theorem indexed_flat_step (A B C D : PtSSet.{0}) {S U V W : CofSp}
    (m : S ⟶ U ⊗ V) (i : U ⟶ asCofSpectrum A) (v : V ⟶ W)
    {Z : CofSp} (φ : W ⟶ Z) (k : Z ⟶ asCofSpectrum C) (c : V ⟶ asCofSpectrum B)
    (p : B ⟶ C) (f : D ⟶ smash A B) (a : S ⟶ asCofSpectrum D)
    (hi : v ≫ φ ≫ k = c ≫ asCofSpectrumMap p)
    (ha : m ≫ (i ⊗ₘ c) ≫ (asCofSpectrumSmash A B).hom = a ≫ asCofSpectrumMap f) :
    (m ≫ U ◁ v) ≫ (i ⊗ₘ φ) ≫ asCofSpectrum A ◁ k ≫ (asCofSpectrumSmash A C).hom =
      a ≫ asCofSpectrumMap (f ≫ smashMap (𝟙 A) p) := by
  exact flat_block_full (C := CofSp) m v i φ k c (asCofSpectrumMap p)
    (asCofSpectrumSmash A B).hom (asCofSpectrumSmash A C).hom
    (asCofSpectrumMap (smashMap (𝟙 A) p)) a (asCofSpectrumMap f)
    (asCofSpectrumMap (f ≫ smashMap (𝟙 A) p)) hi (cofTensor_left_read A p).symm
    ha (asCof_map_comp f (smashMap (𝟙 A) p))

end StableAdams.EvenPicardSpectrum.MayRectification
