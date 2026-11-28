module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedBlock
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.Map
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedPermutationWord
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {ι κ : Type}

theorem pointedMixedBlockComp {A B : ι → PtSSet.{0}} {R S : κ → PtSSet.{0}} {Z : PtSSet.{0}}
    (D : κ → List ι) (J : List κ) (w : List ℕ)
    (hl : (J.flatMap D).Nodup) (hJ : J.Nodup)
    (q : ∀ i, A i ⟶ B i) (r : ∀ j, R j ⟶ S j)
    (F : ∀ j, indexedBlock A D j ⟶ R j) (F' : ∀ j, indexedBlock B D j ⟶ S j)
    (v : orderedTensor ((act w (J.flatMap D)).map A) ⟶ Z)
    (v' : orderedTensor ((act w (J.flatMap D)).map B) ⟶ Z)
    (g : orderedTensor (J.map S) ⟶ Z)
    (hv : v = indexedPointedMap q (act w (J.flatMap D)) ≫ v')
    (hF : ∀ j, F j ≫ r j = indexedPointedMap q (D j) ≫ F' j)
    (h : nativeIndexedWord B w (J.flatMap D) ≫ v' =
      indexedPointedFlat B D J ≫ indexedPointedMap F' J ≫ g) :
    nativeIndexedWord A w (J.flatMap D) ≫ v =
      indexedPointedFlat A D J ≫ indexedPointedMap F J ≫ indexedPointedMap r J ≫ g := by
  let l := J.flatMap D
  have hw := nativeIndexedWord_natural q w l hl
  have hf := indexedPointedFlat_natural q D J hl
  have hF' := congrArg (indexedPointedMap · J) (funext hF)
  rw [hv, ← reassoc_of% hw, h, reassoc_of% hf]
  rw [← Category.assoc (indexedPointedMap (fun i ↦ indexedPointedMap q (D i)) J),
    indexedPointedMap_comp (fun i ↦ indexedPointedMap q (D i)) F' hJ,
    ← hF', ← indexedPointedMap_comp F r hJ, Category.assoc]

theorem pointedMixedBlockComp_cast {A B : ι → PtSSet.{0}} {R S : κ → PtSSet.{0}} {Z : PtSSet.{0}}
    (D : κ → List ι) (J : List κ) (w : List ℕ)
    (hl : (J.flatMap D).Nodup) (hJ : J.Nodup)
    (q : ∀ i, A i ⟶ B i) (r : ∀ j, R j ⟶ S j)
    (F : ∀ j, indexedBlock A D j ⟶ R j) (F' : ∀ j, indexedBlock B D j ⟶ S j)
    {l' : List ι} (e : act w (J.flatMap D) = l')
    (v : orderedTensor (l'.map A) ⟶ Z) (v' : orderedTensor (l'.map B) ⟶ Z)
    (g : orderedTensor (J.map S) ⟶ Z)
    (hv : v = indexedPointedMap q l' ≫ v')
    (hF : ∀ j, F j ≫ r j = indexedPointedMap q (D j) ≫ F' j)
    (h : nativeIndexedWord B w (J.flatMap D) ≫
        eqToHom (congrArg (fun l ↦ orderedTensor (l.map B)) e) ≫ v' =
      indexedPointedFlat B D J ≫ indexedPointedMap F' J ≫ g) :
    nativeIndexedWord A w (J.flatMap D) ≫ eqToHom (congrArg (fun l ↦ orderedTensor (l.map A)) e) ≫ v =
      indexedPointedFlat A D J ≫ indexedPointedMap F J ≫ indexedPointedMap r J ≫ g := by
  subst l'
  simp only [eqToHom_refl, Category.id_comp] at h ⊢
  exact pointedMixedBlockComp D J w hl hJ q r F F' v v' g hv hF h

end StableAdams.EvenPicardSpectrum.MayRectification
