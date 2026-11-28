module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.Map
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedAppend
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedBlock
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {ι : Type}

set_option maxHeartbeats 40000 in
def IndexedSpectrumMapSquare {A B : ι → PtSSet.{0}} (f : ∀ i, A i ⟶ B i) (l : List ι) : Prop :=
  mapFam (C := CofSp) (X := asCofSpectrum ∘ A) (Y := asCofSpectrum ∘ B)
      (fun i ↦ asCofSpectrumMap (f i)) l ≫ indexedSpectrumChart B l =
    indexedSpectrumChart A l ≫ asCofSpectrumMap (indexedPointedMap f l)

set_option maxHeartbeats 70000 in
theorem indexedSpectrumMapSquare_nil {A B : ι → PtSSet.{0}} (f : ∀ i, A i ⟶ B i) :
    IndexedSpectrumMapSquare f [] := by
  have hm : asCofSpectrumMap (𝟙 (ptS0 : PtSSet.{0})) = 𝟙 _ :=
    (StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed ⋙ symmetricSuspension).map_id _
  let c : (𝟙_ CofSp) ⟶ asCofSpectrum ptS0 := (orderedSpectrumIso []).hom
  have h₁ : 𝟙 (𝟙_ CofSp) ≫ indexedSpectrumChart B [] = c :=
    (Category.id_comp _).trans (indexedSpectrumChart_nil B)
  have h₂ : indexedSpectrumChart A [] ≫ asCofSpectrumMap (𝟙 (ptS0 : PtSSet.{0})) = c :=
    (congrArg₂ (· ≫ ·) (indexedSpectrumChart_nil A) hm).trans (Category.comp_id c)
  exact h₁.trans h₂.symm

end StableAdams.EvenPicardSpectrum.MayRectification
