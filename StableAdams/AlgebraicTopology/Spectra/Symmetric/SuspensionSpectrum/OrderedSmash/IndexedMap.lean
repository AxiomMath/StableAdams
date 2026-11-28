module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedAppend
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.Map
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedMapCons
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {ι : Type}

private theorem indexedSpectrumMapSquare {A B : ι → PtSSet.{0}} (f : ∀ i, A i ⟶ B i)
    (l : List ι) : IndexedSpectrumMapSquare f l :=
  List.rec (motive := IndexedSpectrumMapSquare f) (indexedSpectrumMapSquare_nil f)
    (indexedSpectrumMapSquare_cons f) l

theorem indexedSpectrumChart_map {A B : ι → PtSSet.{0}} (f : ∀ i, A i ⟶ B i) (l : List ι) :
    mapFam (C := CofSp) (X := asCofSpectrum ∘ A) (Y := asCofSpectrum ∘ B)
        (fun i ↦ asCofSpectrumMap (f i)) l ≫ indexedSpectrumChart B l =
      indexedSpectrumChart A l ≫ asCofSpectrumMap (indexedPointedMap f l) :=
  indexedSpectrumMapSquare f l

end StableAdams.EvenPicardSpectrum.MayRectification
