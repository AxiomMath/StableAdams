module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedMapNil
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedBlock
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedMapSmash
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {ι : Type}

set_option maxHeartbeats 240000 in
theorem indexedSpectrumMapSquare_cons {A B : ι → PtSSet.{0}} (f : ∀ i, A i ⟶ B i)
    (i : ι) (l : List ι) (ih : IndexedSpectrumMapSquare f l) :
    IndexedSpectrumMapSquare f (i :: l) := by
  let g := mapFam (C := CofSp) (X := asCofSpectrum ∘ A) (Y := asCofSpectrum ∘ B) (fun j ↦ asCofSpectrumMap (f j)) l
  let k := indexedPointedMap f l
  let p := asCofSpectrumMap (smashMap (f i) k)
  have hl := congrArg (fun a ↦ (asCofSpectrumMap (f i) ⊗ₘ g) ≫ a)
    (indexedSpectrumChart_cons B i l)
  have hr := congrArg (fun a ↦ a ≫ p) (indexedSpectrumChart_cons A i l)
  have h := indexed_suspension_map_step (f i) k g
    (indexedSpectrumChart A l) (indexedSpectrumChart B l) ih
  exact hl.trans (h.trans hr.symm)

end StableAdams.EvenPicardSpectrum.MayRectification
