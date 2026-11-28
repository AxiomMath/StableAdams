module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.CotensorAction
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedAppend
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedPermutationWord
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {ι : Type}

private theorem orderedActionSpectrum_cast {L : SSet.{0}} {a b : List PtSSet.{0}}
    (e : (a.map (ptCotensor L)) = b) {C : PtSSet.{0}}
    (f : smash (plus.obj L) (orderedTensor a) ⟶ C) :
    eqToHom (congrArg orderedSpectrum e.symm) ≫ cofibrantOrderedAction f =
      (orderedSpectrumIso b).hom ≫
        asCofSpectrumMap (eqToHom (congrArg orderedTensor e.symm) ≫ orderedAction f) := by
  subst b
  simp only [eqToHom_refl, Category.id_comp]
  rfl

set_option maxHeartbeats 420000 in
theorem indexedOrderedAction_spectrum {L : SSet.{0}} (A : ι → PtSSet.{0}) (l : List ι) {C : PtSSet.{0}}
    (f : smash (plus.obj L) (orderedTensor (l.map A)) ⟶ C) :
    let B := fun i ↦ ptCotensor L (A i)
    let e : (l.map A).map (ptCotensor L) = l.map B := List.map_map
    eqToHom ((congrArg orderedSpectrum e).trans (orderedSpectrum_map_index B l)).symm ≫
      cofibrantOrderedAction f =
    indexedSpectrumChart B l ≫ asCofSpectrumMap (indexedOrderedAction A l f) := by
  intro B e
  let c := eqToHom (orderedSpectrum_map_index B l).symm
  have h := orderedActionSpectrum_cast e f
  have hh := congrArg (fun a ↦ c ≫ a) h
  simpa only [c, Category.assoc, indexedSpectrumChart, indexedOrderedAction, eqToHom_trans_assoc] using hh

end StableAdams.EvenPicardSpectrum.MayRectification
