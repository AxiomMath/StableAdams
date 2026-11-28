module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.ArrowFiber
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

set_option maxHeartbeats 1000000 in
theorem nativeTensorIdentityComponent {ι : Type} (q : ℕ) (rank : ι → ℕ)
    (l : List ι) (i : ι) (hl : l = [i]) (m : ℕ) (hm : m = rank i)
    (hr : (l.map rank).sum = m)
    (f : orderedSpectrum (((l.map rank).map (maySingularPower (smallPointed X))).map
        (ptCotensor (Δ[q] : SSet.{0}))) ⟶
      asCofSpectrum (ptCotensor (Δ[q] : SSet.{0}) (maySingularPower (smallPointed X) (l.map rank).sum)))
    (hf : HEq f (ρ_ (asCofSpectrum (ptCotensor (Δ[q] : SSet.{0})
      (maySingularPower (smallPointed X) (rank i))))).hom) :
    (powerSlotSpectrumTensorIso X q rank l).hom ≫ f ≫
      eqToHom (congrArg (fun n ↦ asCofSpectrum
        (ptCotensor (Δ[q] : SSet.{0}) (maySingularPower (smallPointed X) n))) hr) ≫
      (powerSlotSpectrumCotensorIso X q m).inv =
      eqToHom (congrArg (tensorFam (fun j ↦ powerSlotSpectrum X q (rank j))) hl) ≫
        (ρ_ (powerSlotSpectrum X q (rank i))).hom ≫
        eqToHom (congrArg (powerSlotSpectrum X q) hm.symm) := by
  subst l
  subst m
  have h0 := eq_of_heq hf
  rw [h0]
  let e := powerSlotSpectrumCotensorIso X q (rank i)
  let Y := asCofSpectrum (ptCotensor (Δ[q] : SSet.{0})
    (maySingularPower (smallPointed X) (rank i)))
  change (e.hom ⊗ₘ 𝟙 (𝟙_ CofSp)) ≫ (ρ_ Y).hom ≫ 𝟙 Y ≫ e.inv =
    𝟙 _ ≫ (ρ_ (powerSlotSpectrum X q (rank i))).hom ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id, Category.id_comp, tensorHom_id,
    rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

end StableAdams.EvenPicardSpectrum.MayRectification
