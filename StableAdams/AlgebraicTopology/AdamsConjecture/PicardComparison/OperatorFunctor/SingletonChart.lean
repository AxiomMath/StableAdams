module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.ArrowFiber
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

set_option maxHeartbeats 1000000 in
theorem nativeFiberChart_eq_arrow (q r : ℕ)
    (rank : Fin 1 → ℕ) (l : List (Fin 1)) (hr : rank 0 = 1) (hl : l = [0])
    (m : ℕ) (hm : m = 1)
    (e : (l.map rank).sum = m)
    (f : orderedSpectrum (((l.map rank).map (maySingularPower (smallPointed X))).map
      (ptCotensor (Δ[q] : SSet.{0}))) ⟶
      asCofSpectrum (ptCotensor (Δ[r] : SSet.{0}) (maySingularPower (smallPointed X) (l.map rank).sum)))
    (f' : orderedSpectrum [ptCotensor (Δ[q] : SSet.{0}) (maySingularPower (smallPointed X) 1)] ⟶
      asCofSpectrum (ptCotensor (Δ[r] : SSet.{0}) (maySingularPower (smallPointed X) 1)))
    (hf : HEq f f') :
    Arrow.mk ((powerSlotSpectrumTensorIso X q rank l).hom ≫ f ≫ eqToHom
      (congrArg (fun n ↦ asCofSpectrum
        (ptCotensor (Δ[r] : SSet.{0}) (maySingularPower (smallPointed X) n))) e)) = Arrow.mk f' := by
  subst l m
  have ht : rank = fun _ ↦ 1 := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hr
  subst rank
  have hF : f = f' := eq_of_heq hf
  subst f
  have hU : (powerSlotSpectrumTensorIso X q (fun _ : Fin 1 ↦ 1) [0]).hom = 𝟙 _ := by
    change 𝟙 _ ⊗ₘ 𝟙 _ = _
    exact id_tensorHom_id _ _
  change Arrow.mk ((powerSlotSpectrumTensorIso X q (fun _ : Fin 1 ↦ 1) [0]).hom ≫ f' ≫ eqToHom _) = _
  let B := orderedSpectrum [ptCotensor (Δ[q] : SSet.{0}) (maySingularPower (smallPointed X) 1)]
  let D := asCofSpectrum (ptCotensor (Δ[r] : SSet.{0}) (maySingularPower (smallPointed X) 1))
  change Arrow.mk ((powerSlotSpectrumTensorIso X q (fun _ : Fin 1 ↦ 1) [0]).hom ≫ f' ≫ 𝟙 D) = _
  exact congrArg Arrow.mk ((congrArg (fun u : B ⟶ B ↦ u ≫ f' ≫ 𝟙 D) hU).trans
    ((Category.id_comp _).trans (Category.comp_id f')))

end StableAdams.EvenPicardSpectrum.MayRectification
