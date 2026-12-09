module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.FoldClassParallel
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.SuspendedSelfMapClass
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.PicardCoreUnitCoordinate
open StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

open StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

private abbrev V₀ := asCofSpectrum (ptCotensor (Δ[0] : SSet.{0}) (nativeRankOneSingular X))

private abbrev V := asCofSpectrum (nativeRankOneSingular X)

private abbrev z (p : ℕ) (D : CofSp) := vtx p ((pushA fold2).obj (pairFam D (V₀ X)))

def nativeF4FoldChart (p : ℕ) (D : CofSp) :
    (foldPhi p).obj (SSet.Truncated.HomotopyCategory₂.mk (z X p D)) ≅
      obP p D ⊗ obP p (V X) := by
  letI := nativeRankOneEvaluation_HP_isIso X p
  exact foldFibreImageMap p D (V₀ X) ≪≫
    whiskerLeftIso (obP p D) (asIso ((obPF p).map (nativeRankOneEvaluation X)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem nativeF4FoldedCut_readout (p : ℕ) (D : CofSp) (a : SM X 1)
    [hI : IsIso ((obPF p).map (nativeRankOneInitial X))]
    [hM : IsIso (foldedRightMapClass p D (nativeRankOneInitial X))] :
    inv (foldedRightMapClass p D (nativeRankOneInitial X)) ≫
      foldedRightMapClass p D (nativeRankOneTerminal X a) =
      (nativeF4FoldChart X p D).hom ≫ (obP p D ◁ (obPF p).map (nativeRankOneSuspendedLabel X a)) ≫
        (nativeF4FoldChart X p D).inv := by
  let F := obPF p
  let E := nativeRankOneEvaluation X
  let e := foldFibreImageMap p D (V₀ X)
  letI := nativeRankOneEvaluation_HP_isIso X p
  have h₀ : IsIso (obP p D ◁ F.map (nativeRankOneInitial X)) :=
    Functor.map_isIso (tensorLeft (obP p D)) _
  have hE : IsIso (obP p D ◁ F.map E) := Functor.map_isIso (tensorLeft (obP p D)) _
  let W := whiskerLeftIso (obP p D) (asIso (F.map E))
  have h₁ : W.hom = obP p D ◁ F.map E := rfl
  have h₂ : W.inv = @inv _ _ _ _ (obP p D ◁ F.map E) hE :=
    IsIso.eq_inv_of_hom_inv_id (h₁ ▸ W.hom_inv_id)
  refine (foldedRightMapClass_cut p D (nativeRankOneInitial X) (nativeRankOneTerminal X a)).trans ?_
  refine (congrArg (fun f ↦ e.hom ≫ f ≫ e.inv)
    (@nativeRankOneFoldedCutClass X _ p D a h₀ hE)).trans ?_
  let g := obP p D ◁ F.map (nativeRankOneSuspendedLabel X a)
  have hW : W.hom ≫ g ≫ W.inv =
      (obP p D ◁ F.map E) ≫ g ≫ @inv _ _ _ _ _ hE :=
    congrArg₂ (fun l r ↦ l ≫ g ≫ r) h₁ h₂
  refine (congrArg (fun f ↦ e.hom ≫ f ≫ e.inv) hW.symm).trans ?_
  change _ = (e ≪≫ W).hom ≫ g ≫ (e ≪≫ W).inv
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc]

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
