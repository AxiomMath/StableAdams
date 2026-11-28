module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
import all StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.OperatorRestriction
import all StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.ColoredSuffixHom
import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.TargetComposition

@[expose] public section

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve
open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
attribute [local instance] symSimplicial
open private RankChain RankLaws RankBar raw bareSource dimension power from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
open private map_heq from StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.OperatorRestriction
open private pairComp_target from StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.ColoredSuffixHom
set_option backward.isDefEq.respectTransparency false
variable (X : PtSSet.{1}) (m : ℕ) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

theorem nativeMayMixedRankGapLabels_comp_target {n : ℕ} (laws : RankLaws X m)
    (s : RankChain X m n) (colour : Fin (n+1) →o Fin 2) (a c b : Binerve.T.{0} n)
    (ha : colour a.as.down = 0) (hc : colour c.as.down ≠ 0) :
    eComp SSet.{0} a c b ≫ nativeMayMixedRankGapLabels X m laws s colour a b =
      (nativeMayMixedRankGapLabels X m laws s colour a c ⊗ₘ
        ((firstVertexMap (RankBar X m) ≫ nativeMayRawRankAction m laws).app (op ⦋n⦌) s).map c b) ≫
        eComp SSet.{0} (raw X m) (raw X m) (raw X m) := by
  have e := eq_of_heq (map_heq (nativeMaySubdividedSmallLabelChain_eta X m laws s) c b)
  rw [e]
  exact mayCotensorMixedThetaMap_comp_target_phi (nativeMaySubdividedSmallLabelChain X m laws s) colour a c b ha hc

theorem nativeMayMixedRankBareGapHom_comp_target {n : ℕ} (laws : RankLaws X m)
    (s : RankChain X m n) (colour : Fin (n+1) →o Fin 2) (a c b : Binerve.T.{0} n)
    (ha : colour a.as.down = 0) (hc : colour c.as.down ≠ 0) (hcb : c.as ≤ b.as) :
    eComp SSet.{0} a c b ≫ nativeMayMixedRankBareGapHom X m laws s colour a b =
      (nativeMayMixedRankBareGapHom X m laws s colour a c ⊗ₘ
        ((firstVertexMap (RankBar X m) ≫ nativeMayRawRankAction m laws).app (op ⦋n⦌) s).map c b) ≫
        eComp SSet.{0} (bareSource X m s a) (raw X m) (raw X m) := by
  have hac : a.as < c.as := by
    by_contra! h
    exact hc (le_antisymm (ha ▸ colour.monotone h) (Fin.zero_le _))
  exact pairComp_target (O := NativeCofSpectrum) (A := bareSource X m s a) (B := raw X m)
    (C := raw X m) (D := raw X m) (eComp SSet.{0} a c b) _ _ _ _ _
    (mayCotensorPathEvaluation_comp_one (dimension X m s) (colour.comp OrderHom.id.uliftLeftMap)
      (power X m) hac hcb hc)
    (nativeMayMixedRankGapLabels_comp_target X m laws s colour a c b ha hc)

end StableAdams.EvenPicardSpectrum.MayRectification
