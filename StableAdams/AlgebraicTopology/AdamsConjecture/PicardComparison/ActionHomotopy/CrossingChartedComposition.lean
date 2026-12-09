module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingSourceComposition
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Multiplicativity
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingTargetComposition

@[expose] public section

attribute [local irreducible] StableAdams.SmashingLocalization.symSimplicial
/-! Composition of the literal mixed gap after transport to the ordinary May charts. -/


open CategoryTheory MonoidalCategory Opposite Simplicial
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.SmashingLocalization
open StableAdams.SectionedFibrationClassification.Binerve

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] symSimplicial

open private RankChain RankLaws RankBar raw from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
  (h : MayOperatorBarGrothLaws X) (m : ℕ)

private abbrev ordinary {n : ℕ} (s : RankChain X m n) :=
  (nativeMayRawRankCoherent X h (m + 1)).app (op ⦋n⦌) s

private abbrev pure {n : ℕ} (s : RankChain X m n) :=
  (firstVertexMap (RankBar X m) ≫ nativeMayRawRankAction m (nativeMayRawRankAction_laws X m)).app (op ⦋n⦌) s

theorem nativeMayMixedRankGapHom_comp_target {n : ℕ} (s : RankChain X m n)
    (colour : Fin (n + 1) →o Fin 2) (a c b : T.{0} n)
    (ha : colour a.as.down = 0) (hc : colour c.as.down ≠ 0) (hcb : c.as ≤ b.as) :
    eComp SSet.{0} a c b ≫ nativeMayMixedRankGapHom X m h (nativeMayRawRankAction_laws X m) s colour a b =
      (nativeMayMixedRankGapHom X m h (nativeMayRawRankAction_laws X m) s colour a c ⊗ₘ
        (pure X m s).map c b) ≫
        eComp SSet.{0} ((ordinary X h m s).obj a) ((pure X m s).obj c) ((pure X m s).obj b) := by
  let chart := (nativeMayRawRankOrdinary_cotensorIso X h s a.as.down).hom
  let post := eHomWhiskerRight SSet.{0} (C := NativeCofSpectrum) chart (raw X m)
  let laws := nativeMayRawRankAction_laws X m
  let f := nativeMayMixedRankBareGapHom X m laws s colour a b
  let f' := nativeMayMixedRankBareGapHom X m laws s colour a c
  have bare := nativeMayMixedRankBareGapHom_comp_target X m laws s colour a c b ha hc hcb
  have charted := nativeMayMixedComp_targetChart (C := NativeCofSpectrum) chart f' ((pure X m s).map c b)
  exact (Category.assoc _ f post).symm.trans
    ((congrArg (· ≫ post) bare).trans ((Category.assoc _ _ post).trans charted))

theorem nativeMayMixedRankGapHom_comp_source_of_evaluation {n : ℕ} (s : RankChain X m n)
    (colour : Fin (n + 1) →o Fin 2) (a c b : T.{0} n)
    (hac : a.as ≤ c.as) (hc : colour c.as.down = 0)
    (he : NativeMayMixedGapSourceEvaluation X m (nativeMayRawRankAction_laws X m) s colour a c b hac) :
    eComp SSet.{0} a c b ≫ nativeMayMixedRankGapHom X m h (nativeMayRawRankAction_laws X m) s colour a b =
      ((ordinary X h m s).map a c ⊗ₘ
        nativeMayMixedRankGapHom X m h (nativeMayRawRankAction_laws X m) s colour c b) ≫
        eComp SSet.{0} ((ordinary X h m s).obj a) ((ordinary X h m s).obj c) ((pure X m s).obj b) := by
  let chartA := (nativeMayRawRankOrdinary_cotensorIso X h s a.as.down).hom
  let chartC := (nativeMayRawRankOrdinary_cotensorIso X h s c.as.down).hom
  let post := eHomWhiskerRight SSet.{0} (C := NativeCofSpectrum) chartA (raw X m)
  let laws := nativeMayRawRankAction_laws X m
  let f := nativeMayMixedRankBareGapHom X m laws s colour a b
  let f' := nativeMayMixedRankBareGapHom X m laws s colour c b
  have bare := nativeMayMixedRankBareGapHom_comp_source_of_evaluation X m laws s colour a c b hac hc he
  have charted := nativeMayMixedComp_sourceChart (C := NativeCofSpectrum) chartA chartC
    ((ordinary X h m s).map a c) (nativeMayMixedGapConstantSource X m s a c hac) f'
    (nativeMayRawRankCoherent_cotensorActionChart X h s a c hac)
  exact (Category.assoc _ f post).symm.trans
    ((congrArg (· ≫ post) bare).trans ((Category.assoc _ _ post).trans charted))

end StableAdams.EvenPicardSpectrum.MayRectification
