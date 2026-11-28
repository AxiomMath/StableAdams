module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
import all StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.OperatorRestriction
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation

@[expose] public section

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.FreeChain
open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
attribute [local instance] symSimplicial
open private phi_reindex from StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.OperatorRestriction
open private RankChain RankLaws bareSource raw from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation

private abbrev collapse (n : ℕ) := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0

private theorem degenerateGap {O : Type 1} [EnrichedCategory SSet.{0} O] {n : ℕ}
    (X : ComposableArrows (Lvl O 0) 0) (Y : ComposableArrows (Lvl O n) n)
    (h : Y = pullChain (collapse n) X) (colour : Fin (n+1) →o Fin 2) (a b : Binerve.T.{0} n) :
    HEq (mayCotensorMixedThetaMap colour a b ≫ (phi Y).map a.as b.as)
      (toUnit (a ⟶[SSet.{0}] b) ≫ eId SSet.{0} (X.obj 0).as) := by
  subst Y
  apply heq_of_eq
  rw [phi_reindex (collapse n) X a.as.down b.as.down]
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun w => ?_)
  obtain ⟨⟨p⟩⟩ := U
  let t := (opMap (collapse n) a.as.down b.as.down).app (op ⦋p⦌)
    ((mayCotensorMixedThetaMap colour a b).app (op ⦋p⦌) w)
  change (chain X t).map (homOfLE le_rfl) = lid p (X.obj 0).as
  exact (chain X t).map_id 0

variable (X : PtSSet.{1}) (m : ℕ) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

theorem nativeMayMixedRankGapLabels_degenerateEdge {n : ℕ} (laws : RankLaws X m)
    (c : RankChain X m 0) (colour : Fin (n+1) →o Fin 2) (a b : Binerve.T.{0} n) :
    nativeMayMixedRankGapLabels X m laws ((SimplexCategory.toCat.map (collapse n)).toFunctor ⋙ c) colour a b =
      toUnit (a ⟶[SSet.{0}] b) ≫ eId SSet.{0} (raw X m) :=
  eq_of_heq (degenerateGap _ _ (nativeMaySubdividedSmallLabelChain_restrict X m laws c (collapse n)) colour a b)

private theorem compose_constant_id {O : Type 1} [EnrichedCategory SSet.{0} O] {A B : O} {K : SSet.{0}}
    (f : K ⟶ (A ⟶[SSet.{0}] B)) (g : K ⟶ (B ⟶[SSet.{0}] B))
    (h : g = toUnit K ≫ eId SSet.{0} B) :
    lift f g ≫ eComp SSet.{0} A B B = f := by
  subst g
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun w => ?_)
  obtain ⟨⟨p⟩⟩ := U
  let v : (⟨A⟩ : Lvl O p) ⟶ ⟨B⟩ := f.app _ w
  exact Category.comp_id v

theorem nativeMayMixedRankBareGapHom_degenerateEdge {n : ℕ} (laws : RankLaws X m)
    (c : RankChain X m 0) (colour : Fin (n+1) →o Fin 2) (a b : Binerve.T.{0} n) :
    let d := (SimplexCategory.toCat.map (collapse n)).toFunctor ⋙ c
    nativeMayMixedRankBareGapHom X m laws d colour a b = nativeMayMixedRankBareEvaluation X m d colour a b :=
  compose_constant_id (O := NativeCofSpectrum) (A := bareSource X m _ a) (B := raw X m) _ _
    (nativeMayMixedRankGapLabels_degenerateEdge X m laws c colour a b)

end StableAdams.EvenPicardSpectrum.MayRectification
