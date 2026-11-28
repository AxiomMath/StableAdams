module

import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits
import all StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopicMaps
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SphereBarToPicard.SubdivisionComparison
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.CommutingSquare
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.EvenPicardSquare
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Saturation
import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PicardComparisonIsIso

@[expose] public section

/-!
# The strict sphere-bar lower arrow induces the ordinary fundamental-group isomorphism

The literal May Q space and the native even Picard space are compared by
an actual representative of the derived May roof. The sphere-bar maps then
agree by a realized homotopy, with transport at its actual image point.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.EvenPicardSpectrum StableAdams.SectionedFibrationClassification.CBar

set_option autoImplicit false

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open private qZeroSSet unaryToQ sphereBar sphereBarInclusion from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
open private representative_into_kan from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits
open private realized_homotopy from StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopicMaps
open private map_piOne_of_weak from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SphereBarToPicard.SubdivisionComparison
open private spaceHo from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.CommutingSquare

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable (p : ℕ) [Fact p.Prime]

local notation "M" => mayZeroSectionGamma (singularLocalTwoSphere p)

private abbrev roofClass : spaceHo.obj (qZeroSSet M) ⟶ spaceHo.obj (evenPicardSpace p) :=
  (derivedZeroSpaceFacIso.app (mayZeroSectionSpectrum p)).inv ≫
    derivedZeroSpace.map (mayToEvenPicardHo p) ≫ (evenPicardZeroSpaceIso p).hom

private theorem exists_roofRepresentative :
    ∃ f : qZeroSSet M ⟶ evenPicardSpace p, spaceHo.map f = roofClass p := by
  let _ : SSet.KanComplex (evenPicardSpace p) := (evenPicard_kanOmega p).2 0
  exact representative_into_kan (roofClass p)

/-- A simplicial representative of the retained May roof at the actual Q zero space. -/
def placLiteralMayOmegaToEvenSimplicial : qZeroSSet M ⟶ evenPicardSpace p :=
  (exists_roofRepresentative p).choose

theorem placLiteralMayOmegaToEvenSimplicial_map :
    spaceHo.map (placLiteralMayOmegaToEvenSimplicial p) = roofClass p :=
  (exists_roofRepresentative p).choose_spec

/-- The chosen simplicial map is a weak equivalence on the full Q zero space. -/
theorem placLiteralMayOmegaToEvenSimplicial_isWeak :
    SSetW.IsWeakEquivalence (placLiteralMayOmegaToEvenSimplicial p) := by
  apply KanQuillenSaturation.weak_of_isIso_Q
  rw [placLiteralMayOmegaToEvenSimplicial_map]
  let := placMayRoof_isIso p
  unfold roofClass
  infer_instance

/-- Both sphere-bar maps realize the same class under the May roof. -/
theorem placRankOneSphereBarToLiteralOmega_even_map :
    spaceHo.map (placRankOneSphereBarToLiteralOmegaSimplicial p ≫
      placLiteralMayOmegaToEvenSimplicial p) =
      spaceHo.map (placRankOneSphereBarMayToEvenPicard p) := by
  have h : spaceHo.map (unaryToQ M) ≫ roofClass p = placLiteralMayToEvenZero p := by
    simpa only [roofClass, placSegalZeroUnit, Category.assoc] using placMayRoof_zero_literal p
  change spaceHo.map ((sphereBarInclusion p ≫ unaryToQ M) ≫ placLiteralMayOmegaToEvenSimplicial p) =
    spaceHo.map (placRankOneSphereBarMayToEvenPicard p)
  rw [Functor.map_comp, Functor.map_comp, placLiteralMayOmegaToEvenSimplicial_map,
    placRankOneSphereBarMayToEvenPicard_map, Category.assoc, h]

/-- The actual sphere-bar composite is homotopic to the native lower arrow. -/
def placRankOneSphereBarToLiteralOmega_evenHomotopy :
    ((SSet.toTop.map (placLiteralMayOmegaToEvenSimplicial p)).hom.comp
      (SSet.toTop.map (placRankOneSphereBarToLiteralOmegaSimplicial p)).hom).Homotopy
      (SSet.toTop.map (placRankOneSphereBarMayToEvenPicard p)).hom := by
  let _ : SSet.KanComplex (evenPicardSpace p) := (evenPicard_kanOmega p).2 0
  have h : Nonempty (SSet.Homotopy
      (placRankOneSphereBarToLiteralOmegaSimplicial p ≫ placLiteralMayOmegaToEvenSimplicial p)
      (placRankOneSphereBarMayToEvenPicard p)) :=
    StableAdams.EtaleHomotopyType.homotopy_of_toHo_map_eq (placRankOneSphereBarToLiteralOmega_even_map p)
  have H := (realized_homotopy h.some).some
  rw [SSet.toTop.map_comp] at H
  exact H

/-- The strict lower arrow induces an isomorphism on the ordinary fundamental
group at every point of the actual one-object sphere bar. -/
theorem placRankOneSphereBarToLiteralOmega_onPiOne_bijective
    (x : SSet.toTop.obj (sphereBar p)) :
    Function.Bijective (FundamentalGroup.map
      (SSet.toTop.map (placRankOneSphereBarToLiteralOmegaSimplicial p)).hom x) := by
  let f := (SSet.toTop.map (placRankOneSphereBarToLiteralOmegaSimplicial p)).hom
  let g := (SSet.toTop.map (placLiteralMayOmegaToEvenSimplicial p)).hom
  let k := (SSet.toTop.map (placRankOneSphereBarMayToEvenPicard p)).hom
  let H := placRankOneSphereBarToLiteralOmega_evenHomotopy p
  let c := FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt x)
  have hMap : FundamentalGroup.map (g.comp f) x = c.symm ∘ FundamentalGroup.map k x := by
    funext a
    exact (c.symm_apply_apply _).symm.trans
      (congrArg c.symm (H.fundamentalGroupMulEquivOfPath_evalAt_map x a))
  have hComp : Function.Bijective (FundamentalGroup.map (g.comp f) x) := by
    rw [hMap]
    exact c.symm.bijective.comp (placRankOneSphereBarMayToEvenPicard_onPiOne_bijective_at p x)
  have hg := map_piOne_of_weak (placLiteralMayOmegaToEvenSimplicial p)
    (placLiteralMayOmegaToEvenSimplicial_isWeak p) (f x)
  rw [FundamentalGroup.map_comp] at hComp
  exact (Function.Bijective.of_comp_iff' hg _).mp hComp

end StableAdams.PLocalStableAdamsConjecture
