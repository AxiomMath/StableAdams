module

import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.EvenPicard
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits
import all StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopicMaps
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.ToMappingCylinder
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.ToOrbitZeroSpace
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.ToOrbitZeroSpace

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

open private sourceComparison from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU
open private evenQUnit evenQUnit_weak from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.EvenPicard
open private representative_into_kan from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits
open private realized_homotopy from StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopicMaps
open private realPower from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.ToMappingCylinder
open private E v from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.ToOrbitZeroSpace

variable (p : ℕ) [Fact p.Prime]

private abbrev spaceHo := SSetW.weakEquivalences.{1}.Q
private abbrev unitIso :=
  Localization.isoOfHom spaceHo SSetW.weakEquivalences (evenQUnit p) (evenQUnit_weak p)

private def returnToEven : PtSSet.toSSet.obj ((evenPicardSpectrum p).qSpectrum.E 0) ⟶
    StableAdams.EvenPicardSpectrum.evenPicardSpace p := by
  let _ : SSet.KanComplex (StableAdams.EvenPicardSpectrum.evenPicardSpace p) :=
    (StableAdams.EvenPicardSpectrum.evenPicard_kanOmega p).2 0
  exact (representative_into_kan (Y := StableAdams.EvenPicardSpectrum.evenPicardSpace p) (unitIso p).inv).choose

private theorem returnToEven_map : spaceHo.map (returnToEven p) = (unitIso p).inv := by
  let _ : SSet.KanComplex (StableAdams.EvenPicardSpectrum.evenPicardSpace p) :=
    (StableAdams.EvenPicardSpectrum.evenPicard_kanOmega p).2 0
  exact (representative_into_kan (Y := StableAdams.EvenPicardSpectrum.evenPicardSpace p) (unitIso p).inv).choose_spec

private def evenUnitRetraction :
    ((SSet.toTop.map (returnToEven p)).hom.comp
      (realizedSpectrumMap (evenPicardSpectrum p).qUnitHom)).Homotopy
        (ContinuousMap.id (SSet.toTop.obj (StableAdams.EvenPicardSpectrum.evenPicardSpace p))) := by
  let _ : SSet.KanComplex (StableAdams.EvenPicardSpectrum.evenPicardSpace p) :=
    (StableAdams.EvenPicardSpectrum.evenPicard_kanOmega p).2 0
  have h : Nonempty (SSet.Homotopy (evenQUnit p ≫ returnToEven p) (𝟙 _)) := by
    apply StableAdams.EtaleHomotopyType.homotopy_of_toHo_map_eq
    change spaceHo.map (evenQUnit p ≫ returnToEven p) = spaceHo.map (𝟙 _)
    rw [Functor.map_comp, returnToEven_map]
    exact (unitIso p).hom_inv_id.trans (CategoryTheory.Functor.map_id spaceHo (StableAdams.EvenPicardSpectrum.evenPicardSpace p)).symm
  have H := (realized_homotopy h.some).some
  rw [SSet.toTop.map_comp, SSet.toTop.map_id] at H
  exact H

variable (q : ℕ) [Fact q.Prime] (hpq : p ≠ q)
  (e : sourceComparison p q) (he : IsZeroSectionZigzag _ _ e)

private abbrev k := placStrictCylinderClassifier p q (fractureToKuIsoOfRow p q e) hpq

/-- The simplicial representative of the derived orbit classifier into the original even zero space. -/
def placOrbitOmegaZeroToEvenPicardSimplicial :
    PtSSet.toSSet.obj ((E p q e).qSpectrum.E 0) ⟶ StableAdams.EvenPicardSpectrum.evenPicardSpace p :=
  PtSSet.toSSet.map ((qMapHom (k p q hpq e)).f 0) ≫ returnToEven p

/-- The right arrow takes the orbit Ω zero space into the actual even Picard space. -/
def placOrbitOmegaZeroToEvenPicard :=
  (SSet.toTop.map (placOrbitOmegaZeroToEvenPicardSimplicial p q hpq e)).hom

/-- The square with the actual even Picard target commutes by a specified homotopy. -/
def placProjectiveOrbitNativeSquare_homotopy :
    ((placOrbitOmegaZeroToEvenPicard p q hpq e).comp
      (placProjectiveToOrbitOmegaZero p q hpq e he)).Homotopy
        (placProjectiveLinePicardClassifier p q hpq e he) := by
  let F := placProjectiveLinePicardClassifier p q hpq e he
  refine ((evenUnitRetraction p).compContinuousMap F).cast ?_ ?_
  · rw [placOrbitOmegaZeroToEvenPicard, placOrbitOmegaZeroToEvenPicardSimplicial, SSet.toTop.map_comp]
    change (((SSet.toTop.map (returnToEven p)).hom.comp
      (realizedSpectrumMap (evenPicardSpectrum p).qUnitHom)).comp F) =
        (((SSet.toTop.map (returnToEven p)).hom.comp
          (realizedSpectrumMap (qMapHom (k p q hpq e)))).comp
            (placProjectiveToOrbitOmegaZero p q hpq e he))
    simp only [ContinuousMap.comp_assoc, placProjectiveToOrbitOmegaZero_classifier_square]
    rfl
  · exact ContinuousMap.id_comp F

end StableAdams.PLocalStableAdamsConjecture
