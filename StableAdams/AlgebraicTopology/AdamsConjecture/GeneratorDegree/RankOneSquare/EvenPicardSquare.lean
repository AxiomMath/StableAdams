module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.GammaMappingCylinder.PiOne
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.EvenPicardMap
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits
import all StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopicMaps
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.EvenPicardMap
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.CommutingSquare
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ
public import StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.PicardComparison
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopicMaps

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.EvenPicardSpectrum
open StableAdams.SectionedFibrationClassification.CBar StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option quotPrecheck false

open private representative_into_kan from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits
open private realized_homotopy from StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopicMaps
open private original from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.EvenPicardMap
open private spaceHo from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.CommutingSquare
open private zeroSSet from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "a" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "Z" => rfZeroRigidBarGamma Bpre X hR
local notation "m" => rfZeroRigidBarGammaAdams Bpre a X hR hA
local notation "j" => rfZeroRigidBarMayClassifier Bpre X hR
local notation "hj" => original_rf_may_classifier_adams Bpre a X hR hA
local notation "C" => gammaCylinder (𝟙 Z) m

private abbrev upperSource := placCorrectedRankOneUnaryInterval p q hpq
private abbrev bar := (selfEqRankMonoidAction X 1).actionCat.singNerve
private abbrev enterMay :=
  (mayZeroSectionGammaRankMonoidBarIso X 1).hom ≫ mayZeroSectionGammaGradeInclusion X (unaryNatGrade 1)

private abbrev upperClass :
    spaceHo.obj (upperSource p q hpq) ⟶ spaceHo.obj (zeroSSet.obj (original p q)) :=
  spaceHo.map (placCorrectedRankOneUnaryIntervalInclusion p q hpq) ≫
    placSegalZeroUnit C ≫ derivedZeroSpace.map (placNamedOrbitToGammaCylinderIso p q hpq).inv ≫
    (derivedZeroSpaceFacIso.app (original p q)).hom

/-- The upper arrow from the literal corrected rank-one interval to the original named Ω orbit. -/
def placCorrectedRankOneUnaryToOriginalOrbitOmega :
    upperSource p q hpq ⟶ zeroSSet.obj (original p q) := by
  let _ : SSet.KanComplex (zeroSSet.obj (original p q)) :=
    (OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy (original p q)).1 0
  exact (representative_into_kan (Y := zeroSSet.obj (original p q)) (upperClass p q hpq)).choose

theorem placCorrectedRankOneUnaryToOriginalOrbitOmega_map :
    spaceHo.map (placCorrectedRankOneUnaryToOriginalOrbitOmega p q hpq) = upperClass p q hpq := by
  let _ : SSet.KanComplex (zeroSSet.obj (original p q)) :=
    (OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy (original p q)).1 0
  exact (representative_into_kan (Y := zeroSSet.obj (original p q)) (upperClass p q hpq)).choose_spec

/-- The bottom arrow from the literal one-object sphere bar into the even Picard space. -/
def placRankOneSphereBarMayToEvenPicard (p : ℕ) [Fact p.Prime] : bar p ⟶ evenPicardSpace p := by
  let _ : SSet.KanComplex (evenPicardSpace p) := (evenPicard_kanOmega p).2 0
  exact (representative_into_kan (Y := evenPicardSpace p)
    (spaceHo.map (enterMay p) ≫ placLiteralMayToEvenZero p)).choose

theorem placRankOneSphereBarMayToEvenPicard_map (p : ℕ) [Fact p.Prime] :
    spaceHo.map (placRankOneSphereBarMayToEvenPicard p) =
      spaceHo.map (enterMay p) ≫ placLiteralMayToEvenZero p := by
  let _ : SSet.KanComplex (evenPicardSpace p) := (evenPicard_kanOmega p).2 0
  exact (representative_into_kan (Y := evenPicardSpace p)
    (spaceHo.map (enterMay p) ≫ placLiteralMayToEvenZero p)).choose_spec

/-- Both routes around the literal rank-one square have the same localized simplicial map. -/
theorem placCorrectedRankOneUnaryMaySquare_map :
    spaceHo.map (placCorrectedRankOneUnaryToOriginalOrbitOmega p q hpq ≫
      placOriginalOrbitOmegaToEvenPicardSimplicial p q hpq) =
      spaceHo.map (placCorrectedRankOneUnaryToSphereBar p q hpq ≫
        placRankOneSphereBarMayToEvenPicard p) := by
  let e := placNamedOrbitToGammaCylinderIso p q hpq
  let i := derivedZeroSpaceFacIso.app (original p q)
  let I := placCorrectedRankOneUnaryIntervalInclusion p q hpq
  have hJ : derivedZeroSpace.map e.inv ≫ derivedZeroSpace.map (homotopyOrbitJ p q hpq) =
      derivedZeroSpace.map (placGammaCylinderJ p q hpq) := by
    rw [← Functor.map_comp]
    exact congrArg derivedZeroSpace.map
      ((congrArg (e.inv ≫ ·) (homotopyOrbitJ_fromGammaCylinder p q hpq)).trans (e.inv_hom_id_assoc _))
  have upperMap :
      spaceHo.map (placCorrectedRankOneUnaryToOriginalOrbitOmega p q hpq ≫
        placOriginalOrbitOmegaToEvenPicardSimplicial p q hpq) =
      spaceHo.map I ≫ placSegalZeroUnit C ≫ derivedZeroSpace.map (placGammaCylinderJ p q hpq) ≫
        (evenPicardZeroSpaceIso p).hom := by
    rw [Functor.map_comp, placCorrectedRankOneUnaryToOriginalOrbitOmega_map,
      placOriginalOrbitOmegaToEvenPicardSimplicial_map]
    change (spaceHo.map I ≫ placSegalZeroUnit C ≫ derivedZeroSpace.map e.inv ≫ i.hom) ≫
      i.inv ≫ derivedZeroSpace.map (homotopyOrbitJ p q hpq) ≫ (evenPicardZeroSpaceIso p).hom = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← hJ]
  let L := placCorrectedRankOneUnaryToSphereBar p q hpq
  let u := gammaInvariantExtension m j hj
  let k := PtSSet.toSSet.map (u.hom.app (FinPt.of 1))
  have hb : spaceHo.map L ≫ spaceHo.map (enterMay p) = spaceHo.map I ≫ spaceHo.map k :=
    (spaceHo.map_comp L (enterMay p)).symm.trans
      ((congrArg spaceHo.map (placCorrectedRankOneUnaryToSphereBar_inclusion p q hpq)).trans
        (spaceHo.map_comp I k))
  rw [upperMap, Functor.map_comp, placRankOneSphereBarMayToEvenPicard_map]
  change _ = spaceHo.map L ≫ spaceHo.map (enterMay p) ≫ placLiteralMayToEvenZero p
  rw [← Category.assoc (spaceHo.map L), hb, Category.assoc (spaceHo.map I)]
  rw [← placMayRoof_zero_literal, ← Category.assoc (spaceHo.map k), placSegalZeroUnit_natural u]
  simp only [placGammaCylinderJ, Functor.map_comp, Category.assoc]
  rfl

/-- Realization of the homotopy of the actual upper/right and left/bottom composites. -/
def placCorrectedRankOneUnaryMaySquare_homotopy :
    ((placOriginalOrbitOmegaToEvenPicard p q hpq).comp
      (SSet.toTop.map (placCorrectedRankOneUnaryToOriginalOrbitOmega p q hpq)).hom).Homotopy
      ((SSet.toTop.map (placRankOneSphereBarMayToEvenPicard p)).hom.comp
        (SSet.toTop.map (placCorrectedRankOneUnaryToSphereBar p q hpq)).hom) := by
  let _ : SSet.KanComplex (evenPicardSpace p) := (evenPicard_kanOmega p).2 0
  have h : Nonempty (SSet.Homotopy
      (placCorrectedRankOneUnaryToOriginalOrbitOmega p q hpq ≫
        placOriginalOrbitOmegaToEvenPicardSimplicial p q hpq)
      (placCorrectedRankOneUnaryToSphereBar p q hpq ≫ placRankOneSphereBarMayToEvenPicard p)) := by
    apply StableAdams.EtaleHomotopyType.homotopy_of_toHo_map_eq
    exact placCorrectedRankOneUnaryMaySquare_map p q hpq
  have H := (realized_homotopy h.some).some
  rw [SSet.toTop.map_comp, SSet.toTop.map_comp] at H
  exact H

end StableAdams.PLocalStableAdamsConjecture
