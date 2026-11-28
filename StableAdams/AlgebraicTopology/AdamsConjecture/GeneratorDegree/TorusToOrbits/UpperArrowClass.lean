module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.SingularCylinderHomotopy
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.FractureTorusToCylinder
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.CylinderComparison
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.CylinderComparison

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.SectionedFibrationClassification.CBar StableAdams.PLocalStableAdamsConjecture.LeftLegTrace

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000
set_option quotPrecheck false

open private singMap singMap_comp gammaSpec from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.FractureTorusToCylinder
open private correctedGammaEvaluationIso_hom from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.CylinderComparison
open private originalBase originalAdams from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "E" => wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "A" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "Z" => originalBase p q
local notation "m" => originalAdams p q
local notation "u" => uB Z
local notation "hu" => uB_adams p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "s" => singAdams p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "S" => (gammaCylinder (𝟙 (SgB Z)) s).nabla
local notation "C" => rfZeroRigidBarGamma Bpre X hR
local notation "c" => rfZeroRigidBarGammaAdams Bpre A X hR hA
local notation "v" => rfZeroRigidBarGammaEval Bpre X hR
local notation "hv" => original_rf_zero_gamma_eval_adams Bpre A X hR hA
local notation "Fu" => GammaSpace.nablaMap (cylMap m s u hu)
local notation "Fv" => GammaSpace.nablaMap (cylMap c s v hv)
local notation "Cs" => (gammaCylinder (𝟙 C) c).nabla
local notation "D" => placCorrectedRankOneUnaryToOriginalLocalizedTorus p q hpq
local notation "O" => placMarkedLocalizedRankOneToOriginalGammaCylinder p q
local notation "T" => placCorrectedRankOneTorusToGamma p q hpq
local notation "P" => placOriginalGammaCylinderToCorrected p q hpq
local notation "M" => placNamedOrbitToGammaCylinderIso p q hpq

/-- The compared original upper entrance is the corrected Γ entrance in the full localized zero space. -/
theorem placCorrectedRankOneTorusToGamma_fromOriginal :
    singMap ((O).comp D) ≫ placSingularRealizedZeroEntrance (gammaSpec p q) ≫ derivedZeroSpace.map P =
      singMap T ≫ placSingularRealizedZeroEntrance Cs := by
  have h : singMap ((realizedSpectrumMap Fu).comp ((O).comp D)) =
      singMap ((realizedSpectrumMap Fv).comp T) :=
    StableAdams.EtaleHomotopyType.Q_map_eq_of_homotopy (TopCat.Homotopy.toSSet
      (placCorrectedRankOneTorusToGamma_singularHomotopy p q hpq).some)
  have he : IsIso (Ho.map Fv) := by
    rw [← correctedGammaEvaluationIso_hom p q hpq]
    infer_instance
  apply (cancel_mono (derivedZeroSpace.map (Ho.map Fv))).1
  simp only [Category.assoc]
  rw [← Functor.map_comp, placOriginalGammaCylinderToCorrected_evaluation p q hpq]
  have hs := congrArg (· ≫ placSingularRealizedZeroEntrance S) h
  simp only [singMap_comp, Category.assoc] at hs
  calc
    _ = singMap ((O).comp D) ≫ singMap (realizedSpectrumMap Fu) ≫ placSingularRealizedZeroEntrance S :=
      congrArg (singMap ((O).comp D) ≫ ·) (placSingularRealizedZeroEntrance_natural Fu).symm
    _ = singMap T ≫ singMap (realizedSpectrumMap Fv) ≫ placSingularRealizedZeroEntrance S := by
      simpa only [singMap_comp, Category.assoc] using hs
    _ = _ := congrArg (singMap T ≫ ·) (placSingularRealizedZeroEntrance_natural Fv)

/-- On the whole corrected torus the paper's actual κQ upper arrow has the
class of the corrected Γ entrance followed by the fixed orbit comparison. -/
theorem placCorrectedRankOneTorusToOriginalOrbitOmega_fromGamma :
    singMap ((placMarkedLocalizedRankOneToOriginalOrbitOmega p q).comp D) ≫
      (placOriginalOrbitOmegaEntrance p q).hom =
    singMap T ≫ placSingularRealizedZeroEntrance Cs ≫ derivedZeroSpace.map (M).inv := by
  let H := endomorphismDerivedIso m Ho
  have h : P ≫ (M).inv = H.hom := by
    rw [← placOriginalGammaCylinderToCorrected_derived p q hpq, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  let F := derivedZeroSpace
  have hc := congrArg (· ≫ F.map (M).inv) (placCorrectedRankOneTorusToGamma_fromOriginal p q hpq)
  simp only [Category.assoc] at hc
  rw [← Functor.map_comp, h] at hc
  simpa only [singMap_comp, Category.assoc,
    placMarkedLocalizedRankOneToOriginalOrbitOmega_fromGammaCylinder] using hc

end StableAdams.PLocalStableAdamsConjecture
