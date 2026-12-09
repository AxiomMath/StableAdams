module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.SingularFiberInclusion
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.SimplicialTorusComparison
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.SingularFiberInclusion
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.ZigzagOrbitMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarToFractureTorus

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.ClassicalAdams
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.SectionedFibrationClassification.CBar StableAdams.PLocalStableAdamsConjecture.LeftLegTrace

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
set_option quotPrecheck false

open private f fibre from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
open private originalBase originalAdams from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow
open private fibreAdams from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
open private gammaZero singularReal originalEntrance from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.SingularFiberInclusion

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

local notation "E" => wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "A" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "Z" => originalBase p q
local notation "S" => SgB Z
local notation "m" => originalAdams p q
local notation "s" => singAdams p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "u" => uB Z
local notation "hu" => uB_adams p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "F" => f p q
local notation "SF" => singularReal.map F

/-- The strict original rank-one torus entrance into the original Γ cylinder. -/
def placOriginalRankOneSimplicialTorusToGamma :
    simplicialEndPushout F ⟶ gammaZero.obj (gammaCylinder (𝟙 Z) m) :=
  simplicialTorusToGamma F m (originalEntrance p q)
    (RankOneFractureZero.incl_adams p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))

/-- The common singular torus enters the actual singular Γ cylinder. -/
def placRankOneSingularSimplicialTorusToGamma :
    simplicialEndPushout SF ⟶ gammaZero.obj (gammaCylinder (𝟙 S) s) :=
  simplicialTorusToGamma SF s (placOriginalRankOneSingularFibreEntrance p q)
    (placOriginalRankOneSingularFibreEntrance_adams p q)

/-- The directed simplicial torus map induced by the realization–singular unit. -/
def placOriginalRankOneSimplicialTorusSingularUnit :
    simplicialEndPushout F ⟶ simplicialEndPushout SF :=
  simplicialEndPushoutMap F SF (sSetTopAdj.unit.app (fibre p q)) (sSetTopAdj.unit.naturality F)

theorem placOriginalRankOneSimplicialTorusToGamma_singular :
    placOriginalRankOneSimplicialTorusToGamma p q ≫ gammaZero.map (cylMap m s u hu) =
      placOriginalRankOneSimplicialTorusSingularUnit p q ≫
        placRankOneSingularSimplicialTorusToGamma p q :=
  simplicialTorusToGamma_natural F m (originalEntrance p q)
    (RankOneFractureZero.incl_adams p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))
    SF s (placOriginalRankOneSingularFibreEntrance p q)
    (placOriginalRankOneSingularFibreEntrance_adams p q)
    (sSetTopAdj.unit.app (fibre p q)) (sSetTopAdj.unit.naturality F) u hu
    (placOriginalRankOneSingularFibreEntrance_unit p q)

variable (hpq : p ≠ q)

local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "C" => rfZeroRigidBarGamma Bpre X hR
local notation "c" => rfZeroRigidBarGammaAdams Bpre A X hR hA
local notation "v" => rfZeroRigidBarGammaEval Bpre X hR
local notation "hv" => original_rf_zero_gamma_eval_adams Bpre A X hR hA
local notation "CF" => fibreAdams p q hpq

/-- The strict corrected unary torus entrance into its Γ cylinder. -/
def placCorrectedRankOneSimplicialTorusToGamma :
    simplicialEndPushout CF ⟶ gammaZero.obj (gammaCylinder (𝟙 C) c) :=
  simplicialTorusToGamma CF c (placCorrectedRankOneUnaryFibreEntrance p q hpq)
    (placCorrectedRankOneUnaryFibreEntrance_adams p q hpq)

/-- The directed simplicial torus map induced by the corrected fibre evaluation. -/
def placCorrectedRankOneSimplicialTorusSingularEvaluation :
    simplicialEndPushout CF ⟶ simplicialEndPushout SF :=
  simplicialEndPushoutMap CF SF (placCorrectedRankOneUnaryFibreEvaluation p q hpq)
    (placCorrectedRankOneUnaryFibreEvaluation_adams p q hpq)

/-- Both strict corrected legs evaluate through the common singular torus. -/
theorem placCorrectedRankOneSimplicialTorusToGamma_singular :
    placCorrectedRankOneSimplicialTorusToGamma p q hpq ≫ gammaZero.map (cylMap c s v hv) =
      placCorrectedRankOneSimplicialTorusSingularEvaluation p q hpq ≫
        placRankOneSingularSimplicialTorusToGamma p q :=
  simplicialTorusToGamma_natural CF c (placCorrectedRankOneUnaryFibreEntrance p q hpq)
    (placCorrectedRankOneUnaryFibreEntrance_adams p q hpq)
    SF s (placOriginalRankOneSingularFibreEntrance p q)
    (placOriginalRankOneSingularFibreEntrance_adams p q)
    (placCorrectedRankOneUnaryFibreEvaluation p q hpq)
    (placCorrectedRankOneUnaryFibreEvaluation_adams p q hpq) v hv
    (placCorrectedRankOneUnaryFibreEvaluation_entrance p q hpq)

end StableAdams.PLocalStableAdamsConjecture
