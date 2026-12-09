module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.EquivariantMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ReedyReplacement
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.CoequalizerComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.RationalEquivalence.Equivalence
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.HomotopyCategory
import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.AdamsInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover StableAdams.SequentialDerivedCoequalizer
open StableAdams.SectionedFibrationClassification.CBar StableAdams.ArithmeticFractureSquare.ClassicalAdams
open StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open OrbitIndex.Ray

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option quotPrecheck false

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "a" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "f" => (RankOneFractureZero.adams p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).f
local notation "s" => singAdams p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "m" => rfZeroRigidBarGammaAdams Bpre a X hR hA
local notation "u" => uB (Constr.RF.obj Bpre).X.zeroGamma
local notation "hu" => uB_adams p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "v" => rfZeroRigidBarGammaEval Bpre X hR
local notation "hv" => original_rf_zero_gamma_eval_adams Bpre a X hR hA
local notation "j" => rfZeroRigidBarMayClassifier Bpre X hR

private abbrev gammaBar {B : GammaSpace.{1}} (α : B ⟶ B) : Spectrum.{1} :=
  barSpectrum ((AsSmall.down : AsSmall.{1} Iterates ⥤ Iterates) ⋙
    iterateDiagram (GammaSpace.nablaMap α))

/-- The original marked arithmetic action bar maps to the actual singular row. -/
def placMarkedActionBarToSingular : markedMonoidBar p q ⟶ gammaBar s :=
  gammaActionBarMap f s u hu

/-- The corrected RF action bar maps to that same singular row by the strict evaluation. -/
def placCorrectedActionBarToSingular : gammaBar m ⟶ gammaBar s :=
  gammaActionBarMap m s v hv

theorem placMarkedActionBarToSingular_stableWeak :
    Spectrum.IsStableWeakEquivalence (placMarkedActionBarToSingular p q) :=
  gammaActionBarMap_stableWeak f s u hu (RelativeCategoryHammocks.levelWeak_le_stableWeak
    (StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.nabla_isLevelWeakEquivalence u (uB_weak _)))

theorem placCorrectedActionBarToSingular_stableWeak :
    Spectrum.IsStableWeakEquivalence (placCorrectedActionBarToSingular p q hpq) :=
  gammaActionBarMap_stableWeak m s v hv (RelativeCategoryHammocks.levelWeak_le_stableWeak
    (StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.nabla_isLevelWeakEquivalence v (original_rf_zero_gamma_eval_level_weak Bpre X hR)))

private abbrev originalBarIso := Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences
  (placMarkedActionBarToSingular p q) (placMarkedActionBarToSingular_stableWeak p q)

private abbrev correctedBarIso := Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences
  (placCorrectedActionBarToSingular p q hpq) (placCorrectedActionBarToSingular_stableWeak p q hpq)

/-- The whole original and corrected action bars compare through the actual
singular action, using the same strict maps as the RF construction. -/
def placMarkedActionBarCorrectedIso :
    Ho.obj (markedMonoidBar p q) ≅ Ho.obj (gammaBar m) :=
  originalBarIso p q ≪≫ (correctedBarIso p q hpq).symm

end StableAdams.PLocalStableAdamsConjecture
