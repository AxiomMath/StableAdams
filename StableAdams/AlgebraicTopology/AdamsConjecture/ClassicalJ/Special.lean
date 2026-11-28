module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Localization.GLQuotientComparison
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.KSpaceGradedGammaSpace
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.LocalizedBGL
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ReedyReplacement
public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.ZeroSectionBar
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.SegalCondition
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSection.Special
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.UnitEquivalence
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.GammaSpace
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.MayGamma
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

variable (p : ℕ) [Fact p.Prime]

set_option quotPrecheck false in
local notation "MayZero" =>
  (mayRigSObjK (selfEqFixedSmash (singularLocalTwoSphere p))).X.zeroGamma

/-- The actual May zero Γ-space in the unary classifier is special. -/
theorem classicalJMayZero_isSpecial : GammaSpace.IsSpecial MayZero :=
  zero_isSpecial _ (mayRigSObjK_special _)

variable (q : ℕ) [Fact q.Prime] (hpq : p ≠ q)

local notation "ClassicalRow" => componentwisePLocalization p (StableAdams.ArithmeticFractureSquare.SerreLocal.AGL analyticBaseVertex)
local notation "Sphere" => singularLocalTwoSphere p
local notation "sectioned" =>
  isSectioned_reedyFibrant_localizedBGL p q hpq (isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq)
local notation "CorrectedZero" => rfZeroRigidBarGamma ClassicalRow Sphere sectioned

/-- The literal corrected-bar source of the named classical classifier is special. -/
theorem classicalJCorrectedZero_isSpecial : GammaSpace.IsSpecial CorrectedZero := by
  have row : SegalWeak ClassicalRow :=
    segalWeak_componentwisePLocalization p _ (topGL_segalWeak analyticBaseVertex)
  have compare : RigSObj.WeaklyEquivalent ClassicalRow (RF.obj ClassicalRow) :=
    .rel _ _ ⟨ηR.app ClassicalRow, isEquiv_ηR ClassicalRow⟩
  have rf := (segalWeak_transfer compare).mp row
  have zero := zero_isSpecial (RF.obj ClassicalRow).X (isSpecial_of_segalWeak rf)
  exact (GammaSpace.isSpecial_iff_of_isLevelWeakEquivalence
    (rfZeroRigidBarGammaEval ClassicalRow Sphere sectioned).hom
    (original_rf_zero_gamma_eval_level_weak ClassicalRow Sphere sectioned)).mpr
    (sgB_isSpecial _ zero)

end StableAdams.PLocalStableAdamsConjecture
