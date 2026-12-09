module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.GammaMappingCylinder
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.ZeroSpaceComponents
import all StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.AdamsInvariantGrade
import all StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.ZeroSpaceComponents

@[expose] public section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.SectionedFibrationClassification.CBar StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma StableAdams.SuspensionSpectrumHomEquiv
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalIntegerRank StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open private integralGrade correctedIntegralGrade_invariant from StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.AdamsInvariantGrade
open private unitEquiv from StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.ZeroSpaceComponents

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private abbrev qZero (F : Spectrum.{1}) := PtSSet.toSSet.obj ((qFunctor.obj F).E 0)

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "a" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "m" => rfZeroRigidBarGammaAdams Bpre a X hR hA

local notation "Z" => rfZeroRigidBarGamma Bpre X hR
local notation "C" => GammaSpace.nabla (gammaCylinder (𝟙 Z) m)
local notation "g" => integralGrade (originalRFZeroGradedGamma Bpre X hR)

local notation "hg" => correctedIntegralGrade_invariant p q hpq

local notation "H" => liftedIntegerGamma.nabla
local notation "G" => GammaSpace.nablaMap (gammaInvariantExtension m g hg)

/-- Virtual rank on the path components of the actual realized derived zero
space of the literal Γ orbit. -/
def placGammaCylinderOmegaComponentRank : ZerothHomotopy (SSet.toTop.obj (qZero C)) ≃ ℤ :=
  (piZeroRealizationEquiv (qZero C)).trans ((placDerivedZeroComponentEquiv C).trans
    (placGammaCylinderPiZeroRankEquiv p q hpq).toEquiv)

private abbrev qBasePoint (v : ((Z).nabla.E 0).obj (op ⦋0⦌)) :
    SSet.toTop.obj (qZero C) :=
  RealizationPiZero.vertex (((C).qUnitHom.f 0).app _
    (((GammaSpace.nablaMap (gammaBase (𝟙 Z) m)).f 0).app _ v))

end StableAdams.PLocalStableAdamsConjecture
