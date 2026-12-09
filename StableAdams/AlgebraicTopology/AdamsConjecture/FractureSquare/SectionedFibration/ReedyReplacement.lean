module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberModelZeroGrade
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace

noncomputable section

namespace StableAdams.SectionedFibrationClassification.CBar

theorem isSectioned_reedyFibrant_arithmeticFractureBGL
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    IsSectioned (singularLocalTwoSphere p)
      (Constr.RF.obj (AFS.afsObj (kapAn p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p)
        (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)))) :=
  original_literal_rf_concrete_isSectioned p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p)
    (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) analyticBaseVertex (weaklyEquivalent_afsKapAn_plTop_marked p q hpq)

end StableAdams.SectionedFibrationClassification.CBar
