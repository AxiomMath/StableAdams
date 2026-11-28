module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Generator.DerivedCoequalizer
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.LegWeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.RealizedLegWeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.CechBasePoint
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.CompletedRealizationEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory MonoidalCategory
open StableAdams.EtaleHomotopyType.Straighten StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

variable (p : ℕ) [Fact p.Prime] (q : ℕ) [Fact q.Prime] (hpq : p ≠ q)

abbrev fractureAdamsOperation :=
  segalAdams p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)

def kuOrbitInclMarked :
    Ho.obj (kuLocalRankPullback p : Spectrum.{1}) ⟶ Ho.obj (homotopyOrbits (fractureAdamsOperation p q) : Spectrum.{1}) :=
  kuOrbitIncl p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p)
    (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (StableAdams.RankOneFiberDegree.canonicalPaperPoint p)
    (markH p) (markH p) (markH p) (markL p) (markL p) (markL p) (markR p) (markR p) (markR p)
    mark0 analyticBaseVertex (zWeak_actual p) (alphaWeak_SN_actual p) (alphaWeak_EN_actual p)
    (alphaWeak_DGL_actual p) hpq (StableAdams.ArithmeticFractureSquare.HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p))
    analyticBaseVertex analyticBaseVertex StableAdams.ArithmeticFractureSquare.PointNerve.zWeak_singularAnalyticRealization_id

abbrev FractureRankOneVertex :=
  (StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.X₁ p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p)
    (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).obj (op ⦋0⦌)

abbrev FractureRankOneClosingEdge (y : FractureRankOneVertex p q) :=
  SSet.Edge (X := StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.X₁ p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (completedPointBaseVertex p)
      (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))
    ((StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.f₁ p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p)
      (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).app (op ⦋0⦌) y) y

def kuOrbitRankEquivMarked (y : FractureRankOneVertex p q) (cy : FractureRankOneClosingEdge p q y) :
    (homotopyOrbits (fractureAdamsOperation p q) : Spectrum.{1}).stableHomotopyGroup 1 ≃+ ℤ :=
  kuOrbitRankEquiv p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p)
    (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (StableAdams.RankOneFiberDegree.canonicalPaperPoint p)
    (markH p) (markH p) (markH p) (markL p) (markL p) (markL p) (markR p) (markR p) (markR p)
    mark0 analyticBaseVertex (zWeak_actual p) (alphaWeak_SN_actual p) (alphaWeak_EN_actual p)
    (alphaWeak_DGL_actual p) hpq (StableAdams.ArithmeticFractureSquare.HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p))
    analyticBaseVertex analyticBaseVertex StableAdams.ArithmeticFractureSquare.PointNerve.zWeak_singularAnalyticRealization_id y cy

def kuOrbitGeneratorAtBasePoint (y : FractureRankOneVertex p q) (cy : FractureRankOneClosingEdge p q y) :
    (homotopyOrbits (fractureAdamsOperation p q) : Spectrum.{1}).stableHomotopyGroup 1 :=
  kuOrbitGenerator p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) y cy

theorem kuOrbitRankEquivMarked_generator (y : FractureRankOneVertex p q) (cy : FractureRankOneClosingEdge p q y) :
    kuOrbitRankEquivMarked p q hpq y cy (kuOrbitGeneratorAtBasePoint p q y cy) = 1 :=
  kuOrbitRankEquiv_generator p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p)
    (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (StableAdams.RankOneFiberDegree.canonicalPaperPoint p)
    (markH p) (markH p) (markH p) (markL p) (markL p) (markL p) (markR p) (markR p) (markR p)
    mark0 analyticBaseVertex (zWeak_actual p) (alphaWeak_SN_actual p) (alphaWeak_EN_actual p)
    (alphaWeak_DGL_actual p) hpq (StableAdams.ArithmeticFractureSquare.HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p))
    analyticBaseVertex analyticBaseVertex StableAdams.ArithmeticFractureSquare.PointNerve.zWeak_singularAnalyticRealization_id y cy

end StableAdams.PLocalStableAdamsConjecture
