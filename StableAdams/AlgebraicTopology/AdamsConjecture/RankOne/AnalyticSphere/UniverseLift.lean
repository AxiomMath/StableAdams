module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.RealizationComparison
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularUniverseLift
public import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.PowerMap.Localization
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The power scalar on PU of the actual lifted raw analytic sphere

Apply PU to the natural weak comparison from the lifted diagonal singular
sphere to the singular set of the lifted compact realization.
-/

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SimplicialSpaceRealization StableAdams.AlgebraicPermutativeCategories
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.TeichFrob
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.StrictLocalization StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.SuspendedPowerMapDegree.UniverseCoefficient

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace StableAdams.RankOneFiberDegree

/-- The literal raw simplicial sphere in the universe of the marked fracture. -/
abbrev positiveAnalyticSphereRawU (m : ℕ) : SSet.{1} :=
  SSet.uliftFunctor.{1, 0}.obj (diagSing (sphTop (m + 1)))

/-- The raw simplicial analytic power, lifted without changing the map. -/
abbrev positiveAnalyticSphereRawPowerU (m q : ℕ) :
    positiveAnalyticSphereRawU m ⟶ positiveAnalyticSphereRawU m :=
  SSet.uliftFunctor.{1, 0}.map (diagSingMap (powTopSK q (m + 1)))

/-- Lift May's comparison to the singular set of the actual lifted realization. -/
def positiveAnalyticSphereMayU (m : ℕ) :
    positiveAnalyticSphereRawU m ⟶
      TopCat.toSSet.obj (TopCat.of (analyticPositiveSphereUPt m).carrier) :=
  SSet.uliftFunctor.{1, 0}.map (positiveAnalyticSphereMayComparison m) ≫
    (singularULiftIso (TopCat.of (Qk (sphTop (m + 1))))).hom

theorem positiveAnalyticSphereMayU_weak (m : ℕ) :
    SSetW.IsWeakEquivalence (positiveAnalyticSphereMayU m) :=
  (MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _ (positiveAnalyticSphereMayComparison_weak m)).comp
    (SSetW.isWeakEquivalence_of_isIso _)

variable (p : ℕ) [Fact p.Prime]

end StableAdams.RankOneFiberDegree
