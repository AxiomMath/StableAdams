module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.GLFiberHomeomorph
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.PathFiberHomology
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.GLComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The top homology of the actual rational analytic unary fibre

Compare along the rational analytic, normalizer and GL rows. The
ordinary geometric fibre of the GL row supplies the coefficient line.
-/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section
set_option maxHeartbeats 3200000

namespace StableAdams.RankOneFiberDegree

/-- The normalized rational homology in degree (2(m+1)) of the actual
analytic homotopy fibre is a one-dimensional rational vector space. -/
def positiveAnalyticUnaryRationalFibreHomologyIso
    (e0 : Vtx (diagF (𝟭 SSet.{0}))) (eT eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0}))) (m : ℕ)
    (zA : rationalSourceRealization.obj ((rigSObjAnU.X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1)))
    (zS : rationalSourceRealization.obj
      (((rowS (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1)))
    (zEN : rationalSourceRealization.obj
      (((rowEN (singularAnalyticRealization (𝟭 SSet.{0})) eT₁).X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1)))
    (w : rationalSourceRealization.obj
      (SR.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃).X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1))))
    (b : SSet.toTop.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃).X.sec 1 (positiveAnalyticUnaryGrade m)).obj
      (zeroRS 1))) :
    homotopyFibreHomology Qu.{1} (2 * (m + 1))
        (rationalSourceProjection rigSObjAnU 1 (positiveAnalyticUnaryGrade m) rankOneSupport).hom zA ≅
      ModuleCat.of Qu.{1} Qu.{1} := by
  let hJ := positiveAnalyticUnaryGrade_ne_zero m
  let k := 2 * (m + 1)
  let compareAnalytic := @analyticTopGLRationalFibreIso e0 eT eT₁ eT₃ hzT
    1 (positiveAnalyticUnaryGrade m) rankOneSupport Qu.{1} inferInstance k
  let compareAtAnalytic := compareAnalytic zA
  let compareAtSN := compareAtAnalytic zS
  let compareAtEN := compareAtSN zEN
  let A := compareAtEN w
  let compareGL := topGLRationalFibreHomologyIso eT₃ (positiveAnalyticUnaryGrade m) hJ rankOneSupport
  let compareAtGeometric := compareGL b
  let compareAtRational := compareAtGeometric w
  let G := compareAtRational k
  let F := GLTop.topGL_fibType (positiveAnalyticUnaryGrade m) eT₃ hJ (zeroRS_le 1 rankOneSupport) b
  let H := topWE_singularHomologyIso Qu.{1} k F
  refine Iso.trans A ?_
  refine Iso.trans G.symm ?_
  refine Iso.trans H ?_
  exact positiveUnaryGLFibreTopHomologyIso Qu.{1} m

end StableAdams.RankOneFiberDegree
