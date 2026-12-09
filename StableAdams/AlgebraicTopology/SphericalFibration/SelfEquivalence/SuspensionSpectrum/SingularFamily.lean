module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.EvaluationFamily
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SimplexParametrizedFamily
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable (X : PtSSet.{u})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

def commonRealPointed (n : ℕ) : PtTop.{0} :=
  ⟨TopCat.of (RV (smallPointed X) (n + 1)), rpt (smallPointed X) (n + 1)⟩

def singularEvalLabel {n q : ℕ} (f : C(simplexParameter q, SM X (n + 1))) :
    smash (plus.obj (Δ[q] : SSet.{0})) (PtTop.sing (commonRealPointed X n)) ⟶
      PtTop.sing (commonRealPointed X n) :=
  singularLabelFamily (A := commonRealPointed X n) (B := commonRealPointed X n)
    (commonEvalLabelFamily X f) (commonEvalLabelFamily_mark X f)

theorem singularEvalLabel_read {n q : ℕ} (f : C(simplexParameter q, SM X (n + 1)))
    (U : SimplexCategoryᵒᵖ) (α : U.unop ⟶ ⦋q⦌)
    (x : (PtTop.sing (commonRealPointed X n)).obj U)
    (z : Convexity.StdSimplex ℝ (Fin (U.unop.len + 1))) :
    let A := commonRealPointed X n
    A.X.toSSetObjEquiv U (((singularEvalLabel X f).app U).toFun
      (PointedSmash.mk (some (SSet.stdSimplex.objEquiv.{0}.symm α)) x)) z =
      smallPowerTensorHomeo X n
        (sv (f (stdSimplex.map α.toOrderHom (simplexParameterHomeo _ z)))
          ((smallPowerTensorHomeo X n).symm (A.X.toSSetObjEquiv U x z))) := by
  intro A
  change A.X.toSSetObjEquiv U
    (singularLabelValue (commonEvalLabelFamily X f) U
      (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm α)) x) z = _
  simp only [Equiv.apply_symm_apply, singularLabelValue, ContinuousMap.coe_mk] <;> rfl

end StableAdams.EvenPicardSpectrum.MayRectification
