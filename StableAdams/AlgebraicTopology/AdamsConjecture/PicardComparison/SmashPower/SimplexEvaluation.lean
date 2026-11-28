module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.PointAction
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (Y : PtSSet.{0})

def nativeSimplexRead (U : SimplexCategoryᵒᵖ) (n : ℕ) (a : (maySingularPower Y n).obj U)
    (z : simplexParameter U.unop.len) : nativePowerValue Y n := by
  cases n with
  | zero => exact (show ULift.{0} Bool from a).down
  | succ n => exact (mayRealPower Y (n + 1)).X.toSSetObjEquivSet U a z

theorem nativeSimplexRead_injective (U : SimplexCategoryᵒᵖ) (n : ℕ) :
    Function.Injective (nativeSimplexRead Y U n) := by
  cases n with
  | zero =>
    intro a b h
    apply ULift.ext
    exact congrFun h (stdSimplex.map (SimplexCategory.const ⦋0⦌ U.unop 0).toOrderHom default)
  | succ n =>
    intro a b h
    apply ((mayRealPower Y (n + 1)).X.toSSetObjEquivSet U).injective
    exact ContinuousMap.ext (congrFun h)

theorem nativeSimplexRead_point (U : SimplexCategoryᵒᵖ) (n : ℕ) (z : simplexParameter U.unop.len) :
    nativeSimplexRead Y U n ((maySingularPower Y n).obj U).point z = nativePowerBase Y n := by
  cases n with
  | zero => rfl
  | succ n => rfl

theorem nativeSimplexRead_cast (U : SimplexCategoryᵒᵖ) {i j : ℕ} (e : i = j)
    (a : (maySingularPower Y i).obj U) (z : simplexParameter U.unop.len) :
    nativeSimplexRead Y U j
      (((eqToHom (congrArg (maySingularPower Y) e)).app U).toFun a) z =
      e ▸ nativeSimplexRead Y U i a z := by
  subst j
  rw [eqToHom_refl]
  rfl

theorem maySingularPowerMul_read (U : SimplexCategoryᵒᵖ) (i j : ℕ)
    (a : (maySingularPower Y i).obj U) (b : (maySingularPower Y j).obj U)
    (z : simplexParameter U.unop.len) :
    nativeSimplexRead Y U (i + j) (((maySingularPowerMul Y i j).app U).toFun (PointedSmash.mk a b)) z =
      nativePowerProduct Y (nativeSimplexRead Y U i a z) (nativeSimplexRead Y U j b z) := by
  cases i with
  | zero =>
    have h := nativeSimplexRead_cast Y U (Nat.zero_add j).symm
      (((unitorS0 (maySingularPower Y j)).inv.app U).toFun (PointedSmash.mk a b)) z
    refine h.trans ?_
    rcases (show ULift.{0} Bool from a) with ⟨x⟩
    cases x
    · exact congrArg (fun v : nativePowerValue Y j ↦ (Nat.zero_add j).symm ▸ v)
        (nativeSimplexRead_point Y U j z)
    · rfl
  | succ i =>
    cases j with
    | zero =>
      rcases (show ULift.{0} Bool from b) with ⟨x⟩
      cases x
      · exact nativeSimplexRead_point Y U (i + 1) z
      · rfl
    | succ j => exact maySingularTensorValue_read Y U a b z

universe u

variable (X : PtSSet.{u})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

theorem maySingularPowerFamily_read {q n : ℕ} (f : C(simplexParameter q, SM X n))
    (U : SimplexCategoryᵒᵖ) (θ : U.unop ⟶ ⦋q⦌) (x : (maySingularPower (smallPointed X) n).obj U)
    (z : simplexParameter U.unop.len) :
    nativeSimplexRead (smallPointed X) U n (((maySingularPowerFamily X f).app U).toFun
      (PointedSmash.mk (some (SSet.stdSimplex.objEquiv.{0}.symm θ)) x)) z =
    nativeSmallLabelAct X n (f (stdSimplex.map θ.toOrderHom z))
      (nativeSimplexRead (smallPointed X) U n x z) := by
  cases n with
  | zero => rfl
  | succ n =>
    refine (singularEvalLabel_read X f U θ x ((simplexParameterHomeo _).symm z)).trans ?_
    rw [Homeomorph.apply_symm_apply]
    rfl

end StableAdams.EvenPicardSpectrum.MayRectification
