module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Basic
public import Mathlib.AlgebraicTopology.SingularSet
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.StdSimplexSetModel
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial Topology
open StableAdams.ArithmeticFractureSquare.SphereDegree

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

theorem small_continuousMap {A : Type} {X : Type u}
    [TopologicalSpace A] [TopologicalSpace X] [Small.{0} X] :
    Small.{0} C(A, X) :=
  small_of_injective (f := fun f : C(A, X) ↦ (f : A → X)) DFunLike.coe_injective

theorem small_localizationStep (S : Submonoid ℤ) {X : Type u} [TopologicalSpace X]
    [Small.{0} X] (x : X) : Small.{0} (T S x) := by
  let (j : JIdx S) : Small.{0} C(JIdx.A.{u} j, X) := small_continuousMap
  exact inferInstanceAs (Small.{0} (Quot (TRel S x)))

theorem small_localizationStage (S : Submonoid ℤ) (X : PtSp.{u})
    [Small.{0} X.carrier] (n : ℕ) : Small.{0} (Xr S X n) := by
  induction n with
  | zero => exact inferInstanceAs (Small.{0} X.carrier)
  | succ n smallStage =>
    let := smallStage
    exact small_localizationStep S (stageSp S X n).base

theorem small_localization (S : Submonoid ℤ) (X : PtSp.{u})
    [Small.{0} X.carrier] : Small.{0} (LS S X) := by
  let (n : ℕ) : Small.{0} (Xr S X n) := small_localizationStage S X n
  exact inferInstanceAs (Small.{0}
    (Quotient (StableAdams.ArithmeticFractureSquare.CWHEP.colimSetoid (stageIncl S X))))

theorem small_singularSimplex (X : TopCat.{u}) [Small.{0} X] (U : SimplexCategoryᵒᵖ) :
    Small.{0} ((TopCat.toSSet.obj X).obj U) := by
  let e := X.toSSetObjEquivSet U
  let := small_continuousMap (A := stdSimplex ℝ (Fin (U.unop.len + 1))) (X := X)
  exact small_of_injective e.injective

variable (K : SSet.{u}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} (K.obj U)]

def shrinkSSet : SSet.{0} where
  obj U := Shrink.{0} (K.obj U)
  map {U V} f := TypeCat.ofHom fun x ↦ equivShrink (K.obj V) (K.map f ((equivShrink (K.obj U)).symm x))
  map_id U := by
    ext x
    simp
  map_comp f g := by
    ext x
    simp

end StableAdams.EvenPicardSpectrum.MayRectification
