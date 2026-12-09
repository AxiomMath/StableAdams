module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Restriction
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.ActionRestriction
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.SimplexEvaluation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable (X : PtSSet.{u})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

theorem maySingularPowerFamily_parameter {q r n : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (f : C(simplexParameter q, SM X n)) :
    smashMap (plus.map (SSet.stdSimplex.{0}.map θ)) (𝟙 _) ≫ maySingularPowerFamily X f =
      maySingularPowerFamily X (f.comp ⟨_, stdSimplex.continuous_map θ.toOrderHom⟩) := by
  let A := maySingularPower (smallPointed X) n
  let F : C(simplexParameter r, SM X n) := f.comp ⟨_, stdSimplex.continuous_map θ.toOrderHom⟩
  let lhs := smashMap (plus.map (SSet.stdSimplex.{0}.map θ)) (𝟙 A) ≫ maySingularPowerFamily X f
  let rhs := maySingularPowerFamily X F
  change lhs = rhs
  apply NatTrans.ext
  funext U
  apply PointedSmash.hom_ext
  intro t x
  cases t with
  | none =>
    let S := (plus.obj (Δ[r] : SSet.{0})).obj U
    have hp : PointedSmash.mk (X := S) (Y := A.obj U) S.point x =
        (PointedSmash.obj S (A.obj U)).point :=
      PointedSmash.mk_point_left x
    exact (congrArg (lhs.app U).toFun hp).trans ((lhs.app U).map_point.trans
      ((rhs.app U).map_point.symm.trans (congrArg (rhs.app U).toFun hp).symm))
  | some t =>
    let α := SSet.stdSimplex.objEquiv.{0} t
    let Y := smallPointed X
    have ha : SSet.stdSimplex.objEquiv.{0}.symm α = t := Equiv.symm_apply_apply _ _
    have hθ : (SSet.stdSimplex.{0}.map θ).app U t = SSet.stdSimplex.objEquiv.{0}.symm (α ≫ θ) := by
      rw [SSet.stdSimplex.objEquiv_symm_comp, ha]
    change ((maySingularPowerFamily X f).app U).toFun
      (PointedSmash.mk (some ((SSet.stdSimplex.{0}.map θ).app U t)) x) =
        ((maySingularPowerFamily X F).app U).toFun (PointedSmash.mk (some t) x)
    rw [hθ]
    have hd : ((maySingularPowerFamily X F).app U).toFun (PointedSmash.mk (some t) x) =
        ((maySingularPowerFamily X F).app U).toFun
          (PointedSmash.mk (some (SSet.stdSimplex.objEquiv.{0}.symm α)) x) :=
      congrArg (fun s ↦ ((maySingularPowerFamily X F).app U).toFun (PointedSmash.mk (some s) x)) ha.symm
    rw [hd]
    apply nativeSimplexRead_injective Y U n
    funext z
    rw [maySingularPowerFamily_read X f U (α ≫ θ) x z, maySingularPowerFamily_read X F U α x z]
    exact congrArg (fun a ↦ nativeSmallLabelAct X n (f a) (nativeSimplexRead Y U n x z))
      (stdSimplex.map_comp_apply α.toOrderHom θ.toOrderHom z).symm

private theorem smashMap_pointwise_exchange {A B C D : PtSSet.{0}} (f : A ⟶ B) (g : C ⟶ D) :
    smashMap f (𝟙 C) ≫ smashMap (𝟙 B) g = smashMap (𝟙 A) g ≫ smashMap f (𝟙 D) :=
  NatTrans.ext (funext fun _ ↦ PointedSmash.hom_ext fun _ _ ↦ rfl)

theorem maySingularPowerOperator_restrict {q r : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (l : List ℕ) (f : C(simplexParameter q, SM X l.sum)) :
    maySingularPowerOperator X l f ≫ asCofSpectrumMap
        (cotensorRestriction (SSet.stdSimplex.{0}.map θ) (maySingularPower (smallPointed X) l.sum)) =
      maySingularPowerOperatorOfSimplex X θ l f := by
  let a := SSet.stdSimplex.{0}.map θ
  let g := maySingularPowerFold (smallPointed X) l
  let F := smashMap (𝟙 _) g ≫ maySingularPowerFamily X f
  let h := cofibrantOrderedAction_restriction a F
  have hpar : smashMap (plus.map a) (𝟙 _) ≫ F =
    smashMap (𝟙 _) g ≫ maySingularPowerFamily X (f.comp ⟨_, stdSimplex.continuous_map θ.toOrderHom⟩) := by
    dsimp only [F]
    rw [← Category.assoc, smashMap_pointwise_exchange, Category.assoc, maySingularPowerFamily_parameter]
  exact h.trans (congrArg (fun k ↦ orderedCofibrantRestriction a _ ≫ cofibrantOrderedAction k) hpar)

end StableAdams.EvenPicardSpectrum.MayRectification
