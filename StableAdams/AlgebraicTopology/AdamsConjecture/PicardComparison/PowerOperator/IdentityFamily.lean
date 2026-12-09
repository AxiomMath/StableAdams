module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.HomExt
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable (X : PtSSet.{u})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

theorem maySingularPowerFamily_one (q n : ℕ) :
    maySingularPowerFamily X (ContinuousMap.const (simplexParameter q) (1 : SM X n)) =
      ignoreFamilyParameter (Δ[q] : SSet.{0}) (maySingularPower (smallPointed X) n) := by
  cases n with
  | zero => rfl
  | succ n =>
    apply NatTrans.ext
    funext U
    apply PointedSmash.hom_ext
    intro t x
    cases t with
    | none => rfl
    | some t =>
      let A := commonRealPointed X n
      apply (A.X.toSSetObjEquiv U).injective
      apply ContinuousMap.ext
      intro z
      have h := singularEvalLabel_read X (ContinuousMap.const (simplexParameter q) (1 : SM X (n + 1)))
        U (SSet.stdSimplex.objEquiv.{0} t) x z
      change A.X.toSSetObjEquiv U
        (((singularEvalLabel X (ContinuousMap.const (simplexParameter q) (1 : SM X (n + 1)))).app U).toFun
          (PointedSmash.mk (some t) x)) z = A.X.toSSetObjEquiv U x z
      dsimp only at h
      simp only [Equiv.symm_apply_apply, ContinuousMap.const_apply, sv_one] at h
      exact h.trans ((smallPowerTensorHomeo X n).apply_symm_apply _)

theorem maySingularPowerFold_singleton (Y : PtSSet.{0}) (n : ℕ) :
    maySingularPowerFold Y [n] = rightUnitFold (maySingularPower Y n) := by
  cases n with
  | zero =>
    apply NatTrans.ext
    funext U
    apply PointedSmash.hom_ext
    intro x y
    rcases (show ULift.{0} Bool from x) with ⟨x⟩
    rcases (show ULift.{0} Bool from y) with ⟨y⟩
    cases x <;> cases y <;> rfl
  | succ n =>
    have h : smashMap (𝟙 (maySingularPower Y (n + 1))) (𝟙 ptS0) = 𝟙 _ := by
      apply NatTrans.ext
      funext U
      exact PointedSmash.hom_ext fun _ _ ↦ rfl
    change smashMap (𝟙 _) (𝟙 ptS0) ≫ rightUnitFold (maySingularPower Y (n + 1)) = _
    exact (congrArg (· ≫ rightUnitFold (maySingularPower Y (n + 1))) h).trans (Category.id_comp _)

theorem orderedAction_power_one (q n : ℕ) :
    orderedAction (xs := [maySingularPower (smallPointed X) n])
      (smashMap (𝟙 _) (maySingularPowerFold (smallPointed X) [n]) ≫
        maySingularPowerFamily X (ContinuousMap.const (simplexParameter q) (1 : SM X n))) =
      rightUnitFold (ptCotensor (Δ[q] : SSet.{0}) (maySingularPower (smallPointed X) n)) := by
  let A := maySingularPower (smallPointed X) n
  refine (congrArg₂ (fun (u : orderedTensor [A] ⟶ A)
      (v : smash (plus.obj (Δ[q] : SSet.{0})) A ⟶ A) ↦ orderedAction (smashMap (𝟙 _) u ≫ v))
      (maySingularPowerFold_singleton _ n) (maySingularPowerFamily_one X q n)).trans ?_
  exact orderedAction_singleton_identity _ _

end StableAdams.EvenPicardSpectrum.MayRectification
