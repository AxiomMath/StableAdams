module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Coend.Basic
public import StableAdams.AlgebraicTopology.BarConstruction.Principal.Realization

@[expose] public section

/-!
# The two ordinary realizations agree

The realization `StableAdams.ArithmeticFractureSquare.Bar.Real Z` (quotient of `Σ n : ℕ, Zₙ × Δⁿ`) and the
coend `StableAdams.SimplicialSpaceRealization.Q Z` (quotient of `Σ n : SimplexCategory, Z(n) × Δ(n)`) are the
same ordinary quotient, indexed by `ℕ` resp. by `SimplexCategory`. `realQHomeo Z` is the
homeomorphism `[z, t] ↦ [z, t]` (`realQHomeo_ι`, `realQHomeo_symm_mk`).
-/

open CategoryTheory Opposite Topology
open scoped Simplicial

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.DerivedBar

variable (Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u})

/-- `Real Z → Q Z`. -/
def realToQ : C(StableAdams.ArithmeticFractureSquare.Bar.Real Z, StableAdams.SimplicialSpaceRealization.Q Z) :=
  ⟨StableAdams.ArithmeticFractureSquare.Bar.Real.lift
      (fun n z t => StableAdams.SimplicialSpaceRealization.mk ⦋n⦌ z (StableAdams.ArithmeticFractureSquare.Bar.Simp.toTopHomeo n t))
      (fun θ z t => (StableAdams.SimplicialSpaceRealization.mk_rel θ z _).trans
        (congrArg (StableAdams.SimplicialSpaceRealization.mk _ z) (StableAdams.ArithmeticFractureSquare.Bar.smap_eq_toTop θ t).symm)),
    StableAdams.ArithmeticFractureSquare.Bar.Real.continuous_lift _ _ fun n => (StableAdams.SimplicialSpaceRealization.continuous_mk ⦋n⦌).comp
      (continuous_fst.prodMk
        ((StableAdams.ArithmeticFractureSquare.Bar.Simp.toTopHomeo n).continuous.comp continuous_snd))⟩

/-- `Q Z → Real Z`. -/
def qToReal : C(StableAdams.SimplicialSpaceRealization.Q Z, StableAdams.ArithmeticFractureSquare.Bar.Real Z) :=
  StableAdams.SimplicialSpaceRealization.lift (fun n => ⟨fun p => StableAdams.ArithmeticFractureSquare.Bar.Real.ι n.len p.1
        ((StableAdams.ArithmeticFractureSquare.Bar.Simp.toTopHomeo n.len).symm p.2),
      (StableAdams.ArithmeticFractureSquare.Bar.Real.continuous_ι n.len).comp (continuous_fst.prodMk
        ((StableAdams.ArithmeticFractureSquare.Bar.Simp.toTopHomeo n.len).symm.continuous.comp continuous_snd))⟩)
    fun α z t => (StableAdams.ArithmeticFractureSquare.Bar.Real.ι_rel α z _).trans
      (congrArg (StableAdams.ArithmeticFractureSquare.Bar.Real.ι _ z) (by
        rw [Homeomorph.eq_symm_apply, StableAdams.ArithmeticFractureSquare.Bar.smap_eq_toTop,
          Homeomorph.apply_symm_apply]))

/-- **The two ordinary realizations are homeomorphic.** -/
def realQHomeo : StableAdams.ArithmeticFractureSquare.Bar.Real Z ≃ₜ StableAdams.SimplicialSpaceRealization.Q Z where
  toFun := realToQ Z
  invFun := qToReal Z
  left_inv x := by
    induction x using StableAdams.ArithmeticFractureSquare.Bar.Real.ind with
    | h n z t => exact congrArg (StableAdams.ArithmeticFractureSquare.Bar.Real.ι n z) (Homeomorph.symm_apply_apply _ t)
  right_inv x := by
    obtain ⟨n, z, t, rfl⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective x
    exact congrArg (StableAdams.SimplicialSpaceRealization.mk n z) (Homeomorph.apply_symm_apply _ t)
  continuous_toFun := (realToQ Z).continuous
  continuous_invFun := (qToReal Z).continuous

@[simp] theorem realQHomeo_ι (n : ℕ) (z : Z.obj (op ⦋n⦌)) (t : StableAdams.ArithmeticFractureSquare.Bar.Simp.{u} n) :
    realQHomeo Z (StableAdams.ArithmeticFractureSquare.Bar.Real.ι n z t) =
      StableAdams.SimplicialSpaceRealization.mk ⦋n⦌ z (StableAdams.ArithmeticFractureSquare.Bar.Simp.toTopHomeo n t) := rfl

@[simp] theorem realQHomeo_symm_mk (n : SimplexCategory) (z : Z.obj (op n))
    (t : StableAdams.SimplicialSpaceRealization.Δ.{u} n) :
    (realQHomeo Z).symm (StableAdams.SimplicialSpaceRealization.mk n z t) =
      StableAdams.ArithmeticFractureSquare.Bar.Real.ι n.len z ((StableAdams.ArithmeticFractureSquare.Bar.Simp.toTopHomeo n.len).symm t) := rfl

variable {Z} {Z' : SimplexCategoryᵒᵖ ⥤ TopCat.{u}}

end StableAdams.ArithmeticFractureSquare.DerivedBar
