module

public import Mathlib.RingTheory.TensorProduct.Maps
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Products of affine point spaces and product/closed-immersion inputs
-/

universe u

open CategoryTheory CategoryTheory.Limits Topology TensorProduct

namespace StableAdams.AlgebraicPermutativeCategories

namespace AffPt

variable (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- `P_{A ⊗ B} ≃ₜ P_A × P_B`, by restriction to the two tensor factors. -/
noncomputable def tensorHomeomorph : AffPt (A ⊗[ℂ] B) ≃ₜ AffPt A × AffPt B where
  toFun x := ((x : A ⊗[ℂ] B →ₐ[ℂ] ℂ).comp Algebra.TensorProduct.includeLeft,
    (x : A ⊗[ℂ] B →ₐ[ℂ] ℂ).comp Algebra.TensorProduct.includeRight)
  invFun p := Algebra.TensorProduct.lift p.1 p.2 fun _ _ => Commute.all _ _
  left_inv x := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp [← map_mul]
  right_inv p := by
    ext a
    · simp
    · simp
  continuous_toFun :=
    (continuous_comap _).prodMk (continuous_comap _)
  continuous_invFun := by
    rw [continuous_iff]
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simpa using continuous_const
    | tmul a b =>
      simp only [Algebra.TensorProduct.lift_tmul]
      exact ((continuous_apply a).comp continuous_fst).mul ((continuous_apply b).comp continuous_snd)
    | add s t hs ht =>
      simp only [map_add]
      exact hs.add ht

end AffPt

end StableAdams.AlgebraicPermutativeCategories
