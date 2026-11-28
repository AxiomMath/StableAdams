module

public import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.BasepointReflection
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.UnitSphereHomology
public import StableAdams.AlgebraicTopology.KTheory.BU.UnitaryStabilization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `U(1)` as a circle

* `u1SphereHomeo : U(1) ≃ₜ S(ℂ¹)`, `u ↦ u₀₀`;
* `c1RealSphereHomeo : S(ℂ¹) ≃ₜ S¹ ⊂ ℝ²`, from a real orthonormal basis of `ℂ¹` (Mathlib `stdOrthonormalBasis`,
  real dimension `2` by `finrank_real_euclidean`) and `unitSphereHomeomorphOfLinearIsometryEquiv`;
* `u1CircleHomeo : U(1) ≃ₜ S¹`, their composite;
* `sUC_one`: the stabilization `sUC n` sends `1` to `1`.
-/

noncomputable section

open Set Function Topology StableAdams.ArithmeticFractureSquare.Serre Matrix Metric

namespace StableAdams.ConnectiveComplexKTheory.KGeom

theorem u1_hip (u : UG (Fin 1)) : hip (fun _ : Fin 1 => (u : Matrix (Fin 1) (Fin 1) ℂ) 0 0)
    (fun _ => (u : Matrix (Fin 1) (Fin 1) ℂ) 0 0) = 1 := by
  have h : (star (u : Matrix (Fin 1) (Fin 1) ℂ) * (u : Matrix (Fin 1) (Fin 1) ℂ)) = 1 :=
    Unitary.star_mul_self_of_mem u.2
  have h2 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) h
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_apply, Matrix.one_apply_eq] at h2
  simpa [hip, dotProduct, Fin.sum_univ_one] using h2

theorem sphere1_mem (y : USphere (Fin 1)) :
    Matrix.of (fun _ _ : Fin 1 => y.1 0) ∈ unitary (Matrix (Fin 1) (Fin 1) ℂ) := by
  have hy : star (y.1 0) * y.1 0 = 1 := by simpa [hip, dotProduct, Fin.sum_univ_one] using y.2
  have hy' : y.1 0 * star (y.1 0) = 1 := by rw [mul_comm]; exact hy
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.star_apply] <;> first | exact hy | exact hy'

/-- `U(1) ≃ₜ S(ℂ¹)`. -/
def u1SphereHomeo : UG (Fin 1) ≃ₜ USphere (Fin 1) where
  toFun u := ⟨fun _ => (u : Matrix (Fin 1) (Fin 1) ℂ) 0 0, u1_hip u⟩
  invFun y := ⟨Matrix.of fun _ _ => y.1 0, sphere1_mem y⟩
  left_inv u := by
    apply Subtype.ext
    ext i j
    fin_cases i; fin_cases j; rfl
  right_inv y := by
    apply Subtype.ext
    funext i
    fin_cases i; rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (f := fun u : UG (Fin 1) => fun _ : Fin 1 => (u : Matrix (Fin 1) (Fin 1) ℂ) 0 0) ?_ _
    exact continuous_pi fun _ => (continuous_apply_apply (0 : Fin 1) (0 : Fin 1)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (f := fun y : USphere (Fin 1) => (Matrix.of fun _ _ => y.1 0 : Matrix (Fin 1) (Fin 1) ℂ)) ?_ _
    exact continuous_pi fun _ => continuous_pi fun _ => (continuous_apply (0 : Fin 1)).comp continuous_subtype_val

theorem finrank_c1 : Module.finrank ℝ (EuclideanSpace ℂ (Fin 1)) = 2 := by
  rw [finrank_real_euclidean]; rfl

/-- A real orthonormal basis of `ℂ¹` indexed by `Fin 2`. -/
def c1Basis : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℂ (Fin 1)) :=
  (stdOrthonormalBasis ℝ (EuclideanSpace ℂ (Fin 1))).reindex (finCongr finrank_c1)

/-- `S(ℂ¹) ≃ₜ S¹ ⊂ ℝ²`. -/
def c1RealSphereHomeo :
    ESph (Fin 1) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.unitSphereHomeomorphOfLinearIsometryEquiv c1Basis.repr

/-- `U(1) ≃ₜ S¹`. -/
def u1CircleHomeo : UG (Fin 1) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (u1SphereHomeo.trans uSphereHomeo).trans c1RealSphereHomeo

theorem sUC_one (n : ℕ) : sUC n 1 = 1 := (sU n).map_one

end StableAdams.ConnectiveComplexKTheory.KGeom
