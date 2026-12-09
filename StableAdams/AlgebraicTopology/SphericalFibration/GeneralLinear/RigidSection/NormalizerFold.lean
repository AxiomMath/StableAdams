module

public import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.BlockSmash
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Right unit laws of the block smash and block sum in rank zero

`csSmash_zero_right`, `blockUnits_zero_right`: the block smash with the point of the rank-zero
sphere, and the block sum with the rank-zero unit matrix, are the identity.
-/

open CategoryTheory StableAdams.SectionedFibrationClassification
 StableAdams.PolarDeformationRetraction
 OnePoint

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.GammaBar

/-! ### Unit laws in rank zero -/

theorem csSmash_zero_right (j : ℕ) (y : CS (Fin j)) :
    csSmash j 0 (y, ((0 : Fin 0 → ℂ) : CS (Fin 0))) = y := by
  induction y using OnePoint.rec with
  | infty => rfl
  | coe w =>
    rw [csSmash_coe]
    congr 1
    funext t
    exact Fin.append_left w (0 : Fin 0 → ℂ) t

theorem blockUnits_zero_right (j : ℕ) (g : MatrixUnits j) : blockUnits j 0 (g, 1) = g := by
  apply Units.ext
  funext a b
  change StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum (g : Mat j) ((1 : MatrixUnits 0) : Mat 0) (Fin.castAdd 0 a)
    (Fin.castAdd 0 b) = _
  rw [StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum_apply_castAdd_castAdd]

variable (k l : ℕ)

end StableAdams.ConnectiveComplexKTheory.GammaBar
