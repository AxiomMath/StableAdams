module

public import StableAdams.Topology.Algebra.UnitaryGroup.ProjectionStabilizerPath
import Mathlib.Tactic.Measurability.Init
import StableAdams.Analysis.Matrix.Projection.PartialIsometry
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Correcting the endpoint mismatch of an interval partial isometry

Two partial isometries of one finite orthogonal projection to itself differ
by a unitary on its range. Adding the identity on the orthogonal complement
extends that difference to a unitary matrix in the projection stabilizer.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero

open Matrix
open scoped Matrix
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

/-- The finite unitary correcting two endpoint partial isometries that have
the same source and target projection. -/
theorem endpointCorrectionUnitary {n : ℕ}
    (R E₀ E₁ : Matrix (Fin n) (Fin n) ℂ)
    (hR : IsStarProjection R)
    (h₀s : E₀ᴴ * E₀ = R) (h₀t : E₀ * E₀ᴴ = R)
    (h₁s : E₁ᴴ * E₁ = R) (h₁t : E₁ * E₁ᴴ = R) :
    ∃ U : UnitaryCentralizer R, U.1 * E₁ = E₀ := by
  have h₀R : E₀ * R = E₀ :=
    rectangular_mul_sourceProjection E₀ R hR h₀s
  have hR₀ : R * E₀ = E₀ :=
    targetProjection_mul_rectangular E₀ R hR h₀t
  have h₁R : E₁ * R = E₁ :=
    rectangular_mul_sourceProjection E₁ R hR h₁s
  have hR₁ : R * E₁ = E₁ :=
    targetProjection_mul_rectangular E₁ R hR h₁t
  let V : Matrix (Fin n) (Fin n) ℂ := E₀ * E₁ᴴ
  have hVs : Vᴴ * V = R := by
    change (E₀ * E₁ᴴ)ᴴ * (E₀ * E₁ᴴ) = R
    calc
      (E₀ * E₁ᴴ)ᴴ * (E₀ * E₁ᴴ) = E₁ * (E₀ᴴ * E₀) * E₁ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = E₁ * E₁ᴴ := by rw [h₀s, h₁R]
      _ = R := h₁t
  have hVt : V * Vᴴ = R := by
    change (E₀ * E₁ᴴ) * (E₀ * E₁ᴴ)ᴴ = R
    calc
      (E₀ * E₁ᴴ) * (E₀ * E₁ᴴ)ᴴ = E₀ * (E₁ᴴ * E₁) * E₀ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = E₀ * E₀ᴴ := by rw [h₁s, h₀R]
      _ = R := h₀t
  have hVR : V * R = V :=
    rectangular_mul_sourceProjection V R hR hVs
  have hRV : R * V = V :=
    targetProjection_mul_rectangular V R hR hVt
  have hVhR : Vᴴ * R = Vᴴ :=
    rectangular_mul_sourceProjection Vᴴ R hR (by
      simpa only [Matrix.conjTranspose_conjTranspose] using hVt)
  have hRVh : R * Vᴴ = Vᴴ :=
    targetProjection_mul_rectangular Vᴴ R hR (by
      simpa only [Matrix.conjTranspose_conjTranspose] using hVs)
  let C : Matrix (Fin n) (Fin n) ℂ := 1 - R
  have hCs : Cᴴ = C := by
    change (1 - R)ᴴ = 1 - R
    rw [← Matrix.star_eq_conjTranspose]
    exact (hR.one_sub).isSelfAdjoint.star_eq
  have hCC : C * C = C := (hR.one_sub).isIdempotentElem.eq
  have hVC : V * C = 0 := by
    change V * (1 - R) = 0
    rw [Matrix.mul_sub, Matrix.mul_one, hVR, sub_self]
  have hCV : C * V = 0 := by
    change (1 - R) * V = 0
    rw [Matrix.sub_mul, Matrix.one_mul, hRV, sub_self]
  have hVhC : Vᴴ * C = 0 := by
    change Vᴴ * (1 - R) = 0
    rw [Matrix.mul_sub, Matrix.mul_one, hVhR, sub_self]
  have hCVh : C * Vᴴ = 0 := by
    change (1 - R) * Vᴴ = 0
    rw [Matrix.sub_mul, Matrix.one_mul, hRVh, sub_self]
  have hUadj : (V + C)ᴴ * (V + C) = 1 := by
    rw [Matrix.conjTranspose_add, hCs, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, hVs, hVhC, hCV, hCC]
    simp [C]
  have hUmul : (V + C) * (V + C)ᴴ = 1 := by
    rw [Matrix.conjTranspose_add, hCs, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, hVt, hVC, hCVh, hCC]
    simp [C]
  have hUcomm : (V + C) * R = R * (V + C) := by
    rw [Matrix.add_mul, Matrix.mul_add, hVR, hRV]
    have hCR : C * R = 0 := hR.one_sub_mul_self
    have hRC : R * C = 0 := hR.mul_one_sub_self
    simp [hCR, hRC]
  have hUE : (V + C) * E₁ = E₀ := by
    have hCE : C * E₁ = 0 := by
      change (1 - R) * E₁ = 0
      rw [Matrix.sub_mul, Matrix.one_mul, hR₁, sub_self]
    calc
      (V + C) * E₁ = V * E₁ := by rw [Matrix.add_mul, hCE, add_zero]
      _ = E₀ := by
        change (E₀ * E₁ᴴ) * E₁ = E₀
        rw [Matrix.mul_assoc, h₁s, h₀R]
  exact ⟨⟨V + C, hUadj, hUmul, hUcomm⟩, hUE⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero
