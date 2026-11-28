module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import StableAdams.Analysis.Matrix.RieszProjection.Separation.AffineCoefficient
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.SpectralProjection
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar
import StableAdams.Analysis.Matrix.Projection.OrthogonalizationRange
import StableAdams.Analysis.Matrix.RieszProjection.NormalizedPencil.OfIdempotent
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Affine deformation from a nonnormal idempotent to its orthogonalization

The contour idempotent and its orthogonal projection have the same image.
Their two absorption identities make every affine intermediate coefficient
idempotent, hence its normalized pencil is invertible on the circle.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open scoped Matrix.Norms.Operator

variable {N : ℕ}

/-- Two idempotents with the same image have an idempotent affine segment. -/
theorem affineRieszCoefficient_mul_self_of_absorb
    (Q R : Matrix (Fin N) (Fin N) ℂ)
    (hQ : Q * Q = Q) (hR : R * R = R)
    (hQR : Q * R = R) (hRQ : R * Q = Q) (t : ℝ) :
    affineRieszCoefficient Q R t * affineRieszCoefficient Q R t =
      affineRieszCoefficient Q R t := by
  let a : ℝ := 1 - t
  let b : ℝ := t
  change (a • Q + b • R) * (a • Q + b • R) = a • Q + b • R
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    hQ, hR, hQR, hRQ, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply]
  dsimp [a, b]
  push_cast
  ring

/-- Every affine intermediate between an idempotent and its orthogonal
projection is itself idempotent. -/
theorem affineRieszCoefficient_orthogonalized_mul_self
    (Q : Matrix (Fin N) (Fin N) ℂ) (hQ : Q * Q = Q) (t : ℝ) :
    affineRieszCoefficient Q (orthogonalizedIdempotent Q) t *
      affineRieszCoefficient Q (orthogonalizedIdempotent Q) t =
        affineRieszCoefficient Q (orthogonalizedIdempotent Q) t := by
  exact affineRieszCoefficient_mul_self_of_absorb Q (orthogonalizedIdempotent Q)
    hQ (orthogonalizedIdempotent_mul_self Q hQ)
    (source_mul_orthogonalizedIdempotent Q hQ)
    (orthogonalizedIdempotent_mul_source Q hQ) t

/-- The whole orthogonalization segment has invertible normalized pencils
on the complex unit circle. -/
theorem orthogonalizedAffinePencil_isUnit
    (Q : Matrix (Fin N) (Fin N) ℂ) (hQ : Q * Q = Q)
    (t : ℝ) (z : Circle) :
    IsUnit (1 + ((z : ℂ) - 1) •
      affineRieszCoefficient Q (orthogonalizedIdempotent Q) t) :=
  idempotentPencil_isUnit _
    (affineRieszCoefficient_orthogonalized_mul_self Q hQ t)
    (z : ℂ) (Circle.coe_ne_zero z)


variable {X : Type} [TopologicalSpace X]

/-- The Hermitian projection obtained from the actual contour idempotent,
viewed as a continuous matrix coefficient. -/
def parametricPencilOrthogonalCoefficient
    (A : C(X, Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    C(X, Matrix (Fin N) (Fin N) ℂ) :=
  ⟨fun x => parametricPencilOrthogonalizedProjectionFamily X A h x,
    (parametricPencilOrthogonalizedProjectionFamily X A h).continuous⟩

/-- The continuous idempotent segment from the contour projector to its
Hermitian orthogonalization. -/
def parametricPencilOrthogonalAffineCoefficientPath
    (A : C(X, Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    C(X × Set.Icc (0 : ℝ) 1, Matrix (Fin N) (Fin N) ℂ) := by
  let P := parametricPencilSpectralProjection X A h
  let R := parametricPencilOrthogonalCoefficient A h
  refine ⟨fun p => affineRieszCoefficient (P p.1) (R p.1) p.2.1, ?_⟩
  unfold affineRieszCoefficient
  fun_prop

@[simp] theorem parametricPencilOrthogonalAffineCoefficientPath_zero
    (A : C(X, Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (x : X) :
    parametricPencilOrthogonalAffineCoefficientPath A h
      (x, (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) =
        parametricPencilSpectralProjection X A h x := by
  simp [parametricPencilOrthogonalAffineCoefficientPath,
    affineRieszCoefficient]

@[simp] theorem parametricPencilOrthogonalAffineCoefficientPath_one
    (A : C(X, Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (x : X) :
    parametricPencilOrthogonalAffineCoefficientPath A h
      (x, (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) =
        parametricPencilOrthogonalCoefficient A h x := by
  simp [parametricPencilOrthogonalAffineCoefficientPath,
    affineRieszCoefficient]

/-- The whole orthogonalization segment has an invertible circle boundary. -/
theorem parametricPencilOrthogonalAffineCoefficientPath_isUnit
    (A : C(X, Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (p : (X × Set.Icc (0 : ℝ) 1) × Circle) :
    IsUnit (1 + ((p.2 : ℂ) - 1) •
      parametricPencilOrthogonalAffineCoefficientPath A h p.1) := by
  change IsUnit (1 + ((p.2 : ℂ) - 1) •
    affineRieszCoefficient (parametricPencilSpectralProjection X A h p.1.1)
      (orthogonalizedIdempotent
        (parametricPencilSpectralProjection X A h p.1.1)) p.1.2.1)
  exact orthogonalizedAffinePencil_isUnit
    (parametricPencilSpectralProjection X A h p.1.1)
    (parametricPencilSpectralProjection_idempotent X A h p.1.1)
    p.1.2.1 p.2

/-- The genuine Hermitian spectral projection has an invertible
normalized pencil on the unit circle. -/
theorem parametricPencilOrthogonalCoefficient_pencilUnit
    (A : C(X, Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (p : X × Circle) :
    IsUnit (1 + ((p.2 : ℂ) - 1) •
      parametricPencilOrthogonalCoefficient A h p.1) :=
  idempotentPencil_isUnit _
    ((parametricPencilOrthogonalizedProjectionFamily X A h).mul_self p.1)
    (p.2 : ℂ) (Circle.coe_ne_zero p.2)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
