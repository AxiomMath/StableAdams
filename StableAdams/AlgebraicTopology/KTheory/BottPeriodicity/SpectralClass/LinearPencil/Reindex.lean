module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.HomotopyInvariance
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.RieszProjection.BlockSum.CircleIntegral
import StableAdams.Analysis.Matrix.RieszProjection.Resolvent.Holomorphic
import StableAdams.AlgebraicTopology.KTheory.K0.Space.Reindex
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Finite reindexing of nonnormal spectral pencil algebra

A simultaneous permutation of both matrix axes respects the normalized
boundary, its resolvent, and Hermitian orthogonalization.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open scoped Matrix Matrix.Norms.Operator

variable {α β : Type*} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β]

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
private theorem reindex_add (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e (A + B) =
      Matrix.reindex e e A + Matrix.reindex e e B := by
  ext i j
  rfl

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
private theorem reindex_sub (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e (A - B) =
      Matrix.reindex e e A - Matrix.reindex e e B := by
  ext i j
  rfl

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
private theorem reindex_smul (e : α ≃ β) (z : ℂ) (A : Matrix α α ℂ) :
    Matrix.reindex e e (z • A) = z • Matrix.reindex e e A := by
  ext i j
  rfl

omit [Fintype α] [Fintype β] in
private theorem reindex_one (e : α ≃ β) :
    Matrix.reindex e e (1 : Matrix α α ℂ) = 1 := by
  simp [Matrix.reindex]

omit [DecidableEq α] [DecidableEq β] in
private theorem reindex_mul (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e (A * B) =
      Matrix.reindex e e A * Matrix.reindex e e B := by
  simpa only [Matrix.reindex_apply] using
    (Matrix.submatrix_mul_equiv A B e.symm e.symm e.symm).symm

private theorem reindex_inv (e : α ≃ β) (A : Matrix α α ℂ) :
    Matrix.reindex e e A⁻¹ = (Matrix.reindex e e A)⁻¹ := by
  exact (Matrix.inv_reindex e e A).symm

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
private theorem reindex_conjTranspose (e : α ≃ β) (A : Matrix α α ℂ) :
    Matrix.reindex e e (Aᴴ) = (Matrix.reindex e e A)ᴴ := by
  exact (Matrix.conjTranspose_reindex e e A).symm

omit [Fintype α] [Fintype β] in
/-- Simultaneous finite reindexing commutes with the normalized pencil
boundary. -/
theorem normalizedPencil_boundary_reindex (e : α ≃ β)
    (A : Matrix α α ℂ) (z : ℂ) :
    1 + (z - 1) • Matrix.reindex e e A =
      Matrix.reindex e e (1 + (z - 1) • A) := by
  rw [reindex_add, reindex_one, reindex_smul]

/-- Unit-circle invertibility of a normalized pencil survives finite
reindexing in either direction. -/
theorem normalizedPencil_unit_reindex_iff (e : α ≃ β)
    (A : Matrix α α ℂ) (z : ℂ) :
    IsUnit (1 + (z - 1) • Matrix.reindex e e A) ↔
      IsUnit (1 + (z - 1) • A) := by
  rw [normalizedPencil_boundary_reindex]
  simpa only [Matrix.reindex_apply] using
    (Matrix.isUnit_submatrix_equiv (A := 1 + (z - 1) • A) e.symm e.symm)

/-- The finite normalized resolvent integrand commutes with simultaneous
reindexing whenever it is defined. -/
theorem normalizedPencil_resolvent_reindex (e : α ≃ β)
    (A : Matrix α α ℂ) (z : ℂ) :
    (1 + (z - 1) • Matrix.reindex e e A)⁻¹ * Matrix.reindex e e A =
      Matrix.reindex e e ((1 + (z - 1) • A)⁻¹ * A) := by
  rw [normalizedPencil_boundary_reindex, ← reindex_inv, ← reindex_mul]

/-- The explicit Hermitian orthogonalization formula commutes with every
simultaneous finite-axis reindexing. -/
theorem orthogonalizedIdempotent_reindex (e : α ≃ β)
    (Q : Matrix α α ℂ) :
    orthogonalizedIdempotent (Matrix.reindex e e Q) =
      Matrix.reindex e e (orthogonalizedIdempotent Q) := by
  have hD : idempotentOrthogonalDenominator (Matrix.reindex e e Q) =
      Matrix.reindex e e (idempotentOrthogonalDenominator Q) := by
    simp only [idempotentOrthogonalDenominator,
      reindex_one, reindex_add, reindex_sub,
      reindex_mul, reindex_conjTranspose]
  unfold orthogonalizedIdempotent
  rw [hD, ← reindex_inv, ← reindex_conjTranspose,
    ← reindex_mul, ← reindex_mul]

omit [DecidableEq α] [DecidableEq β] in
/-- A finite simultaneous reindex commutes with a matrix-valued circle
integral whenever both integrands are circle integrable. -/
theorem circleIntegral_reindex (e : α ≃ β)
    (f : ℂ → Matrix α α ℂ)
    (hf : CircleIntegrable f 0 1)
    (hfe : CircleIntegrable (fun z => Matrix.reindex e e (f z)) 0 1) :
    (∮ z in C(0, 1), Matrix.reindex e e (f z)) =
      Matrix.reindex e e (∮ z in C(0, 1), f z) := by
  ext i j
  rw [circleIntegral_matrix_apply _ hfe i j]
  simpa only [Matrix.reindex_apply, Matrix.submatrix_apply] using
    (circleIntegral_matrix_apply f hf (e.symm i) (e.symm j)).symm

/-- The genuine nonnormal Riesz contour projection commutes with simultaneous
finite matrix-axis reindexing on an invertible circle boundary. -/
theorem normalizedPencilSpectralProjection_reindex (e : α ≃ β)
    (A : Matrix α α ℂ)
    (hA : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      IsUnit (1 + (z - 1) • A)) :
    normalizedPencilSpectralProjection (Matrix.reindex e e A) =
      Matrix.reindex e e (normalizedPencilSpectralProjection A) := by
  let F : ℂ → Matrix α α ℂ :=
    fun z => (1 + (z - 1) • A)⁻¹ * A
  let G : ℂ → Matrix β β ℂ :=
    fun z => (1 + (z - 1) • Matrix.reindex e e A)⁻¹ * Matrix.reindex e e A
  have hB : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      IsUnit (1 + (z - 1) • Matrix.reindex e e A) := by
    intro z hz
    exact (normalizedPencil_unit_reindex_iff e A z).2 (hA z hz)
  have hcontF : ContinuousOn F (Metric.sphere (0 : ℂ) 1) := by
    intro z hz
    exact (differentiableAt_normalizedPencil_resolvent A z
      (hA z hz)).continuousAt.continuousWithinAt
  have hcontG : ContinuousOn G (Metric.sphere (0 : ℂ) 1) := by
    intro z hz
    exact (differentiableAt_normalizedPencil_resolvent
      (Matrix.reindex e e A) z (hB z hz)).continuousAt.continuousWithinAt
  have hF : CircleIntegrable F 0 1 := hcontF.circleIntegrable (by norm_num)
  have hG : CircleIntegrable G 0 1 := hcontG.circleIntegrable (by norm_num)
  have hFG : G = fun z => Matrix.reindex e e (F z) := by
    funext z
    exact normalizedPencil_resolvent_reindex e A z
  have hR : CircleIntegrable (fun z => Matrix.reindex e e (F z)) 0 1 := by
    simpa only [← hFG] using hG
  unfold normalizedPencilSpectralProjection
  calc
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (∮ z in C(0, 1), G z) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          (∮ z in C(0, 1), Matrix.reindex e e (F z)) := by rw [hFG]
    _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          Matrix.reindex e e (∮ z in C(0, 1), F z) := by
            rw [circleIntegral_reindex e F hF hR]
    _ = Matrix.reindex e e
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (∮ z in C(0, 1), F z)) := by
            rw [reindex_smul]



variable (X : Type*) [TopologicalSpace X]

/-- A simultaneous matrix-axis reindex of a continuous normalized
coefficient family. -/
def reindexedCoefficientFamily (e : α ≃ β)
    (A : C(X, Matrix α α ℂ)) : C(X, Matrix β β ℂ) :=
  ⟨fun x => Matrix.reindex e e (A x), by
    apply continuous_matrix
    intro i j
    simpa only [Matrix.reindex_apply, Matrix.submatrix_apply] using
      A.continuous.matrix_elem (e.symm i) (e.symm j)⟩

/-- The reindexed continuous coefficient family has an invertible normalized
circle boundary exactly when the original family does. -/
theorem reindexedCoefficientFamily_unit (e : α ≃ β)
    (A : C(X, Matrix α α ℂ))
    (hA : ∀ p : X × Circle,
      IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (p : X × Circle) :
    IsUnit (1 + ((p.2 : ℂ) - 1) •
      reindexedCoefficientFamily X e A p.1) :=
  (normalizedPencil_unit_reindex_iff e (A p.1) (p.2 : ℂ)).2 (hA p)

/-- The continuous genuine nonnormal Riesz family commutes with finite
simultaneous matrix-axis reindexing. -/
theorem parametricPencilSpectralProjection_reindexed (e : α ≃ β)
    (A : C(X, Matrix α α ℂ))
    (hA : ∀ p : X × Circle,
      IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    parametricPencilSpectralProjection X
      (reindexedCoefficientFamily X e A)
      (reindexedCoefficientFamily_unit X e A hA) =
    reindexedCoefficientFamily X e
      (parametricPencilSpectralProjection X A hA) := by
  apply ContinuousMap.ext
  intro x
  rw [parametricPencilSpectralProjection_apply]
  change normalizedPencilSpectralProjection (Matrix.reindex e e (A x)) =
    Matrix.reindex e e (parametricPencilSpectralProjection X A hA x)
  rw [parametricPencilSpectralProjection_apply]
  exact normalizedPencilSpectralProjection_reindex e (A x)
    (fun z hz => hA (x, ⟨z, hz⟩))

/-- The actual Hermitian spectral projection family is the ordinary finite
reindex of the original Hermitian spectral projection family. -/
theorem parametricPencilOrthogonalizedProjectionFamily_reindexed (e : α ≃ β)
    (A : C(X, Matrix α α ℂ))
    (hA : ∀ p : X × Circle,
      IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    parametricPencilOrthogonalizedProjectionFamily X
      (reindexedCoefficientFamily X e A)
      (reindexedCoefficientFamily_unit X e A hA) =
    StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.ProjectionFamily.reindex
      (parametricPencilOrthogonalizedProjectionFamily X A hA) e.symm := by
  apply StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionFamily.ext
  intro x
  change orthogonalizedIdempotent
      (parametricPencilSpectralProjection X
        (reindexedCoefficientFamily X e A)
        (reindexedCoefficientFamily_unit X e A hA) x) =
    Matrix.reindex e e (orthogonalizedIdempotent
      (parametricPencilSpectralProjection X A hA x))
  rw [parametricPencilSpectralProjection_reindexed X e A hA]
  exact orthogonalizedIdempotent_reindex e _

/-- Reindexing a normalized pencil relabels its canonical finite projection
family through the equivalence induced on the two `Fin` models. -/
theorem parametricPencilSpectralFinFamily_reindexed (e : α ≃ β)
    (A : C(X, Matrix α α ℂ))
    (hA : ∀ p : X × Circle,
      IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    parametricPencilSpectralFinFamily X
      (reindexedCoefficientFamily X e A)
      (reindexedCoefficientFamily_unit X e A hA) =
    StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.ProjectionFamily.reindex
      (parametricPencilSpectralFinFamily X A hA)
      (((Fintype.equivFin β).symm.trans e.symm).trans
        (Fintype.equivFin α)) := by
  unfold parametricPencilSpectralFinFamily
  rw [parametricPencilOrthogonalizedProjectionFamily_reindexed X e A hA]
  apply StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionFamily.ext
  intro x
  ext i j
  simp [StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.ProjectionFamily.reindex_apply,
    Matrix.submatrix_apply]

/-- Genuine finite spectral K₀ classes are invariant under a simultaneous
reindexing of both matrix axes. -/
theorem parametricPencilSpectralKZero_reindexed (e : α ≃ β)
    (A : C(X, Matrix α α ℂ))
    (hA : ∀ p : X × Circle,
      IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    parametricPencilSpectralKZero X
      (reindexedCoefficientFamily X e A)
      (reindexedCoefficientFamily_unit X e A hA) =
    parametricPencilSpectralKZero X A hA := by
  let ef : Fin (Fintype.card β) ≃ Fin (Fintype.card α) :=
    ((Fintype.equivFin β).symm.trans e.symm).trans (Fintype.equivFin α)
  change (parametricPencilSpectralFinFamily X
      (reindexedCoefficientFamily X e A)
      (reindexedCoefficientFamily_unit X e A hA)).toKZero =
    (parametricPencilSpectralFinFamily X A hA).toKZero
  rw [parametricPencilSpectralFinFamily_reindexed X e A hA]
  exact (StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionFamily.toKZero_reindex_fin
    (parametricPencilSpectralFinFamily X A hA) ef).symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
