module

public import StableAdams.Analysis.Matrix.PolarDecomposition.UnitaryFactorContinuous
public import StableAdams.AlgebraicTopology.KTheory.K0.Space.ProjectionFamilyClass
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.KZeroEq
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Projection isomorphism from an invertible intertwiner

A continuous family of invertible matrices intertwining two orthogonal
projection families polar-normalizes to a continuous unitary intertwiner.
Its restriction to the source projection is the partial isometry required by
the projection-cycle K₀ relation.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ProjectionFamily

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- Polar normalization of a continuous invertible intertwiner gives an
actual isomorphism of finite projection families. -/
noncomputable def polarIsoOfIntertwiner
    (p q : ProjectionFamily X (Fin n))
    (T : X → Matrix (Fin n) (Fin n) ℂ)
    (hT : Continuous T) (hdet : ∀ x, IsUnit (T x).det)
    (hinter : ∀ x, T x * p x = q x * T x) : ProjectionIso p q := by
  let U : X → Matrix (Fin n) (Fin n) ℂ := fun x => polarUnitary (T x)
  have hUcont : Continuous U := continuous_polarUnitary T hT hdet
  refine {
    hom := fun x => U x * p x
    continuous_hom := hUcont.matrix_mul p.continuous
    adjoint_mul := ?_
    mul_adjoint := ?_
  }
  · intro x
    change (U x * p x)ᴴ * (U x * p x) = p x
    have hpstar : (p x)ᴴ = p x := p.conjTranspose_eq x
    have hpp : p x * p x = p x := p.mul_self x
    have hUgram : (U x)ᴴ * U x = 1 :=
      polarUnitary_conjTranspose_mul (T x) (hdet x)
    calc
      (U x * p x)ᴴ * (U x * p x)
          = p x * ((U x)ᴴ * U x) * p x := by
              rw [Matrix.conjTranspose_mul, hpstar]
              simp only [Matrix.mul_assoc]
      _ = p x := by rw [hUgram, mul_one, hpp]
  · intro x
    change (U x * p x) * (U x * p x)ᴴ = q x
    have hpstar : (p x)ᴴ = p x := p.conjTranspose_eq x
    have hpp : p x * p x = p x := p.mul_self x
    have hUp : U x * p x = q x * U x :=
      polarUnitary_mul_projection (T x) (p x) (q x) (hdet x)
        (p.isStarProjection x) (q.isStarProjection x) (hinter x)
    have hUco : U x * (U x)ᴴ = 1 :=
      polarUnitary_mul_conjTranspose (T x) (hdet x)
    calc
      (U x * p x) * (U x * p x)ᴴ
          = U x * (p x * p x) * (U x)ᴴ := by
              rw [Matrix.conjTranspose_mul, hpstar]
              simp only [Matrix.mul_assoc]
      _ = (U x * p x) * (U x)ᴴ := by rw [hpp]
      _ = (q x * U x) * (U x)ᴴ := by rw [hUp]
      _ = q x := by rw [Matrix.mul_assoc, hUco, mul_one]

/-- Such a continuous invertible intertwiner identifies the two actual
projection-cycle K₀ classes. -/
theorem toKZero_eq_of_invertibleIntertwiner
    (p q : ProjectionFamily X (Fin n))
    (T : X → Matrix (Fin n) (Fin n) ℂ)
    (hT : Continuous T) (hdet : ∀ x, IsUnit (T x).det)
    (hinter : ∀ x, T x * p x = q x * T x) : p.toKZero = q.toKZero :=
  (p.polarIsoOfIntertwiner q T hT hdet hinter).toKZero_eq

end ProjectionFamily

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
