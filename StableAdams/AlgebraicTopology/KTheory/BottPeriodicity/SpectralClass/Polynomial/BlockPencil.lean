module

public import StableAdams.Analysis.Matrix.RieszProjection.NormalizedPencil.Basic
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.PadShift
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Continuous finite block pencils with an advertised polynomial grade

The support-derived polynomial degree can drop after a zero padding. Keeping
an explicit `Fin (d+1)` coefficient index records the advertised grade and
makes the literal larger padded and shifted block pencils continuous in a
parameter space.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open scoped Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ℕ}

/-- The leading coefficient of the advertised-grade block pencil, as a
constant continuous family. -/
def gradedMatrixBlockPencilLeading (d : ℕ) (ι : Type*)
    [Fintype ι] [DecidableEq ι] :
    C(X, Matrix (Fin (d + 1) × ι) (Fin (d + 1) × ι) ℂ) :=
  ⟨fun _ => finiteMatrixBlockPencilLeading d ι, continuous_const⟩

/-- The constant coefficient of a continuous advertised-grade block pencil. -/
def gradedMatrixBlockPencilConstant
    (a : Fin (d + 1) → C(X, Matrix ι ι ℂ)) :
    C(X, Matrix (Fin (d + 1) × ι) (Fin (d + 1) × ι) ℂ) :=
  ⟨fun x => finiteMatrixBlockPencilConstant (fun j => a j x),
    continuous_matrix fun r c => by
      unfold finiteMatrixBlockPencilConstant
      split_ifs <;> fun_prop⟩

/-- The value at the circle base point of each advertised-grade block pencil
is invertible under a circle invertibility assumption. -/
theorem gradedMatrixBlockPencil_basepoint_unit
    (a : Fin (d + 1) → C(X, Matrix ι ι ℂ))
    (ha : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => a j p.1) (p.2 : ℂ)))
    (x : X) :
    IsUnit (gradedMatrixBlockPencilLeading X d ι x +
      gradedMatrixBlockPencilConstant X a x) := by
  have h := ha (x, (1 : Circle))
  change IsUnit (finiteMatrixBlockPencil (fun j => a j x) 1) at h
  rw [finiteMatrixBlockPencil_affine] at h
  change IsUnit (finiteMatrixBlockPencilLeading d ι +
    finiteMatrixBlockPencilConstant (fun j => a j x))
  simpa only [one_smul] using h

/-- The continuous normalized coefficient of a graded polynomial block
pencil. The grade remains part of its matrix index. -/
def gradedMatrixBlockPencilNormalizedCoefficient
    (a : Fin (d + 1) → C(X, Matrix ι ι ℂ))
    (ha : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => a j p.1) (p.2 : ℂ))) :
    C(X, Matrix (Fin (d + 1) × ι) (Fin (d + 1) × ι) ℂ) :=
  normalizedPencilCoefficientFamily X
    (gradedMatrixBlockPencilLeading X d ι)
    (gradedMatrixBlockPencilConstant X a)
    (gradedMatrixBlockPencil_basepoint_unit X a ha)

@[simp] theorem gradedMatrixBlockPencilNormalizedCoefficient_apply
    (a : Fin (d + 1) → C(X, Matrix ι ι ℂ))
    (ha : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => a j p.1) (p.2 : ℂ)))
    (x : X) :
    gradedMatrixBlockPencilNormalizedCoefficient X a ha x =
      normalizedPencilCoefficient (finiteMatrixBlockPencilLeading d ι)
        (finiteMatrixBlockPencilConstant (fun j => a j x)) := rfl

/-- The normalized graded pencil remains invertible on its circle boundary. -/
theorem gradedMatrixBlockPencilNormalizedCoefficient_unit
    (a : Fin (d + 1) → C(X, Matrix ι ι ℂ))
    (ha : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => a j p.1) (p.2 : ℂ)))
    (p : X × Circle) :
    IsUnit (1 + ((p.2 : ℂ) - 1) •
      gradedMatrixBlockPencilNormalizedCoefficient X a ha p.1) := by
  change IsUnit (1 + ((p.2 : ℂ) - 1) •
    normalizedPencilCoefficient (finiteMatrixBlockPencilLeading d ι)
      (finiteMatrixBlockPencilConstant (fun j => a j p.1)))
  apply (affinePencil_isUnit_iff
    (finiteMatrixBlockPencilLeading d ι)
    (finiteMatrixBlockPencilConstant (fun j => a j p.1))
    (gradedMatrixBlockPencil_basepoint_unit X a ha p.1) (p.2 : ℂ)).mp
  rw [← finiteMatrixBlockPencil_affine]
  exact ha p

/-- Append a zero coefficient to a continuous polynomial while recording the
larger advertised grade. -/
def gradedMatrixPolynomialPad
    (a : Fin (d + 1) → C(X, Matrix ι ι ℂ)) :
    Fin (d + 2) → C(X, Matrix ι ι ℂ) :=
  Fin.snoc a 0

/-- Prepend a zero coefficient, multiplying a continuous polynomial by the
complex variable and increasing its advertised grade. -/
def gradedMatrixPolynomialShift
    (a : Fin (d + 1) → C(X, Matrix ι ι ℂ)) :
    Fin (d + 2) → C(X, Matrix ι ι ℂ) :=
  Fin.cons 0 a

omit [Fintype ι] [DecidableEq ι] in
/-- Evaluation of the padded continuous coefficient array at a parameter is
exactly the literal padded finite coefficient array. -/
theorem gradedMatrixPolynomialPad_apply
    (a : Fin (d + 1) → C(X, Matrix ι ι ℂ)) (x : X) :
    (fun j => gradedMatrixPolynomialPad X a j x) =
      finiteMatrixPolynomialPad (fun j => a j x) := by
  funext j
  refine Fin.lastCases ?_ ?_ j
  · simp [gradedMatrixPolynomialPad, finiteMatrixPolynomialPad]
  · intro j
    simp [gradedMatrixPolynomialPad, finiteMatrixPolynomialPad]

omit [Fintype ι] [DecidableEq ι] in
/-- Evaluation of the shifted continuous coefficient array at a parameter
is exactly the literal shifted finite coefficient array. -/
theorem gradedMatrixPolynomialShift_apply
    (a : Fin (d + 1) → C(X, Matrix ι ι ℂ)) (x : X) :
    (fun j => gradedMatrixPolynomialShift X a j x) =
      finiteMatrixPolynomialShift (fun j => a j x) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [gradedMatrixPolynomialShift, finiteMatrixPolynomialShift]
  · intro j
    simp [gradedMatrixPolynomialShift, finiteMatrixPolynomialShift]

/-- Literal zero-coefficient grade padding preserves the entire invertible
circle boundary of a continuous finite block pencil. -/
theorem gradedMatrixPolynomialPad_unit
    (a : Fin (d + 1) → C(X, Matrix ι ι ℂ))
    (ha : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => a j p.1) (p.2 : ℂ)))
    (p : X × Circle) :
    IsUnit (finiteMatrixBlockPencil
      (fun j => gradedMatrixPolynomialPad X a j p.1) (p.2 : ℂ)) := by
  rw [gradedMatrixPolynomialPad_apply]
  apply (finiteMatrixBlockPencil_pad_isUnit_iff
    (fun j => a j p.1) (p.2 : ℂ)).2
  exact (finiteMatrixBlockPencil_isUnit_iff
    (fun j => a j p.1) (p.2 : ℂ)).mp (ha p)

/-- Multiplication of a continuous finite matrix polynomial by the circle
coordinate preserves its invertible graded block-pencil boundary. -/
theorem gradedMatrixPolynomialShift_unit
    (a : Fin (d + 1) → C(X, Matrix ι ι ℂ))
    (ha : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => a j p.1) (p.2 : ℂ)))
    (p : X × Circle) :
    IsUnit (finiteMatrixBlockPencil
      (fun j => gradedMatrixPolynomialShift X a j p.1) (p.2 : ℂ)) := by
  rw [gradedMatrixPolynomialShift_apply]
  apply finiteMatrixBlockPencil_shift_isUnit (fun j => a j p.1)
    (p.2 : ℂ) (Circle.coe_ne_zero p.2)
  exact (finiteMatrixBlockPencil_isUnit_iff
    (fun j => a j p.1) (p.2 : ℂ)).mp (ha p)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
