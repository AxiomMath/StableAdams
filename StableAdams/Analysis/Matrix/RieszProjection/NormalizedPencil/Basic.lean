module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.BlockPencilFamily
public import Mathlib.Tactic.Measurability.Init
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.ContinuousMap.Units
public import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Normalizing continuous finite matrix pencils

An affine matrix pencil with invertible value at the circle base point
factors through a continuous family `1 + (z - 1) • N(x)`. Applying this to
the finite polynomial block pencil preserves its whole invertible circle
boundary. The normalization is a prerequisite for a finite index
construction; no index or Bott inverse is asserted here.
-/

open scoped Matrix.Norms.Operator
noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

local instance : TopologicalSpace (Matrix κ κ ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix κ κ ℂ)).toUniformSpace.toTopologicalSpace

/-- The coefficient of a normalized affine pencil. -/
def normalizedPencilCoefficient
    (a b : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  (a + b)⁻¹ * a

private theorem normalizedPencilCoefficient_cancel
    (a b : Matrix κ κ ℂ) (h : IsUnit (a + b)) :
    (a + b) * normalizedPencilCoefficient a b = a := by
  exact Matrix.mul_nonsing_inv_cancel_left (a + b) a
    ((Matrix.isUnit_iff_isUnit_det _).mp h)

/-- Normalization isolates a matrix of the form 1+(z-1)A. -/
theorem affinePencil_factor
    (a b : Matrix κ κ ℂ) (h : IsUnit (a + b)) (z : ℂ) :
    z • a + b = (a + b) * (1 + (z - 1) • normalizedPencilCoefficient a b) := by
  calc
    z • a + b = (a + b) + (z - 1) • a := by module
    _ = (a + b) * (1 + (z - 1) • normalizedPencilCoefficient a b) := by
      rw [mul_add, mul_one, Matrix.mul_smul,
        normalizedPencilCoefficient_cancel a b h]

/-- An affine pencil with invertible value at one is invertible precisely when
its normalized factor is. -/
theorem affinePencil_isUnit_iff
    (a b : Matrix κ κ ℂ) (h : IsUnit (a + b)) (z : ℂ) :
    IsUnit (z • a + b) ↔
      IsUnit (1 + (z - 1) • normalizedPencilCoefficient a b) := by
  rw [affinePencil_factor a b h z]
  exact h.mul_left_iff

variable (X : Type*) [TopologicalSpace X]

/-- A continuous family of normalized coefficients for an affine pencil
which is invertible at the base parameter z=1. -/
def normalizedPencilCoefficientFamily
    (a b : C(X, Matrix κ κ ℂ))
    (h : ∀ x, IsUnit (a x + b x)) : C(X, Matrix κ κ ℂ) := by
  have hu : Continuous (fun x : X => (h x).unit) := by
    have hf : ∀ x, IsUnit ((a + b) x) := by simpa using h
    simpa using (ContinuousMap.continuous_isUnit_unit (f := a + b) hf)
  have hinv : Continuous (fun x : X => (a x + b x)⁻¹) := by
    have hc := Units.continuous_coe_inv.comp hu
    have heq : (fun x : X => (a x + b x)⁻¹) =
        ((fun u : (Matrix κ κ ℂ)ˣ => ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ)) ∘
          (fun x : X => (h x).unit)) := by
      funext x
      simp only [Function.comp_apply]
      calc
        (a x + b x)⁻¹ = Ring.inverse (a x + b x) :=
          Matrix.nonsing_inv_eq_ringInverse _
        _ = Ring.inverse ((h x).unit : Matrix κ κ ℂ) :=
          congrArg Ring.inverse (h x).unit_spec.symm
        _ = (((h x).unit⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ) := Ring.inverse_unit _
    rw [heq]
    exact hc

  have hprod : Continuous (fun x : X => (a x + b x)⁻¹ * a x) := by
    convert hinv.mul a.continuous using 1
  exact ⟨fun x => normalizedPencilCoefficient (a x) (b x), by
    simpa only [normalizedPencilCoefficient] using hprod⟩

/-- The continuous normalized factor 1+(z-1)A(x). -/
def normalizedPencilFamily (c : C(X, Matrix κ κ ℂ)) :
    C(X × ℂ, Matrix κ κ ℂ) :=
  ⟨fun p => 1 + (p.2 - 1) • c p.1,
    continuous_const.add ((continuous_snd.sub continuous_const).smul
      (c.continuous.comp continuous_fst))⟩

/-- Continuous families of affine pencils have the pointwise normalization. -/
theorem affinePencilFamily_factor
    (a b : C(X, Matrix κ κ ℂ))
    (h : ∀ x, IsUnit (a x + b x)) (p : X × ℂ) :
    p.2 • a p.1 + b p.1 =
      (a p.1 + b p.1) *
        normalizedPencilFamily X (normalizedPencilCoefficientFamily X a b h) p := by
  exact affinePencil_factor (a p.1) (b p.1) (h p.1) p.2

/-- A parametrized affine pencil is invertible exactly when the continuous
normalized family is invertible. -/
theorem affinePencilFamily_isUnit_iff
    (a b : C(X, Matrix κ κ ℂ))
    (h : ∀ x, IsUnit (a x + b x)) (p : X × ℂ) :
    IsUnit (p.2 • a p.1 + b p.1) ↔
      IsUnit (normalizedPencilFamily X
        (normalizedPencilCoefficientFamily X a b h) p) := by
  exact affinePencil_isUnit_iff (a p.1) (b p.1) (h p.1) p.2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Invertibility of the block-pencil circle boundary includes the value at z=1. -/
theorem matrixPolynomialBlockPencil_at_one_isUnit
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialBlockPencilCircle X b p))
    (x : X) :
    IsUnit (matrixPolynomialBlockPencilLeading X b x +
      matrixPolynomialBlockPencilConstant X b x) := by
  have h1 := hb (x, (1 : Circle))
  have heq := matrixPolynomialBlockPencilComplex_affine X b (x, (1 : ℂ))
  have h1' : IsUnit (matrixPolynomialBlockPencilComplex X b (x, (1 : ℂ))) := by
    simpa [matrixPolynomialBlockPencilCircle] using h1
  rw [heq] at h1'
  simpa using h1'

/-- The normalized coefficient of the continuous block-pencil family. -/
def matrixPolynomialBlockPencilNormalizedCoefficient
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialBlockPencilCircle X b p)) :
    C(X, Matrix
      (Fin (matrixPolynomialDegreeBound X b + 1) × ι)
      (Fin (matrixPolynomialDegreeBound X b + 1) × ι) ℂ) :=
  normalizedPencilCoefficientFamily X
    (matrixPolynomialBlockPencilLeading X b)
    (matrixPolynomialBlockPencilConstant X b)
    (matrixPolynomialBlockPencil_at_one_isUnit X b hb)

/-- At each complex point, the normalized family is invertible precisely
when the original polynomial block pencil is invertible. -/
theorem matrixPolynomialBlockPencil_isUnit_iff_normalized
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialBlockPencilCircle X b p))
    (p : X × ℂ) :
    IsUnit (matrixPolynomialBlockPencilComplex X b p) ↔
      IsUnit (normalizedPencilFamily X
        (matrixPolynomialBlockPencilNormalizedCoefficient X b hb) p) := by
  rw [matrixPolynomialBlockPencilComplex_affine]
  exact affinePencilFamily_isUnit_iff X
    (matrixPolynomialBlockPencilLeading X b)
    (matrixPolynomialBlockPencilConstant X b)
    (matrixPolynomialBlockPencil_at_one_isUnit X b hb) p

/-- The normalized block-pencil factor is invertible on the entire chosen
circle boundary, and equals one at the base scalar z=1. -/
theorem matrixPolynomialBlockPencil_normalized_circle_isUnit
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialBlockPencilCircle X b p))
    (p : X × Circle) :
    IsUnit (normalizedPencilFamily X
      (matrixPolynomialBlockPencilNormalizedCoefficient X b hb)
      (p.1, (p.2 : ℂ))) := by
  apply (matrixPolynomialBlockPencil_isUnit_iff_normalized X b hb _).mp
  exact hb p

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
