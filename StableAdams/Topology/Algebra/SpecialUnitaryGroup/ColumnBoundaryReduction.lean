module

public import StableAdams.Topology.Algebra.SpecialUnitaryGroup.DeterminantCorrectionRetraction
public import StableAdams.Topology.Algebra.SpecialUnitaryGroup.FirstColumnFiber
public import Mathlib.Tactic.TypeStar
public import TauCeti.Topology.Algebra.UnitaryGroup

@[expose] public section

set_option backward.privateInPublic true

/-!
# Anchored SU transport and fixed-column discrepancy in successor size

The determinant correction in `Fin (1+n)` matches the checked first-column
SU(n) fiber of SU(1+n). An anchored unitary transport gives an SU family
with the prescribed first column; the quotient of a boundary map by this
family lies exactly in that fiber.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUColumnBoundaryReductionSucc

open Matrix
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUDeterminantCorrectionSucc
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUFiberBlock

private abbrev U (n : ℕ) := Matrix.unitaryGroup (Fin (1+n)) ℂ
private abbrev SU (n : ℕ) := Matrix.specialUnitaryGroup (Fin (1+n)) ℂ

variable {X : Type*} [TopologicalSpace X]

/-- Multiply a unitary family on the right by a fixed special-unitary matrix. -/
def anchorUnitary (n : ℕ) (T : C(X, U n)) (g₀ : SU n) : C(X, U n) :=
  ⟨fun x => T x * specialToUnitary n g₀, T.continuous.mul continuous_const⟩

/-- Correct an anchored unitary family into an SU family. -/
def anchoredSpecialLift (n : ℕ) (hn : 1 ≤ n)
    (T : C(X, U n)) (g₀ : SU n) : C(X, SU n) :=
  (correctDetContinuous n hn).comp (anchorUnitary n T g₀)

/-- The corrected lift carries the anchor's first column to the varying column. -/
theorem anchoredSpecialLift_firstColumn (n : ℕ) (hn : 1 ≤ n)
    (T : C(X, U n)) (g₀ : SU n)
    (F : C(X, Fin (1+n) → ℂ))
    (hT : ∀ x, (T x).1 *ᵥ (fun j => g₀.1 j 0) = F x)
    (x : X) (i : Fin (1+n)) :
    (anchoredSpecialLift n hn T g₀ x).1 i 0 = F x i := by
  change (correctDet n hn (anchorUnitary n T g₀ x)).1 i 0 = F x i
  rw [correctDet_firstColumn]
  change ((T x).1 * g₀.1) i 0 = F x i
  exact congrArg (fun v : Fin (1+n) → ℂ => v i) (hT x)

/-- A special-unitary matrix, followed by the inverse of another one
with the same first column, fixes the standard first column. -/
theorem inverse_mul_fixesFirstColumn (n : ℕ) (g h : SU n)
    (hcol : ∀ i : Fin (1+n), g.1 i 0 = h.1 i 0) :
    FixesFirstColumn n (g⁻¹ * h) := by
  have hcols : g.1.col 0 = h.1.col 0 := funext hcol
  have hmat : ((g⁻¹ * h).1).col 0 =
      (1 : Matrix (Fin (1+n)) (Fin (1+n)) ℂ).col 0 := by
    calc
      ((g⁻¹ * h).1).col 0 = (g⁻¹).1 *ᵥ h.1.col 0 := rfl
      _ = (g⁻¹).1 *ᵥ g.1.col 0 := by rw [hcols]
      _ = ((g⁻¹ * g).1).col 0 := rfl
      _ = (1 : Matrix (Fin (1+n)) (Fin (1+n)) ℂ).col 0 := by
        rw [inv_mul_cancel]
        rfl
  intro i
  exact congrArg (fun v : Fin (1+n) → ℂ => v i) hmat

variable {Y : Type*} [TopologicalSpace Y]

/-- Restrict a special-unitary family to a boundary parameter space. -/
def boundaryLift (n : ℕ) (b : C(Y, X)) (V : C(X, SU n)) : C(Y, SU n) :=
  V.comp b

/-- The boundary discrepancy between a family and a boundary map. -/
def boundaryDifference (n : ℕ) (b : C(Y, X))
    (V : C(X, SU n)) (A : C(Y, SU n)) : C(Y, SU n) :=
  ⟨fun y => (V (b y))⁻¹ * A y,
    (V.continuous.comp b.continuous).inv.mul A.continuous⟩

/-- The boundary discrepancy lies in the checked SU(n) fiber. -/
theorem boundaryDifference_fixesFirstColumn (n : ℕ)
    (b : C(Y, X)) (V : C(X, SU n)) (A : C(Y, SU n))
    (hcol : ∀ y i, (V (b y)).1 i 0 = (A y).1 i 0)
    (y : Y) :
    FixesFirstColumn n (boundaryDifference n b V A y) := by
  exact inverse_mul_fixesFirstColumn n (V (b y)) (A y) (hcol y)

/-- The boundary factor and the fixed-column factor reconstruct the
original boundary map exactly. -/
theorem boundaryLift_mul_difference (n : ℕ)
    (b : C(Y, X)) (V : C(X, SU n)) (A : C(Y, SU n)) (y : Y) :
    boundaryLift n b V y * boundaryDifference n b V A y = A y := by
  change V (b y) * ((V (b y))⁻¹ * A y) = A y
  simp

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUColumnBoundaryReductionSucc
