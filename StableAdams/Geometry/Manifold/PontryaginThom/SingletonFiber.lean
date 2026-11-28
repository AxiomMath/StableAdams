module

public import StableAdams.Geometry.Manifold.PontryaginThom.Generator
public import StableAdams.Geometry.Manifold.PontryaginThom.SmoothRegularLoop
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Tactic.Extensions

@[expose] public section



/-!
# The singleton regular-fiber local-normal-form interface

For a `SmoothRegularLoop` whose north fiber in the cube has cardinality one,
this file packages the unique northern preimage, proves that it is an interior
regular point, and records the resulting Jacobian-sign dichotomy.

The genuinely geometric step needed for a full local-degree argument is
isolated as `SmoothRegularLoop.HasSignedLocalNormalForm`: according to the sign
of the Jacobian, it asks for a based homotopy to the explicit diagonal generator
or to its first-coordinate reversal.  Once such a local-normal-form homotopy is
available, the class-level signed conclusion follows formally.
-/

noncomputable section

open scoped Topology unitInterval RealInnerProductSpace
open Metric Set Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

variable {d : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

open DiagonalRegularValueData

namespace SmoothRegularLoop

/-- The unique cube point in a cardinality-one north fiber. -/
def singletonCubePoint (P : SmoothRegularLoop d)
    (hcard : P.cubeNorthFiber.card = 1) : I^(Fin d) :=
  Classical.choose (Finset.card_eq_one.mp hcard)

theorem cubeNorthFiber_eq_singletonCubePoint (P : SmoothRegularLoop d)
    (hcard : P.cubeNorthFiber.card = 1) :
    P.cubeNorthFiber = {P.singletonCubePoint hcard} :=
  Classical.choose_spec (Finset.card_eq_one.mp hcard)

@[simp] theorem singletonCubePoint_mem_cubeNorthFiber (P : SmoothRegularLoop d)
    (hcard : P.cubeNorthFiber.card = 1) :
    P.singletonCubePoint hcard ∈ P.cubeNorthFiber := by
  rw [P.cubeNorthFiber_eq_singletonCubePoint hcard]
  simp

theorem eq_singletonCubePoint_of_mem_cubeNorthFiber (P : SmoothRegularLoop d)
    (hcard : P.cubeNorthFiber.card = 1) {t : I^(Fin d)}
    (ht : t ∈ P.cubeNorthFiber) :
    t = P.singletonCubePoint hcard := by
  rw [P.cubeNorthFiber_eq_singletonCubePoint hcard] at ht
  simpa using ht

@[simp] theorem singletonCubePoint_loop_eq_ptNorthPole (P : SmoothRegularLoop d)
    (hcard : P.cubeNorthFiber.card = 1) :
    P.loop (P.singletonCubePoint hcard) = ptNorthPole :=
  (P.cubeNorthFiber_spec _).mp (P.singletonCubePoint_mem_cubeNorthFiber hcard)

/-- The unique cube preimage viewed in the ambient Euclidean domain. -/
def singletonNorthPoint (P : SmoothRegularLoop d)
    (hcard : P.cubeNorthFiber.card = 1) : D :=
  cubeToDiagonalDomain (P.singletonCubePoint hcard)

@[simp] theorem singletonNorthPoint_mem_northFiber (P : SmoothRegularLoop d)
    (hcard : P.cubeNorthFiber.card = 1) :
    P.singletonNorthPoint hcard ∈ P.northFiber :=
  by
    simpa [singletonNorthPoint] using
      (P.mem_cubeNorthFiber _).mp (P.singletonCubePoint_mem_cubeNorthFiber hcard)

/-- The horizontal Jacobian at the unique cube preimage. -/
def singletonJacobian (P : SmoothRegularLoop d)
    (hcard : P.cubeNorthFiber.card = 1) : ℝ :=
  (fderiv ℝ P.horizontal (P.singletonNorthPoint hcard)).det

theorem singletonJacobian_ne_zero (P : SmoothRegularLoop d)
    (hcard : P.cubeNorthFiber.card = 1) :
    P.singletonJacobian hcard ≠ 0 := by
  rw [singletonJacobian]
  change (fderiv ℝ (fun y => initCLM d (P.ambient y))
    (P.singletonNorthPoint hcard)).det ≠ 0
  exact P.regular (P.singletonNorthPoint hcard)
    (P.singletonNorthPoint_mem_northFiber hcard)

/-- Every singleton regular fiber has a well-defined positive or negative local
orientation. -/
theorem singletonJacobian_sign (P : SmoothRegularLoop d)
    (hcard : P.cubeNorthFiber.card = 1) :
    P.singletonJacobian hcard < 0 ∨ 0 < P.singletonJacobian hcard :=
  lt_or_gt_of_ne (P.singletonJacobian_ne_zero hcard)

/-- The unique northern preimage cannot lie on the cubical boundary. -/
theorem singletonCubePoint_not_mem_boundary (P : SmoothRegularLoop d)
    (hcard : P.cubeNorthFiber.card = 1) :
    P.singletonCubePoint hcard ∉ Cube.boundary (Fin d) := by
  intro ht
  have hnorth := P.singletonCubePoint_loop_eq_ptNorthPole hcard
  have hsouth := P.loop.2 (P.singletonCubePoint hcard) ht
  have hns : (ptNorthPole (d := d)) = southPole d := hnorth.symm.trans hsouth
  have hv := congrArg
    (fun q : UnitSphere E => vertC (q : E)) hns
  have : (1 : ℝ) = -1 := by
    simpa [ptNorthPole_coe, southPole_coe, vertC, eLast] using hv
  norm_num at this

theorem singletonCubePoint_coord_pos (P : SmoothRegularLoop d)
    (hcard : P.cubeNorthFiber.card = 1) (i : Fin d) :
    0 < (P.singletonCubePoint hcard i : ℝ) := by
  have hneI : P.singletonCubePoint hcard i ≠ 0 := by
    intro hi
    exact P.singletonCubePoint_not_mem_boundary hcard ⟨i, Or.inl hi⟩
  have hneR : (P.singletonCubePoint hcard i : ℝ) ≠ 0 := by
    intro hi
    exact hneI (Subtype.ext hi)
  exact lt_of_le_of_ne (unitInterval.nonneg _) hneR.symm

theorem singletonCubePoint_coord_lt_one (P : SmoothRegularLoop d)
    (hcard : P.cubeNorthFiber.card = 1) (i : Fin d) :
    (P.singletonCubePoint hcard i : ℝ) < 1 := by
  have hneI : P.singletonCubePoint hcard i ≠ 1 := by
    intro hi
    exact P.singletonCubePoint_not_mem_boundary hcard ⟨i, Or.inr hi⟩
  have hneR : (P.singletonCubePoint hcard i : ℝ) ≠ 1 := by
    intro hi
    exact hneI (Subtype.ext hi)
  exact lt_of_le_of_ne (unitInterval.le_one _) hneR

/-! ## The precise local-normal-form obligation -/

/-- The geometric local-normal-form statement needed at a singleton regular
fiber.  Its positive branch is a based homotopy to the explicit diagonal
generator; its negative branch is a based homotopy to the coordinate-reversed
generator.

All data preceding this definition are forced by `cubeNorthFiber.card = 1` and
regularity.  Establishing this proposition for every `P` is exactly the missing
local-degree/Pontryagin--Thom argument. -/
def HasSignedLocalNormalForm (P : SmoothRegularLoop d)
    (hd : 0 < d) (hcard : P.cubeNorthFiber.card = 1) : Prop :=
  (0 < P.singletonJacobian hcard →
      GenLoop.Homotopic P.loop (diagonalGeneratorLoop d)) ∧
    (P.singletonJacobian hcard < 0 →
      GenLoop.Homotopic P.loop (diagonalGeneratorInverseLoop hd))

/-- The remaining global obligation, packaged independently of any particular
singleton regular loop. -/
def SingletonLocalNormalFormPrinciple (d : ℕ) : Prop :=
  ∀ (hd : 0 < d) (P : SmoothRegularLoop d)
    (hcard : P.cubeNorthFiber.card = 1),
    P.HasSignedLocalNormalForm hd hcard

theorem class_eq_diagonalGeneratorClass_of_singletonJacobian_pos
    (P : SmoothRegularLoop d) (hd : 0 < d)
    (hcard : P.cubeNorthFiber.card = 1)
    (hnormal : P.HasSignedLocalNormalForm hd hcard)
    (hpos : 0 < P.singletonJacobian hcard) :
    homotopyClassOfGenLoop P.loop = diagonalGeneratorClass d := by
  calc
    homotopyClassOfGenLoop P.loop =
        homotopyClassOfGenLoop (diagonalGeneratorLoop d) :=
      Quotient.sound (hnormal.1 hpos)
    _ = diagonalGeneratorClass d := rfl

theorem class_eq_diagonalGeneratorClass_inv_of_singletonJacobian_neg
    (P : SmoothRegularLoop d) (hd : 0 < d)
    (hcard : P.cubeNorthFiber.card = 1)
    (hnormal : P.HasSignedLocalNormalForm hd hcard)
    (hneg : P.singletonJacobian hcard < 0) :
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    homotopyClassOfGenLoop P.loop = (diagonalGeneratorClass d)⁻¹ := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  calc
    homotopyClassOfGenLoop P.loop =
        homotopyClassOfGenLoop (diagonalGeneratorInverseLoop hd) :=
      Quotient.sound (hnormal.2 hneg)
    _ = diagonalGeneratorInverseClass hd := rfl
    _ = (diagonalGeneratorClass d)⁻¹ :=
      diagonalGeneratorInverseClass_eq_inv hd

/-- Class-level singleton classification, retaining the derivative sign which
chooses the generator or inverse branch. -/
theorem signed_classification_of_local_normal_form
    (P : SmoothRegularLoop d) (hd : 0 < d)
    (hcard : P.cubeNorthFiber.card = 1)
    (hnormal : P.HasSignedLocalNormalForm hd hcard) :
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    (0 < P.singletonJacobian hcard ∧
        homotopyClassOfGenLoop P.loop = diagonalGeneratorClass d) ∨
      (P.singletonJacobian hcard < 0 ∧
        homotopyClassOfGenLoop P.loop = (diagonalGeneratorClass d)⁻¹) := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rcases P.singletonJacobian_sign hcard with hneg | hpos
  · right
    exact ⟨hneg,
      P.class_eq_diagonalGeneratorClass_inv_of_singletonJacobian_neg
        hd hcard hnormal hneg⟩
  · left
    exact ⟨hpos,
      P.class_eq_diagonalGeneratorClass_of_singletonJacobian_pos
        hd hcard hnormal hpos⟩

/-- Unsigned corollary of the signed singleton classification. -/
theorem class_eq_generator_or_inv_of_local_normal_form
    (P : SmoothRegularLoop d) (hd : 0 < d)
    (hcard : P.cubeNorthFiber.card = 1)
    (hnormal : P.HasSignedLocalNormalForm hd hcard) :
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    homotopyClassOfGenLoop P.loop = diagonalGeneratorClass d ∨
      homotopyClassOfGenLoop P.loop = (diagonalGeneratorClass d)⁻¹ := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rcases P.signed_classification_of_local_normal_form hd hcard hnormal with h | h
  · exact Or.inl h.2
  · exact Or.inr h.2

end SmoothRegularLoop

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
