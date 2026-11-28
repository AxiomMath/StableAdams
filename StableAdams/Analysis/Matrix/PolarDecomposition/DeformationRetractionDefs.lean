module

public import StableAdams.Analysis.Matrix.PolarDecomposition.ParametrizedDeformation
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

namespace StableAdams.PolarDeformationRetraction

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open scoped ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev MatrixUnits (n : ℕ) := (Mat n)ˣ
abbrev U (n : ℕ) := unitary (Mat n)
abbrev I := Set.Icc (0 : ℝ) 1

structure PolarDeformation (n : ℕ) where
  polar_fixed : ∀ u : U n, polarUnitary (u : Mat n) = (u : Mat n)
  blend_fixed : ∀ (u : U n) (t : I),
    matrixConstantPolarBlend (ContinuousMap.const PUnit (u : Mat n))
      (fun _ ↦ Unitary.isUnit_coe) (PUnit.unit, t) = (u : Mat n)
  gram_posDef : ∀ a : MatrixUnits n, (CFC.sqrt ((a : Mat n)ᴴ * (a : Mat n))).PosDef
  inclusion_continuous : Continuous (Unitary.toUnits : U n → MatrixUnits n)
  retraction : C(MatrixUnits n, U n)
  retraction_formula : ∀ a : MatrixUnits n,
    (retraction a : Mat n) = (a : Mat n) * (CFC.sqrt ((a : Mat n)ᴴ * (a : Mat n)))⁻¹
  retracts : ∀ u : U n, retraction (Unitary.toUnits u) = u
  homotopy : C(I × MatrixUnits n, MatrixUnits n)
  homotopy_formula : ∀ (t : I) (a : MatrixUnits n),
    (homotopy (t, a) : Mat n) = polarUnitary (a : Mat n) *
      ((1 - (t : ℝ)) • CFC.sqrt ((a : Mat n)ᴴ * (a : Mat n)) +
        (t : ℝ) • (1 : Mat n))
  at_zero : ∀ a : MatrixUnits n, homotopy (⟨0, by norm_num⟩, a) = a
  at_one : ∀ a : MatrixUnits n, homotopy (⟨1, by norm_num⟩, a) = Unitary.toUnits (retraction a)
  fixed : ∀ (t : I) (u : U n), homotopy (t, Unitary.toUnits u) = Unitary.toUnits u

end StableAdams.PolarDeformationRetraction
