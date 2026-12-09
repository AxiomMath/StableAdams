module

public import StableAdams.Analysis.Matrix.PolarDecomposition.UnitaryCovariance
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import StableAdams.Analysis.Matrix.PolarDecomposition.DeformationRetractionDefs
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.BlockSum
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

universe u v w

namespace StableAdams.MatrixPolarDecomposition.PolarEquivariance

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

structure PolarCoherence : Prop where
  permutation_unitary : ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (e : Equiv.Perm ι),
    e.permMatrix ℂ ∈ Matrix.unitaryGroup ι ℂ
  permutation_reindex : ∀ (ι : Type u) [Fintype ι] [DecidableEq ι]
    (e : Equiv.Perm ι) (A : Matrix ι ι ℂ),
    Matrix.reindex e e A = (Equiv.Perm.permMatrix ℂ e.symm) * A * ((Equiv.Perm.permMatrix ℂ e.symm))ᴴ
  permutation_gram : ∀ (ι : Type u) [Fintype ι] [DecidableEq ι]
    (e : Equiv.Perm ι) (A : Matrix ι ι ℂ),
    gramSqrt (e.permMatrix ℂ * A * (e.permMatrix ℂ)ᴴ) =
      e.permMatrix ℂ * gramSqrt A * (e.permMatrix ℂ)ᴴ
  permutation_polar : ∀ (ι : Type u) [Fintype ι] [DecidableEq ι]
    (e : Equiv.Perm ι) (A : Matrix ι ι ℂ), IsUnit A →
    polarFactor (e.permMatrix ℂ * A * (e.permMatrix ℂ)ᴴ) =
      e.permMatrix ℂ * polarFactor A * (e.permMatrix ℂ)ᴴ
  permutation_homotopy : ∀ (ι : Type u) [Fintype ι] [DecidableEq ι]
    (e : Equiv.Perm ι) (A : Matrix ι ι ℂ), IsUnit A → ∀ (t : StableAdams.PolarDeformationRetraction.I),
    polarHomotopy t (e.permMatrix ℂ * A * (e.permMatrix ℂ)ᴴ) =
      e.permMatrix ℂ * polarHomotopy t A * (e.permMatrix ℂ)ᴴ
  reindex_identity : ∀ (ι : Type u) (A : Matrix ι ι ℂ),
    Matrix.reindex (Equiv.refl ι) (Equiv.refl ι) A = A
  reindex_composition : ∀ (ι : Type u) (κ : Type v) (μ : Type w)
    (e : ι ≃ κ) (f : κ ≃ μ) (A : Matrix ι ι ℂ),
    Matrix.reindex f f (Matrix.reindex e e A) = Matrix.reindex (e.trans f) (e.trans f) A
  block_associativity : ∀ (ι : Type u) (κ : Type v) (μ : Type w)
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (C : Matrix μ μ ℂ),
    Matrix.reindex (Equiv.sumAssoc ι κ μ) (Equiv.sumAssoc ι κ μ)
      (Matrix.fromBlocks (Matrix.fromBlocks A 0 0 B) 0 0 C) =
        Matrix.fromBlocks A 0 0 (Matrix.fromBlocks B 0 0 C)
  block_symmetry : ∀ (ι : Type u) (κ : Type v)
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ),
    Matrix.reindex (Equiv.sumComm ι κ) (Equiv.sumComm ι κ)
      (Matrix.fromBlocks A 0 0 B) = Matrix.fromBlocks B 0 0 A
  block_empty_right : ∀ (ι : Type u) (E : Type v) [IsEmpty E] (A : Matrix ι ι ℂ),
    Matrix.reindex (Equiv.sumEmpty ι E) (Equiv.sumEmpty ι E)
      (Matrix.fromBlocks A 0 0 (0 : Matrix E E ℂ)) = A
  block_empty_left : ∀ (E : Type u) (ι : Type v) [IsEmpty E] (A : Matrix ι ι ℂ),
    Matrix.reindex (Equiv.emptySum E ι) (Equiv.emptySum E ι)
      (Matrix.fromBlocks (0 : Matrix E E ℂ) 0 0 A) = A
  numbered_block : ∀ (m n : ℕ) (A : StableAdams.PolarDeformationRetraction.Mat m) (B : StableAdams.PolarDeformationRetraction.Mat n),
    StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum A B =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)
  numbered_gram : ∀ (m n : ℕ) (A : StableAdams.PolarDeformationRetraction.Mat m) (B : StableAdams.PolarDeformationRetraction.Mat n),
    gramSqrt (StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum A B) =
      StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum (gramSqrt A) (gramSqrt B)
  numbered_polar : ∀ (m n : ℕ) (A : StableAdams.PolarDeformationRetraction.Mat m) (B : StableAdams.PolarDeformationRetraction.Mat n),
    IsUnit A → IsUnit B →
    polarFactor (StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum A B) =
      StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum (polarFactor A) (polarFactor B)
  numbered_homotopy : ∀ (m n : ℕ) (A : StableAdams.PolarDeformationRetraction.Mat m) (B : StableAdams.PolarDeformationRetraction.Mat n),
    IsUnit A → IsUnit B → ∀ (t : StableAdams.PolarDeformationRetraction.I),
    polarHomotopy t (StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum A B) =
      StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum (polarHomotopy t A) (polarHomotopy t B)
  numbered_empty_right : ∀ (n : ℕ) (A : StableAdams.PolarDeformationRetraction.Mat n),
    Matrix.reindex (finCongr (Nat.add_zero n)) (finCongr (Nat.add_zero n))
      (StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum A (0 : StableAdams.PolarDeformationRetraction.Mat 0)) = A
  numbered_empty_left : ∀ (n : ℕ) (A : StableAdams.PolarDeformationRetraction.Mat n),
    Matrix.reindex (finCongr (Nat.zero_add n)) (finCongr (Nat.zero_add n))
      (StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum (0 : StableAdams.PolarDeformationRetraction.Mat 0) A) = A
  retraction_bridge : ∀ (n : ℕ) (d : StableAdams.PolarDeformationRetraction.PolarDeformation n)
    (a : StableAdams.PolarDeformationRetraction.MatrixUnits n), (d.retraction a : StableAdams.PolarDeformationRetraction.Mat n) = polarFactor (a : StableAdams.PolarDeformationRetraction.Mat n)
  homotopy_bridge : ∀ (n : ℕ) (d : StableAdams.PolarDeformationRetraction.PolarDeformation n)
    (a : StableAdams.PolarDeformationRetraction.MatrixUnits n) (t : StableAdams.PolarDeformationRetraction.I),
    (d.homotopy (t, a) : StableAdams.PolarDeformationRetraction.Mat n) = polarHomotopy t (a : StableAdams.PolarDeformationRetraction.Mat n)

end StableAdams.MatrixPolarDecomposition.PolarEquivariance
