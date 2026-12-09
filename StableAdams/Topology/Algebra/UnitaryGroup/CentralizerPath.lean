module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-!
# Paths of invertible complex matrices in a fixed centralizer

An affine complex line from `A` to `B` stays in the centralizer of `R`.
Its determinant is a nonzero polynomial, so the line can be traversed while
avoiding the finitely many singular parameters. This is the endpoint-gluing
input for finite projection families over the circle.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero

open Matrix Polynomial Set
open scoped Matrix

/-- Invertible finite complex matrices commuting with a fixed matrix. -/
abbrev InvertibleCentralizer {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) :=
  {A : Matrix (Fin n) (Fin n) ℂ // IsUnit A.det ∧ A * R = R * A}

/-- Any two invertible complex matrices in the centralizer of the same
finite matrix are joined by a path in that centralizer. -/
theorem invertibleCentralizer_joined {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ)
    (A B : InvertibleCentralizer R) : Joined A B := by
  let D : Matrix (Fin n) (Fin n) ℂ := B.1 - A.1
  let M : Matrix (Fin n) (Fin n) ℂ[X] :=
    (X : ℂ[X]) • D.map C + A.1.map C
  let p : ℂ[X] := M.det
  have hp_eval (z : ℂ) : p.eval z = (A.1 + z • D).det := by
    have hmap : (evalRingHom z).mapMatrix M = A.1 + z • D := by
      ext i j
      simp [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    change (evalRingHom z) p = _
    rw [RingHom.map_det, hmap]
  have hp0 : p.eval 0 = A.1.det := by
    rw [hp_eval]
    simp
  have hp_ne : p ≠ 0 := by
    intro hp
    have hA : A.1.det ≠ 0 := isUnit_iff_ne_zero.mp A.2.1
    exact hA (by simpa [hp] using hp0.symm)
  let S : Set ℂ := {z | p.eval z = 0}
  have hS_fin : S.Finite := by
    apply Set.Finite.subset (p.roots.toFinset.finite_toSet)
    intro z hz
    change p.eval z = 0 at hz
    simp [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot, hz]
  have hpc : IsPathConnected Sᶜ :=
    hS_fin.countable.isPathConnected_compl_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)
  have h0 : (0 : ℂ) ∈ Sᶜ := by
    change p.eval 0 ≠ 0
    rw [hp0]
    exact isUnit_iff_ne_zero.mp A.2.1
  have h1 : (1 : ℂ) ∈ Sᶜ := by
    change p.eval 1 ≠ 0
    rw [hp_eval]
    simpa [D] using (isUnit_iff_ne_zero.mp B.2.1)
  obtain ⟨γ, hγ_mem⟩ := hpc.joinedIn 0 h0 1 h1
  have hDcomm : D * R = R * D := by
    change (B.1 - A.1) * R = R * (B.1 - A.1)
    rw [sub_mul, mul_sub, B.2.2, A.2.2]
  have hcomm (z : ℂ) : (A.1 + z • D) * R = R * (A.1 + z • D) := by
    calc
      (A.1 + z • D) * R = A.1 * R + z • (D * R) := by
        rw [add_mul, smul_mul_assoc]
      _ = R * A.1 + z • (R * D) := by rw [A.2.2, hDcomm]
      _ = R * (A.1 + z • D) := by rw [mul_add, mul_smul_comm]
  let F : unitInterval → InvertibleCentralizer R := fun t =>
    ⟨A.1 + γ t • D,
      ⟨isUnit_iff_ne_zero.mpr (by
          have ht := hγ_mem t
          change p.eval (γ t) ≠ 0 at ht
          rwa [hp_eval] at ht), hcomm (γ t)⟩⟩
  have hF : Continuous F := by
    exact Continuous.subtype_mk
      (continuous_const.add (γ.continuous.smul continuous_const)) _
  refine ⟨Path.mk ⟨F, hF⟩ ?_ ?_⟩
  · apply Subtype.ext
    change A.1 + γ 0 • D = A.1
    rw [γ.source]
    simp
  · apply Subtype.ext
    change A.1 + γ 1 • D = B.1
    rw [γ.target]
    simp [D]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero
