module

public import StableAdams.AlgebraicTopology.KTheory.BottClass.Basic
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Complement
public import StableAdams.AlgebraicTopology.KTheory.K0.Product.ProjectionFamilyTensor
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Trivializing the tensor of a rank-one two-dimensional projection and its complement

A self-adjoint rank-one `2 × 2` projection `P` has a canonical unit vector in
`range (P ⊗ (1-P))`, formed from the entries of `P`. Its formula is polynomial
in those entries, so it varies continuously in a projection family.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open Matrix KTheory
open scoped Matrix

private def tensorLinePair (p : Matrix (Fin 2) (Fin 2) ℂ) (ij : Fin 2 × Fin 2) : ℂ :=
  if ij.1 = 0 then
    if ij.2 = 0 then -p 0 1 else p 0 0
  else if ij.2 = 0 then -p 1 1 else p 1 0

private def tensorLineVector (p : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin (2 * 2)) : ℂ :=
  tensorLinePair p (finProdFinEquiv.symm k)

@[simp] private theorem tensorLineVector_pair (p : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin 2) :
    tensorLineVector p (finProdFinEquiv (i, j)) = tensorLinePair p (i, j) := by
  simp [tensorLineVector]

private theorem rankOneTrace_det {p : Matrix (Fin 2) (Fin 2) ℂ}
    (hp : IsStarProjection p) (htr : p.trace = 1) :
    p 0 0 * p 1 1 = p 0 1 * p 1 0 := by
  have htrace : p 0 0 + p 1 1 = 1 := by
    simpa only [Matrix.trace_fin_two] using htr
  have h00 : p 0 0 * p 0 0 + p 0 1 * p 1 0 = p 0 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0)
      hp.isIdempotentElem.eq
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero] using h
  have hd : p 1 1 = 1 - p 0 0 := by linear_combination htrace
  calc
    p 0 0 * p 1 1 = p 0 0 * (1 - p 0 0) := by rw [hd]
    _ = p 0 1 * p 1 0 := by linear_combination -h00

/-- The canonical tensor vector has outer product `P ⊗ (1-P)`. -/
private theorem tensorLineVector_outer {p : Matrix (Fin 2) (Fin 2) ℂ}
    (hp : IsStarProjection p) (htr : p.trace = 1)
    (i j : Fin (2 * 2)) :
    tensorLineVector p i * star (tensorLineVector p j) =
      kron (multiplicationPairing ℂ) p (1 - p) i j := by
  have hadj : pᴴ = p := by
    rw [← Matrix.star_eq_conjTranspose]
    exact hp.isSelfAdjoint.star_eq
  have hstar (i j : Fin 2) : star (p i j) = p j i := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M j i) hadj
    simpa [Matrix.conjTranspose_apply] using h
  have htrace : p 0 0 + p 1 1 = 1 := by
    simpa only [Matrix.trace_fin_two] using htr
  have hd : p 1 1 = 1 - p 0 0 := by linear_combination htrace
  have hdet : p 0 1 * p 1 0 = p 0 0 * (1 - p 0 0) := by
    rw [← hd]
    exact (rankOneTrace_det hp htr).symm
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [tensorLineVector_pair, tensorLineVector_pair]
  rw [kron_apply, multiplicationPairing_apply]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [tensorLinePair, Matrix.sub_apply, hstar, hd] <;>
    ring_nf <;> linear_combination hdet

/-- The canonical tensor vector has squared norm one. -/
private theorem tensorLineVector_norm {p : Matrix (Fin 2) (Fin 2) ℂ}
    (hp : IsStarProjection p) (htr : p.trace = 1) :
    (∑ k : Fin (2 * 2), star (tensorLineVector p k) * tensorLineVector p k) = 1 := by
  have hadj : pᴴ = p := by
    rw [← Matrix.star_eq_conjTranspose]
    exact hp.isSelfAdjoint.star_eq
  have hstar (i j : Fin 2) : star (p i j) = p j i := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M j i) hadj
    simpa [Matrix.conjTranspose_apply] using h
  have htrace : p 0 0 + p 1 1 = 1 := by
    simpa only [Matrix.trace_fin_two] using htr
  have hd : p 1 1 = 1 - p 0 0 := by linear_combination htrace
  have hdet : p 0 1 * p 1 0 = p 0 0 * (1 - p 0 0) := by
    rw [← hd]
    exact (rankOneTrace_det hp htr).symm
  have hsum :
      (∑ k : Fin (2 * 2), star (tensorLineVector p k) * tensorLineVector p k) =
        ∑ ij : Fin 2 × Fin 2,
          star (tensorLinePair p ij) * tensorLinePair p ij := by
    apply Fintype.sum_equiv finProdFinEquiv.symm
    intro k
    rfl
  rw [hsum]
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ,
    tensorLinePair, hd]
  simp only [starRingEnd_apply, hstar]
  linear_combination 2 * hdet

/-- The canonical vector depends continuously on the sphere point. -/
private theorem continuous_bottTensorLineVector :
    Continuous (fun s : SphereTwo => tensorLineVector (bottMatrix s)) := by
  refine continuous_pi fun k => ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  have hpair (i j : Fin 2) :
      Continuous (fun s : SphereTwo => tensorLinePair (bottMatrix s) (i, j)) := by
    fin_cases i <;> fin_cases j
    · exact (continuous_bottMatrix.matrix_elem (0 : Fin 2) (1 : Fin 2)).neg
    · exact continuous_bottMatrix.matrix_elem (0 : Fin 2) (0 : Fin 2)
    · exact (continuous_bottMatrix.matrix_elem (1 : Fin 2) (1 : Fin 2)).neg
    · exact continuous_bottMatrix.matrix_elem (1 : Fin 2) (0 : Fin 2)
  have hfun :
      (fun s : SphereTwo => tensorLineVector (bottMatrix s) (finProdFinEquiv (i, j))) =
        (fun s : SphereTwo => tensorLinePair (bottMatrix s) (i, j)) := by
    funext s
    exact tensorLineVector_pair (bottMatrix s) i j
  rw [hfun]
  exact hpair i j

/-- A rank-one projection tensored with its orthogonal complement is globally
trivial for the explicit Bott family. -/
noncomputable def bottTensorComplementIso :
    ProjectionIso (bottProjection.tensor bottProjection.complement)
      (ProjectionFamily.trivial SphereTwo (Fin 1)) where
  hom s := (Matrix.of fun i (_ : Fin 1) => tensorLineVector (bottMatrix s) i)ᴴ
  continuous_hom := by
    have hcol : Continuous (fun s : SphereTwo =>
        (Matrix.of fun i (_ : Fin 1) => tensorLineVector (bottMatrix s) i :
          Matrix (Fin (2 * 2)) (Fin 1) ℂ)) := by
      refine continuous_matrix fun i j => ?_
      exact (continuous_apply i).comp continuous_bottTensorLineVector
    exact hcol.matrix_conjTranspose
  adjoint_mul s := by
    change ((Matrix.of fun i (_ : Fin 1) => tensorLineVector (bottMatrix s) i)ᴴ)ᴴ *
        (Matrix.of fun i (_ : Fin 1) => tensorLineVector (bottMatrix s) i)ᴴ =
      kron (multiplicationPairing ℂ) (bottMatrix s) (1 - bottMatrix s)
    rw [Matrix.conjTranspose_conjTranspose]
    ext i j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero] using
      tensorLineVector_outer (bottMatrix_isStarProjection s) (bottMatrix_trace s) i j
  mul_adjoint s := by
    rw [Matrix.conjTranspose_conjTranspose]
    change (Matrix.of fun i (_ : Fin 1) => tensorLineVector (bottMatrix s) i)ᴴ *
        (Matrix.of fun i (_ : Fin 1) => tensorLineVector (bottMatrix s) i) = 1
    ext i j
    fin_cases i
    fin_cases j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
      tensorLineVector_norm (bottMatrix_isStarProjection s) (bottMatrix_trace s)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
