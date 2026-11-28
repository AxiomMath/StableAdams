/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Extension.Presentation.Submersive
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The étale algebra of idempotents of a finite free algebra

Let `D` be an `R`-algebra, free with basis `b : Basis (Fin N) R D`, and let `c i k j = b.repr (b i * b k) j` be its
structure constants. The idempotents of `D` (and of its base changes) are the points of
`IdemAlg b = R[x₁, …, x_N] / (F_j)`, `F_j = ∑_{i,k} c i k j x_i x_k - x_j`: the coordinates of `x² - x` for
`x = ∑ x_i b_i`.

* `cst`, `idemRel`, `IdemAlg`, `xbar`;
* `lmat b`: left multiplication matrices, base-changed to `IdemAlg b`; `Lm b = ∑ x̄_k lmat (b_k)`;
* **`Lm_mul_self`**: `Lm * Lm = Lm` (the universal element is idempotent);
* `map_jacobi`: the Jacobian matrix of the presentation is `(2 Lm - 1)ᵀ`; the square of its
  determinant is `1` (`jacobian_sq`);
* **`etale_idemAlg`**: `IdemAlg b` is étale over `R`.
-/

noncomputable section

open MvPolynomial

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {R D : Type} [CommRing R] [CommRing D] [Algebra R D] {N : ℕ} (b : Module.Basis (Fin N) R D)

/-- Structure constants `b_i b_k = ∑_j c i k j b_j`. -/
def cst (i k j : Fin N) : R := b.repr (b i * b k) j

lemma cst_comm (i k j : Fin N) : cst b i k j = cst b k i j := by
  rw [cst, cst, mul_comm]

/-- The relations: the coordinates of `x² - x`. -/
def idemRel (j : Fin N) : MvPolynomial (Fin N) R :=
  (∑ i, ∑ k, C (cst b i k j) * X i * X k) - X j

/-- **The algebra of idempotents.** -/
abbrev IdemAlg : Type := MvPolynomial (Fin N) R ⧸ Ideal.span (Set.range (idemRel b))

/-- The coordinate functions on `IdemAlg b`. -/
abbrev xbar (k : Fin N) : IdemAlg b := Ideal.Quotient.mk _ (X k)

lemma idemRel_eq (j : Fin N) :
    (∑ i, ∑ k, algebraMap R (IdemAlg b) (cst b i k j) * xbar b i * xbar b k) = xbar b j := by
  have h : Ideal.Quotient.mk (Ideal.span (Set.range (idemRel b))) (idemRel b j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨j, rfl⟩)
  rw [idemRel, map_sub, sub_eq_zero] at h
  refine Eq.trans ?_ h
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul]
  rfl

/-- Left multiplication matrices, over `IdemAlg b`. -/
def lmat : D →ₐ[R] Matrix (Fin N) (Fin N) (IdemAlg b) :=
  (Algebra.ofId R (IdemAlg b)).mapMatrix.comp (Algebra.leftMulMatrix b)

lemma lmat_apply (x : D) (j l : Fin N) :
    lmat b x j l = algebraMap R (IdemAlg b) (b.repr (x * b l) j) := by
  change algebraMap R (IdemAlg b) (Algebra.leftMulMatrix b x j l) = _
  rw [Algebra.leftMulMatrix_eq_repr_mul]

/-- The matrix of left multiplication by the universal element. -/
def Lm : Matrix (Fin N) (Fin N) (IdemAlg b) := ∑ k, xbar b k • lmat b (b k)

lemma lmat_mul_basis (k m : Fin N) :
    lmat b (b k * b m) = ∑ j, algebraMap R (IdemAlg b) (cst b k m j) • lmat b (b j) := by
  conv_lhs => rw [← b.sum_repr (b k * b m)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, algebraMap_smul]
  rfl

lemma smul_mul_smul' {S : Type} [CommRing S] (a c : S) (M M' : Matrix (Fin N) (Fin N) S) :
    (a • M) * (c • M') = (a * c) • (M * M') := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **The universal element is idempotent.** -/
theorem Lm_mul_self : Lm b * Lm b = Lm b := by
  calc Lm b * Lm b = ∑ k, ∑ m, (xbar b k * xbar b m) • lmat b (b k * b m) := by
        rw [Lm, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
        rw [smul_mul_smul', map_mul]
    _ = ∑ k, ∑ m, ∑ j, (xbar b k * xbar b m * algebraMap R (IdemAlg b) (cst b k m j)) • lmat b (b j) := by
        simp_rw [lmat_mul_basis, Finset.smul_sum, smul_smul]
    _ = ∑ j, (∑ k, ∑ m, algebraMap R (IdemAlg b) (cst b k m j) * xbar b k * xbar b m) • lmat b (b j) := by
        simp_rw [Finset.sum_smul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
        congr 1
        ring
    _ = Lm b := by
        rw [Lm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [idemRel_eq]

lemma Lm_apply (j l : Fin N) : Lm b j l = ∑ k, xbar b k * algebraMap R (IdemAlg b) (cst b k l j) := by
  rw [Lm, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, lmat_apply, smul_eq_mul]
  rfl

/-- The pre-submersive presentation of `IdemAlg b`. -/
def idemPre : Algebra.PreSubmersivePresentation R (IdemAlg b) (Fin N) (Fin N) :=
  Algebra.PreSubmersivePresentation.naive (v := idemRel b) id Function.injective_id

lemma pderiv_idemRel_poly (l j : Fin N) :
    pderiv l (idemRel b j) = (∑ k, (C (cst b k l j) + C (cst b l k j)) * X k) -
      Pi.single (M := fun _ => MvPolynomial (Fin N) R) l 1 j := by
  classical
  have hx : ∀ i k : Fin N, pderiv l (C (cst b i k j) * X i * X k : MvPolynomial (Fin N) R) =
      (if k = l then C (cst b i k j) * X i else 0) + (if i = l then C (cst b i k j) * X k else 0) := by
    intro i k
    rw [mul_assoc, pderiv_C_mul, Derivation.leibniz, pderiv_X, pderiv_X, smul_eq_mul, smul_eq_mul,
      Pi.single_apply, Pi.single_apply]
    split_ifs <;> ring
  rw [idemRel, map_sub, pderiv_X, map_sum]
  congr 1
  simp_rw [map_sum, hx, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun i k => if i = l then C (cst b i k j) * X k else 0)]
  simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma algebraMap_idemPre (p : MvPolynomial (Fin N) R) :
    algebraMap (idemPre b).Ring (IdemAlg b) p = Ideal.Quotient.mk _ p := by
  rw [Algebra.Generators.algebraMap_apply]
  change aeval (fun i => Ideal.Quotient.mk (Ideal.span (Set.range (idemRel b))) (X i)) p = _
  have : (aeval (fun i => Ideal.Quotient.mk (Ideal.span (Set.range (idemRel b))) (X i)) :
      MvPolynomial (Fin N) R →ₐ[R] IdemAlg b) = Ideal.Quotient.mkₐ R _ := by
    ext i; rw [aeval_X]; rfl
  rw [this]; rfl

lemma map_jacobi :
    (algebraMap (idemPre b).Ring (IdemAlg b)).mapMatrix (idemPre b).jacobiMatrix = (2 • Lm b - 1).transpose := by
  ext l j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply,
    show (idemPre b).jacobiMatrix l j = pderiv l (idemRel b j) from
      Algebra.PreSubmersivePresentation.jacobiMatrix_naive id Function.injective_id _ _ l j,
    algebraMap_idemPre, Matrix.transpose_apply, pderiv_idemRel_poly, map_sub, map_sum, Matrix.sub_apply,
    Matrix.smul_apply, Lm_apply, Matrix.one_apply]
  congr 1
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_add, cst_comm b l k j, two_smul]
    change (algebraMap R (IdemAlg b) (cst b k l j) + algebraMap R (IdemAlg b) (cst b k l j)) * xbar b k = _
    ring
  · rw [Pi.single_apply]
    by_cases h : j = l
    · subst h; simp
    · simp [h]

lemma jacobian_sq : (idemPre b).jacobian * (idemPre b).jacobian = 1 := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, RingHom.map_det, map_jacobi,
    Matrix.det_transpose, ← Matrix.det_mul]
  have hsq : (2 • Lm b - 1) * (2 • Lm b - 1) = 1 := by
    have h := Lm_mul_self b
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, h]
    abel
  rw [hsq, Matrix.det_one]

/-- **The algebra of idempotents is étale.** -/
theorem etale_idemAlg : Algebra.Etale R (IdemAlg b) := by
  have hu : IsUnit (idemPre b).jacobian := IsUnit.of_mul_eq_one _ (jacobian_sq b)
  let P : Algebra.SubmersivePresentation R (IdemAlg b) (Fin N) (Fin N) :=
    { idemPre b with jacobian_isUnit := hu }
  rw [Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero]
  exact P.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
