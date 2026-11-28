/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.RingTheory.Henselian.IdempotentAlgebra
public import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.NNReal.Defs
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Lemma
import StableAdams.RingTheory.Henselian.EtaleSectionPointed

@[expose] public section

/-!
# Lifting idempotents in finite free algebras over henselian local rings

Let `R` be a henselian local ring and `D` an `R`-algebra free with basis `b`. If `c ∈ D` is idempotent modulo the
maximal ideal (every coordinate of `c² - c` lies in `𝔪`), there is an idempotent `e ∈ D` with the same residue
coordinates as `c`.

* `ofCoords`, `repr_ofCoords`: elements from coordinates;
* **`repr_sq_ofCoords`**: the coordinates of `z²` are the quadratic forms of the relations of `IdemAlg b`;
* `eval_idemRel`: the relations evaluated at the coordinates of `z` are the coordinates of `z² - z`;
* **`exists_idempotent_lift`**: the lifting of idempotents (`IdemAlg b` is étale and has an `R`-point
  reducing to the residue point of `c`, `exists_algHom_lift_of_henselian`).
-/

noncomputable section

open MvPolynomial IsLocalRing

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {R D : Type} [CommRing R] [CommRing D] [Algebra R D] {N : ℕ} (b : Module.Basis (Fin N) R D)

/-- The element with coordinates `a`. -/
def ofCoords (a : Fin N → R) : D := ∑ i, a i • b i

lemma repr_ofCoords (a : Fin N → R) (j : Fin N) : b.repr (ofCoords b a) j = a j := by
  rw [ofCoords, map_sum]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
    Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ j (fun i => a i)]
  simp

lemma ofCoords_repr (z : D) : ofCoords b (fun i => b.repr z i) = z := by
  rw [ofCoords]
  exact b.sum_repr z

/-- **Coordinates of a square.** -/
theorem repr_sq_ofCoords (a : Fin N → R) (j : Fin N) :
    b.repr (ofCoords b a * ofCoords b a) j = ∑ i, ∑ k, cst b i k j * a i * a k := by
  rw [ofCoords, Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [cst]
  ring

lemma eval_idemRel (a : Fin N → R) (j : Fin N) :
    eval a (idemRel b j) = b.repr (ofCoords b a * ofCoords b a - ofCoords b a) j := by
  rw [idemRel, map_sub, map_sum, eval_X, map_sub, Finsupp.sub_apply, repr_sq_ofCoords, repr_ofCoords]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [eval_X, eval_C]

variable [HenselianLocalRing R]

/-- **Idempotents lift in finite free algebras over henselian local rings.** -/
theorem exists_idempotent_lift (c : D) (hc : ∀ j, b.repr (c * c - c) j ∈ maximalIdeal R) :
    ∃ e : D, e * e = e ∧ ∀ i, residue R (b.repr e i) = residue R (b.repr c i) := by
  have : Algebra.Etale R (IdemAlg b) := etale_idemAlg b
  let a₀ : Fin N → ResidueField R := fun i => residue R (b.repr c i)
  have hker : ∀ p ∈ Ideal.span (Set.range (idemRel b)),
      aeval (R := R) a₀ p = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨j, rfl⟩
      have h1 : aeval (R := R) a₀ (idemRel b j) = residue R (eval (fun i => b.repr c i) (idemRel b j)) := by
        rw [show a₀ = algebraMap R (ResidueField R) ∘ fun i => b.repr c i from rfl, aeval_algebraMap_apply]
        rfl
      rw [h1, eval_idemRel, ofCoords_repr, residue_eq_zero_iff]
      exact hc j
    · exact map_zero _
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro r x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]
  let φ : IdemAlg b →ₐ[R] ResidueField R := Ideal.Quotient.liftₐ _ (aeval a₀) hker
  obtain ⟨ψ, hψ⟩ := Algebra.Etale.exists_algHom_lift_of_henselian φ
  let a : Fin N → R := fun i => ψ (xbar b i)
  refine ⟨ofCoords b a, ?_, fun i => ?_⟩
  · have hz : ∀ j, b.repr (ofCoords b a * ofCoords b a - ofCoords b a) j = 0 := by
      intro j
      rw [← eval_idemRel]
      have : ψ (Ideal.Quotient.mk _ (idemRel b j)) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self j)), map_zero]
      rw [← this]
      change eval a (idemRel b j) = (ψ.comp (Ideal.Quotient.mkₐ R _)) (idemRel b j)
      rw [show ψ.comp (Ideal.Quotient.mkₐ R (Ideal.span (Set.range (idemRel b)))) = aeval a by
        ext i; rw [aeval_X]; rfl]
      rfl
    have hzero : ofCoords b a * ofCoords b a - ofCoords b a = 0 :=
      b.repr.injective (Finsupp.ext fun j => by rw [hz j, map_zero, Finsupp.zero_apply])
    exact sub_eq_zero.1 hzero
  · rw [repr_ofCoords]
    have := congrArg (fun χ : IdemAlg b →ₐ[R] ResidueField R => χ (xbar b i)) hψ
    exact this.trans (by change aeval a₀ (X i) = _; rw [aeval_X])

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
