module

public import StableAdams.AlgebraicTopology.KTheory.K0.Product.InternalProduct
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Ring laws for the projection-cycle K₀ product

The internal product was constructed as a bilinear operation on the
Grothendieck group of continuous projection cycles. Finite matrix reindexing
shows that it is associative and commutative, with the rank-one full
projection as its unit. These laws do not compute any sphere or cone K-ring.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

open Matrix
open scoped Matrix

section MatrixLaws

variable {A : Type*} [CommSemiring A] [StarRing A]

private def finProductSwap (m n : ℕ) : Fin (m * n) ≃ Fin (n * m) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin m) (Fin n)).trans finProdFinEquiv)

private theorem finProductSwap_apply {m n : ℕ} (i : Fin m) (j : Fin n) :
    finProductSwap m n (finProdFinEquiv (i, j)) = finProdFinEquiv (j, i) := by
  simp [finProductSwap]

private theorem kron_mul_comm {m n : ℕ}
    (p : Matrix (Fin m) (Fin m) A) (q : Matrix (Fin n) (Fin n) A) :
    (kron (multiplicationPairing A) p q).submatrix
        (finProductSwap n m) (finProductSwap n m) =
      kron (multiplicationPairing A) q p := by
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Matrix.submatrix_apply, finProductSwap_apply, kron_apply,
    multiplicationPairing_apply]
  exact mul_comm _ _

private theorem finProductAssoc_apply {m n r : ℕ}
    (i : Fin m) (j : Fin n) (k : Fin r) :
    (finCongr (Nat.mul_assoc m n r)).symm
        (finProdFinEquiv (i, finProdFinEquiv (j, k))) =
      finProdFinEquiv (finProdFinEquiv (i, j), k) := by
  apply Fin.ext
  simp only [finCongr_symm_apply_coe, finProdFinEquiv_apply_val]
  ring

private theorem kron_mul_assoc {m n r : ℕ}
    (p : Matrix (Fin m) (Fin m) A)
    (q : Matrix (Fin n) (Fin n) A)
    (t : Matrix (Fin r) (Fin r) A) :
    (kron (multiplicationPairing A) (kron (multiplicationPairing A) p q) t).submatrix
        (finCongr (Nat.mul_assoc m n r)).symm
        (finCongr (Nat.mul_assoc m n r)).symm =
      kron (multiplicationPairing A) p (kron (multiplicationPairing A) q t) := by
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨i₂₁, i₂₂⟩, rfl⟩ := finProdFinEquiv.surjective i₂
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨j₂₁, j₂₂⟩, rfl⟩ := finProdFinEquiv.surjective j₂
  simp only [Matrix.submatrix_apply, finProductAssoc_apply, kron_apply,
    multiplicationPairing_apply]
  exact mul_assoc _ _ _

private theorem finProductOneLeft_apply {n : ℕ} (i : Fin n) :
    (finCongr (Nat.one_mul n)).symm i = finProdFinEquiv ((0 : Fin 1), i) := by
  apply Fin.ext
  simp only [finCongr_symm_apply_coe, finProdFinEquiv_apply_val]
  simp

private theorem finProductOneRight_apply {n : ℕ} (i : Fin n) :
    (finCongr (Nat.mul_one n)).symm i = finProdFinEquiv (i, (0 : Fin 1)) := by
  apply Fin.ext
  simp only [finCongr_symm_apply_coe, finProdFinEquiv_apply_val]
  simp

private theorem kron_mul_one_left {n : ℕ} (p : Matrix (Fin n) (Fin n) A) :
    (kron (multiplicationPairing A) (1 : Matrix (Fin 1) (Fin 1) A) p).submatrix
        (finCongr (Nat.one_mul n)).symm (finCongr (Nat.one_mul n)).symm = p := by
  ext i j
  rw [Matrix.submatrix_apply, finProductOneLeft_apply, finProductOneLeft_apply, kron_apply]
  simp [multiplicationPairing_apply]

private theorem kron_mul_one_right {n : ℕ} (p : Matrix (Fin n) (Fin n) A) :
    (kron (multiplicationPairing A) p (1 : Matrix (Fin 1) (Fin 1) A)).submatrix
        (finCongr (Nat.mul_one n)).symm (finCongr (Nat.mul_one n)).symm = p := by
  ext i j
  rw [Matrix.submatrix_apply, finProductOneRight_apply, finProductOneRight_apply, kron_apply]
  simp [multiplicationPairing_apply]

private theorem cycle_product_comm (x y : Cycle A) :
    Cycle.Rel (Cycle.extProd (multiplicationPairing A) x y)
      (Cycle.extProd (multiplicationPairing A) y x) := by
  obtain ⟨m, p, hp⟩ := x
  obtain ⟨n, q, hq⟩ := y
  exact Cycle.rel_reindex_eq
    (isStarProjection_kron (multiplicationPairing A) hp hq)
    (isStarProjection_kron (multiplicationPairing A) hq hp)
    (finProductSwap n m) (kron_mul_comm p q)

private theorem cycle_product_assoc (x y z : Cycle A) :
    Cycle.Rel (Cycle.extProd (multiplicationPairing A)
        (Cycle.extProd (multiplicationPairing A) x y) z)
      (Cycle.extProd (multiplicationPairing A) x
        (Cycle.extProd (multiplicationPairing A) y z)) := by
  obtain ⟨m, p, hp⟩ := x
  obtain ⟨n, q, hq⟩ := y
  obtain ⟨r, t, ht⟩ := z
  exact Cycle.rel_reindex_eq
    (isStarProjection_kron (multiplicationPairing A)
      (isStarProjection_kron (multiplicationPairing A) hp hq) ht)
    (isStarProjection_kron (multiplicationPairing A) hp
      (isStarProjection_kron (multiplicationPairing A) hq ht))
    (finCongr (Nat.mul_assoc m n r)).symm (kron_mul_assoc p q t)

private theorem cycle_product_one_left (x : Cycle A) :
    Cycle.Rel (Cycle.extProd (multiplicationPairing A) Cycle.one x) x := by
  obtain ⟨n, p, hp⟩ := x
  exact Cycle.rel_reindex_eq
    (isStarProjection_kron (multiplicationPairing A) (IsStarProjection.one _) hp)
    hp (finCongr (Nat.one_mul n)).symm (kron_mul_one_left p)

private theorem cycle_product_one_right (x : Cycle A) :
    Cycle.Rel (Cycle.extProd (multiplicationPairing A) x Cycle.one) x := by
  obtain ⟨n, p, hp⟩ := x
  exact Cycle.rel_reindex_eq
    (isStarProjection_kron (multiplicationPairing A) hp (IsStarProjection.one _))
    hp (finCongr (Nat.mul_one n)).symm (kron_mul_one_right p)

end MatrixLaws

section KZeroRing

variable (X : Type*) [TopologicalSpace X]

/-- The internal projection-cycle K₀ product is commutative. -/
theorem KZeroSpace.product_comm (a b : KZeroSpace X) :
    KZeroSpace.product X a b = KZeroSpace.product X b a := by
  let μ := KZeroSpace.product X
  have h : μ = μ.flip := by
    apply KZero.hom_ext
    intro x
    apply KZero.hom_ext
    intro y
    change μ (KZero.mk x) (KZero.mk y) = μ (KZero.mk y) (KZero.mk x)
    rw [KZeroSpace.product_mk, KZeroSpace.product_mk]
    exact KZero.mk_eq_mk_of_rel (cycle_product_comm x y)
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

/-- The internal projection-cycle K₀ product is associative. -/
theorem KZeroSpace.product_assoc (a b c : KZeroSpace X) :
    KZeroSpace.product X (KZeroSpace.product X a b) c =
      KZeroSpace.product X a (KZeroSpace.product X b c) := by
  let μ := KZeroSpace.product X
  have hxy (x y : Cycle C(X, ℂ)) :
      μ (μ (KZero.mk x) (KZero.mk y)) =
        (μ (KZero.mk x)).comp (μ (KZero.mk y)) := by
    apply KZero.hom_ext
    intro z
    change μ (μ (KZero.mk x) (KZero.mk y)) (KZero.mk z) =
      μ (KZero.mk x) (μ (KZero.mk y) (KZero.mk z))
    rw [KZeroSpace.product_mk, KZeroSpace.product_mk,
      KZeroSpace.product_mk, KZeroSpace.product_mk]
    exact KZero.mk_eq_mk_of_rel (cycle_product_assoc x y z)
  have hx (x : Cycle C(X, ℂ)) :
      μ.comp (μ (KZero.mk x)) =
        (AddMonoidHom.compHom (μ (KZero.mk x))).comp μ := by
    apply KZero.hom_ext
    intro y
    change μ (μ (KZero.mk x) (KZero.mk y)) =
      (μ (KZero.mk x)).comp (μ (KZero.mk y))
    exact hxy x y
  have hb (b : KZeroSpace X) :
      μ.comp (μ.flip b) = (AddMonoidHom.compHom' (μ b)).comp μ := by
    apply KZero.hom_ext
    intro x
    change μ (μ (KZero.mk x) b) =
      (μ (KZero.mk x)).comp (μ b)
    exact DFunLike.congr_fun (hx x) b
  have h := DFunLike.congr_fun (DFunLike.congr_fun (hb b) a) c
  change μ (μ a b) c = μ a (μ b c) at h
  exact h

/-- The rank-one full projection is a left unit for the internal product. -/
theorem KZeroSpace.product_unitClass_left (a : KZeroSpace X) :
    KZeroSpace.product X (KZero.unitClass C(X, ℂ)) a = a := by
  let μ := KZeroSpace.product X
  have h : μ (KZero.unitClass C(X, ℂ)) = AddMonoidHom.id (KZeroSpace X) := by
    apply KZero.hom_ext
    intro x
    change μ (KZero.mk Cycle.one) (KZero.mk x) = KZero.mk x
    rw [KZeroSpace.product_mk]
    exact KZero.mk_eq_mk_of_rel (cycle_product_one_left x)
  exact DFunLike.congr_fun h a

/-- The rank-one full projection is a right unit for the internal product. -/
theorem KZeroSpace.product_unitClass_right (a : KZeroSpace X) :
    KZeroSpace.product X a (KZero.unitClass C(X, ℂ)) = a := by
  let μ := KZeroSpace.product X
  have h : μ.flip (KZero.unitClass C(X, ℂ)) = AddMonoidHom.id (KZeroSpace X) := by
    apply KZero.hom_ext
    intro x
    change μ (KZero.mk x) (KZero.mk Cycle.one) = KZero.mk x
    rw [KZeroSpace.product_mk]
    exact KZero.mk_eq_mk_of_rel (cycle_product_one_right x)
  exact DFunLike.congr_fun h a

end KZeroRing

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
