module

public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Functoriality
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.RectangularEquiv
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Projection-cycle K₀ interface

Adapted from SauersML/group-approximation@f541c13486b24a4986380f16f97e6b61ee4da55f,
GroupApproximation/KTheory/K0Basic.lean (SHA256 20eb13760816990cfc5a692f8ec8dcbbbd44f13c4185aecdf2e2adbe2fe72a20), Apache License 2.0.
This module strengthens the algebraic projection-cycle K₀ interface. It does
not supply Bott periodicity, Adams operations, or a cone K-ring computation.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

open scoped Matrix

namespace VMonoid

variable {A : Type*} [NonUnitalSemiring A] [StarRing A]

theorem mk_surjective : Function.Surjective (mk : Cycle A → VMonoid A) :=
  fun a => Quotient.exists_rep a

end VMonoid

namespace KZero

variable {A : Type*} [NonUnitalSemiring A] [StarRing A]

theorem mk_eq_mk_of_rel {x y : Cycle A} (h : Cycle.Rel x y) : mk x = mk y := by
  show Algebra.GrothendieckAddGroup.of (VMonoid.mk x) =
    Algebra.GrothendieckAddGroup.of (VMonoid.mk y)
  rw [VMonoid.mk_eq_mk_of_rel h]

/-- A homomorphism out of `K₀(A)` is determined by its values on classes of projections. -/
theorem hom_ext {G : Type*} [AddCommGroup G] {f g : KZero A →+ G}
    (h : ∀ x : Cycle A, f (mk x) = g (mk x)) : f = g := by
  apply Algebra.GrothendieckAddGroup.lift.symm.injective
  ext a
  obtain ⟨x, rfl⟩ := VMonoid.mk_surjective a
  exact h x

end KZero

namespace Cycle

variable {A B C : Type*} [NonUnitalSemiring A] [StarRing A] [NonUnitalSemiring B] [StarRing B]
  [NonUnitalSemiring C] [StarRing C]

@[simp] theorem map_id (x : Cycle A) : x.map (NonUnitalStarRingHom.id A) = x := by
  cases x; rfl

theorem map_comp (g : B →⋆ₙ+* C) (f : A →⋆ₙ+* B) (x : Cycle A) :
    x.map (g.comp f) = (x.map f).map g := by
  cases x; rfl

end Cycle

namespace KZero

variable {A B C : Type*} [NonUnitalSemiring A] [StarRing A] [NonUnitalSemiring B] [StarRing B]
  [NonUnitalSemiring C] [StarRing C]

/-- `K₀` sends the identity to the identity. -/
theorem map_id : map (NonUnitalStarRingHom.id A) = AddMonoidHom.id (KZero A) :=
  hom_ext fun x => by rw [map_mk, Cycle.map_id, AddMonoidHom.id_apply]

/-- `K₀` sends composites to composites. -/
theorem map_comp (g : B →⋆ₙ+* C) (f : A →⋆ₙ+* B) :
    map (g.comp f) = (map g).comp (map f) :=
  hom_ext fun x => by simp only [AddMonoidHom.comp_apply, map_mk, Cycle.map_comp]

end KZero

section RowsCols

variable {A : Type*} [NonUnitalSemiring A]

theorem fromRows_mul_fromCols_of_nonUnital {l₁ l₂ o o₁ o₂ : Type*} [Fintype o]
    (v₁ : Matrix l₁ o A) (v₂ : Matrix l₂ o A) (w₁ : Matrix o o₁ A) (w₂ : Matrix o o₂ A) :
    Matrix.fromRows v₁ v₂ * Matrix.fromCols w₁ w₂ =
      Matrix.fromBlocks (v₁ * w₁) (v₁ * w₂) (v₂ * w₁) (v₂ * w₂) := by
  ext (_ | _) (_ | _) <;> simp [Matrix.mul_apply]

theorem fromCols_mul_fromRows_of_nonUnital {l o o₁ o₂ : Type*} [Fintype o₁] [Fintype o₂]
    (v₁ : Matrix l o₁ A) (v₂ : Matrix l o₂ A) (w₁ : Matrix o₁ o A) (w₂ : Matrix o₂ o A) :
    Matrix.fromCols v₁ v₂ * Matrix.fromRows w₁ w₂ = v₁ * w₁ + v₂ * w₂ := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

end RowsCols

namespace Cycle

variable {A : Type*} [NonUnitalSemiring A] [StarRing A]

/-- The block sum of two orthogonal projections is equivalent to their sum. -/
theorem rectMvN_add_of_mul_eq_zero {n : ℕ} {p q : Matrix (Fin n) (Fin n) A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p * q = 0) :
    RectMvN (⟨n, p, hp⟩ + ⟨n, q, hq⟩) ⟨n, p + q, hp.add hq hpq⟩ := by
  have hqp : q * p = 0 := by
    have h := congrArg Matrix.conjTranspose hpq
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, ← Matrix.star_eq_conjTranspose,
      ← Matrix.star_eq_conjTranspose, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] at h
  refine ⟨(Matrix.fromCols p q).submatrix id finSumFinEquiv.symm, ?_, ?_⟩
  · show ((Matrix.fromCols p q).submatrix id finSumFinEquiv.symm)ᴴ *
        (Matrix.fromCols p q).submatrix id finSumFinEquiv.symm =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p 0 0 q)
    rw [Matrix.conjTranspose_submatrix,
      ← Matrix.submatrix_mul (Matrix.fromCols p q)ᴴ (Matrix.fromCols p q)
        finSumFinEquiv.symm id finSumFinEquiv.symm Function.bijective_id,
      Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul_fromCols_of_nonUnital, ← Matrix.star_eq_conjTranspose,
      ← Matrix.star_eq_conjTranspose, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq,
      hp.isIdempotentElem.eq, hq.isIdempotentElem.eq, hpq, hqp, Matrix.reindex_apply]
  · show (Matrix.fromCols p q).submatrix id finSumFinEquiv.symm *
        ((Matrix.fromCols p q).submatrix id finSumFinEquiv.symm)ᴴ = p + q
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromCols_mul_fromRows_of_nonUnital, ← Matrix.star_eq_conjTranspose,
      ← Matrix.star_eq_conjTranspose, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq,
      hp.isIdempotentElem.eq, hq.isIdempotentElem.eq, Matrix.submatrix_id_id]

end Cycle

namespace KZero

variable {A : Type*} [NonUnitalSemiring A] [StarRing A]

/-- **Orthogonal additivity**: `[p + q] = [p] + [q]` when `p * q = 0`. -/
theorem mk_add_of_mul_eq_zero {n : ℕ} {p q : Matrix (Fin n) (Fin n) A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p * q = 0) :
    mk (⟨n, p + q, hp.add hq hpq⟩ : Cycle A) = mk ⟨n, p, hp⟩ + mk ⟨n, q, hq⟩ := by
  rw [← mk_add]
  exact mk_eq_mk_of_rel (Cycle.rel_of_rectMvN (Cycle.rectMvN_add_of_mul_eq_zero hp hq hpq).symm)

/-- A zero projection of any size has class zero. -/
theorem mk_zero_proj (n : ℕ) : mk (⟨n, 0, IsStarProjection.zero _⟩ : Cycle A) = 0 := by
  rw [mk_eq_mk_of_rel (Cycle.rel_zero_proj n), mk_zero]

end KZero

section Unital

variable {A B : Type*} [Semiring A] [StarRing A] [Semiring B] [StarRing B]

/-- The unit cycle: the `1 × 1` identity matrix. -/
def Cycle.one : Cycle A := ⟨1, 1, IsStarProjection.one _⟩

theorem Cycle.map_one (f : A →⋆ₙ+* B) (hf : f 1 = 1) : (Cycle.one : Cycle A).map f = Cycle.one := by
  show (⟨1, (1 : Matrix (Fin 1) (Fin 1) A).map f, _⟩ : Cycle B) = ⟨1, 1, IsStarProjection.one _⟩
  exact Cycle.eq_of_proj_eq (Matrix.map_one _ (_root_.map_zero f) hf)

variable (A) in
/-- **The unit class** `[1] ∈ K₀(A)`. -/
def KZero.unitClass : KZero A := KZero.mk Cycle.one

/-- A unital `*`-homomorphism preserves the unit class. -/
theorem KZero.map_unitClass (f : A →⋆ₙ+* B) (hf : f 1 = 1) :
    KZero.map f (KZero.unitClass A) = KZero.unitClass B := by
  show KZero.map f (KZero.mk Cycle.one) = KZero.mk Cycle.one
  rw [KZero.map_mk, Cycle.map_one f hf]

end Unital

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
