module

public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Projection-cycle K₀ interface

Adapted from SauersML/group-approximation@f541c13486b24a4986380f16f97e6b61ee4da55f,
GroupApproximation/KTheory/K0Trace.lean (SHA256 bb058215d663c3e3be4206f728d5b22beed0606bf88b1ba0542d21717e5b9588), Apache License 2.0.
This module strengthens the algebraic projection-cycle K₀ interface. It does
not supply Bott periodicity, Adams operations, or a cone K-ring computation.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

open scoped Matrix

/-- The trace of a block sum is the sum of the traces. -/
theorem blockSum_trace {R : Type*} [AddCommMonoid R] {m n : ℕ} (p : Matrix (Fin m) (Fin m) R)
    (q : Matrix (Fin n) (Fin n) R) : (blockSum p q).trace = p.trace + q.trace := by
  show ∑ i, blockSum p q i i = ∑ i, p i i + ∑ i, q i i
  rw [Fin.sum_univ_add]
  simp only [blockSum_apply_castAdd_castAdd, blockSum_apply_natAdd_natAdd]

namespace Cycle

variable {R : Type*} [CommSemiring R] [StarRing R]

/-- Rectangularly Murray–von Neumann equivalent projections have equal traces. -/
theorem trace_eq_of_rectMvN {x y : Cycle R} (h : RectMvN x y) : x.proj.trace = y.proj.trace := by
  obtain ⟨v, hv₁, hv₂⟩ := h
  rw [← hv₁, ← hv₂, Matrix.trace_mul_comm]

/-- Stably isomorphic projections have equal traces. -/
theorem trace_eq_of_rel {x y : Cycle R} (h : Rel x y) : x.proj.trace = y.proj.trace :=
  trace_eq_of_rectMvN (rel_iff_rectMvN.mp h)

theorem trace_proj_add (x y : Cycle R) : (x + y).proj.trace = x.proj.trace + y.proj.trace :=
  blockSum_trace x.proj y.proj

end Cycle

namespace VMonoid

variable {R : Type*} [CommSemiring R] [StarRing R]

/-- The trace on stable isomorphism classes of projections. -/
def trace : VMonoid R →+ R where
  toFun := Quotient.lift (fun x : Cycle R => x.proj.trace) fun _ _ h => Cycle.trace_eq_of_rel h
  map_zero' := by
    show Matrix.trace (0 : Matrix (Fin 0) (Fin 0) R) = 0
    simp
  map_add' a b := Quotient.inductionOn₂ a b fun x y => Cycle.trace_proj_add x y

@[simp] theorem trace_mk (x : Cycle R) : trace (mk x) = x.proj.trace := rfl

end VMonoid

namespace KZero

section Trace

variable {R : Type*} [CommRing R] [StarRing R]

/-- **The trace on `K₀`**: `trace [p] = tr p`. -/
noncomputable def trace : KZero R →+ R :=
  Algebra.GrothendieckAddGroup.lift VMonoid.trace

@[simp] theorem trace_mk (x : Cycle R) : trace (mk x) = x.proj.trace :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply VMonoid.trace)
    (VMonoid.mk x)

theorem trace_unitClass : trace (unitClass R) = 1 := by
  show trace (mk Cycle.one) = 1
  rw [trace_mk]
  show Matrix.trace (1 : Matrix (Fin 1) (Fin 1) R) = 1
  simp

theorem trace_zsmul_unitClass (k : ℤ) : trace (k • unitClass R) = k := by
  rw [map_zsmul, trace_unitClass, Int.smul_one_eq_cast]

/-- In characteristic zero the multiples of `[1]` are pairwise distinct. -/
theorem zsmul_unitClass_injective [CharZero R] :
    Function.Injective fun k : ℤ => k • unitClass R := fun a b h =>
  Int.cast_injective (α := R) <| by
    simpa only [trace_zsmul_unitClass] using congrArg trace h

end Trace

section Generation

variable {A : Type*} [NonUnitalSemiring A] [StarRing A]

/-- An additive subgroup of `K₀(A)` containing the class of every projection is everything. -/
theorem mem_of_forall_mk_mem {S : AddSubgroup (KZero A)} (h : ∀ x : Cycle A, mk x ∈ S)
    (y : KZero A) : y ∈ S := by
  have hq : (QuotientAddGroup.mk' S : KZero A →+ KZero A ⧸ S) = 0 :=
    hom_ext fun x => (QuotientAddGroup.eq_zero_iff (N := S) (mk x)).mpr (h x)
  exact (QuotientAddGroup.eq_zero_iff (N := S) y).mp (DFunLike.congr_fun hq y)

end Generation

end KZero

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
