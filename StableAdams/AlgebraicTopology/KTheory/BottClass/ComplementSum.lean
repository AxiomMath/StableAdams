module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Complement
public import StableAdams.AlgebraicTopology.KTheory.BottClass.Basic
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Lemmas
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.BottClass.PointEvaluation
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Additive identities for the explicit Bott projection

The Bott projection and its orthogonal complement add to the full rank-two
class. The latter is twice the unit class in the projection-cycle K₀ group.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open Matrix KTheory
open scoped Matrix

/-- The constant rank-one line is the unit of projection-cycle K₀ multiplication. -/
theorem trivialLine_toKZero_eq_unit :
    (ProjectionFamily.trivial SphereTwo (Fin 1)).toKZero =
      KZero.unitClass C(SphereTwo, ℂ) := by
  rw [← constant_unitClass_eq_trivialLine]
  exact KZero.map_unitClass (constantCoeffHom SphereTwo) (by ext; rfl)

private theorem trivialTwo_section_eq_one :
    (ProjectionFamily.trivial SphereTwo (Fin 2)).toMatrixSection = 1 := by
  ext i j s
  change (1 : Matrix (Fin 2) (Fin 2) ℂ) i j =
    ((1 : Matrix (Fin 2) (Fin 2) C(SphereTwo, ℂ)) i j) s
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private theorem blockSum_one_one :
    blockSum (1 : Matrix (Fin 1) (Fin 1) C(SphereTwo, ℂ))
      (1 : Matrix (Fin 1) (Fin 1) C(SphereTwo, ℂ)) =
        (1 : Matrix (Fin 2) (Fin 2) C(SphereTwo, ℂ)) := by
  simp [blockSum, Matrix.fromBlocks_one]

/-- The full rank-two trivial class is the sum of two unit classes. -/
theorem trivialTwo_toKZero_eq_two_unit :
    (ProjectionFamily.trivial SphereTwo (Fin 2)).toKZero =
      KZero.unitClass C(SphereTwo, ℂ) + KZero.unitClass C(SphereTwo, ℂ) := by
  change KZero.mk (ProjectionFamily.trivial SphereTwo (Fin 2)).toCycle =
    KZero.mk Cycle.one + KZero.mk Cycle.one
  rw [← KZero.mk_add]
  congr 1
  apply Cycle.eq_of_proj_eq
  exact trivialTwo_section_eq_one.trans blockSum_one_one.symm

private theorem bottComplement_section :
    bottProjection.complement.toMatrixSection =
      1 - bottProjection.toMatrixSection := by
  ext i j s
  change (1 - bottProjection s) i j =
    ((1 : Matrix (Fin 2) (Fin 2) C(SphereTwo, ℂ)) i j) s - bottProjection s i j
  rw [Matrix.sub_apply]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- The Bott line plus its orthogonal complement is the rank-two trivial class. -/
theorem bottKZero_add_complement :
    bottKZero + bottProjection.complement.toKZero =
      (ProjectionFamily.trivial SphereTwo (Fin 2)).toKZero := by
  let P := bottProjection.toMatrixSection
  have hp : IsStarProjection P := bottProjection.isStarProjection_toMatrixSection
  have hc : IsStarProjection (1 - P) := hp.one_sub
  have horth : P * (1 - P) = 0 := hp.mul_one_sub_self
  have hcompCycle : bottProjection.complement.toCycle =
      (⟨2, 1 - P, hc⟩ : KTheory.Cycle C(SphereTwo, ℂ)) := by
    apply Cycle.eq_of_proj_eq
    exact bottComplement_section
  have hsum : P + (1 - P) = (1 : Matrix (Fin 2) (Fin 2) C(SphereTwo, ℂ)) := by
    abel
  calc
    bottKZero + bottProjection.complement.toKZero =
        KZero.mk (⟨2, P, hp⟩ : KTheory.Cycle C(SphereTwo, ℂ)) +
          KZero.mk (⟨2, 1 - P, hc⟩ : KTheory.Cycle C(SphereTwo, ℂ)) := by
            change KZero.mk bottProjection.toCycle +
              KZero.mk bottProjection.complement.toCycle = _
            rw [hcompCycle]
            rfl
    _ = KZero.mk (⟨2, P + (1 - P), hp.add hc horth⟩ : KTheory.Cycle C(SphereTwo, ℂ)) :=
      (KZero.mk_add_of_mul_eq_zero hp hc horth).symm
    _ = (ProjectionFamily.trivial SphereTwo (Fin 2)).toKZero := by
      congr 1
      apply Cycle.eq_of_proj_eq
      rw [hsum]
      exact trivialTwo_section_eq_one.symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
