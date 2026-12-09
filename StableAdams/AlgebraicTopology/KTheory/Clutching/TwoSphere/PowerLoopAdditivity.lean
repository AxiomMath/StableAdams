module

public import StableAdams.Topology.Algebra.UnitaryGroup.Loop.DeterminantWinding
public import StableAdams.AlgebraicTopology.KTheory.BottClass.PointEvaluation
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.LoopProjectionFrames
public import StableAdams.Topology.Algebra.UnitaryGroup.DeterminantSection
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.PullbackSplitting
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.ZeroPadded
import StableAdams.AlgebraicTopology.KTheory.K0.Space.Contractible
import StableAdams.Topology.Algebra.SpecialUnitaryGroup.SU2LoopNullhomotopy
import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.LoopDifferenceExtension
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

theorem loopSphereProjection_toKZero_eq_of_homotopic {N : ℕ}
    {U V : C(CircleOne, UnitaryMatrices N)} (h : U.Homotopic V) :
    (loopSphereProjection (unitaryAdjointLoop U)).toKZero =
      (loopSphereProjection (unitaryAdjointLoop V)).toKZero := by
  let c := loopSphereAlignedClutching (unitaryAdjointLoop U)
  let d := loopSphereAlignedClutching (unitaryAdjointLoop V)
  have h' : c.unitaryLoop.Homotopic d.unitaryLoop := by
    simpa only [c, d, loopSphereAlignedClutching_realizes_unitaryLoop] using h
  exact toKZero_eq_of_homotopic_alignedClutching
    (loopSphereProjection (unitaryAdjointLoop U))
    (loopSphereProjection (unitaryAdjointLoop V)) c d h'

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix

private def pairUnitaryEntries (f g : C(CircleOne, Circle))
    (u : CircleOne) (i : Fin 2) : ℂ :=
  if i = 0 then f u else g u

private theorem pairUnitaryEntries_star_mul
    (f g : C(CircleOne, Circle)) (u : CircleOne) (i : Fin 2) :
    star (pairUnitaryEntries f g u i) * pairUnitaryEntries f g u i = 1 := by
  fin_cases i
  · simpa [pairUnitaryEntries, Complex.star_def, ← Circle.coe_inv_eq_conj] using
      congrArg (fun w : Circle => (w : ℂ)) (inv_mul_cancel₀ (f u).coe_ne_zero)
  · simpa [pairUnitaryEntries, Complex.star_def, ← Circle.coe_inv_eq_conj] using
      congrArg (fun w : Circle => (w : ℂ)) (inv_mul_cancel₀ (g u).coe_ne_zero)

private theorem pairUnitaryEntries_mul_star
    (f g : C(CircleOne, Circle)) (u : CircleOne) (i : Fin 2) :
    pairUnitaryEntries f g u i * star (pairUnitaryEntries f g u i) = 1 := by
  fin_cases i
  · simpa [pairUnitaryEntries, Complex.star_def, ← Circle.coe_inv_eq_conj] using
      congrArg (fun w : Circle => (w : ℂ)) (mul_inv_cancel₀ (f u).coe_ne_zero)
  · simpa [pairUnitaryEntries, Complex.star_def, ← Circle.coe_inv_eq_conj] using
      congrArg (fun w : Circle => (w : ℂ)) (mul_inv_cancel₀ (g u).coe_ne_zero)

/-- Two scalar loops on the diagonal of U(2). -/
def unitaryPairLoop (f g : C(CircleOne, Circle)) :
    C(CircleOne, UnitaryMatrices 2) := by
  refine ⟨fun u => ⟨Matrix.diagonal (pairUnitaryEntries f g u), ?_⟩, ?_⟩
  · constructor
    · rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        ← Matrix.diagonal_one]
      congr 1
      funext i
      exact pairUnitaryEntries_star_mul f g u i
    · rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        ← Matrix.diagonal_one]
      congr 1
      funext i
      exact pairUnitaryEntries_mul_star f g u i
  · apply Continuous.subtype_mk
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun u : CircleOne => (f u : ℂ))
      exact continuous_subtype_val.comp f.continuous
    · change Continuous (fun u : CircleOne => (g u : ℂ))
      exact continuous_subtype_val.comp g.continuous

@[simp] theorem unitaryPairLoop_det (f g : C(CircleOne, Circle)) :
    unitaryLoopDeterminant (unitaryPairLoop f g) = f * g := by
  apply ContinuousMap.ext
  intro u
  apply Circle.ext
  change (Matrix.diagonal (pairUnitaryEntries f g u)).det =
    ((f u : Circle) * (g u : Circle) : ℂ)
  rw [Matrix.det_diagonal]
  simp [pairUnitaryEntries, Fin.prod_univ_two]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

/-- In U(2), the two diagonal scalar loops have the same homotopy class as
putting their product in the first entry. -/
theorem unitaryPairLoop_homotopic_diagonal_mul
    (f g : C(CircleOne, Circle)) :
    (unitaryPairLoop f g).Homotopic (unitaryDiagonalLoop 1 (f * g)) := by
  apply unitaryTwoLoops_homotopic_of_determinants_homotopic
  rw [unitaryPairLoop_det, unitaryDiagonalLoop_determinant]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

theorem circleOnePowerLoop_add (k l : ℤ) :
    circleOnePowerLoop (k + l) = circleOnePowerLoop k * circleOnePowerLoop l := by
  apply ContinuousMap.ext
  intro u
  apply Circle.ext
  change (((complexCircleToCircleOne.symm u : Circle) : ℂ) ^ (k + l)) =
    (((complexCircleToCircleOne.symm u : Circle) : ℂ) ^ k) *
      (((complexCircleToCircleOne.symm u : Circle) : ℂ) ^ l)
  exact zpow_add₀ (complexCircleToCircleOne.symm u).coe_ne_zero k l

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

theorem unitaryPairPowerLoop_homotopic_diagonal_add (k l : ℤ) :
    (unitaryPairLoop (circleOnePowerLoop k) (circleOnePowerLoop l)).Homotopic
      (unitaryDiagonalLoop 1 (circleOnePowerLoop (k + l))) := by
  rw [circleOnePowerLoop_add]
  exact unitaryPairLoop_homotopic_diagonal_mul _ _

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix

private theorem loopRotationCylinder_formula {N : ℕ}
    (U : C(CircleOne, UnitaryMatrices N)) (u : CircleOne) (t : unitInterval) :
    loopRotationCylinder U (u,t) =
      (rotationColumn (rotationCos t) (rotationSin t) 1 (U u).1 *
        (rotationColumn (rotationCos t) (rotationSin t) 1 (U u).1)ᴴ).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  change (rotationColumn (rotationCos t) (rotationSin t)
    (fullFamily CircleOne N u) (U u).1 *
      (rotationColumn (rotationCos t) (rotationSin t)
        (fullFamily CircleOne N u) (U u).1)ᴴ).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm = _
  rw [fullFamily_apply]

private def loopShuffleFour : Fin 4 ≃ Fin 4 := Equiv.swap 1 2

private theorem finSum11_zero :
    (finSumFinEquiv.symm (0 : Fin (1 + 1)) : Fin 1 ⊕ Fin 1) = Sum.inl 0 := by
  decide

private theorem finSum11_one :
    (finSumFinEquiv.symm (1 : Fin (1 + 1)) : Fin 1 ⊕ Fin 1) = Sum.inr 0 := by
  decide

private theorem finSum22_zero :
    (finSumFinEquiv.symm (0 : Fin (2 + 2)) : Fin 2 ⊕ Fin 2) = Sum.inl 0 := by
  decide

private theorem finSum22_one :
    (finSumFinEquiv.symm (1 : Fin (2 + 2)) : Fin 2 ⊕ Fin 2) = Sum.inl 1 := by
  decide

private theorem finSum22_two :
    (finSumFinEquiv.symm (2 : Fin (2 + 2)) : Fin 2 ⊕ Fin 2) = Sum.inr 0 := by
  decide

private theorem finSum22_three :
    (finSumFinEquiv.symm (3 : Fin (2 + 2)) : Fin 2 ⊕ Fin 2) = Sum.inr 1 := by
  decide

private theorem loopRotationCylinder_pair_block
    (f g : C(CircleOne, Circle)) (u : CircleOne) (t : unitInterval) :
    StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum
      (loopRotationCylinder (unitaryDiagonalLoop 0 f) (u,t))
      (loopRotationCylinder (unitaryDiagonalLoop 0 g) (u,t)) =
    (loopRotationCylinder (unitaryPairLoop f g) (u,t)).submatrix
      loopShuffleFour loopShuffleFour := by
  simp only [loopRotationCylinder_formula]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [rotationColumn, unitaryDiagonalLoop, unitaryDiagonalMap,
      unitaryDiagonalSection, unitaryDiagonal, unitaryDiagonalEntries,
      unitaryPairLoop, pairUnitaryEntries, loopShuffleFour,
      StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.fromRows, Matrix.fromBlocks,
      Matrix.diagonal_apply, Matrix.one_apply, Sum.elim, Equiv.swap_apply_def,
      finSum11_zero, finSum11_one, finSum22_zero, finSum22_one,
      finSum22_two, finSum22_three]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped Matrix

private theorem loopSphereProjection_suspension {N : ℕ}
    (U : C(CircleOne, UnitaryMatrices N)) (t : unitInterval) (u : CircleOne) :
    loopSphereProjection U
      (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)
        (Suspension.mk t u)) = loopRotationCylinder U (u,t) := by
  change loopSuspensionProjection U
    ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num)).symm
      ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
        (by norm_num)) (Suspension.mk t u))) = _
  rw [(StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
    (by norm_num)).symm_apply_apply]
  rfl

/-- The U(2) rotation projector of a pair of scalar loops splits, after
one constant coordinate permutation, into the direct sum of the U(1)
rotation projectors. -/
theorem loopSphereProjection_pair_block (f g : C(CircleOne, Circle)) :
    StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.ProjectionFamily.reindex
      (loopSphereProjection (unitaryPairLoop f g)) loopShuffleFour =
      (loopSphereProjection (unitaryDiagonalLoop 0 f)).blockDirectSum
        (loopSphereProjection (unitaryDiagonalLoop 0 g)) := by
  apply ProjectionFamily.ext
  intro s
  obtain ⟨t, u, ht⟩ := Suspension.exists_rep
    ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num)).symm s)
  have hs : s = StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num) (Suspension.mk t u) := by
    calc
      s = StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
        (by norm_num)
          ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
            (by norm_num)).symm s) :=
          ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
            (by norm_num)).apply_symm_apply s).symm
      _ = _ := congrArg _ ht
  rw [hs]
  rw [StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.ProjectionFamily.reindex_apply]
  rw [StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.ProjectionFamily.blockDirectSum_apply]
  simp only [loopSphereProjection_suspension]
  exact (loopRotationCylinder_pair_block f g u t).symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

private theorem ProjectionFamily.toKZero_reindex_local {X : Type*}
    [TopologicalSpace X] {m n : ℕ}
    (p : ProjectionFamily X (Fin n)) (e : Fin m ≃ Fin n) :
    p.toKZero = (StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.ProjectionFamily.reindex p e).toKZero := by
  have hsection : p.toMatrixSection.submatrix e e =
      (StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.ProjectionFamily.reindex p e).toMatrixSection := by
    ext i j x
    rfl
  exact KZero.mk_eq_mk_of_rel
    (Cycle.rel_reindex_eq p.isStarProjection_toMatrixSection
      (StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.ProjectionFamily.reindex p e).isStarProjection_toMatrixSection e hsection)

/-- In unreduced K₀, the loop projector of a diagonal pair is the sum
of the two scalar loop projectors. -/
theorem loopSphereProjection_pair_toKZero_add
    (f g : C(CircleOne, Circle)) :
    (loopSphereProjection (unitaryPairLoop f g)).toKZero =
      (loopSphereProjection (unitaryDiagonalLoop 0 f)).toKZero +
        (loopSphereProjection (unitaryDiagonalLoop 0 g)).toKZero := by
  have h := ProjectionFamily.toKZero_reindex_local
    (loopSphereProjection (unitaryPairLoop f g)) loopShuffleFour
  rw [loopSphereProjection_pair_block,
    ProjectionFamily.toKZero_blockDirectSum] at h
  exact h

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

private theorem circleOnePowerLoop_zero (u : CircleOne) :
    circleOnePowerLoop 0 u = 1 := by
  apply Circle.ext
  simp [circleOnePowerLoop, ScalarWinding.powerLoop]

private theorem unitaryPowerZero_const (u v : CircleOne) :
    unitaryDiagonalLoop 0 (circleOnePowerLoop 0) u =
      unitaryDiagonalLoop 0 (circleOnePowerLoop 0) v := by
  apply Subtype.ext
  change (unitaryDiagonal 0 (circleOnePowerLoop 0 u)).1 =
    (unitaryDiagonal 0 (circleOnePowerLoop 0 v)).1
  rw [circleOnePowerLoop_zero, circleOnePowerLoop_zero]

private theorem loopRotationCylinder_eq_of_apply {N : ℕ}
    (U V : C(CircleOne, UnitaryMatrices N))
    (u v : CircleOne) (t : unitInterval) (h : U u = V v) :
    loopRotationCylinder U (u,t) = loopRotationCylinder V (v,t) := by
  rw [loopRotationCylinder_formula, loopRotationCylinder_formula, h]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

private def loopPowerZeroCirclePoint : CircleOne :=
  complexCircleToCircleOne 1

private def loopPowerZeroIntervalProjection :
    ProjectionFamily unitInterval (Fin 2) :=
  (loopRotationCylinder (unitaryDiagonalLoop 0 (circleOnePowerLoop 0))).pullback
    ⟨fun t => (loopPowerZeroCirclePoint, t),
      continuous_const.prodMk continuous_id⟩

private def loopSphereTimeMap : C(SphereTwo, unitInterval) :=
  ⟨fun s => StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
    ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num)).symm s),
    StableAdams.SphereKTheory.HopfSuspensionHemisphere.continuous_suspensionTime.comp
      (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
        (by norm_num)).symm.continuous⟩

private theorem loopSpherePowerZero_factors :
    loopSphereProjection (unitaryDiagonalLoop 0 (circleOnePowerLoop 0)) =
      loopPowerZeroIntervalProjection.pullback loopSphereTimeMap := by
  apply ProjectionFamily.ext
  intro s
  obtain ⟨t, u, ht⟩ := Suspension.exists_rep
    ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num)).symm s)
  have hs : s = StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num) (Suspension.mk t u) := by
    calc
      s = StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
        (by norm_num)
          ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
            (by norm_num)).symm s) :=
          ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
            (by norm_num)).apply_symm_apply s).symm
      _ = _ := congrArg _ ht
  rw [hs]
  change loopSphereProjection (unitaryDiagonalLoop 0 (circleOnePowerLoop 0))
      (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
        (by norm_num) (Suspension.mk t u)) =
    loopRotationCylinder (unitaryDiagonalLoop 0 (circleOnePowerLoop 0))
      (loopPowerZeroCirclePoint,
        loopSphereTimeMap
          (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
            (by norm_num) (Suspension.mk t u)))
  rw [loopSphereProjection_suspension]
  change loopRotationCylinder (unitaryDiagonalLoop 0 (circleOnePowerLoop 0))
      (u,t) = loopRotationCylinder (unitaryDiagonalLoop 0 (circleOnePowerLoop 0))
        (loopPowerZeroCirclePoint,
          StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
            ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
              (by norm_num)).symm
                ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
                  (by norm_num)) (Suspension.mk t u))))
  rw [(StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
    (by norm_num)).symm_apply_apply,
    StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime_mk]
  exact loopRotationCylinder_eq_of_apply _ _ u loopPowerZeroCirclePoint t
    (unitaryPowerZero_const u loopPowerZeroCirclePoint)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

private theorem loopSpherePowerZero_reducedPart_zero :
    KZeroSpace.reducedPart bottNorth
      (loopSphereProjection (unitaryDiagonalLoop 0 (circleOnePowerLoop 0))).toKZero =
        0 := by
  letI : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hi : KZeroSpace.reducedPart (loopSphereTimeMap bottNorth)
      loopPowerZeroIntervalProjection.toKZero = 0 :=
    ReducedKZeroSpace.eq_zero_of_contractible
      (loopSphereTimeMap bottNorth) _
  rw [loopSpherePowerZero_factors,
    ProjectionFamily.toKZero_pullback,
    ← StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.KZeroSpace.reducedPart_map loopSphereTimeMap bottNorth
      loopPowerZeroIntervalProjection.toKZero,
    hi, map_zero]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

private def unitaryAdjointSection (N : ℕ) :
    C(UnitaryMatrices N, UnitaryMatrices N) :=
  ⟨UnitaryMatrices.adjoint, UnitaryMatrices.continuous_adjoint N⟩

private theorem unitaryAdjointSection_comp {N : ℕ}
    (U : C(CircleOne, UnitaryMatrices N)) :
    (unitaryAdjointSection N).comp U = unitaryAdjointLoop U := by
  apply ContinuousMap.ext
  intro u
  apply Subtype.ext
  rfl

private theorem unitaryAdjointLoop_homotopic {N : ℕ}
    {U V : C(CircleOne, UnitaryMatrices N)} (h : U.Homotopic V) :
    (unitaryAdjointLoop U).Homotopic (unitaryAdjointLoop V) := by
  have h' := (ContinuousMap.Homotopic.refl (unitaryAdjointSection N)).comp h
  rw [unitaryAdjointSection_comp, unitaryAdjointSection_comp] at h'
  exact h'

private theorem loopSphereAlignedClutching_unitaryLoop_eq_adjoint {N : ℕ}
    (U : C(CircleOne, UnitaryMatrices N)) :
    (loopSphereAlignedClutching U).unitaryLoop = unitaryAdjointLoop U := by
  apply ContinuousMap.ext
  intro u
  apply Subtype.ext
  exact loopSphereAlignedClutching_unitaryLoop U u

/-- Homotopic raw unitary loops give the same actual rotation-projector K₀ class. -/
theorem loopSphereProjection_toKZero_eq_of_homotopic_raw {N : ℕ}
    {U V : C(CircleOne, UnitaryMatrices N)} (h : U.Homotopic V) :
    (loopSphereProjection U).toKZero = (loopSphereProjection V).toKZero := by
  let c := loopSphereAlignedClutching U
  let d := loopSphereAlignedClutching V
  have h' : c.unitaryLoop.Homotopic d.unitaryLoop := by
    rw [show c.unitaryLoop = unitaryAdjointLoop U from
      loopSphereAlignedClutching_unitaryLoop_eq_adjoint U]
    rw [show d.unitaryLoop = unitaryAdjointLoop V from
      loopSphereAlignedClutching_unitaryLoop_eq_adjoint V]
    exact unitaryAdjointLoop_homotopic h
  exact toKZero_eq_of_homotopic_alignedClutching
    (loopSphereProjection U) (loopSphereProjection V) c d h'

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory

/-- Reduced K₀ class of the raw rank-one rotation projector with scalar power `k`. -/
def rawPowerClass (k : ℤ) : ReducedKZeroSpace SphereTwo bottNorth :=
  KZeroSpace.reducedPart bottNorth
    (loopSphereProjection (unitaryDiagonalLoop 0 (circleOnePowerLoop k))).toKZero

theorem rawPowerClass_zero : rawPowerClass 0 = 0 :=
  loopSpherePowerZero_reducedPart_zero

/-- Direct-sum additivity of the actual integer-power rotation projectors. -/
theorem rawPowerClass_add (k l : ℤ) :
    rawPowerClass (k + l) = rawPowerClass k + rawPowerClass l := by
  let f := circleOnePowerLoop k
  let g := circleOnePowerLoop l
  let h := circleOnePowerLoop (k + l)
  let z := circleOnePowerLoop 0
  have ha : (unitaryPairLoop f g).Homotopic (unitaryDiagonalLoop 1 h) :=
    unitaryPairPowerLoop_homotopic_diagonal_add k l
  have hb : (unitaryPairLoop h z).Homotopic (unitaryDiagonalLoop 1 h) := by
    have hhz : h * z = h := by
      ext u
      simp [z, circleOnePowerLoop_zero]
    simpa only [hhz] using unitaryPairLoop_homotopic_diagonal_mul h z
  have hpair : (loopSphereProjection (unitaryPairLoop h z)).toKZero =
      (loopSphereProjection (unitaryPairLoop f g)).toKZero :=
    (loopSphereProjection_toKZero_eq_of_homotopic_raw hb).trans
      (loopSphereProjection_toKZero_eq_of_homotopic_raw ha).symm
  have hleft := congrArg (KZeroSpace.reducedPart bottNorth)
    (loopSphereProjection_pair_toKZero_add h z)
  have hright := congrArg (KZeroSpace.reducedPart bottNorth)
    (loopSphereProjection_pair_toKZero_add f g)
  have hmiddle := congrArg (KZeroSpace.reducedPart bottNorth) hpair
  change KZeroSpace.reducedPart bottNorth
      (loopSphereProjection (unitaryDiagonalLoop 0 h)).toKZero =
    KZeroSpace.reducedPart bottNorth
        (loopSphereProjection (unitaryDiagonalLoop 0 f)).toKZero +
      KZeroSpace.reducedPart bottNorth
        (loopSphereProjection (unitaryDiagonalLoop 0 g)).toKZero
  rw [map_add] at hleft hright
  have hz : KZeroSpace.reducedPart bottNorth
      (loopSphereProjection (unitaryDiagonalLoop 0 z)).toKZero = 0 :=
    rawPowerClass_zero
  rw [hz, add_zero] at hleft
  exact hleft.symm.trans (hmiddle.trans hright)

/-- The raw power classes form an additive map from the integers. -/
def rawPowerClassHom : ℤ →+ ReducedKZeroSpace SphereTwo bottNorth where
  toFun := rawPowerClass
  map_zero' := rawPowerClass_zero
  map_add' := rawPowerClass_add

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix

private theorem circleOnePowerLoop_neg_apply (k : ℤ) (u : CircleOne) :
    circleOnePowerLoop (-k) u = (circleOnePowerLoop k u)⁻¹ := by
  change (complexCircleToCircleOne.symm u : Circle) ^ (-k) =
    ((complexCircleToCircleOne.symm u : Circle) ^ k)⁻¹
  exact zpow_neg _ _

/-- Adjoint changes the scalar loop exponent's sign in the literal rank-one model. -/
theorem unitaryAdjointLoop_diagonalPower (k : ℤ) :
    unitaryAdjointLoop (unitaryDiagonalLoop 0 (circleOnePowerLoop k)) =
      unitaryDiagonalLoop 0 (circleOnePowerLoop (-k)) := by
  apply ContinuousMap.ext
  intro u
  apply Subtype.ext
  change (Matrix.diagonal
      (unitaryDiagonalEntries 0 (circleOnePowerLoop k u)))ᴴ =
    Matrix.diagonal (unitaryDiagonalEntries 0 (circleOnePowerLoop (-k) u))
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  fin_cases i
  have h : star ((circleOnePowerLoop k u : Circle) : ℂ) =
      ((circleOnePowerLoop (-k) u : Circle) : ℂ) := by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj,
      ← circleOnePowerLoop_neg_apply]
  simpa [unitaryDiagonalEntries] using h

/-- The model whose actual transition has degree `k`. -/
def transitionPowerClass (k : ℤ) : ReducedKZeroSpace SphereTwo bottNorth :=
  KZeroSpace.reducedPart bottNorth
    (loopSphereProjection
      (unitaryAdjointLoop (unitaryDiagonalLoop 0 (circleOnePowerLoop k)))).toKZero

theorem transitionPowerClass_eq_raw_neg (k : ℤ) :
    transitionPowerClass k = rawPowerClass (-k) := by
  simp only [transitionPowerClass, rawPowerClass,
    unitaryAdjointLoop_diagonalPower]

/-- The actual transition-power class is the integer multiple of the
positive transition-power class. -/
theorem transitionPowerClass_eq_zsmul (k : ℤ) :
    transitionPowerClass k = k • transitionPowerClass 1 := by
  rw [transitionPowerClass_eq_raw_neg, transitionPowerClass_eq_raw_neg]
  have h := rawPowerClassHom.map_zsmul k (-1 : ℤ)
  change rawPowerClass (k • (-1 : ℤ)) = k • rawPowerClass (-1) at h
  simpa using h

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
