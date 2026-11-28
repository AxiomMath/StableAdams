module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.BlockSumFrames
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.TransitionLoop
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.BlockSum
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.RieszProjection.BlockSum.Resolvent
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.ZeroPadded
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Diagonal behavior of actual parametric hemisphere transitions

The full matrix transition of block-summed normalized hemisphere frames is
the pointwise block sum of the two original full matrix transitions.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open scoped Matrix Matrix.Norms.Operator

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}
variable {P : ProjectionFamily (X × SphereTwo) (Fin m)}
variable {Q : ProjectionFamily (X × SphereTwo) (Fin n)}

private theorem upperEquatorFrame_blockDirectSum_hom
    (z : Equator) (eP : NormalizedParametricFrames P z)
    (eQ : NormalizedParametricFrames Q z) (y : X × Equator) :
    (upperEquatorFrame (P.blockDirectSum Q) z
      (eP.blockDirectSum z eQ).upper).hom y =
      blockSum ((upperEquatorFrame P z eP.upper).hom y)
        ((upperEquatorFrame Q z eQ.upper).hom y) := by
  rfl

private theorem lowerEquatorFrame_blockDirectSum_hom
    (z : Equator) (eP : NormalizedParametricFrames P z)
    (eQ : NormalizedParametricFrames Q z) (y : X × Equator) :
    (lowerEquatorFrame (P.blockDirectSum Q) z
      (eP.blockDirectSum z eQ).lower).hom y =
      blockSum ((lowerEquatorFrame P z eP.lower).hom y)
        ((lowerEquatorFrame Q z eQ.lower).hom y) := by
  rfl

private theorem equatorSlice_blockDirectSum
    (z : Equator) (y : X × Equator) :
    parametricEquatorSliceRestriction (P.blockDirectSum Q) z y =
      blockSum (parametricEquatorSliceRestriction P z y)
        (parametricEquatorSliceRestriction Q z y) := by
  simp only [parametricEquatorSliceRestriction,
    ProjectionFamily.pullback_apply, ProjectionFamily.blockDirectSum_apply]

private theorem blockSum_conjTranspose
    (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    (blockSum A B)ᴴ = blockSum Aᴴ Bᴴ := by
  simpa only [Matrix.star_eq_conjTranspose] using star_blockSum A B

/-- For explicit normalized frame pairs, the actual full transition of
their finite block sum is the diagonal sum of their actual transitions. -/
theorem parametricFullTransitionMatrix_blockDirectSum
    (z : Equator) (eP : NormalizedParametricFrames P z)
    (eQ : NormalizedParametricFrames Q z) :
    parametricFullTransitionMatrix (P.blockDirectSum Q) z
      (eP.blockDirectSum z eQ).upper (eP.blockDirectSum z eQ).lower =
    matrixLoopDiagonal X
      (parametricFullTransitionMatrix P z eP.upper eP.lower)
      (parametricFullTransitionMatrix Q z eQ.upper eQ.lower) := by
  apply ContinuousMap.ext
  intro p
  let y := parametricComplexCircleToEquator X p
  let UP := (upperEquatorFrame P z eP.upper).hom y
  let UQ := (upperEquatorFrame Q z eQ.upper).hom y
  let LP := (lowerEquatorFrame P z eP.lower).hom y
  let LQ := (lowerEquatorFrame Q z eQ.lower).hom y
  let RP := parametricEquatorSliceRestriction P z y
  let RQ := parametricEquatorSliceRestriction Q z y
  change
    (lowerEquatorFrame (P.blockDirectSum Q) z
      (eP.blockDirectSum z eQ).lower).hom y *
      ((upperEquatorFrame (P.blockDirectSum Q) z
        (eP.blockDirectSum z eQ).upper).hom y)ᴴ +
      (1 - parametricEquatorSliceRestriction (P.blockDirectSum Q) z y) =
    blockSum (LP * UPᴴ + (1 - RP)) (LQ * UQᴴ + (1 - RQ))
  rw [lowerEquatorFrame_blockDirectSum_hom,
    upperEquatorFrame_blockDirectSum_hom,
    equatorSlice_blockDirectSum]
  change blockSum LP LQ * (blockSum UP UQ)ᴴ +
      (1 - blockSum RP RQ) =
    blockSum (LP * UPᴴ + (1 - RP)) (LQ * UQᴴ + (1 - RQ))
  rw [blockSum_conjTranspose, blockSum_mul_blockSum]
  calc
    blockSum (LP * UPᴴ) (LQ * UQᴴ) + (1 - blockSum RP RQ) =
      blockSum (LP * UPᴴ) (LQ * UQᴴ) +
        blockSum (1 - RP) (1 - RQ) := by
          rw [blockSum_sub, blockSum_one]
    _ = _ := (blockSum_add _ _ _ _).symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
