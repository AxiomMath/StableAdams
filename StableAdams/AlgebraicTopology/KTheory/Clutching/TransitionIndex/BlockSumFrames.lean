module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.BlockSum
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.NormalizedFrames
public import Mathlib.Tactic.Measurability.Init
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.ZeroPadded
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StablePadding
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Block sums of normalized parametric hemisphere frames

A pair of finite projection families over the same parameter space and
sphere share a selected equator point. Their normalized upper and lower
frames assemble in orthogonal matrix blocks and remain normalized there.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}

/-- Assemble normalized hemisphere frames in the finite block sum of two
projection families. -/
def NormalizedParametricFrames.blockDirectSum
    {P : ProjectionFamily (X × SphereTwo) (Fin m)}
    {Q : ProjectionFamily (X × SphereTwo) (Fin n)} (z : Equator)
    (eP : NormalizedParametricFrames P z)
    (eQ : NormalizedParametricFrames Q z) :
    NormalizedParametricFrames (P.blockDirectSum Q) z := by
  let eU := eP.upper.blockDirectSum eQ.upper
  let eL := eP.lower.blockDirectSum eQ.lower
  refine {
    upper := ?_
    lower := ?_
    upper_basepoint := ?_
    lower_basepoint := ?_
  }
  · exact eU.ofEq
      (by simp only [ProjectionFamily.pullback_blockDirectSum])
      (by simp only [ProjectionFamily.pullback_blockDirectSum])
  · exact eL.ofEq
      (by simp only [ProjectionFamily.pullback_blockDirectSum])
      (by simp only [ProjectionFamily.pullback_blockDirectSum])
  · intro x
    rw [ProjectionIso.ofEq_hom]
    rw [ProjectionFamily.pullback_apply, ProjectionFamily.blockDirectSum_apply]
    rw [ProjectionIso.blockDirectSum_hom]
    rw [eP.upper_basepoint x, eQ.upper_basepoint x]
    rfl
  · intro x
    rw [ProjectionIso.ofEq_hom]
    rw [ProjectionFamily.pullback_apply, ProjectionFamily.blockDirectSum_apply]
    rw [ProjectionIso.blockDirectSum_hom]
    rw [eP.lower_basepoint x, eQ.lower_basepoint x]
    rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
