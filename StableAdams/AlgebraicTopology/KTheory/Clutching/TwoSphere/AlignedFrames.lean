module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.EquatorTransition
public import StableAdams.Topology.Sphere.Hemisphere.EquatorCircle
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StablePadding
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.ZeroPadded
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Common-size finite frames for S² clutching comparisons

The upper and lower stable trivializations of a finite sphere projection
can be aligned at one full target size. Their actual change-of-frame loop
is a finite unitary map on the literal equatorial circle.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix

/-- Genuine finite upper/lower partial-isometry frames, both with a common
full target size `r+k`. The source is one stabilized projection family. -/
structure AlignedClutching {m : ℕ}
    (p : ProjectionFamily SphereTwo (Fin m)) (r k : ℕ) where
  upper : ProjectionIso
    ((upperRestriction p).blockDirectSum (fullFamily Upper k))
    (fullFamily Upper (r + k))
  lower : ProjectionIso
    ((lowerRestriction p).blockDirectSum (fullFamily Lower k))
    (fullFamily Lower (r + k))

/-- Regard one checked stable clutching pair as common-size frames. -/
def StableClutching.toAlignedClutching {m : ℕ}
    {p : ProjectionFamily SphereTwo (Fin m)} {z : Equator}
    (c : StableClutching p z) :
    AlignedClutching p (p z.1).rank c.stabilizer := by
  refine ⟨?_, ?_⟩
  · simpa only [fullFamily_blockDirectSum] using c.upper
  · simpa only [fullFamily_blockDirectSum] using c.lower

/-- Restrict the upper frame to the exact equator. -/
def AlignedClutching.upperEquator {m r k : ℕ}
    {p : ProjectionFamily SphereTwo (Fin m)}
    (c : AlignedClutching p r k) :
    ProjectionIso
      ((equatorRestriction p).blockDirectSum (fullFamily Equator k))
      (fullFamily Equator (r + k)) where
  hom z := c.upper.hom (equatorToUpper z)
  continuous_hom := c.upper.continuous_hom.comp equatorToUpper.continuous
  adjoint_mul z := by
    simpa [equatorRestriction, upperRestriction, ProjectionFamily.blockDirectSum_apply,
      ProjectionFamily.pullback_apply, fullFamily_apply] using
      c.upper.adjoint_mul (equatorToUpper z)
  mul_adjoint z := by
    simpa [fullFamily_apply] using c.upper.mul_adjoint (equatorToUpper z)

/-- Restrict the lower frame to the same exact equator family. -/
def AlignedClutching.lowerEquator {m r k : ℕ}
    {p : ProjectionFamily SphereTwo (Fin m)}
    (c : AlignedClutching p r k) :
    ProjectionIso
      ((equatorRestriction p).blockDirectSum (fullFamily Equator k))
      (fullFamily Equator (r + k)) where
  hom z := c.lower.hom (equatorToLower z)
  continuous_hom := c.lower.continuous_hom.comp equatorToLower.continuous
  adjoint_mul z := by
    have hz : lowerInclusion (equatorToLower z) =
        upperInclusion (equatorToUpper z) := rfl
    simpa [equatorRestriction, upperRestriction, lowerRestriction,
      ProjectionFamily.blockDirectSum_apply, ProjectionFamily.pullback_apply,
      fullFamily_apply, hz] using c.lower.adjoint_mul (equatorToLower z)
  mul_adjoint z := by
    simpa [fullFamily_apply] using c.lower.mul_adjoint (equatorToLower z)

/-- The actual full-target equatorial change of frame. -/
def AlignedClutching.transitionEquator {m r k : ℕ}
    {p : ProjectionFamily SphereTwo (Fin m)}
    (c : AlignedClutching p r k) :
    ProjectionIso (fullFamily Equator (r + k))
      (fullFamily Equator (r + k)) :=
  c.upperEquator.symm.trans c.lowerEquator

/-- The same transition pulled back to the literal equatorial circle. -/
def AlignedClutching.transitionCircle {m r k : ℕ}
    {p : ProjectionFamily SphereTwo (Fin m)}
    (c : AlignedClutching p r k) :
    ProjectionIso (fullFamily CircleOne (r + k))
      (fullFamily CircleOne (r + k)) where
  hom u := c.transitionEquator.hom (circleToEquator u)
  continuous_hom := c.transitionEquator.continuous_hom.comp circleToEquator.continuous
  adjoint_mul u := by
    simpa only [fullFamily_apply] using c.transitionEquator.adjoint_mul (circleToEquator u)
  mul_adjoint u := by
    simpa only [fullFamily_apply] using c.transitionEquator.mul_adjoint (circleToEquator u)

/-- The concrete continuous finite unitary transition loop. -/
def AlignedClutching.unitaryLoop {m r k : ℕ}
    {p : ProjectionFamily SphereTwo (Fin m)}
    (c : AlignedClutching p r k) :
    C(CircleOne, UnitaryMatrices (r + k)) := by
  refine ⟨fun u => ⟨c.transitionCircle.hom u, ?_⟩, ?_⟩
  · constructor
    · simpa only [fullFamily_apply] using c.transitionCircle.adjoint_mul u
    · simpa only [fullFamily_apply] using c.transitionCircle.mul_adjoint u
  · apply Continuous.subtype_mk
    exact c.transitionCircle.continuous_hom

/-- At an equator point, the loop matrix is exactly lower frame times
the adjoint of the upper frame. -/
theorem AlignedClutching.unitaryLoop_at_equator {m r k : ℕ}
    {p : ProjectionFamily SphereTwo (Fin m)}
    (c : AlignedClutching p r k) (z : Equator) :
    (c.unitaryLoop (circleEquatorHomeomorph.symm z)).1 =
      c.lower.hom (equatorToLower z) *
        (c.upper.hom (equatorToUpper z))ᴴ := by
  have hz : circleToEquator (circleEquatorHomeomorph.symm z) = z :=
    circleEquatorHomeomorph.apply_symm_apply z
  change c.transitionEquator.hom (circleToEquator
    (circleEquatorHomeomorph.symm z)) = _
  rw [hz]
  rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
