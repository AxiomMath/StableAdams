module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.AlignedFrames
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.HemisphereGluing
import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.LoopDifferenceExtension
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Recovering literal S² K₀ classes from homotopic finite clutching loops

A homotopy of actual equal-size unitary equator transitions extends its
frame difference over the upper closed hemisphere. The corrected upper
comparison agrees with the lower comparison on the equator, hence glues to
a global isomorphism of the given stabilized projection families.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix

/-- A continuous finite unitary family is an isomorphism of the full
projection family with itself. -/
def UnitaryMatrices.toFullProjectionIso {X : Type*} [TopologicalSpace X]
    {N : ℕ} (A : C(X, UnitaryMatrices N)) :
    ProjectionIso (fullFamily X N) (fullFamily X N) where
  hom x := (A x).1
  continuous_hom := continuous_subtype_val.comp A.continuous
  adjoint_mul x := by simpa only [fullFamily_apply] using (A x).2.1
  mul_adjoint x := by simpa only [fullFamily_apply] using (A x).2.2

/-- The actual equator transition carries the upper frame to the lower one. -/
theorem AlignedClutching.transition_mul_upper {m r k : ℕ}
    {p : ProjectionFamily SphereTwo (Fin m)}
    (c : AlignedClutching p r k) (z : Equator) :
    c.transitionEquator.hom z * c.upperEquator.hom z =
      c.lowerEquator.hom z := by
  let P := (equatorRestriction p).blockDirectSum (fullFamily Equator k)
  have hP := c.upperEquator.adjoint_mul z
  have hL := c.lowerEquator.adjoint_mul z
  have hLL := c.lowerEquator.mul_adjoint z
  have hLP : c.lowerEquator.hom z * P z = c.lowerEquator.hom z := by
    calc
      c.lowerEquator.hom z * P z =
          c.lowerEquator.hom z *
            ((c.lowerEquator.hom z)ᴴ * c.lowerEquator.hom z) := by rw [hL]
      _ = (c.lowerEquator.hom z * (c.lowerEquator.hom z)ᴴ) *
            c.lowerEquator.hom z := by rw [Matrix.mul_assoc]
      _ = c.lowerEquator.hom z := by rw [hLL]; simp only [fullFamily_apply, Matrix.one_mul]
  calc
    c.transitionEquator.hom z * c.upperEquator.hom z =
        (c.lowerEquator.hom z * (c.upperEquator.hom z)ᴴ) *
          c.upperEquator.hom z := rfl
    _ = c.lowerEquator.hom z *
          ((c.upperEquator.hom z)ᴴ * c.upperEquator.hom z) := by
            rw [Matrix.mul_assoc]
    _ = c.lowerEquator.hom z * P z := by rw [hP]
    _ = c.lowerEquator.hom z := hLP

/-- The literal circle loop evaluates to the exact equator transition. -/
theorem AlignedClutching.unitaryLoop_eq_transition {m r k : ℕ}
    {p : ProjectionFamily SphereTwo (Fin m)}
    (c : AlignedClutching p r k) (z : Equator) :
    (c.unitaryLoop (circleEquatorHomeomorph.symm z)).1 =
      c.transitionEquator.hom z := by
  change c.transitionEquator.hom
    (circleToEquator (circleEquatorHomeomorph.symm z)) = _
  have hz : circleToEquator (circleEquatorHomeomorph.symm z) = z :=
    circleEquatorHomeomorph.apply_symm_apply z
  rw [hz]

private theorem upperRestriction_blockDirectSumFull {m k : ℕ}
    (p : ProjectionFamily SphereTwo (Fin m)) :
    upperRestriction (p.blockDirectSum (fullFamily SphereTwo k)) =
      (upperRestriction p).blockDirectSum (fullFamily Upper k) := by
  simp only [upperRestriction, ProjectionFamily.pullback_blockDirectSum,
    fullFamily_pullback]

private theorem lowerRestriction_blockDirectSumFull {m k : ℕ}
    (p : ProjectionFamily SphereTwo (Fin m)) :
    lowerRestriction (p.blockDirectSum (fullFamily SphereTwo k)) =
      (lowerRestriction p).blockDirectSum (fullFamily Lower k) := by
  simp only [lowerRestriction, ProjectionFamily.pullback_blockDirectSum,
    fullFamily_pullback]

/-- Homotopic actual finite clutching transitions of two aligned S²
projection families determine the same actual projection-cycle K₀ class. -/
theorem toKZero_eq_of_homotopic_alignedClutching {m n r k : ℕ}
    (p : ProjectionFamily SphereTwo (Fin m))
    (q : ProjectionFamily SphereTwo (Fin n))
    (c : AlignedClutching p r k)
    (d : AlignedClutching q r k)
    (h : c.unitaryLoop.Homotopic d.unitaryLoop) :
    p.toKZero = q.toKZero := by
  obtain ⟨A, hA⟩ := exists_upperUnitaryDifference c.unitaryLoop d.unitaryLoop h
  let eU₀ := (c.upper.trans (UnitaryMatrices.toFullProjectionIso A)).trans d.upper.symm
  let eL₀ := c.lower.trans d.lower.symm
  have hEq₀ : ∀ z : Equator,
      eU₀.hom (equatorToUpper z) = eL₀.hom (equatorToLower z) := by
    intro z
    have hc := c.transition_mul_upper z
    have hd := d.transition_mul_upper z
    change c.transitionEquator.hom z * c.upper.hom (equatorToUpper z) =
      c.lower.hom (equatorToLower z) at hc
    change d.transitionEquator.hom z * d.upper.hom (equatorToUpper z) =
      d.lower.hom (equatorToLower z) at hd
    have hd' : (d.upper.hom (equatorToUpper z))ᴴ *
        (d.transitionEquator.hom z)ᴴ =
        (d.lower.hom (equatorToLower z))ᴴ := by
      simpa only [Matrix.conjTranspose_mul] using
        congrArg (fun M => Mᴴ) hd
    have hA' : (A (equatorToUpper z)).1 =
        (d.transitionEquator.hom z)ᴴ * c.transitionEquator.hom z := by
      have hz := congrArg Subtype.val (hA z)
      change (A (equatorToUpper z)).1 =
        ((d.unitaryLoop (circleEquatorHomeomorph.symm z)).1)ᴴ *
          (c.unitaryLoop (circleEquatorHomeomorph.symm z)).1 at hz
      rw [d.unitaryLoop_eq_transition z, c.unitaryLoop_eq_transition z] at hz
      exact hz
    change (d.upper.hom (equatorToUpper z))ᴴ *
      ((A (equatorToUpper z)).1 * c.upper.hom (equatorToUpper z)) =
      (d.lower.hom (equatorToLower z))ᴴ * c.lower.hom (equatorToLower z)
    calc
      (d.upper.hom (equatorToUpper z))ᴴ *
          ((A (equatorToUpper z)).1 * c.upper.hom (equatorToUpper z)) =
        (d.upper.hom (equatorToUpper z))ᴴ *
          (((d.transitionEquator.hom z)ᴴ * c.transitionEquator.hom z) *
            c.upper.hom (equatorToUpper z)) := by rw [hA']
      _ = ((d.upper.hom (equatorToUpper z))ᴴ *
          (d.transitionEquator.hom z)ᴴ) *
            (c.transitionEquator.hom z * c.upper.hom (equatorToUpper z)) := by
              simp only [Matrix.mul_assoc]
      _ = (d.lower.hom (equatorToLower z))ᴴ *
          c.lower.hom (equatorToLower z) := by rw [hd', hc]
  let eU : ProjectionIso
      (upperRestriction (p.blockDirectSum (fullFamily SphereTwo k)))
      (upperRestriction (q.blockDirectSum (fullFamily SphereTwo k))) :=
    { hom := eU₀.hom
      continuous_hom := eU₀.continuous_hom
      adjoint_mul := by
        intro x
        simpa only [upperRestriction_blockDirectSumFull] using eU₀.adjoint_mul x
      mul_adjoint := by
        intro x
        simpa only [upperRestriction_blockDirectSumFull] using eU₀.mul_adjoint x }
  let eL : ProjectionIso
      (lowerRestriction (p.blockDirectSum (fullFamily SphereTwo k)))
      (lowerRestriction (q.blockDirectSum (fullFamily SphereTwo k))) :=
    { hom := eL₀.hom
      continuous_hom := eL₀.continuous_hom
      adjoint_mul := by
        intro x
        simpa only [lowerRestriction_blockDirectSumFull] using eL₀.adjoint_mul x
      mul_adjoint := by
        intro x
        simpa only [lowerRestriction_blockDirectSumFull] using eL₀.mul_adjoint x }
  have hstable : (p.blockDirectSum (fullFamily SphereTwo k)).toKZero =
      (q.blockDirectSum (fullFamily SphereTwo k)).toKZero := by
    apply ProjectionIso.toKZero_eq_of_glueHemispheres eU eL
    intro z
    exact hEq₀ z
  have hsum : p.toKZero + (fullFamily SphereTwo k).toKZero =
      q.toKZero + (fullFamily SphereTwo k).toKZero := by
    simpa only [ProjectionFamily.toKZero_blockDirectSum] using hstable
  exact add_right_cancel hsum

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
