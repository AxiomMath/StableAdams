module

public import StableAdams.AlgebraicTopology.KTheory.Sphere.TwoSphere.BottLineClutching
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Explicit Bott line frames at the positive unit equator anchor

The source-bound rank-one Bott north and south rows are converted to
projection isomorphisms. Their exact matrix transition on the literal
complex equator is the positive circle coordinate. At coordinate one the
two rows agree, so their common row gives a fixed rank-one anchor.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix

/-- The selected positive unit point of the exact two-sphere equator. -/
def positiveBottAnchor : Equator :=
  circleToEquator (complexCircleToCircleOne (1 : Circle))

/-- The explicit upper Bott row as an unstabilized projection isomorphism. -/
def canonicalUpperBottRowIso :
    ProjectionIso (bottProjection.pullback upperInclusion) (fullFamily Upper 1) where
  hom := canonicalBottAlignedClutching.upper.hom
  continuous_hom := canonicalBottAlignedClutching.upper.continuous_hom
  adjoint_mul s := by
    change (canonicalBottAlignedClutching.upper.hom s)ᴴ *
      canonicalBottAlignedClutching.upper.hom s = (upperRestriction bottProjection) s
    simpa only [blockDirectSum_fullZero] using
      canonicalBottAlignedClutching.upper.adjoint_mul s
  mul_adjoint s := by
    simpa only [fullFamily_apply] using
      canonicalBottAlignedClutching.upper.mul_adjoint s

/-- The explicit lower Bott row as an unstabilized projection isomorphism. -/
def canonicalLowerBottRowIso :
    ProjectionIso (bottProjection.pullback lowerInclusion) (fullFamily Lower 1) where
  hom := canonicalBottAlignedClutching.lower.hom
  continuous_hom := canonicalBottAlignedClutching.lower.continuous_hom
  adjoint_mul s := by
    change (canonicalBottAlignedClutching.lower.hom s)ᴴ *
      canonicalBottAlignedClutching.lower.hom s = (lowerRestriction bottProjection) s
    simpa only [blockDirectSum_fullZero] using
      canonicalBottAlignedClutching.lower.adjoint_mul s
  mul_adjoint s := by
    simpa only [fullFamily_apply] using
      canonicalBottAlignedClutching.lower.mul_adjoint s

/-- The actual north/south row transition has the positive complex circle coordinate. -/
theorem canonicalBottRows_transition (w : Circle) :
    canonicalLowerBottRowIso.hom
        (circleToLower (complexCircleToCircleOne w)) *
      (canonicalUpperBottRowIso.hom
        (circleToUpper (complexCircleToCircleOne w)))ᴴ =
      (w : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  let u := complexCircleToCircleOne w
  have hu : circleEquatorHomeomorph.symm (circleToEquator u) = u :=
    circleEquatorHomeomorph.symm_apply_apply u
  have htransition := AlignedClutching.unitaryLoop_at_equator
    canonicalBottAlignedClutching (circleToEquator u)
  rw [hu] at htransition
  have hentry : ((canonicalBottAlignedClutching.unitaryLoop u).1) 0 0 = (w : ℂ) := by
    rw [canonicalBottLoop_eq_diagonalPowerOne]
    simp [unitaryDiagonalLoop, unitaryDiagonalMap, unitaryDiagonalSection,
      unitaryDiagonal, unitaryDiagonalEntries, circleOnePowerLoop,
      ScalarWinding.powerLoop, u]
  have hmatrix : (canonicalBottAlignedClutching.unitaryLoop u).1 =
      (w : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i
    fin_cases j
    simpa [Matrix.smul_apply] using hentry
  change canonicalBottAlignedClutching.lower.hom (circleToLower u) *
      (canonicalBottAlignedClutching.upper.hom (circleToUpper u))ᴴ = _
  exact htransition.symm.trans hmatrix

/-- The common normalized Bott row at the unit equator anchor. -/
def positiveBottAnchorRow : Matrix (Fin 1) (Fin 2) ℂ :=
  canonicalUpperBottRowIso.hom (equatorToUpper positiveBottAnchor)

/-- The anchor row has the actual Bott projection as its source. -/
theorem positiveBottAnchorRow_adjoint_mul :
    positiveBottAnchorRowᴴ * positiveBottAnchorRow =
      bottProjection positiveBottAnchor.1 := by
  exact canonicalUpperBottRowIso.adjoint_mul (equatorToUpper positiveBottAnchor)

/-- The rank-one anchor row is onto its single complex coordinate. -/
theorem positiveBottAnchorRow_mul_adjoint :
    positiveBottAnchorRow * positiveBottAnchorRowᴴ = 1 := by
  simpa only [positiveBottAnchorRow, fullFamily_apply] using
    canonicalUpperBottRowIso.mul_adjoint (equatorToUpper positiveBottAnchor)


/-- The constant sphere point underlying the anchored target line. -/
def positiveBottAnchorConstant (Y : Type*) [TopologicalSpace Y] :
    C(Y, SphereTwo) :=
  ContinuousMap.const Y positiveBottAnchor.1

/-- The common Bott anchor row viewed as a constant isomorphism to one full line. -/
def positiveBottAnchorRowIso (Y : Type*) [TopologicalSpace Y] :
    ProjectionIso
      (bottProjection.pullback (positiveBottAnchorConstant Y))
      (fullFamily Y 1) where
  hom _ := positiveBottAnchorRow
  continuous_hom := continuous_const
  adjoint_mul y := by
    change positiveBottAnchorRowᴴ * positiveBottAnchorRow =
      bottProjection positiveBottAnchor.1
    exact positiveBottAnchorRow_adjoint_mul
  mul_adjoint y := by
    simpa only [fullFamily_apply] using positiveBottAnchorRow_mul_adjoint

/-- The upper Bott frame now lands in the actual fixed anchor projection. -/
def positiveBottUpperAnchorIso :
    ProjectionIso
      (bottProjection.pullback upperInclusion)
      (bottProjection.pullback (positiveBottAnchorConstant Upper)) :=
  canonicalUpperBottRowIso.trans (positiveBottAnchorRowIso Upper).symm

/-- The lower Bott frame lands in the same anchor projection. -/
def positiveBottLowerAnchorIso :
    ProjectionIso
      (bottProjection.pullback lowerInclusion)
      (bottProjection.pullback (positiveBottAnchorConstant Lower)) :=
  canonicalLowerBottRowIso.trans (positiveBottAnchorRowIso Lower).symm

/-- The explicit upper frame is the identity partial isometry at the anchor. -/
theorem positiveBottUpperAnchorIso_basepoint :
    positiveBottUpperAnchorIso.hom (equatorToUpper positiveBottAnchor) =
      bottProjection positiveBottAnchor.1 := by
  change positiveBottAnchorRowᴴ * positiveBottAnchorRow = _
  exact positiveBottAnchorRow_adjoint_mul

/-- The two original Bott rows coincide at complex equator coordinate one. -/
theorem canonicalBottRows_agree_anchor :
    canonicalLowerBottRowIso.hom (equatorToLower positiveBottAnchor) =
      positiveBottAnchorRow := by
  let U : Matrix (Fin 1) (Fin 2) ℂ := positiveBottAnchorRow
  let V : Matrix (Fin 1) (Fin 2) ℂ :=
    canonicalLowerBottRowIso.hom (equatorToLower positiveBottAnchor)
  have hVU : V * Uᴴ = 1 := by
    simpa [U, V, positiveBottAnchorRow, positiveBottAnchor,
      circleToUpper, circleToLower] using
      (canonicalBottRows_transition (1 : Circle))
  have hUP : Uᴴ * U = bottProjection positiveBottAnchor.1 :=
    positiveBottAnchorRow_adjoint_mul
  have hVP : Vᴴ * V = bottProjection positiveBottAnchor.1 :=
    canonicalLowerBottRowIso.adjoint_mul (equatorToLower positiveBottAnchor)
  have hVV : V * Vᴴ = 1 := by
    simpa only [V, fullFamily_apply] using
      canonicalLowerBottRowIso.mul_adjoint (equatorToLower positiveBottAnchor)
  have hVSP : V * bottProjection positiveBottAnchor.1 = V := by
    calc
      V * bottProjection positiveBottAnchor.1 = V * (Vᴴ * V) := by rw [hVP]
      _ = (V * Vᴴ) * V := by rw [Matrix.mul_assoc]
      _ = V := by rw [hVV, Matrix.one_mul]
  change V = U
  calc
    V = V * bottProjection positiveBottAnchor.1 := hVSP.symm
    _ = (V * Uᴴ) * U := by rw [← hUP, Matrix.mul_assoc]
    _ = U := by rw [hVU, Matrix.one_mul]

/-- The lower anchor frame also has identity value at the anchor. -/
theorem positiveBottLowerAnchorIso_basepoint :
    positiveBottLowerAnchorIso.hom (equatorToLower positiveBottAnchor) =
      bottProjection positiveBottAnchor.1 := by
  change positiveBottAnchorRowᴴ *
    canonicalLowerBottRowIso.hom (equatorToLower positiveBottAnchor) = _
  rw [canonicalBottRows_agree_anchor]
  exact positiveBottAnchorRow_adjoint_mul

/-- The actual change of the two anchor frames is `w` times the fixed Bott line. -/
theorem positiveBottAnchorIso_transition (w : Circle) :
    positiveBottLowerAnchorIso.hom
        (circleToLower (complexCircleToCircleOne w)) *
      (positiveBottUpperAnchorIso.hom
        (circleToUpper (complexCircleToCircleOne w)))ᴴ =
      (w : ℂ) • bottProjection positiveBottAnchor.1 := by
  let U := canonicalUpperBottRowIso.hom
    (circleToUpper (complexCircleToCircleOne w))
  let V := canonicalLowerBottRowIso.hom
    (circleToLower (complexCircleToCircleOne w))
  have hVU : V * Uᴴ = (w : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
    canonicalBottRows_transition w
  change (positiveBottAnchorRowᴴ * V) *
    (positiveBottAnchorRowᴴ * U)ᴴ = _
  calc
    (positiveBottAnchorRowᴴ * V) * (positiveBottAnchorRowᴴ * U)ᴴ =
        positiveBottAnchorRowᴴ * (V * Uᴴ) * positiveBottAnchorRow := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    _ = positiveBottAnchorRowᴴ *
          ((w : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
          positiveBottAnchorRow := by rw [hVU]
    _ = (w : ℂ) • (positiveBottAnchorRowᴴ * positiveBottAnchorRow) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    _ = (w : ℂ) • bottProjection positiveBottAnchor.1 := by
      rw [positiveBottAnchorRow_adjoint_mul]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition
