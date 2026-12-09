module

public import StableAdams.AlgebraicTopology.KTheory.BottClass.HemisphereFrames
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.PowerLoopAdditivity
public import StableAdams.AlgebraicTopology.KTheory.BottClass.InfiniteOrder.LineColumn
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.BottClass.HemisphereCoordinates
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix

private theorem bott_complex_relation_local (s : SphereTwo) :
    star (sphereTwo_complex s) * sphereTwo_complex s =
      1 - (s.1 2 : ℂ)^2 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  have h := sphereTwo_complex_normSq s
  exact_mod_cast (show Complex.normSq (sphereTwo_complex s) = 1 - (s.1 2)^2 by linarith)

private theorem north_outer (s : SphereTwo) :
    lineColumn (bottNorthVector s) * (lineColumn (bottNorthVector s))ᴴ =
      (2 * (1 + (s.1 2 : ℂ))) • bottMatrix s := by
  have hw := bott_complex_relation_local s
  change lineColumn (bottNorthVector s) * (lineColumn (bottNorthVector s))ᴴ =
    (2 * (1 + (s.1 2 : ℂ))) •
      !![(1 + (s.1 2 : ℂ)) / 2, star (sphereTwo_complex s) / 2;
         sphereTwo_complex s / 2, (1 - (s.1 2 : ℂ)) / 2]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [lineColumn, bottNorthVector, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.smul_apply]
  all_goals try ring
  rw [mul_comm] at hw
  simpa only [starRingEnd_apply] using hw


private theorem south_outer (s : SphereTwo) :
    lineColumn (bottSouthVector s) * (lineColumn (bottSouthVector s))ᴴ =
      (2 * (1 - (s.1 2 : ℂ))) • bottMatrix s := by
  have hw := bott_complex_relation_local s
  change lineColumn (bottSouthVector s) * (lineColumn (bottSouthVector s))ᴴ =
    (2 * (1 - (s.1 2 : ℂ))) •
      !![(1 + (s.1 2 : ℂ)) / 2, star (sphereTwo_complex s) / 2;
         sphereTwo_complex s / 2, (1 - (s.1 2 : ℂ)) / 2]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [lineColumn, bottSouthVector, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.smul_apply]
  all_goals try ring
  simpa only [starRingEnd_apply] using hw


private def northDenom (x : Upper) : ℝ :=
  Real.sqrt (2 * (1 + x.1.1 2))

private def southDenom (x : Lower) : ℝ :=
  Real.sqrt (2 * (1 - x.1.1 2))

private theorem northDenom_pos (x : Upper) : 0 < northDenom x := by
  apply Real.sqrt_pos.2
  have hx := bottUpperHeight_nonneg x
  dsimp [northDenom]
  linarith

private theorem southDenom_pos (x : Lower) : 0 < southDenom x := by
  apply Real.sqrt_pos.2
  have hx := bottLowerHeight_nonpos x
  dsimp [southDenom]
  linarith

private theorem northDenom_sq (x : Upper) :
    northDenom x ^ 2 = 2 * (1 + x.1.1 2) := by
  unfold northDenom
  exact Real.sq_sqrt (by linarith [bottUpperHeight_nonneg x])

private theorem southDenom_sq (x : Lower) :
    southDenom x ^ 2 = 2 * (1 - x.1.1 2) := by
  unfold southDenom
  exact Real.sq_sqrt (by linarith [bottLowerHeight_nonpos x])

private def northScale (x : Upper) : ℂ := ((northDenom x : ℝ) : ℂ)⁻¹
private def southScale (x : Lower) : ℂ := ((southDenom x : ℝ) : ℂ)⁻¹

private theorem northScale_star (x : Upper) : star (northScale x) = northScale x := by
  simp [northScale, Complex.star_def]

private theorem southScale_star (x : Lower) : star (southScale x) = southScale x := by
  simp [southScale, Complex.star_def]

private theorem northScale_cancel (x : Upper) :
    northScale x * northScale x * (2 * (1 + (x.1.1 2 : ℂ))) = 1 := by
  have hd : (northDenom x : ℂ)^2 = 2 * (1 + (x.1.1 2 : ℂ)) := by
    norm_cast
    simpa using northDenom_sq x
  rw [← hd]
  simp only [northScale, ← pow_two]
  field_simp [Complex.ofReal_ne_zero.mpr (northDenom_pos x).ne']

private theorem southScale_cancel (x : Lower) :
    southScale x * southScale x * (2 * (1 - (x.1.1 2 : ℂ))) = 1 := by
  have hd : (southDenom x : ℂ)^2 = 2 * (1 - (x.1.1 2 : ℂ)) := by
    norm_cast
    simpa using southDenom_sq x
  rw [← hd]
  simp only [southScale, ← pow_two]
  field_simp [Complex.ofReal_ne_zero.mpr (southDenom_pos x).ne']

private def northFrame (x : Upper) : Matrix (Fin 1) (Fin 2) ℂ :=
  northScale x • (lineColumn (bottNorthVector x.1))ᴴ

private def southFrame (x : Lower) : Matrix (Fin 1) (Fin 2) ℂ :=
  southScale x • (lineColumn (bottSouthVector x.1))ᴴ

private theorem northFrame_adjoint_mul (x : Upper) :
    (northFrame x)ᴴ * northFrame x = bottMatrix x.1 := by
  simp only [northFrame, Matrix.conjTranspose_smul, northScale_star,
    Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, north_outer]
  rw [← mul_assoc, northScale_cancel]
  simp

private theorem southFrame_adjoint_mul (x : Lower) :
    (southFrame x)ᴴ * southFrame x = bottMatrix x.1 := by
  simp only [southFrame, Matrix.conjTranspose_smul, southScale_star,
    Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, south_outer]
  rw [← mul_assoc, southScale_cancel]
  simp


private theorem northFrame_mul_adjoint (x : Upper) :
    northFrame x * (northFrame x)ᴴ = 1 := by
  have htr : (northFrame x * (northFrame x)ᴴ).trace = 1 := by
    rw [Matrix.trace_mul_comm, northFrame_adjoint_mul]
    exact bottMatrix_trace x.1
  ext i j
  fin_cases i
  fin_cases j
  simpa [Matrix.trace_fin_one] using htr

private theorem southFrame_mul_adjoint (x : Lower) :
    southFrame x * (southFrame x)ᴴ = 1 := by
  have htr : (southFrame x * (southFrame x)ᴴ).trace = 1 := by
    rw [Matrix.trace_mul_comm, southFrame_adjoint_mul]
    exact bottMatrix_trace x.1
  ext i j
  fin_cases i
  fin_cases j
  simpa [Matrix.trace_fin_one] using htr

private theorem continuous_northDenom : Continuous northDenom := by
  unfold northDenom
  fun_prop

private theorem continuous_southDenom : Continuous southDenom := by
  unfold southDenom
  fun_prop

private theorem continuous_northScale : Continuous northScale := by
  unfold northScale
  exact (Complex.continuous_ofReal.comp continuous_northDenom).inv₀
    (fun x => Complex.ofReal_ne_zero.mpr (northDenom_pos x).ne')

private theorem continuous_southScale : Continuous southScale := by
  unfold southScale
  exact (Complex.continuous_ofReal.comp continuous_southDenom).inv₀
    (fun x => Complex.ofReal_ne_zero.mpr (southDenom_pos x).ne')

private theorem continuous_northFrame : Continuous northFrame := by
  have hv : Continuous (fun x : Upper => bottNorthVector x.1) :=
    continuous_bottNorthVector.comp continuous_subtype_val
  have hc : Continuous (fun x : Upper => lineColumn (bottNorthVector x.1)) := by
    refine continuous_matrix fun i j => ?_
    change Continuous (fun x : Upper => bottNorthVector x.1 i)
    exact (continuous_apply i).comp hv
  exact continuous_northScale.smul hc.matrix_conjTranspose

private theorem continuous_southFrame : Continuous southFrame := by
  have hv : Continuous (fun x : Lower => bottSouthVector x.1) :=
    continuous_bottSouthVector.comp continuous_subtype_val
  have hc : Continuous (fun x : Lower => lineColumn (bottSouthVector x.1)) := by
    refine continuous_matrix fun i j => ?_
    change Continuous (fun x : Lower => bottSouthVector x.1 i)
    exact (continuous_apply i).comp hv
  exact continuous_southScale.smul hc.matrix_conjTranspose

/-- A rank-one Bott clutching with no stabilizing columns. -/
def canonicalBottAlignedClutching : AlignedClutching bottProjection 1 0 where
  upper := {
    hom := northFrame
    continuous_hom := continuous_northFrame
    adjoint_mul := by
      intro x
      rw [blockDirectSum_fullZero]
      exact northFrame_adjoint_mul x
    mul_adjoint := by
      intro x
      simpa only [fullFamily_apply] using northFrame_mul_adjoint x
  }
  lower := {
    hom := southFrame
    continuous_hom := continuous_southFrame
    adjoint_mul := by
      intro x
      rw [blockDirectSum_fullZero]
      exact southFrame_adjoint_mul x
    mul_adjoint := by
      intro x
      simpa only [fullFamily_apply] using southFrame_mul_adjoint x
  }


private theorem canonicalBottLoop_matrix (u : CircleOne) :
    (canonicalBottAlignedClutching.unitaryLoop u).1 =
      southFrame (circleToLower u) * (northFrame (circleToUpper u))ᴴ := by
  have h := AlignedClutching.unitaryLoop_at_equator
    canonicalBottAlignedClutching (circleToEquator u)
  have hu : circleEquatorHomeomorph.symm (circleToEquator u) = u :=
    circleEquatorHomeomorph.symm_apply_apply u
  rw [hu] at h
  exact h

private theorem canonicalBottLoop_coe (u : CircleOne) :
    ((canonicalBottAlignedClutching.unitaryLoop u).1) 0 0 =
      sphereTwo_complex (circleToEquator u).1 := by
  rw [canonicalBottLoop_matrix]
  have hzu : (circleToUpper u).1.1 2 = 0 := bottEquatorHeight_zero u
  have hzl : (circleToLower u).1.1 2 = 0 := bottEquatorHeight_zero u
  have hsphU : (circleToUpper u).1 = (circleToEquator u).1 := rfl
  have hsphL : (circleToLower u).1 = (circleToEquator u).1 := rfl
  have hs : southScale (circleToLower u) = northScale (circleToUpper u) := by
    simp [southScale, northScale, southDenom, northDenom, hzu, hzl]
  have hc : northScale (circleToUpper u) * northScale (circleToUpper u) * 2 = 1 := by
    have h := northScale_cancel (circleToUpper u)
    simpa [hzu] using h
  have hz : (circleToEquator u).1.1 2 = 0 := bottEquatorHeight_zero u
  simp [southFrame, northFrame, Matrix.mul_apply, Matrix.conjTranspose_apply,
    lineColumn, bottSouthVector, bottNorthVector,
    Fin.sum_univ_succ, Fin.sum_univ_zero, hsphU, hsphL,
    hs, northScale_star]
  simp only [hz, Complex.ofReal_zero, add_zero, sub_zero, mul_one, one_mul]
  calc
    _ = (northScale (circleToUpper u) * northScale (circleToUpper u) * 2) *
        sphereTwo_complex (circleToEquator u).1 := by ring
    _ = _ := by rw [hc]; ring


/-- The canonical rank-one Bott transition is the positive first-power
unitary loop on the literal Euclidean equator circle. -/
theorem canonicalBottLoop_eq_diagonalPowerOne :
    canonicalBottAlignedClutching.unitaryLoop =
      unitaryDiagonalLoop 0 (circleOnePowerLoop 1) := by
  apply ContinuousMap.ext
  intro u
  apply Subtype.ext
  ext i j
  fin_cases i
  fin_cases j
  have hz := bottEquatorComplex_eq_coe (complexCircleToCircleOne.symm u)
  rw [complexCircleToCircleOne.apply_symm_apply] at hz
  have hc := canonicalBottLoop_coe u
  simpa [unitaryDiagonalLoop, unitaryDiagonalMap, unitaryDiagonalSection,
    unitaryDiagonal, unitaryDiagonalEntries, circleOnePowerLoop,
    ScalarWinding.powerLoop] using hc.trans hz

/-- The positive degree-one explicit loop projector represents the actual
pointed Bott line class, without a stabilization or SU connectivity premise. -/
theorem bottReducedKZero_eq_transitionPowerClass_one :
    bottReducedKZero bottNorth = transitionPowerClass 1 := by
  let U := unitaryDiagonalLoop 0 (circleOnePowerLoop 1)
  let d := loopSphereAlignedClutching (unitaryAdjointLoop U)
  have hloop : canonicalBottAlignedClutching.unitaryLoop = d.unitaryLoop := by
    rw [canonicalBottLoop_eq_diagonalPowerOne]
    exact (loopSphereAlignedClutching_realizes_unitaryLoop U).symm
  have hK : bottProjection.toKZero =
      (loopSphereProjection (unitaryAdjointLoop U)).toKZero :=
    toKZero_eq_of_homotopic_alignedClutching
      bottProjection (loopSphereProjection (unitaryAdjointLoop U))
      canonicalBottAlignedClutching d (hloop ▸ ContinuousMap.Homotopic.refl _)
  exact congrArg (KZeroSpace.reducedPart bottNorth) hK

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition
