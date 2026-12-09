module

public import StableAdams.Geometry.Manifold.Degree.HomotopyInvariance
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import StableAdams.Geometry.Manifold.PontryaginThom.Generator
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.UniformSpace.Uniformizable
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section



/-!
# A localized form invariant for the diagonal sphere generator

This file constructs a smooth nonnegative form supported near the north pole,
uses it to detect the orientation of the explicit diagonal generator, and
deduces that the generator has infinite order.
-/

noncomputable section

open scoped Topology ContDiff RealInnerProductSpace unitInterval
open Set Function Topology.Homotopy Metric

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

open DiagonalRegularValueData

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (d + 1))
local notation "D" => EuclideanSpace ℝ (Fin d)
local notation "V" => Fin d → ℝ

/-! ## A north-pole bump -/

/-- A standard smooth bump centred at the north pole, with prescribed outer
radius. -/
def northPoleBump (d : ℕ) (r : ℝ) (hr : 0 < r) :
    ContDiffBump (eLast d) where
  rIn := r / 2
  rOut := r
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

theorem contDiff_northPoleBump (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ ∞ (↑(northPoleBump d r hr) : E → ℝ) :=
  (northPoleBump d r hr).contDiff

theorem northPoleBump_nonneg (r : ℝ) (hr : 0 < r) (x : E) :
    0 ≤ northPoleBump d r hr x :=
  (northPoleBump d r hr).nonneg

@[simp] theorem northPoleBump_at_north (r : ℝ) (hr : 0 < r) :
    northPoleBump d r hr (eLast d) = 1 := by
  apply (northPoleBump d r hr).one_of_mem_closedBall
  simp [northPoleBump]
  linarith

theorem support_northPoleBump (r : ℝ) (hr : 0 < r) :
    Function.support (↑(northPoleBump d r hr) : E → ℝ) =
      Metric.ball (eLast d) r := by
  simpa [northPoleBump] using (northPoleBump d r hr).support_eq

/-! ## The smooth ambient generator and its oriented coefficient -/

/-- The ordinary coordinate space, continuously and linearly identified with
the Euclidean `PiLp` model used for the sphere construction. -/
def piToEuclideanLinearMap (d : ℕ) :
    (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun v := WithLp.toLp 2 v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def piToEuclideanCLM (d : ℕ) :
    (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearMap := piToEuclideanLinearMap d
  cont := (PiLp.uniformContinuous_toLp (2 : ENNReal)
    (fun _ : Fin d ↦ ℝ)).continuous

@[simp] theorem piToEuclideanCLM_apply (v : Fin d → ℝ) :
    piToEuclideanCLM d v = WithLp.toLp 2 v := rfl

/-- The centre of the real unit cube. -/
def diagonalRealCubeCenter (d : ℕ) : Fin d → ℝ := fun _ ↦ 1 / 2

/-- Translation of ordinary real cube coordinates to the Euclidean coordinates
used by `diagonalGeneratorMap`. -/
def diagonalCenteredAmbient (v : V) : D :=
  piToEuclideanCLM d v - piToEuclideanCLM d (diagonalRealCubeCenter d)

theorem contDiff_diagonalCenteredAmbient :
    ContDiff ℝ ∞ (diagonalCenteredAmbient (d := d)) :=
  (piToEuclideanCLM d).contDiff.sub contDiff_const

@[simp] theorem diagonalCenteredAmbient_center :
    diagonalCenteredAmbient (diagonalRealCubeCenter d) = 0 := by
  simp [diagonalCenteredAmbient]

/-- The explicit diagonal generator, extended smoothly to all real cube
coordinates. -/
def diagonalGeneratorAmbient (d : ℕ) (v : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  diagonalGeneratorMap d (diagonalCenteredAmbient v)

theorem contDiff_diagonalGeneratorAmbient :
    ContDiff ℝ ∞ (diagonalGeneratorAmbient d) :=
  contDiff_diagonalGeneratorMap.comp contDiff_diagonalCenteredAmbient

@[simp] theorem diagonalGeneratorAmbient_center :
    diagonalGeneratorAmbient d (diagonalRealCubeCenter d) = eLast d := by
  simp [diagonalGeneratorAmbient]

/-- The coefficient of the pullback of the unweighted horizontal volume form. -/
def diagonalGeneratorCoefficient (d : ℕ) (v : Fin d → ℝ) : ℝ :=
  pullbackForm (fun _ ↦ ambientHorizontalVolumeForm d)
      (diagonalGeneratorAmbient d) v (piStandardBasis d)

theorem continuous_diagonalGeneratorCoefficient :
    Continuous (diagonalGeneratorCoefficient d) := by
  have h : Continuous
      (pullbackForm (fun _ : E ↦ ambientHorizontalVolumeForm d)
        (diagonalGeneratorAmbient d)) :=
    (differentiable_pullbackForm (differentiable_const _)
      contDiff_diagonalGeneratorAmbient).continuous
  exact (ContinuousEvalConst.continuous_eval_const (piStandardBasis d)).comp h

theorem hasFDerivAt_diagonalCenteredAmbient (v : V) :
    HasFDerivAt (diagonalCenteredAmbient (d := d)) (piToEuclideanCLM d) v := by
  exact (piToEuclideanCLM d).hasFDerivAt.sub_const _

theorem fderiv_diagonalGeneratorHorizontal_ambient_center :
    fderiv ℝ
        (fun v : V ↦ initCLM d (diagonalGeneratorAmbient d v))
        (diagonalRealCubeCenter d) =
      ((8 : ℝ) • ContinuousLinearMap.id ℝ D).comp
        (piToEuclideanCLM d) := by
  have hout : HasFDerivAt (diagonalGeneratorHorizontal d)
      ((8 : ℝ) • ContinuousLinearMap.id ℝ D)
      (diagonalCenteredAmbient (diagonalRealCubeCenter d)) := by
    simpa using (hasFDerivAt_diagonalGeneratorHorizontal (d := d))
  have h := hout.comp
      (diagonalRealCubeCenter d)
        (hasFDerivAt_diagonalCenteredAmbient (d := d)
          (diagonalRealCubeCenter d))
  have heq : (fun v : V ↦ initCLM d (diagonalGeneratorAmbient d v)) =
      diagonalGeneratorHorizontal d ∘ diagonalCenteredAmbient := rfl
  rw [heq]
  exact h.fderiv

theorem piToEuclideanCLM_piStandardBasis (i : Fin d) :
    piToEuclideanCLM d (piStandardBasis d i) =
      EuclideanSpace.basisFun (Fin d) ℝ i := by
  rw [EuclideanSpace.basisFun_apply]
  ext j
  rw [piToEuclideanCLM_apply]
  rw [WithLp.ofLp_toLp]
  simp [piStandardBasis, EuclideanSpace.single, Pi.single_apply]

theorem horizontalVolumeForm_basisFun :
    horizontalVolumeForm d (EuclideanSpace.basisFun (Fin d) ℝ) = 1 := by
  letI : Fact (Module.finrank ℝ D = d) :=
    ⟨finrank_euclideanSpace_fin⟩
  change (horizontalOrientation d).volumeForm
      (EuclideanSpace.basisFun (Fin d) ℝ) = 1
  have hvol : (horizontalOrientation d).volumeForm =
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det :=
    Orientation.volumeForm_robust (horizontalOrientation d)
      (EuclideanSpace.basisFun (Fin d) ℝ) (by rfl)
  rw [hvol]
  exact Module.Basis.det_self _

theorem diagonalGeneratorCoefficient_center_pos :
    0 < diagonalGeneratorCoefficient d (diagonalRealCubeCenter d) := by
  unfold diagonalGeneratorCoefficient pullbackForm ambientHorizontalVolumeForm
  rw [diagonalGeneratorAmbient_center]
  change 0 < horizontalVolumeForm d (fun i ↦
    initCLM d (fderiv ℝ (diagonalGeneratorAmbient d)
      (diagonalRealCubeCenter d) (piStandardBasis d i)))
  have hchain :
      fderiv ℝ (fun v : V ↦ initCLM d (diagonalGeneratorAmbient d v))
          (diagonalRealCubeCenter d) =
        (initCLM d).comp (fderiv ℝ (diagonalGeneratorAmbient d)
          (diagonalRealCubeCenter d)) := by
    exact ((initCLM d).hasFDerivAt.comp (diagonalRealCubeCenter d)
      ((contDiff_diagonalGeneratorAmbient (d := d)).differentiable
        (by simp) (diagonalRealCubeCenter d)).hasFDerivAt).fderiv
  change 0 < horizontalVolumeForm d (fun i ↦
    ((initCLM d).comp (fderiv ℝ (diagonalGeneratorAmbient d)
      (diagonalRealCubeCenter d))) (piStandardBasis d i))
  rw [← hchain]
  rw [fderiv_diagonalGeneratorHorizontal_ambient_center]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, piToEuclideanCLM_piStandardBasis]
  rw [ContinuousAlternatingMap.map_smul_univ]
  rw [horizontalVolumeForm_basisFun]
  simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  positivity

/-! ## Localizing the coefficient to its positive sheet -/

theorem piToEuclideanCLM_injective :
    Function.Injective (piToEuclideanCLM d) := by
  intro v w h
  apply WithLp.toLp_injective (2 : ENNReal)
  simpa only [piToEuclideanCLM_apply] using h

theorem diagonalCenteredAmbient_eq_zero_iff (v : V) :
    diagonalCenteredAmbient v = 0 ↔ v = diagonalRealCubeCenter d := by
  rw [diagonalCenteredAmbient, sub_eq_zero]
  exact (piToEuclideanCLM_injective (d := d)).eq_iff

theorem diagonalGeneratorAmbient_eq_north_iff (v : V) :
    diagonalGeneratorAmbient d v = eLast d ↔
      v = diagonalRealCubeCenter d := by
  change (diagonalGeneratorMap d (diagonalCenteredAmbient v) : E) = eLast d ↔ _
  rw [← ptNorthPole_coe, Subtype.coe_inj,
    diagonalGeneratorMap_eq_ptNorthPole_iff,
    diagonalCenteredAmbient_eq_zero_iff]

/-- Cube points on which the unweighted oriented coefficient is not positive. -/
def diagonalGeneratorBadSet (d : ℕ) : Set (Fin d → ℝ) :=
  Set.Icc 0 1 ∩ {v | diagonalGeneratorCoefficient d v ≤ 0}

theorem isCompact_diagonalGeneratorBadSet :
    IsCompact (diagonalGeneratorBadSet d) := by
  apply isCompact_Icc.inter_right
  exact isClosed_le continuous_diagonalGeneratorCoefficient continuous_const

theorem north_not_mem_diagonalGeneratorBadImage :
    eLast d ∉ diagonalGeneratorAmbient d '' diagonalGeneratorBadSet d := by
  rintro ⟨v, hv, hvnorth⟩
  have hvcenter : v = diagonalRealCubeCenter d :=
    (diagonalGeneratorAmbient_eq_north_iff v).mp hvnorth
  subst v
  exact (not_le_of_gt diagonalGeneratorCoefficient_center_pos) hv.2

theorem exists_diagonalGeneratorBumpRadius :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      Metric.ball (eLast d) r ⊆
        (diagonalGeneratorAmbient d '' diagonalGeneratorBadSet d)ᶜ := by
  have himage : IsCompact
      (diagonalGeneratorAmbient d '' diagonalGeneratorBadSet d) :=
    isCompact_diagonalGeneratorBadSet.image
      contDiff_diagonalGeneratorAmbient.continuous
  have hopen : IsOpen
      (diagonalGeneratorAmbient d '' diagonalGeneratorBadSet d)ᶜ :=
    himage.isClosed.isOpen_compl
  have hnorth : eLast d ∈
      (diagonalGeneratorAmbient d '' diagonalGeneratorBadSet d)ᶜ :=
    north_not_mem_diagonalGeneratorBadImage
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (eLast d) hnorth
  refine ⟨min ε (1 / 2), lt_min hε (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  exact (Metric.ball_subset_ball (min_le_left _ _)).trans hball

/-- A radius small enough that the corresponding target bump only sees the
positive local sheet of the explicit generator. -/
def diagonalGeneratorBumpRadius (d : ℕ) : ℝ :=
  Classical.choose (exists_diagonalGeneratorBumpRadius (d := d))

theorem diagonalGeneratorBumpRadius_pos :
    0 < diagonalGeneratorBumpRadius d :=
  (Classical.choose_spec (exists_diagonalGeneratorBumpRadius (d := d))).1

theorem diagonalGeneratorBumpRadius_lt_one :
    diagonalGeneratorBumpRadius d < 1 :=
  (Classical.choose_spec (exists_diagonalGeneratorBumpRadius (d := d))).2.1

theorem diagonalGeneratorBump_ball_good :
    Metric.ball (eLast d) (diagonalGeneratorBumpRadius d) ⊆
      (diagonalGeneratorAmbient d '' diagonalGeneratorBadSet d)ᶜ :=
  (Classical.choose_spec (exists_diagonalGeneratorBumpRadius (d := d))).2.2

/-- The localized nonnegative weight used in the form detector. -/
def diagonalGeneratorWeight (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
  northPoleBump d (diagonalGeneratorBumpRadius d)
    (diagonalGeneratorBumpRadius_pos (d := d))

theorem contDiff_diagonalGeneratorWeight :
    ContDiff ℝ ∞ (diagonalGeneratorWeight d) :=
  contDiff_northPoleBump (d := d) _
    (diagonalGeneratorBumpRadius_pos (d := d))

theorem diagonalGeneratorWeight_nonneg (x : E) :
    0 ≤ diagonalGeneratorWeight d x :=
  northPoleBump_nonneg (d := d) _
    (diagonalGeneratorBumpRadius_pos (d := d)) x

@[simp] theorem diagonalGeneratorWeight_north :
    diagonalGeneratorWeight d (eLast d) = 1 :=
  northPoleBump_at_north (d := d) _
    (diagonalGeneratorBumpRadius_pos (d := d))

theorem diagonalGeneratorWeight_support :
    Function.support (diagonalGeneratorWeight d) =
      Metric.ball (eLast d) (diagonalGeneratorBumpRadius d) :=
  support_northPoleBump (d := d) _
    (diagonalGeneratorBumpRadius_pos (d := d))

theorem diagonalGeneratorCoefficient_pos_of_weight_ne_zero
    {v : V} (hv : v ∈ Set.Icc (0 : V) 1)
    (hw : diagonalGeneratorWeight d (diagonalGeneratorAmbient d v) ≠ 0) :
    0 < diagonalGeneratorCoefficient d v := by
  have htarget : diagonalGeneratorAmbient d v ∈
      Metric.ball (eLast d) (diagonalGeneratorBumpRadius d) := by
    rw [← diagonalGeneratorWeight_support]
    exact hw
  have hgood := diagonalGeneratorBump_ball_good htarget
  by_contra hpos
  push_neg at hpos
  exact hgood ⟨v, ⟨hv, hpos⟩, rfl⟩

/-! ## Strict positivity on the explicit generator -/

@[simp] theorem diagonalCenteredAmbient_apply (v : V) (i : Fin d) :
    diagonalCenteredAmbient v i = v i - 1 / 2 := by
  simp [diagonalCenteredAmbient, diagonalRealCubeCenter]

theorem norm_diagonalCenteredAmbient_ge_half_of_not_mem_cube
    {v : V} (hv : v ∉ Set.Icc (0 : V) 1) :
    1 / 2 ≤ ‖diagonalCenteredAmbient v‖ := by
  have hex : ∃ i : Fin d, v i < 0 ∨ 1 < v i := by
    by_contra h
    push_neg at h
    apply hv
    exact ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩
  obtain ⟨i, hi | hi⟩ := hex
  · have hcoord := PiLp.norm_apply_le (diagonalCenteredAmbient v) i
    rw [diagonalCenteredAmbient_apply, Real.norm_eq_abs] at hcoord
    have habs : 1 / 2 ≤ |v i - 1 / 2| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    exact habs.trans hcoord
  · have hcoord := PiLp.norm_apply_le (diagonalCenteredAmbient v) i
    rw [diagonalCenteredAmbient_apply, Real.norm_eq_abs] at hcoord
    have habs : 1 / 2 ≤ |v i - 1 / 2| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    exact habs.trans hcoord

theorem diagonalGeneratorAmbient_eq_south_of_not_mem_cube
    {v : V} (hv : v ∉ Set.Icc (0 : V) 1) :
    diagonalGeneratorAmbient d v = -eLast d := by
  have hmap := diagonalGeneratorMap_eq_southPole_of_norm_ge
    (d := d) (norm_diagonalCenteredAmbient_ge_half_of_not_mem_cube hv)
  exact congrArg Subtype.val hmap

theorem dist_neg_eLast_eLast :
    dist (-eLast d) (eLast d) = 2 := by
  rw [dist_eq_norm]
  have h : -eLast d - eLast d = (-2 : ℝ) • eLast d := by module
  rw [h, norm_smul, norm_eLast, mul_one, Real.norm_eq_abs]
  norm_num

@[simp] theorem diagonalGeneratorWeight_south :
    diagonalGeneratorWeight d (-eLast d) = 0 := by
  by_contra hne
  have hmem : -eLast d ∈ Function.support (diagonalGeneratorWeight d) := hne
  rw [diagonalGeneratorWeight_support, Metric.mem_ball,
    dist_neg_eLast_eLast] at hmem
  linarith [diagonalGeneratorBumpRadius_lt_one (d := d)]

/-- The scalar pullback coefficient of the localized form along the explicit
ambient generator. -/
def diagonalGeneratorFormIntegrand (d : ℕ) (v : Fin d → ℝ) : ℝ :=
  pullbackForm
      (weightedHorizontalForm (diagonalGeneratorWeight d))
      (diagonalGeneratorAmbient d) v (piStandardBasis d)

theorem diagonalGeneratorFormIntegrand_eq (v : V) :
    diagonalGeneratorFormIntegrand d v =
      diagonalGeneratorWeight d (diagonalGeneratorAmbient d v) *
        diagonalGeneratorCoefficient d v := by
  simp [diagonalGeneratorFormIntegrand, diagonalGeneratorCoefficient,
    pullbackForm, weightedHorizontalForm]

theorem continuous_diagonalGeneratorFormIntegrand :
    Continuous (diagonalGeneratorFormIntegrand d) := by
  have hpull : Differentiable ℝ
      (pullbackForm
        (weightedHorizontalForm (diagonalGeneratorWeight d))
        (diagonalGeneratorAmbient d)) :=
    differentiable_pullbackForm
      ((contDiff_weightedHorizontalForm
        (contDiff_diagonalGeneratorWeight (d := d))).differentiable (by simp))
      contDiff_diagonalGeneratorAmbient
  exact (ContinuousEvalConst.continuous_eval_const (piStandardBasis d)).comp
    hpull.continuous

theorem diagonalGeneratorFormIntegrand_nonneg (v : V) :
    0 ≤ diagonalGeneratorFormIntegrand d v := by
  rw [diagonalGeneratorFormIntegrand_eq]
  by_cases hv : v ∈ Set.Icc (0 : V) 1
  · by_cases hw : diagonalGeneratorWeight d (diagonalGeneratorAmbient d v) = 0
    · simp [hw]
    · exact mul_nonneg (diagonalGeneratorWeight_nonneg _)
        (diagonalGeneratorCoefficient_pos_of_weight_ne_zero hv hw).le
  · rw [diagonalGeneratorAmbient_eq_south_of_not_mem_cube hv,
      diagonalGeneratorWeight_south, zero_mul]

theorem diagonalGeneratorFormIntegrand_center_pos :
    0 < diagonalGeneratorFormIntegrand d (diagonalRealCubeCenter d) := by
  rw [diagonalGeneratorFormIntegrand_eq, diagonalGeneratorAmbient_center,
    diagonalGeneratorWeight_north, one_mul]
  exact diagonalGeneratorCoefficient_center_pos

theorem diagonalGeneratorFormIntegrand_eq_zero_of_not_mem_cube
    {v : V} (hv : v ∉ Set.Icc (0 : V) 1) :
    diagonalGeneratorFormIntegrand d v = 0 := by
  rw [diagonalGeneratorFormIntegrand_eq,
    diagonalGeneratorAmbient_eq_south_of_not_mem_cube hv,
    diagonalGeneratorWeight_south, zero_mul]

theorem hasCompactSupport_diagonalGeneratorFormIntegrand :
    HasCompactSupport (diagonalGeneratorFormIntegrand d) := by
  apply HasCompactSupport.intro isCompact_Icc
  exact fun v hv ↦ diagonalGeneratorFormIntegrand_eq_zero_of_not_mem_cube hv

/-- The localized horizontal form evaluates strictly positively on the
explicit diagonal generator. -/
theorem smoothFormIntegral_diagonalGeneratorAmbient_pos :
    0 < smoothFormIntegral
      (weightedHorizontalForm (diagonalGeneratorWeight d))
      (diagonalGeneratorAmbient d) := by
  have hfull : 0 < ∫ v : V, diagonalGeneratorFormIntegrand d v :=
    continuous_diagonalGeneratorFormIntegrand.integral_pos_of_hasCompactSupport_nonneg_nonzero
      hasCompactSupport_diagonalGeneratorFormIntegrand
      diagonalGeneratorFormIntegrand_nonneg
      (ne_of_gt diagonalGeneratorFormIntegrand_center_pos)
  unfold smoothFormIntegral
  change 0 < ∫ v : V in Set.Icc (0 : V) 1,
    diagonalGeneratorFormIntegrand d v
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun v hv ↦ diagonalGeneratorFormIntegrand_eq_zero_of_not_mem_cube hv)]
  exact hfull

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

noncomputable section

open scoped Topology ContDiff RealInnerProductSpace unitInterval
open Set Function Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

variable {d : ℕ}

local notation "V" => Fin d → ℝ
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

open DiagonalRegularValueData
open SmoothHomotopyEndpoints

def testCoordinateScaleCLM (i : Fin d) (a : ℝ) : V →L[ℝ] V :=
  ContinuousLinearMap.pi fun j =>
    (if j = i then a • ContinuousLinearMap.id ℝ ℝ
      else ContinuousLinearMap.id ℝ ℝ).comp
        (ContinuousLinearMap.proj j)

@[simp] theorem testCoordinateScaleCLM_apply (i : Fin d) (a : ℝ)
    (v : V) (j : Fin d) :
    testCoordinateScaleCLM i a v j = if j = i then a * v j else v j := by
  by_cases h : j = i <;> simp [testCoordinateScaleCLM, h]

theorem testCoordinateScaleCLM_det (i : Fin d) (a : ℝ) :
    (testCoordinateScaleCLM i a).det = a := by
  rw [testCoordinateScaleCLM, ContinuousLinearMap.det_pi]
  have hone : (ContinuousLinearMap.id ℝ ℝ).det = 1 := by
    change LinearMap.det LinearMap.id = 1
    exact LinearMap.det_id
  have hscale : (a • ContinuousLinearMap.id ℝ ℝ).det = a := by
    change LinearMap.det (a • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) = a
    rw [LinearMap.det_smul, LinearMap.det_id]
    simp
  classical
  have heach (j : Fin d) :
      (if j = i then a • ContinuousLinearMap.id ℝ ℝ
        else ContinuousLinearMap.id ℝ ℝ).det =
        if j = i then a else 1 := by
    by_cases hji : j = i <;> simp [hji, hscale, hone]
  simp_rw [heach]
  simp

def testCoordinateAffine (i : Fin d) (a b : ℝ) (v : V) : V :=
  Pi.single i b + testCoordinateScaleCLM i a v

@[simp] theorem testCoordinateAffine_apply_same (i : Fin d) (a b : ℝ)
    (v : V) : testCoordinateAffine i a b v i = a * v i + b := by
  simp [testCoordinateAffine, add_comm]

@[simp] theorem testCoordinateAffine_apply_of_ne (i : Fin d) (a b : ℝ)
    (v : V) {j : Fin d} (hji : j ≠ i) :
    testCoordinateAffine i a b v j = v j := by
  simp [testCoordinateAffine, hji]

theorem test_hasFDerivAt_coordinateAffine (i : Fin d) (a b : ℝ) (v : V) :
    HasFDerivAt (testCoordinateAffine i a b)
      (testCoordinateScaleCLM i a) v := by
  exact (testCoordinateScaleCLM i a).hasFDerivAt.const_add (Pi.single i b)

theorem test_contDiff_coordinateAffine (i : Fin d) (a b : ℝ) :
    ContDiff ℝ ∞ (testCoordinateAffine i a b) :=
  contDiff_const.add (testCoordinateScaleCLM i a).contDiff

theorem test_coordinateAffine_injective (i : Fin d) {a : ℝ} (ha : a ≠ 0)
    (b : ℝ) : Function.Injective (testCoordinateAffine i a b) := by
  intro v w h
  funext j
  by_cases hji : j = i
  · subst j
    have hi := congrFun h i
    simp only [testCoordinateAffine_apply_same] at hi
    exact (mul_left_cancel₀ ha) (by linarith)
  · simpa [testCoordinateAffine_apply_of_ne _ _ _ _ hji] using congrFun h j

theorem test_coordinateAffine_surjective (i : Fin d) {a : ℝ} (ha : a ≠ 0)
    (b : ℝ) : Function.Surjective (testCoordinateAffine i a b) := by
  intro w
  let v : V := Function.update w i ((w i - b) / a)
  refine ⟨v, funext fun j => ?_⟩
  by_cases hji : j = i
  · subst j
    simp only [testCoordinateAffine_apply_same, v, Function.update_self]
    field_simp
    linarith
  · simp [v, testCoordinateAffine_apply_of_ne _ _ _ _ hji, hji]

theorem test_integral_coordinateAffine (i : Fin d) {a : ℝ} (ha : a ≠ 0)
    (b : ℝ) (g : V → ℝ) :
    (∫ v : V, g v) = ∫ v : V, |a| * g (testCoordinateAffine i a b v) := by
  have h := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := MeasureTheory.volume) (s := (Set.univ : Set V))
    MeasurableSet.univ
    (fun v _ => (test_hasFDerivAt_coordinateAffine i a b v).hasFDerivWithinAt)
    (Set.injOn_of_injective (test_coordinateAffine_injective i ha b)) g
  rw [image_univ, Set.range_eq_univ.mpr (test_coordinateAffine_surjective i ha b)] at h
  simpa [testCoordinateScaleCLM_det, smul_eq_mul] using h

theorem test_integrable_coordinateAffine_iff (i : Fin d) {a : ℝ} (ha : a ≠ 0)
    (b : ℝ) (g : V → ℝ) :
    MeasureTheory.Integrable g ↔
      MeasureTheory.Integrable
        (fun v : V => |a| * g (testCoordinateAffine i a b v)) := by
  have h := MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (μ := MeasureTheory.volume) (s := (Set.univ : Set V))
    MeasurableSet.univ
    (fun v _ => (test_hasFDerivAt_coordinateAffine i a b v).hasFDerivWithinAt)
    (Set.injOn_of_injective (test_coordinateAffine_injective i ha b)) g
  rw [image_univ, Set.range_eq_univ.mpr (test_coordinateAffine_surjective i ha b)] at h
  simpa [testCoordinateScaleCLM_det, smul_eq_mul] using h

def testFormCoefficient
    (omega : EuclideanSpace ℝ (Fin (d + 1)) →
      EuclideanSpace ℝ (Fin (d + 1)) [⋀^Fin d]→L[ℝ] ℝ)
    (P : V → EuclideanSpace ℝ (Fin (d + 1))) (v : V) : ℝ :=
  pullbackForm omega P v (piStandardBasis d)

theorem testFormCoefficient_coordinateAffine
    (omega : EuclideanSpace ℝ (Fin (d + 1)) →
      EuclideanSpace ℝ (Fin (d + 1)) [⋀^Fin d]→L[ℝ] ℝ)
    {P : V → EuclideanSpace ℝ (Fin (d + 1))}
    (hP : ContDiff ℝ ∞ P) (i : Fin d) (a b : ℝ) (v : V) :
    testFormCoefficient omega (P ∘ testCoordinateAffine i a b) v =
      a * testFormCoefficient omega P (testCoordinateAffine i a b v) := by
  have hchain :
      fderiv ℝ (P ∘ testCoordinateAffine i a b) v =
        (fderiv ℝ P (testCoordinateAffine i a b v)).comp
          (testCoordinateScaleCLM i a) := by
    exact ((hP.differentiable (by simp) _).hasFDerivAt.comp v
      (test_hasFDerivAt_coordinateAffine i a b v)).fderiv
  unfold testFormCoefficient pullbackForm
  rw [hchain]
  change (omega (P (testCoordinateAffine i a b v))).compContinuousLinearMap
      (fderiv ℝ P (testCoordinateAffine i a b v))
      (fun j => testCoordinateScaleCLM i a (piStandardBasis d j)) = _
  have hbasis (j : Fin d) :
      testCoordinateScaleCLM i a (piStandardBasis d j) =
        (if j = i then a else 1) • piStandardBasis d j := by
    ext k
    by_cases hji : j = i <;> by_cases hki : k = i <;>
      simp [testCoordinateScaleCLM_apply, piStandardBasis, hji, hki]
  simp_rw [hbasis]
  rw [ContinuousAlternatingMap.map_smul_univ]
  simp [smul_eq_mul]

def testSmoothFormIntegralFull
    (omega : EuclideanSpace ℝ (Fin (d + 1)) →
      EuclideanSpace ℝ (Fin (d + 1)) [⋀^Fin d]→L[ℝ] ℝ)
    (P : V → EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ∫ v : V, testFormCoefficient omega P v

theorem testSmoothFormIntegralFull_coordinateAffine_pos
    (omega : EuclideanSpace ℝ (Fin (d + 1)) →
      EuclideanSpace ℝ (Fin (d + 1)) [⋀^Fin d]→L[ℝ] ℝ)
    {P : V → EuclideanSpace ℝ (Fin (d + 1))}
    (hP : ContDiff ℝ ∞ P) (i : Fin d) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    testSmoothFormIntegralFull omega (P ∘ testCoordinateAffine i a b) =
      testSmoothFormIntegralFull omega P := by
  unfold testSmoothFormIntegralFull
  simp_rw [testFormCoefficient_coordinateAffine omega hP i a b]
  rw [MeasureTheory.integral_const_mul]
  have hchange := test_integral_coordinateAffine i ha.ne' b
    (testFormCoefficient omega P)
  rw [abs_of_pos ha] at hchange
  rw [MeasureTheory.integral_const_mul] at hchange
  exact hchange.symm

structure TestSmoothSphereMap (d : ℕ) where
  ambient : (Fin d → ℝ) → EuclideanSpace ℝ (Fin (d + 1))
  contDiff_ambient : ContDiff ℝ ∞ ambient
  norm_ambient : ∀ v, ‖ambient v‖ = 1
  face_ambient : ∀ (v : Fin d → ℝ) (i : Fin d),
    v i = 0 ∨ v i = 1 → ambient v = -eLast d

namespace TestSmoothSphereMap

def IsCubeCollared (P : TestSmoothSphereMap d) : Prop :=
  ∀ (v : V) (i : Fin d), v i ≤ 0 ∨ 1 ≤ v i →
    P.ambient v = -eLast d

def IsStronglyCollared (P : TestSmoothSphereMap d) : Prop :=
  ∀ (v : V) (i : Fin d), v i ≤ 1 / 4 ∨ 3 / 4 ≤ v i →
    P.ambient v = -eLast d

def loop (P : TestSmoothSphereMap d) :
    Ω^ (Fin d) (UnitSphere E) (southPole d) :=
  ⟨⟨fun t => ⟨P.ambient (fun i => (t i : ℝ)),
      mem_sphere_zero_iff_norm.mpr (P.norm_ambient _)⟩,
    Continuous.subtype_mk
      (P.contDiff_ambient.continuous.comp
        (continuous_pi fun i =>
          continuous_subtype_val.comp (continuous_apply i))) _⟩,
    fun t ht => by
      apply Subtype.ext
      rw [southPole_coe]
      obtain ⟨i, hi | hi⟩ := ht
      · apply P.face_ambient _ i (Or.inl ?_)
        simpa using congrArg Subtype.val hi
      · apply P.face_ambient _ i (Or.inr ?_)
        simpa using congrArg Subtype.val hi⟩

@[simp] theorem loop_coe (P : TestSmoothSphereMap d) (t : I^(Fin d)) :
    (P.loop t : E) = P.ambient (fun i => (t i : ℝ)) := rfl

def smoothCollarHomotopyMap (s : I) (t : I^(Fin d)) : I^(Fin d) :=
  fun i => ⟨(1 - (s : ℝ)) * (t i : ℝ) +
      (s : ℝ) * smoothUnitCollarReal (t i : ℝ), by
    have hs0 : 0 ≤ (s : ℝ) := s.property.1
    have hs1 : (s : ℝ) ≤ 1 := s.property.2
    have ht0 : 0 ≤ (t i : ℝ) := (t i).property.1
    have ht1 : (t i : ℝ) ≤ 1 := (t i).property.2
    have hc0 := smoothUnitCollarReal_nonneg (t i : ℝ)
    have hc1 := smoothUnitCollarReal_le_one (t i : ℝ)
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs1) ht0)
        (mul_nonneg hs0 hc0)
    · calc
        (1 - (s : ℝ)) * (t i : ℝ) +
            (s : ℝ) * smoothUnitCollarReal (t i : ℝ) ≤
            (1 - (s : ℝ)) * 1 + (s : ℝ) * 1 := by
          gcongr
        _ = 1 := by ring⟩

theorem continuous_smoothCollarHomotopyMap :
    Continuous (fun st : I × I^(Fin d) =>
      smoothCollarHomotopyMap st.1 st.2) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).add
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_smoothUnitCollarReal.comp
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))))

@[simp] theorem smoothCollarHomotopyMap_zero (t : I^(Fin d)) :
    smoothCollarHomotopyMap (d := d) 0 t = t := by
  ext i
  simp [smoothCollarHomotopyMap]

@[simp] theorem smoothCollarHomotopyMap_one (t : I^(Fin d)) :
    smoothCollarHomotopyMap (d := d) 1 t = smoothCubeCollar (fun i => (t i : ℝ)) := by
  ext i
  simp [smoothCollarHomotopyMap, smoothCubeCollar, smoothUnitCollar]

theorem smoothCollarHomotopyMap_mem_boundary (s : I) {t : I^(Fin d)}
    (ht : t ∈ Cube.boundary (Fin d)) :
    smoothCollarHomotopyMap s t ∈ Cube.boundary (Fin d) := by
  obtain ⟨i, hi | hi⟩ := ht
  · refine ⟨i, Or.inl ?_⟩
    apply Subtype.ext
    have hi' : (t i : ℝ) = 0 := congrArg Subtype.val hi
    simp [smoothCollarHomotopyMap, hi', smoothUnitCollarReal_of_le
      (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
  · refine ⟨i, Or.inr ?_⟩
    apply Subtype.ext
    have hi' : (t i : ℝ) = 1 := congrArg Subtype.val hi
    simp [smoothCollarHomotopyMap, hi', smoothUnitCollarReal_of_ge
      (show (3 / 4 : ℝ) ≤ 1 by norm_num)]

def collar (P : TestSmoothSphereMap d) : TestSmoothSphereMap d where
  ambient := smoothCollaredAmbient P.ambient
  contDiff_ambient := contDiff_smoothCollaredAmbient P.contDiff_ambient
  norm_ambient v := P.norm_ambient _
  face_ambient v i hi := by
    apply P.face_ambient _ i
    rcases hi with hi | hi
    · left
      simp [smoothCollaredAmbient, smoothAmbientCollarMap, hi,
        smoothUnitCollarReal_of_le (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
    · right
      simp [smoothCollaredAmbient, smoothAmbientCollarMap, hi,
        smoothUnitCollarReal_of_ge (show (3 / 4 : ℝ) ≤ 1 by norm_num)]

theorem collar_eq_basepoint (P : TestSmoothSphereMap d) (v : V) (i : Fin d)
    (hi : v i ≤ 1 / 4 ∨ 3 / 4 ≤ v i) :
    P.collar.ambient v = -eLast d := by
  apply P.face_ambient _ i
  rcases hi with hi | hi
  · left
    exact smoothUnitCollarReal_of_le hi
  · right
    exact smoothUnitCollarReal_of_ge hi

theorem collar_isStronglyCollared (P : TestSmoothSphereMap d) :
    P.collar.IsStronglyCollared :=
  P.collar_eq_basepoint

def collarLoopHomotopy (P : TestSmoothSphereMap d) :
    ContinuousMap.HomotopyRel P.loop.1 P.collar.loop.1
      (Cube.boundary (Fin d)) where
  toFun st := P.loop (smoothCollarHomotopyMap st.1 st.2)
  continuous_toFun := P.loop.1.continuous.comp continuous_smoothCollarHomotopyMap
  map_zero_left t := by
    simp
  map_one_left t := by
    apply Subtype.ext
    rw [smoothCollarHomotopyMap_one]
    rfl
  prop' s t ht := by
    exact (P.loop.2 _ (smoothCollarHomotopyMap_mem_boundary s ht)).trans
      (P.loop.2 t ht).symm

theorem homotopic_collar (P : TestSmoothSphereMap d) :
    GenLoop.Homotopic P.loop P.collar.loop :=
  ⟨P.collarLoopHomotopy⟩

theorem IsStronglyCollared.isCubeCollared {P : TestSmoothSphereMap d}
    (hP : P.IsStronglyCollared) : P.IsCubeCollared := by
  intro v i hi
  apply hP v i
  rcases hi with hi | hi
  · exact Or.inl (hi.trans (by norm_num))
  · exact Or.inr ((show (3 / 4 : ℝ) ≤ 1 by norm_num).trans hi)

def collarInterpolation (P : TestSmoothSphereMap d)
    (w : Fin (d + 1) → ℝ) : E :=
  P.ambient (fun i =>
    (1 - w (Fin.last d)) * w i.castSucc +
      w (Fin.last d) * smoothUnitCollarReal (w i.castSucc))

theorem contDiff_collarInterpolation (P : TestSmoothSphereMap d) :
    ContDiff ℝ ∞ P.collarInterpolation := by
  apply P.contDiff_ambient.comp
  apply contDiff_pi.2
  intro i
  exact ((contDiff_const.sub (contDiff_apply ℝ (fun _ => ℝ) (Fin.last d))).mul
      (contDiff_apply ℝ (fun _ => ℝ) i.castSucc)).add
    ((contDiff_apply ℝ (fun _ => ℝ) (Fin.last d)).mul
      (contDiff_smoothUnitCollarReal.comp (contDiff_apply ℝ (fun _ => ℝ) i.castSucc)))

theorem collarInterpolation_time_zero (P : TestSmoothSphereMap d) (v : V) :
    P.collarInterpolation (Fin.snoc v 0) = P.ambient v := by
  unfold collarInterpolation
  apply congrArg P.ambient
  funext i
  simp

theorem collarInterpolation_time_one (P : TestSmoothSphereMap d) (v : V) :
    P.collarInterpolation (Fin.snoc v 1) = P.collar.ambient v := by
  unfold collarInterpolation collar smoothCollaredAmbient
  apply congrArg P.ambient
  funext i
  simp [smoothAmbientCollarMap]

theorem smoothFormIntegral_collar (hd : 0 < d)
    (omega : E → E [⋀^Fin d]→L[ℝ] ℝ) (homega : Differentiable ℝ omega)
    (P : TestSmoothSphereMap d) :
    smoothFormIntegral omega P.collar.ambient =
      smoothFormIntegral omega P.ambient := by
  have h := smoothFormIntegral_time_one_eq_time_zero hd homega
    P.contDiff_collarInterpolation
    (fun w => P.norm_ambient _) (-eLast d) (fun s v i hi => by
      apply P.face_ambient _ i
      rcases hi with hi | hi
      · left
        simp [collarInterpolation, hi,
          smoothUnitCollarReal_of_le (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
      · right
        simp [collarInterpolation, hi,
          smoothUnitCollarReal_of_ge (show (3 / 4 : ℝ) ≤ 1 by norm_num)])
  simpa only [P.collarInterpolation_time_zero,
    P.collarInterpolation_time_one] using h

theorem smoothFormIntegral_eq_of_homotopic (hd : 0 < d)
    (omega : E → E [⋀^Fin d]→L[ℝ] ℝ) (homega : Differentiable ℝ omega)
    (P Q : TestSmoothSphereMap d) (H : GenLoop.Homotopic P.loop Q.loop) :
    smoothFormIntegral omega P.ambient = smoothFormIntegral omega Q.ambient := by
  let A : SmoothHomotopyEndpoints d E (southPole d) := {
    left := P.ambient
    right := Q.ambient
    contDiff_left := P.contDiff_ambient
    contDiff_right := Q.contDiff_ambient
    norm_left := P.norm_ambient
    norm_right := Q.norm_ambient
    left_boundary t ht := by
      obtain ⟨i, hi | hi⟩ := ht
      · apply P.face_ambient _ i (Or.inl ?_)
        simpa using congrArg Subtype.val hi
      · apply P.face_ambient _ i (Or.inr ?_)
        simpa using congrArg Subtype.val hi
    right_boundary t ht := by
      obtain ⟨i, hi | hi⟩ := ht
      · apply Q.face_ambient _ i (Or.inl ?_)
        simpa using congrArg Subtype.val hi
      · apply Q.face_ambient _ i (Or.inr ?_)
        simpa using congrArg Subtype.val hi }
  obtain ⟨H⟩ := H
  have hleft : A.leftLoop.1 = P.loop.1 := by
    ext t
    rfl
  have hright : A.rightLoop.1 = Q.loop.1 := by
    ext t
    rfl
  have H' : ContinuousMap.HomotopyRel A.leftLoop.1 A.rightLoop.1
      (Cube.boundary (Fin d)) := by
    rw [hleft, hright]
    exact H
  have hinv := smoothFormIntegral_homotopy_invariant hd homega A H'
  change smoothFormIntegral omega P.collar.ambient =
    smoothFormIntegral omega Q.collar.ambient at hinv
  rw [smoothFormIntegral_collar hd omega homega P,
    smoothFormIntegral_collar hd omega homega Q] at hinv
  exact hinv

theorem testFormCoefficient_eq_of_eventuallyEq
    (omega : E → E [⋀^Fin d]→L[ℝ] ℝ) {P Q : V → E} {v : V}
    (h : P =ᶠ[nhds v] Q) :
    testFormCoefficient omega P v = testFormCoefficient omega Q v := by
  unfold testFormCoefficient pullbackForm
  rw [h.self_of_nhds, h.fderiv_eq]

theorem testFormCoefficient_eq_zero_of_eventually_const
    (hd : 0 < d) (omega : E → E [⋀^Fin d]→L[ℝ] ℝ)
    {P : V → E} {v : V}
    (h : P =ᶠ[nhds v] fun _ => P v) :
    testFormCoefficient omega P v = 0 := by
  rw [testFormCoefficient_eq_of_eventuallyEq omega h]
  exact pullbackForm_const_apply_eq_zero hd omega (P v) v

theorem eventually_const_of_not_mem_cube {P : TestSmoothSphereMap d}
    (hP : P.IsCubeCollared) {v : V} (hv : v ∉ Set.Icc (0 : V) 1) :
    P.ambient =ᶠ[nhds v] fun _ => P.ambient v := by
  have hex : ∃ i : Fin d, v i < 0 ∨ 1 < v i := by
    by_contra h
    apply hv
    push Not at h
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  obtain ⟨i, hi | hi⟩ := hex
  · have hevent : ∀ᶠ w : V in nhds v, w i < 0 :=
      (continuous_apply i).continuousAt.eventually (Iio_mem_nhds hi)
    have hbase : P.ambient v = -eLast d := hP v i (Or.inl hi.le)
    filter_upwards [hevent] with w hw
    rw [hP w i (Or.inl hw.le), hbase]
  · have hevent : ∀ᶠ w : V in nhds v, 1 < w i :=
      (continuous_apply i).continuousAt.eventually (Ioi_mem_nhds hi)
    have hbase : P.ambient v = -eLast d := hP v i (Or.inr hi.le)
    filter_upwards [hevent] with w hw
    rw [hP w i (Or.inr hw.le), hbase]

theorem testFormCoefficient_eq_zero_of_not_mem_cube (hd : 0 < d)
    (omega : E → E [⋀^Fin d]→L[ℝ] ℝ) {P : TestSmoothSphereMap d}
    (hP : P.IsCubeCollared) {v : V} (hv : v ∉ Set.Icc (0 : V) 1) :
    testFormCoefficient omega P.ambient v = 0 :=
  testFormCoefficient_eq_zero_of_eventually_const hd omega
    (eventually_const_of_not_mem_cube hP hv)

theorem continuous_testFormCoefficient
    (omega : E → E [⋀^Fin d]→L[ℝ] ℝ) (homega : Differentiable ℝ omega)
    (P : TestSmoothSphereMap d) :
    Continuous (testFormCoefficient omega P.ambient) := by
  have hpull : Differentiable ℝ (pullbackForm omega P.ambient) :=
    differentiable_pullbackForm homega P.contDiff_ambient
  exact (ContinuousEvalConst.continuous_eval_const (piStandardBasis d)).comp
    hpull.continuous

theorem integrable_testFormCoefficient (hd : 0 < d)
    (omega : E → E [⋀^Fin d]→L[ℝ] ℝ) (homega : Differentiable ℝ omega)
    (P : TestSmoothSphereMap d) (hP : P.IsCubeCollared) :
    MeasureTheory.Integrable (testFormCoefficient omega P.ambient) := by
  apply (continuous_testFormCoefficient omega homega P).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro isCompact_Icc
  exact fun v hv => testFormCoefficient_eq_zero_of_not_mem_cube hd omega hP hv

theorem smoothFormIntegral_eq_full (hd : 0 < d)
    (omega : E → E [⋀^Fin d]→L[ℝ] ℝ) (P : TestSmoothSphereMap d)
    (hP : P.IsCubeCollared) :
    smoothFormIntegral omega P.ambient =
      testSmoothFormIntegralFull omega P.ambient := by
  unfold smoothFormIntegral testSmoothFormIntegralFull testFormCoefficient
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
  exact fun v hv => testFormCoefficient_eq_zero_of_not_mem_cube hd omega hP hv

def concatAmbient (i : Fin d) (P Q : TestSmoothSphereMap d) (v : V) : E :=
  Set.piecewise {w : V | w i ≤ 1 / 2}
    (P.ambient ∘ testCoordinateAffine i 2 0)
    (Q.ambient ∘ testCoordinateAffine i 2 (-1)) v

theorem concatAmbient_of_le (i : Fin d) (P Q : TestSmoothSphereMap d)
    {v : V} (hv : v i ≤ 1 / 2) :
    concatAmbient i P Q v = P.ambient (testCoordinateAffine i 2 0 v) := by
  unfold concatAmbient
  simpa only [Function.comp_apply] using
    (Set.piecewise_eq_of_mem (s := {w : V | w i ≤ 1 / 2})
      (f := P.ambient ∘ testCoordinateAffine i 2 0)
      (g := Q.ambient ∘ testCoordinateAffine i 2 (-1)) hv)

theorem concatAmbient_of_lt (i : Fin d) (P Q : TestSmoothSphereMap d)
    {v : V} (hv : 1 / 2 < v i) :
    concatAmbient i P Q v = Q.ambient (testCoordinateAffine i 2 (-1) v) := by
  unfold concatAmbient
  simpa only [Function.comp_apply] using
    (Set.piecewise_eq_of_notMem (s := {w : V | w i ≤ 1 / 2})
      (f := P.ambient ∘ testCoordinateAffine i 2 0)
      (g := Q.ambient ∘ testCoordinateAffine i 2 (-1)) (not_le_of_gt hv))

theorem contDiff_concatAmbient (i : Fin d) (P Q : TestSmoothSphereMap d)
    (hP : P.IsStronglyCollared) (hQ : Q.IsStronglyCollared) :
    ContDiff ℝ ∞ (concatAmbient i P Q) := by
  let s : Set V := {v | v i ≤ 1 / 2}
  have hleft : ContDiff ℝ ∞ (P.ambient ∘ testCoordinateAffine i 2 0) :=
    P.contDiff_ambient.comp (test_contDiff_coordinateAffine i 2 0)
  have hright : ContDiff ℝ ∞ (Q.ambient ∘ testCoordinateAffine i 2 (-1)) :=
    Q.contDiff_ambient.comp (test_contDiff_coordinateAffine i 2 (-1))
  rw [← contMDiff_iff_contDiff]
  apply (contMDiff_iff_contDiff.mpr hleft).piecewise
    (contMDiff_iff_contDiff.mpr hright)
  intro x hx
  have heval : Continuous (fun v : V => v i) := continuous_apply i
  have hxcoord : x i = 1 / 2 := by
    have hfront := heval.frontier_preimage_subset
      (Set.Iic (1 / 2 : ℝ))
    have hx' : x ∈ frontier ((fun v : V => v i) ⁻¹' Set.Iic (1 / 2 : ℝ)) := by
      change x ∈ frontier {w : V | w i ≤ 1 / 2}
      exact hx
    have := hfront hx'
    rw [frontier_Iic] at this
    exact this
  have hlow : ∀ᶠ y : V in nhds x, 3 / 8 < y i :=
    heval.continuousAt.eventually
      (Ioi_mem_nhds (by change (3 / 8 : ℝ) < x i; rw [hxcoord]; norm_num))
  have hhigh : ∀ᶠ y : V in nhds x, y i < 5 / 8 :=
    heval.continuousAt.eventually
      (Iio_mem_nhds (by change x i < (5 / 8 : ℝ); rw [hxcoord]; norm_num))
  filter_upwards [hlow, hhigh] with y hyl hyu
  have hp : P.ambient (testCoordinateAffine i 2 0 y) = -eLast d := by
    apply hP _ i (Or.inr ?_)
    rw [testCoordinateAffine_apply_same]
    linarith
  have hq : Q.ambient (testCoordinateAffine i 2 (-1) y) = -eLast d := by
    apply hQ _ i (Or.inl ?_)
    rw [testCoordinateAffine_apply_same]
    linarith
  exact hp.trans hq.symm

def concat (i : Fin d) (P Q : TestSmoothSphereMap d)
    (hP : P.IsStronglyCollared) (hQ : Q.IsStronglyCollared) :
    TestSmoothSphereMap d where
  ambient := concatAmbient i P Q
  contDiff_ambient := contDiff_concatAmbient i P Q hP hQ
  norm_ambient v := by
    by_cases hv : v i ≤ 1 / 2
    · rw [concatAmbient_of_le i P Q hv, P.norm_ambient]
    · rw [concatAmbient_of_lt i P Q (lt_of_not_ge hv), Q.norm_ambient]
  face_ambient v j hj := by
    by_cases hv : v i ≤ 1 / 2
    · rw [concatAmbient_of_le i P Q hv]
      apply P.face_ambient _ j
      by_cases hji : j = i
      · subst j
        rcases hj with hj | hj
        · left
          simp [hj]
        · exfalso
          rw [hj] at hv
          norm_num at hv
      · simpa [testCoordinateAffine_apply_of_ne _ _ _ _ hji] using hj
    · have hv' : 1 / 2 < v i := lt_of_not_ge hv
      rw [concatAmbient_of_lt i P Q hv']
      apply Q.face_ambient _ j
      by_cases hji : j = i
      · subst j
        rcases hj with hj | hj
        · exfalso
          rw [hj] at hv'
          norm_num at hv'
        · right
          simp [hj]
          norm_num
      · simpa [testCoordinateAffine_apply_of_ne _ _ _ _ hji] using hj

theorem concat_isCubeCollared (i : Fin d) (P Q : TestSmoothSphereMap d)
    (hP : P.IsStronglyCollared) (hQ : Q.IsStronglyCollared) :
    (concat i P Q hP hQ).IsCubeCollared := by
  intro v j hj
  by_cases hv : v i ≤ 1 / 2
  · change concatAmbient i P Q v = -eLast d
    rw [concatAmbient_of_le i P Q hv]
    apply hP.isCubeCollared _ j
    by_cases hji : j = i
    · subst j
      rcases hj with hj | hj
      · left
        rw [testCoordinateAffine_apply_same]
        linarith
      · exfalso
        linarith
    · simpa [testCoordinateAffine_apply_of_ne _ _ _ _ hji] using hj
  · have hv' : 1 / 2 < v i := lt_of_not_ge hv
    change concatAmbient i P Q v = -eLast d
    rw [concatAmbient_of_lt i P Q hv']
    apply hQ.isCubeCollared _ j
    by_cases hji : j = i
    · subst j
      rcases hj with hj | hj
      · exfalso
        linarith
      · right
        rw [testCoordinateAffine_apply_same]
        linarith
    · simpa [testCoordinateAffine_apply_of_ne _ _ _ _ hji] using hj

theorem concat_eventually_left (i : Fin d) (P Q : TestSmoothSphereMap d)
    {v : V} (hv : v i < 1 / 2) :
    concatAmbient i P Q =ᶠ[nhds v]
      P.ambient ∘ testCoordinateAffine i 2 0 := by
  have hevent : ∀ᶠ w : V in nhds v, w i < 1 / 2 :=
    (continuous_apply i).continuousAt.eventually (Iio_mem_nhds hv)
  filter_upwards [hevent] with w hw
  exact concatAmbient_of_le i P Q hw.le

theorem concat_eventually_right (i : Fin d) (P Q : TestSmoothSphereMap d)
    {v : V} (hv : 1 / 2 < v i) :
    concatAmbient i P Q =ᶠ[nhds v]
      Q.ambient ∘ testCoordinateAffine i 2 (-1) := by
  have hevent : ∀ᶠ w : V in nhds v, 1 / 2 < w i :=
    (continuous_apply i).continuousAt.eventually (Ioi_mem_nhds hv)
  filter_upwards [hevent] with w hw
  exact concatAmbient_of_lt i P Q hw

theorem leftBranch_eventually_const (i : Fin d) (P : TestSmoothSphereMap d)
    (hP : P.IsStronglyCollared) {v : V} (hv : 1 / 2 ≤ v i) :
    (P.ambient ∘ testCoordinateAffine i 2 0) =ᶠ[nhds v]
      fun _ => P.ambient (testCoordinateAffine i 2 0 v) := by
  have hevent : ∀ᶠ w : V in nhds v, 3 / 8 < w i :=
    (continuous_apply i).continuousAt.eventually
      (Ioi_mem_nhds (by linarith))
  have hbase : P.ambient (testCoordinateAffine i 2 0 v) = -eLast d := by
    apply hP _ i (Or.inr ?_)
    rw [testCoordinateAffine_apply_same]
    linarith
  filter_upwards [hevent] with w hw
  change P.ambient (testCoordinateAffine i 2 0 w) =
    P.ambient (testCoordinateAffine i 2 0 v)
  rw [hP (testCoordinateAffine i 2 0 w) i (Or.inr (by
    rw [testCoordinateAffine_apply_same]
    linarith)), hbase]

theorem rightBranch_eventually_const (i : Fin d) (Q : TestSmoothSphereMap d)
    (hQ : Q.IsStronglyCollared) {v : V} (hv : v i ≤ 1 / 2) :
    (Q.ambient ∘ testCoordinateAffine i 2 (-1)) =ᶠ[nhds v]
      fun _ => Q.ambient (testCoordinateAffine i 2 (-1) v) := by
  have hevent : ∀ᶠ w : V in nhds v, w i < 5 / 8 :=
    (continuous_apply i).continuousAt.eventually
      (Iio_mem_nhds (by linarith))
  have hbase : Q.ambient (testCoordinateAffine i 2 (-1) v) = -eLast d := by
    apply hQ _ i (Or.inl ?_)
    rw [testCoordinateAffine_apply_same]
    linarith
  filter_upwards [hevent] with w hw
  change Q.ambient (testCoordinateAffine i 2 (-1) w) =
    Q.ambient (testCoordinateAffine i 2 (-1) v)
  rw [hQ (testCoordinateAffine i 2 (-1) w) i (Or.inl (by
    rw [testCoordinateAffine_apply_same]
    linarith)), hbase]

theorem concat_eventually_const_at_midpoint (i : Fin d)
    (P Q : TestSmoothSphereMap d) (hP : P.IsStronglyCollared)
    (hQ : Q.IsStronglyCollared) {v : V} (hv : v i = 1 / 2) :
    concatAmbient i P Q =ᶠ[nhds v] fun _ => concatAmbient i P Q v := by
  have hlow : ∀ᶠ w : V in nhds v, 3 / 8 < w i :=
    (continuous_apply i).continuousAt.eventually
      (Ioi_mem_nhds (by change (3 / 8 : ℝ) < v i; rw [hv]; norm_num))
  have hhigh : ∀ᶠ w : V in nhds v, w i < 5 / 8 :=
    (continuous_apply i).continuousAt.eventually
      (Iio_mem_nhds (by change v i < (5 / 8 : ℝ); rw [hv]; norm_num))
  have hbase : concatAmbient i P Q v = -eLast d := by
    rw [concatAmbient_of_le i P Q hv.le]
    apply hP _ i (Or.inr ?_)
    rw [testCoordinateAffine_apply_same, hv]
    norm_num
  filter_upwards [hlow, hhigh] with w hwl hwu
  rw [hbase]
  by_cases hw : w i ≤ 1 / 2
  · rw [concatAmbient_of_le i P Q hw]
    apply hP _ i (Or.inr ?_)
    rw [testCoordinateAffine_apply_same]
    linarith
  · rw [concatAmbient_of_lt i P Q (lt_of_not_ge hw)]
    apply hQ _ i (Or.inl ?_)
    rw [testCoordinateAffine_apply_same]
    linarith

theorem testFormCoefficient_concat_add (hd : 0 < d)
    (omega : E → E [⋀^Fin d]→L[ℝ] ℝ) (i : Fin d)
    (P Q : TestSmoothSphereMap d) (hP : P.IsStronglyCollared)
    (hQ : Q.IsStronglyCollared) (v : V) :
    testFormCoefficient omega (concatAmbient i P Q) v =
      testFormCoefficient omega (P.ambient ∘ testCoordinateAffine i 2 0) v +
        testFormCoefficient omega (Q.ambient ∘ testCoordinateAffine i 2 (-1)) v := by
  rcases lt_trichotomy (v i) (1 / 2) with hv | hv | hv
  · rw [testFormCoefficient_eq_of_eventuallyEq omega
      (concat_eventually_left i P Q hv)]
    rw [testFormCoefficient_eq_zero_of_eventually_const hd omega
      (rightBranch_eventually_const i Q hQ hv.le)]
    simp
  · rw [testFormCoefficient_eq_zero_of_eventually_const hd omega
      (concat_eventually_const_at_midpoint i P Q hP hQ hv)]
    rw [testFormCoefficient_eq_zero_of_eventually_const hd omega
      (leftBranch_eventually_const i P hP (by linarith [hv]))]
    rw [testFormCoefficient_eq_zero_of_eventually_const hd omega
      (rightBranch_eventually_const i Q hQ hv.le)]
    simp
  · rw [testFormCoefficient_eq_of_eventuallyEq omega
      (concat_eventually_right i P Q hv)]
    rw [testFormCoefficient_eq_zero_of_eventually_const hd omega
      (leftBranch_eventually_const i P hP hv.le)]
    simp

theorem testSmoothFormIntegralFull_concat_add (hd : 0 < d)
    (omega : E → E [⋀^Fin d]→L[ℝ] ℝ) (homega : Differentiable ℝ omega)
    (i : Fin d) (P Q : TestSmoothSphereMap d)
    (hP : P.IsStronglyCollared) (hQ : Q.IsStronglyCollared) :
    testSmoothFormIntegralFull omega (concatAmbient i P Q) =
      testSmoothFormIntegralFull omega P.ambient +
        testSmoothFormIntegralFull omega Q.ambient := by
  have hPint := integrable_testFormCoefficient hd omega homega P
    hP.isCubeCollared
  have hQint := integrable_testFormCoefficient hd omega homega Q
    hQ.isCubeCollared
  have hleft : MeasureTheory.Integrable
      (testFormCoefficient omega (P.ambient ∘ testCoordinateAffine i 2 0)) := by
    have h := (test_integrable_coordinateAffine_iff i (by norm_num : (2 : ℝ) ≠ 0)
      0 (testFormCoefficient omega P.ambient)).mp hPint
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    exact h.congr (Filter.Eventually.of_forall fun v =>
      (testFormCoefficient_coordinateAffine omega P.contDiff_ambient i 2 0 v).symm)
  have hright : MeasureTheory.Integrable
      (testFormCoefficient omega (Q.ambient ∘ testCoordinateAffine i 2 (-1))) := by
    have h := (test_integrable_coordinateAffine_iff i (by norm_num : (2 : ℝ) ≠ 0)
      (-1) (testFormCoefficient omega Q.ambient)).mp hQint
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    exact h.congr (Filter.Eventually.of_forall fun v =>
      (testFormCoefficient_coordinateAffine omega Q.contDiff_ambient i 2 (-1) v).symm)
  unfold testSmoothFormIntegralFull
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall
    (testFormCoefficient_concat_add hd omega i P Q hP hQ))]
  rw [MeasureTheory.integral_add hleft hright]
  change testSmoothFormIntegralFull omega
      (P.ambient ∘ testCoordinateAffine i 2 0) +
    testSmoothFormIntegralFull omega
      (Q.ambient ∘ testCoordinateAffine i 2 (-1)) =
    testSmoothFormIntegralFull omega P.ambient +
      testSmoothFormIntegralFull omega Q.ambient
  rw [testSmoothFormIntegralFull_coordinateAffine_pos omega
    P.contDiff_ambient i (by norm_num : (0 : ℝ) < 2) 0]
  rw [testSmoothFormIntegralFull_coordinateAffine_pos omega
    Q.contDiff_ambient i (by norm_num : (0 : ℝ) < 2) (-1)]

theorem smoothFormIntegral_concat_add (hd : 0 < d)
    (omega : E → E [⋀^Fin d]→L[ℝ] ℝ) (homega : Differentiable ℝ omega)
    (i : Fin d) (P Q : TestSmoothSphereMap d)
    (hP : P.IsStronglyCollared) (hQ : Q.IsStronglyCollared) :
    smoothFormIntegral omega (concat i P Q hP hQ).ambient =
      smoothFormIntegral omega P.ambient + smoothFormIntegral omega Q.ambient := by
  rw [smoothFormIntegral_eq_full hd omega (concat i P Q hP hQ)
    (concat_isCubeCollared i P Q hP hQ)]
  change testSmoothFormIntegralFull omega (concatAmbient i P Q) =
    smoothFormIntegral omega P.ambient + smoothFormIntegral omega Q.ambient
  rw [testSmoothFormIntegralFull_concat_add hd omega homega i P Q hP hQ]
  rw [← smoothFormIntegral_eq_full hd omega P hP.isCubeCollared]
  rw [← smoothFormIntegral_eq_full hd omega Q hQ.isCubeCollared]

def constMap (d : ℕ) : TestSmoothSphereMap d where
  ambient := fun _ => -eLast d
  contDiff_ambient := contDiff_const
  norm_ambient _ := by rw [norm_neg, norm_eLast]
  face_ambient _ _ _ := rfl

theorem constMap_isStronglyCollared :
    (constMap d).IsStronglyCollared := by
  intro v i hi
  rfl

def diagonalMap (d : ℕ) : TestSmoothSphereMap d where
  ambient := diagonalGeneratorAmbient d
  contDiff_ambient := contDiff_diagonalGeneratorAmbient
  norm_ambient v := by
    exact mem_sphere_zero_iff_norm.mp (diagonalGeneratorMap d _).property
  face_ambient v i hi := by
    have hcoord := PiLp.norm_apply_le (diagonalCenteredAmbient v) i
    rw [diagonalCenteredAmbient_apply, Real.norm_eq_abs] at hcoord
    have hnorm : 1 / 2 ≤ ‖diagonalCenteredAmbient v‖ := by
      rcases hi with hi | hi
      · rw [hi] at hcoord
        norm_num at hcoord
        exact hcoord
      · rw [hi] at hcoord
        norm_num at hcoord
        exact hcoord
    exact congrArg Subtype.val
      (diagonalGeneratorMap_eq_southPole_of_norm_ge hnorm)

theorem diagonalMap_loop :
    (diagonalMap d).loop = diagonalGeneratorLoop d := by
  apply GenLoop.ext
  intro t
  apply Subtype.ext
  have hc : diagonalCenteredAmbient (fun i => (t i : ℝ)) =
      diagonalCenteredCube t := by
    ext i
    simp [diagonalCenteredAmbient_apply, diagonalCenteredCube_apply]
  exact congrArg Subtype.val (congrArg (diagonalGeneratorMap d) hc)

theorem constMap_loop :
    (constMap d).loop = GenLoop.const := by
  apply GenLoop.ext
  intro t
  apply Subtype.ext
  simp [constMap]

theorem concat_loop (i : Fin d) (P Q : TestSmoothSphereMap d)
    (hP : P.IsStronglyCollared) (hQ : Q.IsStronglyCollared) :
    (concat i P Q hP hQ).loop = GenLoop.transAt i P.loop Q.loop := by
  apply GenLoop.ext
  intro t
  apply Subtype.ext
  change concatAmbient i P Q (fun j => (t j : ℝ)) =
    ((GenLoop.transAt i P.loop Q.loop t : UnitSphere E) : E)
  simp only [GenLoop.transAt, GenLoop.coe_copy, loop_coe]
  split_ifs with ht
  · rw [concatAmbient_of_le i P Q ht]
    apply congrArg P.ambient
    funext j
    by_cases hji : j = i
    · subst j
      rw [testCoordinateAffine_apply_same, Function.update_self,
        Set.coe_projIcc,
        min_eq_right (by linarith [ht]),
        max_eq_right (by nlinarith [unitInterval.nonneg (t i)])]
      ring
    · rw [testCoordinateAffine_apply_of_ne _ _ _ _ hji,
        Function.update_of_ne hji]
  · rw [concatAmbient_of_lt i P Q (lt_of_not_ge ht)]
    apply congrArg Q.ambient
    funext j
    by_cases hji : j = i
    · subst j
      rw [testCoordinateAffine_apply_same, Function.update_self,
        Set.coe_projIcc,
        min_eq_right (by linarith [unitInterval.le_one (t i)]),
        max_eq_right (by linarith [unitInterval.nonneg (t i)])]
      ring
    · rw [testCoordinateAffine_apply_of_ne _ _ _ _ hji,
        Function.update_of_ne hji]

theorem concat_loop_class [Nonempty (Fin d)] (i : Fin d)
    (P Q : TestSmoothSphereMap d)
    (hP : P.IsStronglyCollared) (hQ : Q.IsStronglyCollared) :
    (⟦(concat i P Q hP hQ).loop⟧ : DiagonalSpherePi d) =
      ((· * ·) : DiagonalSpherePi d → DiagonalSpherePi d →
        DiagonalSpherePi d) ⟦Q.loop⟧ ⟦P.loop⟧ := by
  rw [concat_loop]
  exact (HomotopyGroup.mul_spec (i := i)).symm

theorem collar_loop_class (P : TestSmoothSphereMap d) :
    (⟦P.collar.loop⟧ : DiagonalSpherePi d) = ⟦P.loop⟧ := by
  exact (Quotient.sound (homotopic_collar P)).symm

structure StrongMap (d : ℕ) where
  toMap : TestSmoothSphereMap d
  strong : toMap.IsStronglyCollared

namespace StrongMap

def constant (d : ℕ) : StrongMap d :=
  ⟨constMap d, constMap_isStronglyCollared⟩

def ofCollar (P : TestSmoothSphereMap d) : StrongMap d :=
  ⟨P.collar, collar_isStronglyCollared P⟩

def concat (i : Fin d) (P Q : StrongMap d) : StrongMap d :=
  ofCollar (TestSmoothSphereMap.concat i P.toMap Q.toMap P.strong Q.strong)

def power (i : Fin d) (G : StrongMap d) : ℕ → StrongMap d
  | 0 => constant d
  | n + 1 => concat i (power i G n) G

def forcedNPow {G : Type*} [Monoid G] (g : G) (n : ℕ) : G :=
  g ^ n

theorem concat_loop_class [Nonempty (Fin d)] (i : Fin d)
    (P Q : StrongMap d) :
    (⟦(concat i P Q).toMap.loop⟧ : DiagonalSpherePi d) =
      ((· * ·) : DiagonalSpherePi d → DiagonalSpherePi d →
        DiagonalSpherePi d) ⟦Q.toMap.loop⟧ ⟦P.toMap.loop⟧ := by
  rw [concat, ofCollar, collar_loop_class]
  exact TestSmoothSphereMap.concat_loop_class i P.toMap Q.toMap P.strong Q.strong

theorem power_loop_class [Nonempty (Fin d)] (i : Fin d)
    (G : StrongMap d) (n : ℕ) :
    (⟦(power i G n).toMap.loop⟧ : DiagonalSpherePi d) =
      @forcedNPow (DiagonalSpherePi d) (HomotopyGroup.group (Fin d)).toMonoid
        (⟦G.toMap.loop⟧ : DiagonalSpherePi d) n := by
  induction n with
  | zero =>
      rw [power.eq_def]
      change (⟦(constMap d).loop⟧ : DiagonalSpherePi d) =
        (1 : DiagonalSpherePi d)
      rw [constMap_loop, ← HomotopyGroup.one_def]
  | succ n ih =>
      rw [power.eq_def, concat_loop_class, ih]
      unfold forcedNPow
      exact (@pow_succ' (DiagonalSpherePi d)
        (HomotopyGroup.group (Fin d)).toMonoid
        (⟦G.toMap.loop⟧ : DiagonalSpherePi d) n).symm

theorem smoothFormIntegral_constant (hd : 0 < d)
    (omega : E → E [⋀^Fin d]→L[ℝ] ℝ) :
    smoothFormIntegral omega (constant d).toMap.ambient = 0 := by
  unfold smoothFormIntegral
  change (∫ x : V in Set.Icc (0 : V) 1,
    pullbackForm omega (fun _ : V => -eLast d) x (piStandardBasis d)) = 0
  simp_rw [pullbackForm_const_apply_eq_zero hd omega (-eLast d)]
  simp

theorem smoothFormIntegral_concat (hd : 0 < d)
    (omega : E → E [⋀^Fin d]→L[ℝ] ℝ) (homega : Differentiable ℝ omega)
    (i : Fin d) (P Q : StrongMap d) :
    smoothFormIntegral omega (concat i P Q).toMap.ambient =
      smoothFormIntegral omega P.toMap.ambient +
        smoothFormIntegral omega Q.toMap.ambient := by
  change smoothFormIntegral omega
      (TestSmoothSphereMap.concat i P.toMap Q.toMap P.strong Q.strong).collar.ambient = _
  rw [TestSmoothSphereMap.smoothFormIntegral_collar hd omega homega]
  exact TestSmoothSphereMap.smoothFormIntegral_concat_add hd omega homega
    i P.toMap Q.toMap P.strong Q.strong

theorem smoothFormIntegral_power (hd : 0 < d)
    (omega : E → E [⋀^Fin d]→L[ℝ] ℝ) (homega : Differentiable ℝ omega)
    (i : Fin d) (G : StrongMap d) (n : ℕ) :
    smoothFormIntegral omega (power i G n).toMap.ambient =
      (n : ℝ) * smoothFormIntegral omega G.toMap.ambient := by
  induction n with
  | zero =>
      rw [power.eq_def, smoothFormIntegral_constant hd omega]
      norm_num
  | succ n ih =>
      rw [power.eq_def, smoothFormIntegral_concat hd omega homega, ih]
      push_cast
      ring

def diagonal (d : ℕ) : StrongMap d :=
  ofCollar (diagonalMap d)

theorem diagonal_loop_class [Nonempty (Fin d)] :
    (⟦(diagonal d).toMap.loop⟧ : DiagonalSpherePi d) =
      diagonalGeneratorClass d := by
  change (⟦(diagonalMap d).collar.loop⟧ : DiagonalSpherePi d) = _
  rw [collar_loop_class, diagonalMap_loop]
  rfl

theorem smoothFormIntegral_diagonal (hd : 0 < d)
    (omega : E → E [⋀^Fin d]→L[ℝ] ℝ) (homega : Differentiable ℝ omega) :
    smoothFormIntegral omega (diagonal d).toMap.ambient =
      smoothFormIntegral omega (diagonalGeneratorAmbient d) := by
  change smoothFormIntegral omega (diagonalMap d).collar.ambient = _
  rw [TestSmoothSphereMap.smoothFormIntegral_collar hd omega homega]
  rfl

end StrongMap

theorem diagonalGeneratorClass_not_isOfFinOrder (hd : 0 < d) :
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    ¬ IsOfFinOrder (diagonalGeneratorClass d) := by
  let i : Fin d := ⟨0, hd⟩
  letI : Nonempty (Fin d) := ⟨i⟩
  intro hfinite
  rw [isOfFinOrder_iff_pow_eq_one] at hfinite
  obtain ⟨n, hn, hpow⟩ := hfinite
  let omega : E → E [⋀^Fin d]→L[ℝ] ℝ :=
    weightedHorizontalForm (diagonalGeneratorWeight d)
  have homega : Differentiable ℝ omega :=
    (contDiff_weightedHorizontalForm
      (contDiff_diagonalGeneratorWeight (d := d))).differentiable (by simp)
  let P := StrongMap.power i (StrongMap.diagonal d) n
  have hp := StrongMap.power_loop_class i (StrongMap.diagonal d) n
  rw [StrongMap.diagonal_loop_class (d := d)] at hp
  have hforced :
      @StrongMap.forcedNPow (DiagonalSpherePi d)
        (HomotopyGroup.group (Fin d)).toMonoid
        (diagonalGeneratorClass d) n = (1 : DiagonalSpherePi d) := by
    simpa only [StrongMap.forcedNPow] using hpow
  rw [hforced] at hp
  have hclass : (⟦P.toMap.loop⟧ : DiagonalSpherePi d) =
      (⟦(constMap d).loop⟧ : DiagonalSpherePi d) := by
    change (⟦(StrongMap.power i (StrongMap.diagonal d) n).toMap.loop⟧ :
      DiagonalSpherePi d) = _
    rw [constMap_loop, ← HomotopyGroup.one_def]
    exact hp
  have H : GenLoop.Homotopic P.toMap.loop (constMap d).loop :=
    Quotient.exact hclass
  have hintegral : smoothFormIntegral omega P.toMap.ambient =
      smoothFormIntegral omega (constMap d).ambient :=
    smoothFormIntegral_eq_of_homotopic hd omega homega P.toMap (constMap d) H
  have hzero : smoothFormIntegral omega P.toMap.ambient = 0 :=
    hintegral.trans (StrongMap.smoothFormIntegral_constant hd omega)
  have hformula := StrongMap.smoothFormIntegral_power
    hd omega homega i (StrongMap.diagonal d) n
  have hdiagpos : 0 < smoothFormIntegral omega
      (StrongMap.diagonal d).toMap.ambient := by
    rw [StrongMap.smoothFormIntegral_diagonal hd omega homega]
    exact smoothFormIntegral_diagonalGeneratorAmbient_pos
  have hprod : 0 < (n : ℝ) * smoothFormIntegral omega
      (StrongMap.diagonal d).toMap.ambient :=
    mul_pos (Nat.cast_pos.mpr hn) hdiagpos
  change smoothFormIntegral omega P.toMap.ambient = _ at hformula
  rw [hzero] at hformula
  linarith

theorem diagonalGenerator_zpow_injective (hd : 0 < d) :
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    Function.Injective (fun z : ℤ => (diagonalGeneratorClass d) ^ z) := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact (injective_zpow_iff_not_isOfFinOrder).2
    (diagonalGeneratorClass_not_isOfFinOrder hd)

end TestSmoothSphereMap

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

theorem diagonalGenerator_zpow_injective {d : ℕ} (hd : 0 < d) :
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    Function.Injective (fun z : ℤ => (diagonalGeneratorClass d) ^ z) := by
  exact TestSmoothSphereMap.diagonalGenerator_zpow_injective hd

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
