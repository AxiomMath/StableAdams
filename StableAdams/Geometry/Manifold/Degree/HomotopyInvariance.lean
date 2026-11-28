module

public import StableAdams.Geometry.Manifold.Degree.CubicalStokes
public import StableAdams.Geometry.Manifold.SmoothApprox.SphereHomotopy
public import StableAdams.Geometry.Manifold.Degree.PullbackVolumeForm
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Geometry.Manifold.Sard.CriticalSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section



/-!
# Homotopy invariance of the smooth sphere-form integral

This file connects the abstract closed-pullback lemma to the cubical Stokes
formula.  It first proves the face-chain-rule identity and then applies it to a
globally smooth relative homotopy.
-/

noncomputable section

open scoped Topology ContDiff RealInnerProductSpace
open Set Function

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

open SmoothHomotopyEndpoints

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- Pullbacks along a smooth map are differentiable as differential forms. -/
theorem differentiable_pullbackForm
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {omega : E → E [⋀^Fin d]→L[ℝ] ℝ} {f : X → E}
    (homega : Differentiable ℝ omega) (hf : ContDiff ℝ ∞ f) :
    Differentiable ℝ (pullbackForm omega f) := by
  have hfdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (add_one_le_infty 1)).differentiable one_ne_zero
  intro x
  exact DifferentiableAt.continuousAlternatingMapCompContinuousLinearMap
    ((homega (f x)).comp x hfdiff.differentiableAt) hdf.differentiableAt

/-- Chain rule on a coordinate face, evaluated on the standard basis. -/
theorem pullbackForm_cubeFace_apply
    {omega : E → E [⋀^Fin d]→L[ℝ] ℝ}
    {f : (Fin (d + 1) → ℝ) → E}
    (hf : Differentiable ℝ f) (i : Fin (d + 1)) (s : ℝ)
    (x : Fin d → ℝ) :
    pullbackForm omega (f ∘ cubeFace i s) x (piStandardBasis d) =
      pullbackForm omega f (cubeFace i s x)
        (i.removeNth (piStandardBasis (d + 1))) := by
  have hcomp : fderiv ℝ (f ∘ cubeFace i s) x =
      (fderiv ℝ f (cubeFace i s x)).comp (faceInsertCLM i) := by
    exact (((hf (cubeFace i s x)).hasFDerivAt.comp x
      (hasFDerivAt_cubeFace i s x)).fderiv)
  rw [pullbackForm, pullbackForm, hcomp]
  change omega (f (cubeFace i s x))
      (fun j => fderiv ℝ f (cubeFace i s x)
        (faceInsertCLM i (piStandardBasis d j))) =
    omega (f (cubeFace i s x))
      (fun j => fderiv ℝ f (cubeFace i s x)
        (i.removeNth (piStandardBasis (d + 1)) j))
  congr 1
  funext j
  rw [faceInsertCLM_piStandardBasis, removeNth_piStandardBasis]

/-- A face component of a pullback is the signed coefficient of the pullback
along that face. -/
theorem stokesComponent_pullbackForm_face
    {omega : E → E [⋀^Fin d]→L[ℝ] ℝ}
    {f : (Fin (d + 1) → ℝ) → E}
    (hf : Differentiable ℝ f) (i : Fin (d + 1)) (s : ℝ)
    (x : Fin d → ℝ) :
    stokesComponent (pullbackForm omega f) i (cubeFace i s x) =
      (-1 : ℤ) ^ i.val •
        pullbackForm omega (f ∘ cubeFace i s) x (piStandardBasis d) := by
  unfold stokesComponent
  rw [pullbackForm_cubeFace_apply hf i s x]

/-- Integral of the pullback coefficient over the unit cube. -/
def smoothFormIntegral
    (omega : E → E [⋀^Fin d]→L[ℝ] ℝ)
    (f : (Fin d → ℝ) → E) : ℝ :=
  ∫ x : Fin d → ℝ in Set.Icc (0 : Fin d → ℝ) 1,
    pullbackForm omega f x (piStandardBasis d)

/-- A constant map has zero pullback coefficient in positive degree. -/
theorem pullbackForm_const_apply_eq_zero
    (hd : 0 < d) (omega : E → E [⋀^Fin d]→L[ℝ] ℝ)
    (c : E) (x : Fin d → ℝ) :
    pullbackForm omega (fun _ : Fin d → ℝ => c) x
      (piStandardBasis d) = 0 := by
  obtain ⟨j⟩ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  unfold pullbackForm
  change ((omega c).compContinuousLinearMap
    ((fderiv ℝ (Function.const (Fin d → ℝ) c)) x))
      (piStandardBasis d) = 0
  rw [fderiv_const]
  exact (omega c).map_coord_zero j rfl

/-! ## Cubical Stokes for a smooth relative homotopy -/

/-- Cubical Stokes identifies the integrals on the two time slices of a
smooth norm-one map which is constant on every spatial face. -/
theorem smoothFormIntegral_time_one_eq_time_zero
    (hd : 0 < d) {omega : E → E [⋀^Fin d]→L[ℝ] ℝ}
    {K : (Fin (d + 1) → ℝ) → E}
    (homega : Differentiable ℝ omega) (hK : ContDiff ℝ ∞ K)
    (hnorm : ∀ v, ‖K v‖ = 1) (c : E)
    (hface : ∀ (s : ℝ) (v : Fin d → ℝ) (i : Fin d),
      v i = 0 ∨ v i = 1 → K (Fin.snoc v s) = c) :
    smoothFormIntegral omega (fun v => K (Fin.snoc v 1)) =
      smoothFormIntegral omega (fun v => K (Fin.snoc v 0)) := by
  have hKdiff : Differentiable ℝ K := hK.differentiable (by simp)
  have hpull : Differentiable ℝ (pullbackForm omega K) :=
    differentiable_pullbackForm homega hK
  have hclosed : extDeriv (pullbackForm omega K) = 0 :=
    extDeriv_pullbackForm_eq_zero_of_norm_one homega hK hnorm
  have hstokes := integral_faces_eq_zero_of_extDeriv_eq_zero hpull hclosed
  have hcomp (i : Fin d) (s : ℝ) (hs : s = 0 ∨ s = 1) :
      K ∘ cubeFace i.castSucc s = fun _ => c := by
    funext y
    let w := cubeFace i.castSucc s y
    have hw : w = Fin.snoc (fun j => w j.castSucc) (w (Fin.last d)) := by
      funext j
      induction j using Fin.lastCases with
      | last => simp
      | cast j => simp
    change K w = c
    rw [hw]
    exact hface (w (Fin.last d)) (fun j => w j.castSucc) i (by
      simpa [w, cubeFace] using hs)
  have hcomponent (i : Fin d) (s : ℝ) (hs : s = 0 ∨ s = 1)
      (y : Fin d → ℝ) :
      stokesComponent (pullbackForm omega K) i.castSucc
          (i.castSucc.insertNth s y) = 0 := by
    change stokesComponent (pullbackForm omega K) i.castSucc
      (cubeFace i.castSucc s y) = 0
    rw [stokesComponent_pullbackForm_face hKdiff]
    rw [hcomp i s hs, pullbackForm_const_apply_eq_zero hd]
    simp
  have hspatial (i : Fin d) :
      ((∫ y : Fin d → ℝ in Set.Icc (0 : Fin d → ℝ) 1,
          stokesComponent (pullbackForm omega K) i.castSucc
            (i.castSucc.insertNth 1 y)) -
        ∫ y : Fin d → ℝ in Set.Icc (0 : Fin d → ℝ) 1,
          stokesComponent (pullbackForm omega K) i.castSucc
            (i.castSucc.insertNth 0 y)) = 0 := by
    simp_rw [hcomponent i 1 (Or.inr rfl), hcomponent i 0 (Or.inl rfl)]
    simp
  rw [Fin.sum_univ_castSucc] at hstokes
  simp_rw [hspatial] at hstokes
  simp only [Finset.sum_const_zero, zero_add] at hstokes
  have htime (s : ℝ) (y : Fin d → ℝ) :
      stokesComponent (pullbackForm omega K) (Fin.last d)
          ((Fin.last d).insertNth s y) =
        (-1 : ℤ) ^ d •
          pullbackForm omega (fun z => K (Fin.snoc z s)) y
            (piStandardBasis d) := by
    have hlastFace : K ∘ cubeFace (Fin.last d) s =
        (fun z => K (Fin.snoc z s)) := by
      funext z
      simp [cubeFace, Fin.insertNth_last']
    simpa only [cubeFace, Fin.insertNth_last', Fin.val_last, hlastFace] using
      stokesComponent_pullbackForm_face (omega := omega) (f := K)
        hKdiff (Fin.last d) s y
  simp_rw [htime] at hstokes
  rcases neg_one_pow_eq_or ℤ d with hsign | hsign
  · simp [hsign] at hstokes
    exact sub_eq_zero.mp hstokes
  · simp [hsign] at hstokes
    rw [MeasureTheory.integral_neg, MeasureTheory.integral_neg] at hstokes
    apply neg_injective
    exact sub_eq_zero.mp hstokes

/-- A bundled smooth relative homotopy has equal form integrals on its two
endpoint slices. -/
theorem smoothFormIntegral_eq_of_smoothRelativeHomotopy
    (hd : 0 < d) {omega : E → E [⋀^Fin d]→L[ℝ] ℝ}
    (homega : Differentiable ℝ omega) {x : UnitSphere E}
    (A : SmoothHomotopyEndpoints d E x)
    (H : ContinuousMap.HomotopyRel A.leftLoop.1 A.rightLoop.1
      (Cube.boundary (Fin d)))
    (K : SmoothHomotopyEndpoints.SmoothRelativeHomotopy A H) :
    smoothFormIntegral omega (smoothCollaredAmbient A.left) =
      smoothFormIntegral omega (smoothCollaredAmbient A.right) := by
  have htime := smoothFormIntegral_time_one_eq_time_zero hd homega
    K.contDiff_map K.norm_map (x : E) K.spatial_boundary
  calc
    smoothFormIntegral omega (smoothCollaredAmbient A.left) =
        smoothFormIntegral omega (fun v => K.map (Fin.snoc v 0)) :=
      congrArg (smoothFormIntegral omega) (funext fun v => (K.time_zero v).symm)
    _ = smoothFormIntegral omega (fun v => K.map (Fin.snoc v 1)) := htime.symm
    _ = smoothFormIntegral omega (smoothCollaredAmbient A.right) :=
      congrArg (smoothFormIntegral omega) (funext K.time_one)

/-- The smooth form integral of collared representatives is invariant under a
relative homotopy of based cubical sphere maps. -/
theorem smoothFormIntegral_homotopy_invariant
    (hd : 0 < d) {omega : E → E [⋀^Fin d]→L[ℝ] ℝ}
    (homega : Differentiable ℝ omega) {x : UnitSphere E}
    (A : SmoothHomotopyEndpoints d E x)
    (H : ContinuousMap.HomotopyRel A.leftLoop.1 A.rightLoop.1
      (Cube.boundary (Fin d))) :
    smoothFormIntegral omega (smoothCollaredAmbient A.left) =
      smoothFormIntegral omega (smoothCollaredAmbient A.right) := by
  obtain ⟨K⟩ :=
    SmoothHomotopyEndpoints.exists_smoothRelativeHomotopy_unconditional A H
  exact smoothFormIntegral_eq_of_smoothRelativeHomotopy hd homega A H K

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
