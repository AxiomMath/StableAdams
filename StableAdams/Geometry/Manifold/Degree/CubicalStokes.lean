module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section



/-!
# A cubical Stokes lemma for differential forms

Mathlib contains the divergence theorem for a rectangular box in
`Fin (n+1) → ℝ`.  This file packages the standard conversion from a
differential `n`-form to the signed vector field of its coordinate
components.  For a closed form, the signed sum of all face integrals is zero.
-/

noncomputable section

open scoped Topology ContDiff
open Set Function

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

/-- The standard coordinate basis of `Fin n → ℝ`, as a family of vectors. -/
def piStandardBasis (n : ℕ) : Fin n → (Fin n → ℝ) :=
  fun i => Pi.single i 1

/-! ## Affine face inclusions -/

/-- The linear part of the inclusion of a coordinate face. -/
def faceInsertLinearMap {n : ℕ} (i : Fin (n + 1)) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun x := i.insertNth 0 x
  map_add' x y := by
    ext k
    refine i.succAboveCases ?_ (fun j => ?_) k <;> simp
  map_smul' c x := by
    ext k
    refine i.succAboveCases ?_ (fun j => ?_) k <;> simp

/-- The linear part, bundled continuously. -/
def faceInsertCLM {n : ℕ} (i : Fin (n + 1)) :
    (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  (faceInsertLinearMap i).toContinuousLinearMap

/-- Insert the fixed coordinate `s` in position `i`. -/
def cubeFace {n : ℕ} (i : Fin (n + 1)) (s : ℝ)
    (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  i.insertNth s x

theorem cubeFace_eq_single_add {n : ℕ} (i : Fin (n + 1)) (s : ℝ)
    (x : Fin n → ℝ) :
    cubeFace i s x = Pi.single i s + faceInsertCLM i x := by
  classical
  ext k
  refine i.succAboveCases ?_ (fun j => ?_) k <;>
    simp [cubeFace, faceInsertCLM, faceInsertLinearMap]

theorem hasFDerivAt_cubeFace {n : ℕ} (i : Fin (n + 1)) (s : ℝ)
    (x : Fin n → ℝ) :
    HasFDerivAt (cubeFace i s) (faceInsertCLM i) x := by
  have hfun : cubeFace i s = fun y => Pi.single i s + faceInsertCLM i y := by
    funext y
    exact cubeFace_eq_single_add i s y
  rw [hfun]
  exact (faceInsertCLM i).hasFDerivAt.const_add (Pi.single i s)

theorem faceInsertCLM_piStandardBasis {n : ℕ} (i : Fin (n + 1))
    (j : Fin n) :
    faceInsertCLM i (piStandardBasis n j) =
      piStandardBasis (n + 1) (i.succAbove j) := by
  classical
  ext k
  refine i.succAboveCases ?_ (fun l => ?_) k
  · simp [faceInsertCLM, faceInsertLinearMap, piStandardBasis]
  · simp only [faceInsertCLM, faceInsertLinearMap, LinearMap.coe_toContinuousLinearMap,
      Fin.insertNth_apply_succAbove, piStandardBasis]
    by_cases hlj : l = j
    · subst l
      simp
    · have hne : i.succAbove l ≠ i.succAbove j := by
        intro h
        exact hlj (Fin.succAbove_right_injective h)
      simp [hlj, hne]

@[simp] theorem removeNth_piStandardBasis {n : ℕ} (i : Fin (n + 1))
    (j : Fin n) :
    i.removeNth (piStandardBasis (n + 1)) j =
      piStandardBasis (n + 1) (i.succAbove j) :=
  rfl

/-- The signed `i`th component of an `n`-form on `(n+1)`-space. -/
def stokesComponent {n : ℕ}
    (omega : (Fin (n + 1) → ℝ) →
      (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : ℝ :=
  (-1 : ℤ) ^ i.val • omega x (i.removeNth (piStandardBasis (n + 1)))

/-- Its derivative, written in the form expected by the divergence theorem. -/
def stokesComponentFDeriv {n : ℕ}
    (omega : (Fin (n + 1) → ℝ) →
      (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
  (-1 : ℤ) ^ i.val •
    fderiv ℝ (fun y => omega y (i.removeNth (piStandardBasis (n + 1)))) x

theorem differentiable_stokesComponent {n : ℕ}
    {omega : (Fin (n + 1) → ℝ) →
      (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ}
    (homega : Differentiable ℝ omega) (i : Fin (n + 1)) :
    Differentiable ℝ (stokesComponent omega i) := by
  unfold stokesComponent
  exact (homega.continuousAlternatingMap_apply_const
    (i.removeNth (piStandardBasis (n + 1)))).const_smul
      ((-1 : ℤ) ^ i.val)

theorem hasFDerivAt_stokesComponent {n : ℕ}
    {omega : (Fin (n + 1) → ℝ) →
      (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ}
    (homega : Differentiable ℝ omega) (i : Fin (n + 1))
    (x : Fin (n + 1) → ℝ) :
    HasFDerivAt (stokesComponent omega i)
      (stokesComponentFDeriv omega i x) x := by
  unfold stokesComponent stokesComponentFDeriv
  exact ((homega.continuousAlternatingMap_apply_const
    (i.removeNth (piStandardBasis (n + 1))) x).hasFDerivAt).const_smul
      ((-1 : ℤ) ^ i.val)

/-- The divergence of the signed component field is the coordinate value of
the exterior derivative. -/
theorem sum_stokesComponentFDeriv_apply {n : ℕ}
    {omega : (Fin (n + 1) → ℝ) →
      (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ}
    (homega : Differentiable ℝ omega) (x : Fin (n + 1) → ℝ) :
    ∑ i, stokesComponentFDeriv omega i x (piStandardBasis (n + 1) i) =
      extDeriv omega x (piStandardBasis (n + 1)) := by
  rw [extDeriv_apply (homega x)]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [stokesComponentFDeriv, piStandardBasis,
    smul_apply]

/-- Stokes' theorem on the unit cube: for a differentiable closed `n`-form on
`(n+1)`-space, the signed sum of its upper-minus-lower face integrals is zero. -/
theorem integral_faces_eq_zero_of_extDeriv_eq_zero {n : ℕ}
    {omega : (Fin (n + 1) → ℝ) →
      (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ}
    (homega : Differentiable ℝ omega) (hclosed : extDeriv omega = 0) :
    ∑ i,
        ((∫ x : Fin n → ℝ in Set.Icc (0 : Fin n → ℝ) 1,
            stokesComponent omega i (i.insertNth 1 x)) -
          ∫ x : Fin n → ℝ in Set.Icc (0 : Fin n → ℝ) 1,
            stokesComponent omega i (i.insertNth 0 x)) = 0 := by
  let a : Fin (n + 1) → ℝ := 0
  let b : Fin (n + 1) → ℝ := 1
  have hab : a ≤ b := by
    intro i
    simp [a, b]
  have hcont : ∀ i : Fin (n + 1),
      ContinuousOn (stokesComponent omega i) (Set.Icc a b) := by
    intro i
    exact (differentiable_stokesComponent homega i).continuous.continuousOn
  have hderiv : ∀ x ∈
      (Set.univ.pi fun i : Fin (n + 1) => Set.Ioo (a i) (b i)) \ (∅ : Set _),
      ∀ i : Fin (n + 1),
        HasFDerivAt (stokesComponent omega i)
          (stokesComponentFDeriv omega i x) x := by
    intro x hx i
    exact hasFDerivAt_stokesComponent homega i x
  have hdivzero : (fun x : Fin (n + 1) → ℝ =>
      ∑ i, stokesComponentFDeriv omega i x (Pi.single i 1)) = 0 := by
    funext x
    calc
      ∑ i, stokesComponentFDeriv omega i x (Pi.single i 1) =
          extDeriv omega x (piStandardBasis (n + 1)) :=
        sum_stokesComponentFDeriv_apply homega x
      _ = 0 := by rw [hclosed]; rfl
  have hint : MeasureTheory.IntegrableOn
      (fun x : Fin (n + 1) → ℝ =>
        ∑ i, stokesComponentFDeriv omega i x (Pi.single i 1))
      (Set.Icc a b) MeasureTheory.volume := by
    rw [hdivzero]
    exact MeasureTheory.integrableOn_zero
  have h := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
    a b hab (fun i => stokesComponent omega i)
      (fun i => stokesComponentFDeriv omega i) (∅ : Set (Fin (n + 1) → ℝ))
      Set.countable_empty hcont hderiv hint
  rw [hdivzero] at h
  simpa [a, b] using h.symm

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
