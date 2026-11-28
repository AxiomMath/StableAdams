module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Measurability.Init
public import Mathlib.Tactic.ReduceModChar
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Hopf coordinates for the exact Euclidean two-sphere

A nonzero vector in `ℂ²` determines a point of the benchmark's round `S²`.
This file only constructs the coordinate map and proves its continuity and
sphere equation. The Bott projection comparison is kept separate.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open scoped Matrix

abbrev PuncturedComplexTwo := {u : Fin 2 → ℂ // u ≠ 0}

/-- The squared radius of a two-coordinate complex vector. -/
def hopfRadSq (u : Fin 2 → ℂ) : ℝ :=
  Complex.normSq (u 0) + Complex.normSq (u 1)

/-- The squared radius is positive away from the origin. -/
theorem hopfRadSq_pos (u : Fin 2 → ℂ) (hu : u ≠ 0) : 0 < hopfRadSq u := by
  by_contra hn
  have ha : 0 ≤ Complex.normSq (u 0) := Complex.normSq_nonneg _
  have hb : 0 ≤ Complex.normSq (u 1) := Complex.normSq_nonneg _
  have h0 : Complex.normSq (u 0) = 0 := by
    have hle : hopfRadSq u ≤ 0 := le_of_not_gt hn
    dsimp [hopfRadSq] at hle
    linarith
  have h1 : Complex.normSq (u 1) = 0 := by
    have hle : hopfRadSq u ≤ 0 := le_of_not_gt hn
    dsimp [hopfRadSq] at hle
    linarith
  have hu0 : u 0 = 0 := Complex.normSq_eq_zero.mp h0
  have hu1 : u 1 = 0 := Complex.normSq_eq_zero.mp h1
  apply hu
  funext i
  fin_cases i <;> simp [hu0, hu1]

/-- The complex off-diagonal coordinate. -/
def hopfOff (u : Fin 2 → ℂ) : ℂ := u 1 * star (u 0)

/-- The three real Hopf coordinates. -/
noncomputable def hopfX (u : Fin 2 → ℂ) : ℝ := 2 * (hopfOff u).re / hopfRadSq u

noncomputable def hopfY (u : Fin 2 → ℂ) : ℝ := 2 * (hopfOff u).im / hopfRadSq u

noncomputable def hopfZ (u : Fin 2 → ℂ) : ℝ :=
  (Complex.normSq (u 0) - Complex.normSq (u 1)) / hopfRadSq u

/-- The Hopf coordinate identity. -/
theorem hopfCoords_sq (u : Fin 2 → ℂ) (hu : u ≠ 0) :
    (hopfX u)^2 + (hopfY u)^2 + (hopfZ u)^2 = 1 := by
  have hr : hopfRadSq u ≠ 0 := (hopfRadSq_pos u hu).ne'
  dsimp [hopfRadSq] at hr
  have hw : (hopfOff u).re ^ 2 + (hopfOff u).im ^ 2 =
      Complex.normSq (u 0) * Complex.normSq (u 1) := by
    calc
      _ = Complex.normSq (hopfOff u) := by simp [Complex.normSq_apply, pow_two]
      _ = Complex.normSq (u 1) * Complex.normSq (u 0) := by
        simp [hopfOff, Complex.normSq_mul, Complex.normSq_conj]
      _ = _ := by ring
  dsimp [hopfX, hopfY, hopfZ, hopfRadSq]
  field_simp [hr]
  nlinarith [hw]

/-- The unbundled real coordinate vector. -/
noncomputable def hopfVector (u : Fin 2 → ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![hopfX u, hopfY u, hopfZ u]

/-- The Hopf coordinate map lands in the benchmark's exact round sphere. -/
noncomputable def hopfSphere (u : PuncturedComplexTwo) :
    ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨hopfVector u.1, ?_⟩
  rw [EuclideanSpace.sphere_zero_eq 1 (by norm_num)]
  simpa [hopfVector, Fin.sum_univ_succ, Fin.sum_univ_zero, add_assoc] using
    hopfCoords_sq u.1 u.2


/-- The Hopf coordinate map is continuous on punctured complex two-space. -/
theorem continuous_hopfSphere : Continuous hopfSphere := by
  apply Continuous.subtype_mk
  have h₀ : Continuous (fun u : PuncturedComplexTwo => u.1 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  have h₁ : Continuous (fun u : PuncturedComplexTwo => u.1 1) :=
    (continuous_apply 1).comp continuous_subtype_val
  have hrad : Continuous (fun u : PuncturedComplexTwo => hopfRadSq u.1) :=
    (Complex.continuous_normSq.comp h₀).add (Complex.continuous_normSq.comp h₁)
  have hoff : Continuous (fun u : PuncturedComplexTwo => hopfOff u.1) :=
    h₁.mul h₀.star
  have hX : Continuous (fun u : PuncturedComplexTwo => hopfX u.1) :=
    (continuous_const.mul (Complex.continuous_re.comp hoff)).div hrad
      (fun u => (hopfRadSq_pos u.1 u.2).ne')
  have hY : Continuous (fun u : PuncturedComplexTwo => hopfY u.1) :=
    (continuous_const.mul (Complex.continuous_im.comp hoff)).div hrad
      (fun u => (hopfRadSq_pos u.1 u.2).ne')
  have hZ : Continuous (fun u : PuncturedComplexTwo => hopfZ u.1) :=
    ((Complex.continuous_normSq.comp h₀).sub
      (Complex.continuous_normSq.comp h₁)).div hrad
      (fun u => (hopfRadSq_pos u.1 u.2).ne')
  change Continuous (fun u : PuncturedComplexTwo => hopfVector u.1)
  unfold hopfVector
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa using hX
  · simpa using hY
  · simpa using hZ


/-- Scaling multiplies the squared radius by the scalar norm square. -/
theorem hopfRadSq_smul (c : ℂ) (u : Fin 2 → ℂ) :
    hopfRadSq (c • u) = Complex.normSq c * hopfRadSq u := by
  simp [hopfRadSq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, mul_add]

/-- Scaling multiplies the off-diagonal coordinate by a real norm square. -/
theorem hopfOff_smul (c : ℂ) (u : Fin 2 → ℂ) :
    hopfOff (c • u) = (Complex.normSq c : ℂ) * hopfOff u := by
  simp only [hopfOff, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def]
  rw [Complex.normSq_eq_conj_mul_self]
  ring


/-- Hopf coordinates are invariant under nonzero complex rescaling. -/
theorem hopfX_smul (c : ℂ) (hc : c ≠ 0) (u : Fin 2 → ℂ) (hu : u ≠ 0) :
    hopfX (c • u) = hopfX u := by
  have hnc : Complex.normSq c ≠ 0 := (Complex.normSq_pos.mpr hc).ne'
  have hru : hopfRadSq u ≠ 0 := (hopfRadSq_pos u hu).ne'
  simp only [hopfX, hopfOff_smul, hopfRadSq_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  field_simp [hnc, hru]

theorem hopfY_smul (c : ℂ) (hc : c ≠ 0) (u : Fin 2 → ℂ) (hu : u ≠ 0) :
    hopfY (c • u) = hopfY u := by
  have hnc : Complex.normSq c ≠ 0 := (Complex.normSq_pos.mpr hc).ne'
  have hru : hopfRadSq u ≠ 0 := (hopfRadSq_pos u hu).ne'
  simp only [hopfY, hopfOff_smul, hopfRadSq_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  field_simp [hnc, hru]

theorem hopfZ_smul (c : ℂ) (hc : c ≠ 0) (u : Fin 2 → ℂ) (hu : u ≠ 0) :
    hopfZ (c • u) = hopfZ u := by
  have hnc : Complex.normSq c ≠ 0 := (Complex.normSq_pos.mpr hc).ne'
  have hru : hopfRadSq u ≠ 0 := (hopfRadSq_pos u hu).ne'
  simp only [hopfZ, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
    hopfRadSq_smul]
  field_simp [hnc, hru]


/-- Nonzero complex scaling preserves the punctured domain. -/
def hopfScale (c : ℂ) (hc : c ≠ 0) (u : PuncturedComplexTwo) :
    PuncturedComplexTwo :=
  ⟨c • u.1, smul_ne_zero hc u.2⟩

/-- The Hopf sphere point only depends on the complex line. -/
theorem hopfSphere_scale (c : ℂ) (hc : c ≠ 0) (u : PuncturedComplexTwo) :
    hopfSphere (hopfScale c hc u) = hopfSphere u := by
  apply Subtype.ext
  change hopfVector (c • u.1) = hopfVector u.1
  ext i
  fin_cases i
  · simpa [hopfVector] using hopfX_smul c hc u.1 u.2
  · simpa [hopfVector] using hopfY_smul c hc u.1 u.2
  · simpa [hopfVector] using hopfZ_smul c hc u.1 u.2


/-- The standard Hermitian pairing on two complex coordinates. -/
def hopfInner (u v : Fin 2 → ℂ) : ℂ :=
  star (u 0) * v 0 + star (u 1) * v 1

/-- The scalar coordinate of a vector along the complex line generated by `u`. -/
noncomputable def hopfCoeff (u v : Fin 2 → ℂ) : ℂ :=
  hopfInner u v / (hopfRadSq u : ℂ)

/-- The Hermitian self-pairing is the squared radius. -/
theorem hopfInner_self (u : Fin 2 → ℂ) :
    hopfInner u u = (hopfRadSq u : ℂ) := by
  simp [hopfInner, hopfRadSq, Complex.normSq_eq_conj_mul_self]

/-- The rank-one orthogonal projection generated by a nonzero vector. -/
noncomputable def hopfOuter (u : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => u i * star (u j) / (hopfRadSq u : ℂ)

/-- The outer-product matrix maps a vector to its scalar line coordinate. -/
theorem hopfOuter_mulVec (u : Fin 2 → ℂ) (v : Fin 2 → ℂ) :
    hopfOuter u *ᵥ v = hopfCoeff u v • u := by
  funext i
  fin_cases i <;>
    simp [hopfOuter, hopfCoeff, hopfInner, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul] <;>
    ring


/-- The first two Hopf coordinates as one complex number. -/
noncomputable def hopfComplex (u : Fin 2 → ℂ) : ℂ :=
  Complex.equivRealProdCLM.symm (hopfX u, hopfY u)

/-- The complex Hopf coordinate is the normalized off-diagonal entry. -/
theorem hopfComplex_eq (u : Fin 2 → ℂ) :
    hopfComplex u = 2 * hopfOff u / (hopfRadSq u : ℂ) := by
  apply Complex.ext
  · simp [hopfComplex, hopfX, Complex.div_ofReal_re, Complex.mul_re]
  · simp [hopfComplex, hopfY, Complex.div_ofReal_im, Complex.mul_im]


/-- The upper diagonal Bott entry in Hopf coordinates. -/
theorem hopfDiag_zero (u : Fin 2 → ℂ) (hu : u ≠ 0) :
    (1 + (hopfZ u : ℂ)) / 2 =
      (Complex.normSq (u 0) : ℂ) / (hopfRadSq u : ℂ) := by
  have hr : hopfRadSq u ≠ 0 := (hopfRadSq_pos u hu).ne'
  have hreal : (1 + hopfZ u) / 2 = Complex.normSq (u 0) / hopfRadSq u := by
    dsimp [hopfZ, hopfRadSq] at *
    field_simp [hr]
    ring
  exact_mod_cast hreal

/-- The lower diagonal Bott entry in Hopf coordinates. -/
theorem hopfDiag_one (u : Fin 2 → ℂ) (hu : u ≠ 0) :
    (1 - (hopfZ u : ℂ)) / 2 =
      (Complex.normSq (u 1) : ℂ) / (hopfRadSq u : ℂ) := by
  have hr : hopfRadSq u ≠ 0 := (hopfRadSq_pos u hu).ne'
  have hreal : (1 - hopfZ u) / 2 = Complex.normSq (u 1) / hopfRadSq u := by
    dsimp [hopfZ, hopfRadSq] at *
    field_simp [hr]
    ring
  exact_mod_cast hreal

/-- The lower off-diagonal Bott entry in Hopf coordinates. -/
theorem hopfOff_lower (u : Fin 2 → ℂ) :
    hopfComplex u / 2 = hopfOff u / (hopfRadSq u : ℂ) := by
  rw [hopfComplex_eq]
  ring

/-- The upper off-diagonal Bott entry in Hopf coordinates. -/
theorem hopfOff_upper (u : Fin 2 → ℂ) :
    star (hopfComplex u) / 2 =
      u 0 * star (u 1) / (hopfRadSq u : ℂ) := by
  have h := congrArg star (hopfOff_lower u)
  simpa [hopfOff, star_div₀, star_mul, mul_comm] using h


/-- The Bott matrix written directly in Hopf coordinates. -/
noncomputable def hopfBottMatrix (u : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 + (hopfZ u : ℂ)) / 2, star (hopfComplex u) / 2;
     hopfComplex u / 2, (1 - (hopfZ u : ℂ)) / 2]

/-- In Hopf coordinates the Bott matrix is the projection onto the line of `u`. -/
theorem hopfBottMatrix_eq_outer (u : Fin 2 → ℂ) (hu : u ≠ 0) :
    hopfBottMatrix u = hopfOuter u := by
  ext i j
  fin_cases i <;> fin_cases j
  · change (1 + (hopfZ u : ℂ)) / 2 = u 0 * star (u 0) / (hopfRadSq u : ℂ)
    rw [hopfDiag_zero u hu, Complex.normSq_eq_conj_mul_self]
    simp only [starRingEnd_apply]
    ring
  · change star (hopfComplex u) / 2 = u 0 * star (u 1) / (hopfRadSq u : ℂ)
    exact hopfOff_upper u
  · change hopfComplex u / 2 = u 1 * star (u 0) / (hopfRadSq u : ℂ)
    simpa only [hopfOff] using hopfOff_lower u
  · change (1 - (hopfZ u : ℂ)) / 2 = u 1 * star (u 1) / (hopfRadSq u : ℂ)
    rw [hopfDiag_one u hu, Complex.normSq_eq_conj_mul_self]
    simp only [starRingEnd_apply]
    ring


end StableAdams.SphereKTheory.ComplexTopologicalKTheory
