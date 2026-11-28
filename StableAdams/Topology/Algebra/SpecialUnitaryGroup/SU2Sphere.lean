module

import all TauCeti.Topology.Algebra.UnitaryGroup
import all TauCeti.LinearAlgebra.UnitaryGroup
import all TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TauCeti.LinearAlgebra.UnitaryGroup
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm

@[expose] public section

/-!
# The literal special unitary two-group is the Euclidean three-sphere
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SU2Sphere

abbrev SU2 : Type := Matrix.specialUnitaryGroup (Fin 2) ℂ
abbrev SphereThree : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A two-by-two special unitary matrix in first-column coordinates. -/
def matrixOfPair (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, -star b; b, star a]

/-- The special unitary equations determine the second column from the first. -/
theorem matrix_eq_matrixOfPair (g : SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) =
      matrixOfPair ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
        ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := g
  have hstar : star M = M.adjugate := Matrix.specialUnitaryGroup.star_eq_adjugate g
  have h11 : M 1 1 = star (M 0 0) := by
    have hh := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 0) hstar.symm
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.adjugate_fin_two] using hh
  have h01 : M 0 1 = -star (M 1 0) := by
    have hh : star (M 1 0) = -M 0 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.adjugate_fin_two] using
        congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 1) hstar
    simpa only [neg_neg] using congrArg Neg.neg hh.symm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, matrixOfPair, h11, h01]

/-- The first column of a special unitary two-by-two matrix has complex
squared norm one. -/
theorem firstColumn_normSq (g : SU2) :
    Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
      Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := g
  have hunit : star M * M = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp
      (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
  have hh : star (M 0 0) * M 0 0 + star (M 1 0) * M 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply] using
      congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 0) hunit
  simp only [Complex.star_def, ← Complex.normSq_eq_conj_mul_self] at hh
  exact_mod_cast hh

/-- Conversely, every unit complex pair gives an actual special unitary
matrix with the displayed conjugate second column. -/
theorem matrixOfPair_mem (a b : ℂ)
    (h : Complex.normSq a + Complex.normSq b = 1) :
    matrixOfPair a b ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hComplex : a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b = (1 : ℂ) := by
    rw [Complex.mul_conj, Complex.mul_conj]
    exact_mod_cast h
  have hdiag1 : a * (starRingEnd ℂ) a + (starRingEnd ℂ) b * b = 1 := by
    calc
      _ = a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b := by ring
      _ = 1 := hComplex
  have hdiag2 : b * (starRingEnd ℂ) b + (starRingEnd ℂ) a * a = 1 := by
    calc
      _ = a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b := by ring
      _ = 1 := hComplex
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
  · apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixOfPair, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        hdiag1, hdiag2] <;> ring
  · change (matrixOfPair a b).det = 1
    rw [matrixOfPair, Matrix.det_fin_two_of]
    change a * (starRingEnd ℂ) a - (-(starRingEnd ℂ) b) * b = 1
    calc
      _ = a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b := by ring
      _ = 1 := hComplex

/-- The four real coordinates of two complex numbers. -/
def pairVector (a b : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[a.re, a.im, b.re, b.im]

/-- The first complex coordinate read from a real four-vector. -/
def firstComplex (v : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ⟨v 0, v 1⟩

/-- The second complex coordinate read from a real four-vector. -/
def secondComplex (v : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ⟨v 2, v 3⟩

@[simp] theorem firstComplex_pairVector (a b : ℂ) : firstComplex (pairVector a b) = a := by
  apply Complex.ext <;> rfl

@[simp] theorem secondComplex_pairVector (a b : ℂ) : secondComplex (pairVector a b) = b := by
  apply Complex.ext <;> rfl

@[simp] theorem pairVector_first_second (v : EuclideanSpace ℝ (Fin 4)) :
    pairVector (firstComplex v) (secondComplex v) = v := by
  ext i
  fin_cases i <;> rfl

/-- The literal Euclidean four-coordinate squared norm is the sum of the
squared complex norms. -/
theorem pairVector_sum_sq (a b : ℂ) :
    (∑ i : Fin 4, (pairVector a b i) ^ 2) =
      Complex.normSq a + Complex.normSq b := by
  simp [pairVector, Fin.sum_univ_four, Complex.normSq_apply, sq]
  ring

/-- Unit complex pairs are exactly the real points of the literal sphere. -/
theorem pairVector_mem_sphere_iff (a b : ℂ) :
    pairVector a b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔
      Complex.normSq a + Complex.normSq b = 1 := by
  rw [EuclideanSpace.sphere_zero_eq (n := Fin 4) 1 (by norm_num)]
  change (∑ i : Fin 4, (pairVector a b i) ^ 2) = (1 : ℝ) ^ 2 ↔ _
  simp only [pairVector_sum_sq, one_pow]

/-- The actual special unitary matrix gives a point on the literal S³. -/
def toSphere (g : SU2) : SphereThree :=
  ⟨pairVector ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0),
    (pairVector_mem_sphere_iff _ _).mpr (firstColumn_normSq g)⟩

/-- The inverse parametrization constructs an actual determinant-one unitary
matrix from a point of the literal S³. -/
def fromSphere (s : SphereThree) : SU2 :=
  ⟨matrixOfPair (firstComplex s.1) (secondComplex s.1),
    matrixOfPair_mem _ _
      ((pairVector_mem_sphere_iff _ _).mp (by
        simpa only [pairVector_first_second] using s.2))⟩

@[simp] theorem fromSphere_toSphere (g : SU2) : fromSphere (toSphere g) = g := by
  apply Subtype.ext
  change matrixOfPair
    (firstComplex (pairVector ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0)))
    (secondComplex (pairVector ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0))) = (g : Matrix (Fin 2) (Fin 2) ℂ)
  simp only [firstComplex_pairVector, secondComplex_pairVector]
  exact (matrix_eq_matrixOfPair g).symm

@[simp] theorem toSphere_fromSphere (s : SphereThree) : toSphere (fromSphere s) = s := by
  apply Subtype.ext
  change pairVector
    ((matrixOfPair (firstComplex s.1) (secondComplex s.1)) 0 0)
    ((matrixOfPair (firstComplex s.1) (secondComplex s.1)) 1 0) = s.1
  simp [matrixOfPair]

/-- The explicit equivalence between the actual `SU(2)` subtype and the
literal Euclidean three-sphere. -/
def su2SphereEquiv : SU2 ≃ SphereThree where
  toFun := toSphere
  invFun := fromSphere
  left_inv := fromSphere_toSphere
  right_inv := toSphere_fromSphere

/-- Continuity of the first-column real-coordinate map. -/
theorem continuous_toSphere : Continuous toSphere := by
  apply Continuous.subtype_mk
  have h00 : Continuous (fun g : SU2 =>
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) :=
    (continuous_apply_apply 0 0).comp continuous_subtype_val
  have h10 : Continuous (fun g : SU2 =>
      (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) :=
    (continuous_apply_apply 1 0).comp continuous_subtype_val
  change Continuous (fun g : SU2 =>
    pairVector ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0))
  unfold pairVector
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa [Function.comp_def] using Complex.continuous_re.comp h00
  · simpa [Function.comp_def] using Complex.continuous_im.comp h00
  · simpa [Function.comp_def] using Complex.continuous_re.comp h10
  · simpa [Function.comp_def] using Complex.continuous_im.comp h10

/-- The actual special unitary two-group is homeomorphic to the exact
Euclidean three-sphere used in the benchmark. -/
def su2SphereHomeomorph :
    Matrix.specialUnitaryGroup (Fin 2) ℂ ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Continuous.homeoOfEquivCompactToT2 (f := su2SphereEquiv) continuous_toSphere

/-- The pinned sphere simple-connectivity theorem transfers to the actual
special unitary matrix subtype. -/
theorem simplyConnectedSpace_su2 :
    SimplyConnectedSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  exact su2SphereHomeomorph.toHomotopyEquiv.simplyConnectedSpace
    (hY := TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 3) (by omega))

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SU2Sphere
