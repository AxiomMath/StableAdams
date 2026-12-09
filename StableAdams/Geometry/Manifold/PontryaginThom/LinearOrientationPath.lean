module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar

@[expose] public section



/-!
# Paths of real linear automorphisms and orientation

This module constructs paths through matrices, and then continuous linear maps,
whose determinant never vanishes.  Two such endomorphisms lie in the same
component exactly when their determinants have the same sign.
-/

noncomputable section

open scoped Topology unitInterval RealInnerProductSpace
open Set

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

/-- A path of square real matrices all of whose members are invertible. -/
def MatrixInvertiblePath {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) : Prop :=
  ∃ p : Path A B, ∀ t, (p t).det ≠ 0

namespace MatrixInvertiblePath

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A B C D : Matrix n n ℝ}

theorem refl (A : Matrix n n ℝ) (hA : A.det ≠ 0) :
    MatrixInvertiblePath A A :=
  ⟨Path.refl A, by simpa using hA⟩

theorem symm (h : MatrixInvertiblePath A B) :
    MatrixInvertiblePath B A := by
  rcases h with ⟨p, hp⟩
  exact ⟨p.symm, fun t ↦ hp (σ t)⟩

theorem trans (hAB : MatrixInvertiblePath A B)
    (hBC : MatrixInvertiblePath B C) : MatrixInvertiblePath A C := by
  rcases hAB with ⟨p, hp⟩
  rcases hBC with ⟨q, hq⟩
  refine ⟨p.trans q, ?_⟩
  intro t
  rw [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

theorem mul (hAC : MatrixInvertiblePath A C)
    (hBD : MatrixInvertiblePath B D) :
    MatrixInvertiblePath (A * B) (C * D) := by
  rcases hAC with ⟨p, hp⟩
  rcases hBD with ⟨q, hq⟩
  refine ⟨p.mul q, ?_⟩
  intro t
  rw [Path.mul_apply, Matrix.det_mul]
  exact mul_ne_zero (hp t) (hq t)

theorem mul_to_one (hA : MatrixInvertiblePath A 1)
    (hB : MatrixInvertiblePath B 1) : MatrixInvertiblePath (A * B) 1 := by
  simpa using hA.mul hB

end MatrixInvertiblePath

/-- A transvection contracts linearly to the identity through transvections. -/
def matrixTransvectionPath {n : Type*} [Fintype n] [DecidableEq n]
    {i j : n} (_hij : i ≠ j) (c : ℝ) :
    Path (Matrix.transvection i j c) 1 where
  toFun t := Matrix.transvection i j ((1 - (t : ℝ)) * c)
  continuous_toFun := by
    apply continuous_pi
    intro k
    apply continuous_pi
    intro l
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
    split_ifs <;> fun_prop
  source' := by simp
  target' := by simp

theorem matrixTransvectionPath_invertible
    {n : Type*} [Fintype n] [DecidableEq n]
    {i j : n} (hij : i ≠ j) (c : ℝ) :
    MatrixInvertiblePath (Matrix.transvection i j c) 1 := by
  refine ⟨matrixTransvectionPath hij c, ?_⟩
  intro t
  change (Matrix.transvection i j ((1 - (t : ℝ)) * c)).det ≠ 0
  rw [Matrix.det_transvection_of_ne i j hij]
  norm_num

/-- The standard two-coordinate determinant-one diagonal matrix is a product
of four transvections. -/
theorem diag2n_eq_four_transvections
    {n : Type*} [Fintype n] [DecidableEq n]
    {i j : n} (hij : i ≠ j) (a : ℝ) (ha : a ≠ 0) :
    (Matrix.SpecialLinearGroup.diag2n hij a ha).1 =
      Matrix.transvection i j (a - 1) *
        Matrix.transvection j i 1 *
          Matrix.transvection i j (a⁻¹ - 1) *
            Matrix.transvection j i (-a) := by
  ext k l
  by_cases hki : k = i <;> by_cases hkj : k = j <;>
    by_cases hli : l = i <;> by_cases hlj : l = j <;>
      by_cases hkl : k = l
  all_goals
    simp_all [Matrix.SpecialLinearGroup.diag2n_coe,
      Matrix.transvection, Matrix.single_apply, mul_add, add_mul, hij.symm]
  all_goals
    try split_ifs <;> simp_all
  all_goals
    field_simp [ha]
  all_goals
    ring

/-- Every real special-linear matrix is joined to the identity through
invertible matrices.  This includes the zero- and one-dimensional cases. -/
theorem specialLinearMatrix_invertiblePath_one
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.SpecialLinearGroup n ℝ) :
    MatrixInvertiblePath M.1 1 := by
  classical
  by_cases hn : Nontrivial n
  · letI := hn
    refine Matrix.SpecialLinearGroup.diagonal_transvection_induction'
      (fun N ↦ MatrixInvertiblePath N.1 1) M ?_ ?_ ?_
    · intro i j hij c hc
      rw [diag2n_eq_four_transvections hij c hc]
      exact (((matrixTransvectionPath_invertible hij (c - 1)).mul_to_one
        (matrixTransvectionPath_invertible hij.symm 1)).mul_to_one
          (matrixTransvectionPath_invertible hij (c⁻¹ - 1))).mul_to_one
            (matrixTransvectionPath_invertible hij.symm (-c))
    · intro i j hij a
      exact matrixTransvectionPath_invertible hij a
    · intro A B hA hB
      simpa using hA.mul_to_one hB
  · haveI : Subsingleton n := not_nontrivial_iff_subsingleton.mp hn
    by_cases hne : Nonempty n
    · let k := Classical.choice hne
      have hkk : M.1 k k = 1 := by
        rw [← Matrix.det_eq_elem_of_subsingleton M.1 k, M.2]
      have hM : M.1 = 1 := by
        ext i j
        simpa [Matrix.one_apply, Subsingleton.elim i k,
          Subsingleton.elim j k] using hkk
      rw [hM]
      exact MatrixInvertiblePath.refl 1 (by simp)
    · letI : IsEmpty n := ⟨fun i ↦ hne ⟨i⟩⟩
      have hM : M.1 = 1 := Subsingleton.elim _ _
      rw [hM]
      exact MatrixInvertiblePath.refl 1 (by simp)

/-! ## The two determinant-sign components -/

/-- Scale one distinguished coordinate and fix all the others. -/
def matrixAxisScale {n : Type*} [DecidableEq n]
    (i₀ : n) (r : ℝ) : Matrix n n ℝ :=
  Matrix.diagonal fun i ↦ if i = i₀ then r else 1

@[simp] theorem matrixAxisScale_det
    {n : Type*} [Fintype n] [DecidableEq n]
    (i₀ : n) (r : ℝ) : (matrixAxisScale i₀ r).det = r := by
  simp [matrixAxisScale, Matrix.det_diagonal]

@[simp] theorem matrixAxisScale_one
    {n : Type*} [Fintype n] [DecidableEq n] (i₀ : n) :
    matrixAxisScale i₀ 1 = 1 := by
  ext i j
  simp [matrixAxisScale, Matrix.diagonal_apply, Matrix.one_apply]

private theorem axisSegment_pos (r : ℝ) (hr : 0 < r) (t : I) :
    0 < (1 - (t : ℝ)) + (t : ℝ) * r := by
  by_cases ht : (t : ℝ) = 1
  · simpa [ht] using hr
  · have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 ht
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr htlt)
      (mul_nonneg t.property.1 hr.le)

/-- Varying one diagonal entry gives a path from `A` to the corresponding
left coordinate scaling of `A`. -/
def matrixAxisScalePath
    {n : Type*} [Fintype n] [DecidableEq n]
    (i₀ : n) (A : Matrix n n ℝ) (r : ℝ) :
    Path A (matrixAxisScale i₀ r * A) where
  toFun t := matrixAxisScale i₀
    ((1 - (t : ℝ)) + (t : ℝ) * r) * A
  continuous_toFun := by
    have hs : Continuous (fun t : I ↦ matrixAxisScale i₀
        ((1 - (t : ℝ)) + (t : ℝ) * r)) := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      simp only [matrixAxisScale, Matrix.diagonal_apply]
      split_ifs <;> fun_prop
    exact hs.mul continuous_const
  source' := by simp
  target' := by simp

/-- A positive-determinant matrix contracts to the identity through
positive-determinant matrices. -/
theorem matrix_invertiblePath_one_of_det_pos
    {n : Type*} [Fintype n] [DecidableEq n]
    (i₀ : n) (A : Matrix n n ℝ) (hA : 0 < A.det) :
    MatrixInvertiblePath A 1 := by
  let r : ℝ := A.det⁻¹
  let M : Matrix n n ℝ := matrixAxisScale i₀ r * A
  have hr : 0 < r := inv_pos.mpr hA
  have hMdet : M.det = 1 := by
    simp [M, r, Matrix.det_mul, hA.ne']
  have hfirst : MatrixInvertiblePath A M := by
    refine ⟨matrixAxisScalePath i₀ A r, ?_⟩
    intro t
    change (matrixAxisScale i₀
      ((1 - (t : ℝ)) + (t : ℝ) * r) * A).det ≠ 0
    rw [Matrix.det_mul, matrixAxisScale_det]
    exact mul_ne_zero (axisSegment_pos r hr t).ne' hA.ne'
  exact hfirst.trans (specialLinearMatrix_invertiblePath_one ⟨M, hMdet⟩)

/-- Reflection in one distinguished coordinate. -/
def matrixAxisReflection {n : Type*} [DecidableEq n]
    (i₀ : n) : Matrix n n ℝ :=
  matrixAxisScale i₀ (-1)

@[simp] theorem matrixAxisReflection_det
    {n : Type*} [Fintype n] [DecidableEq n] (i₀ : n) :
    (matrixAxisReflection i₀).det = -1 := by
  simp [matrixAxisReflection]

@[simp] theorem matrixAxisReflection_mul_self
    {n : Type*} [Fintype n] [DecidableEq n] (i₀ : n) :
    matrixAxisReflection i₀ * matrixAxisReflection i₀ = 1 := by
  rw [matrixAxisReflection, matrixAxisScale, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hi : i = i₀ <;>
    simp [Matrix.diagonal_apply, Matrix.one_apply, hi]

/-- A negative-determinant matrix contracts to the fixed coordinate
reflection through negative-determinant matrices. -/
theorem matrix_invertiblePath_reflection_of_det_neg
    {n : Type*} [Fintype n] [DecidableEq n]
    (i₀ : n) (A : Matrix n n ℝ) (hA : A.det < 0) :
    MatrixInvertiblePath A (matrixAxisReflection i₀) := by
  let R : Matrix n n ℝ := matrixAxisReflection i₀
  have hRA : 0 < (R * A).det := by
    rw [Matrix.det_mul]
    simp [R]
    exact hA
  have hp := matrix_invertiblePath_one_of_det_pos i₀ (R * A) hRA
  have hRdet : R.det ≠ 0 := by simp [R]
  have h := (MatrixInvertiblePath.refl R hRdet).mul hp
  have hs : R * (R * A) = A := by
    rw [← mul_assoc, show R * R = 1 by simp [R], one_mul]
  have ht : R * 1 = R := mul_one R
  rw [hs, ht] at h
  exact h

/-- Determinant sign is constant along a path of invertible matrices. -/
theorem det_mul_pos_of_matrixInvertiblePath
    {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (h : MatrixInvertiblePath A B) :
    0 < A.det * B.det := by
  rcases h with ⟨p, hp⟩
  have hc : Continuous (fun t ↦ (p t).det) := p.continuous.matrix_det
  rcases isPreconnected_univ.mapsTo_Ioi_or_Iio
      (b := (0 : ℝ)) hc.continuousOn (fun t _ ↦ hp t) with hpos | hneg
  · exact mul_pos
      (by simpa using hpos (mem_univ (0 : I)))
      (by simpa using hpos (mem_univ (1 : I)))
  · exact mul_pos_of_neg_of_neg
      (by simpa using hneg (mem_univ (0 : I)))
      (by simpa using hneg (mem_univ (1 : I)))

/-- Matrices whose determinants have the same sign are joined through
invertible matrices, once a coordinate is chosen. -/
theorem matrixInvertiblePath_of_det_mul_pos
    {n : Type*} [Fintype n] [DecidableEq n]
    (i₀ : n) {A B : Matrix n n ℝ} (h : 0 < A.det * B.det) :
    MatrixInvertiblePath A B := by
  rcases (mul_pos_iff.mp h) with hpos | hneg
  · exact (matrix_invertiblePath_one_of_det_pos i₀ A hpos.1).trans
      (matrix_invertiblePath_one_of_det_pos i₀ B hpos.2).symm
  · exact (matrix_invertiblePath_reflection_of_det_neg i₀ A hneg.1).trans
      (matrix_invertiblePath_reflection_of_det_neg i₀ B hneg.2).symm

/-- Complete determinant-sign classification of paths of real `d × d`
matrices.  In dimension zero the unique matrix has determinant one. -/
theorem matrixInvertiblePath_iff_det_mul_pos {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℝ) :
    MatrixInvertiblePath A B ↔ 0 < A.det * B.det := by
  constructor
  · exact det_mul_pos_of_matrixInvertiblePath
  · intro h
    by_cases hd : d = 0
    · subst d
      have hAB : A = B := Subsingleton.elim _ _
      rw [hAB]
      exact MatrixInvertiblePath.refl B (by simp)
    · exact matrixInvertiblePath_of_det_mul_pos
        (⟨0, Nat.pos_of_ne_zero hd⟩ : Fin d) h

/-! ## Continuous linear endomorphisms of Euclidean space -/

/-- The standard Euclidean basis, as an algebraic basis. -/
def euclideanSpaceBasis (d : ℕ) :
    Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

/-- Matrices and continuous linear endomorphisms of Euclidean space are
linearly equivalent. -/
def matrixToEuclideanCLMLinearEquiv (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  (Matrix.toLin (euclideanSpaceBasis d) (euclideanSpaceBasis d)).trans
    LinearMap.toContinuousLinearMap

/-- The matrix/continuous-linear-map equivalence as a homeomorphism. -/
def matrixToEuclideanCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ ≃L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  (matrixToEuclideanCLMLinearEquiv d).toContinuousLinearEquiv

@[simp] theorem matrixToEuclideanCLM_one (d : ℕ) :
    matrixToEuclideanCLM d (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  ext x
  simp [matrixToEuclideanCLM, matrixToEuclideanCLMLinearEquiv,
    euclideanSpaceBasis, Matrix.toLin_one]

@[simp] theorem matrixToEuclideanCLM_det {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) :
    (matrixToEuclideanCLM d A).det = A.det := by
  simp [matrixToEuclideanCLM, matrixToEuclideanCLMLinearEquiv,
    euclideanSpaceBasis]

@[simp] theorem matrixToEuclideanCLM_symm_det {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ((matrixToEuclideanCLM d).symm f).det = f.det := by
  rw [← matrixToEuclideanCLM_det]
  simp

/-- A path of continuous linear endomorphisms all of whose members are
linear equivalences. -/
def ContinuousLinearMapInvertiblePath {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E →L[ℝ] E) : Prop :=
  ∃ p : Path f g, ∀ t, (p t).det ≠ 0

/-- Apply the standard-basis matrix equivalence to an invertible matrix
path. -/
theorem matrixInvertiblePath_to_continuousLinearMap
    {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (h : MatrixInvertiblePath A B) :
    ContinuousLinearMapInvertiblePath
      (matrixToEuclideanCLM d A) (matrixToEuclideanCLM d B) := by
  rcases h with ⟨p, hp⟩
  refine ⟨p.map (matrixToEuclideanCLM d).continuous, ?_⟩
  intro t
  simpa using hp t

/-- Pull an invertible continuous-linear-map path back to standard-basis
matrices. -/
theorem continuousLinearMapInvertiblePath_to_matrix
    {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : ContinuousLinearMapInvertiblePath f g) :
    MatrixInvertiblePath
      ((matrixToEuclideanCLM d).symm f)
      ((matrixToEuclideanCLM d).symm g) := by
  rcases h with ⟨p, hp⟩
  refine ⟨p.map (matrixToEuclideanCLM d).symm.continuous, ?_⟩
  intro t
  simpa using hp t

/-- Complete determinant-sign classification for continuous linear
endomorphisms of Euclidean space. -/
theorem continuousLinearMapInvertiblePath_iff_det_mul_pos
    {d : ℕ}
    (f g : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ContinuousLinearMapInvertiblePath f g ↔ 0 < f.det * g.det := by
  constructor
  · intro h
    have hm := det_mul_pos_of_matrixInvertiblePath
      (continuousLinearMapInvertiblePath_to_matrix h)
    simpa using hm
  · intro h
    let A := (matrixToEuclideanCLM d).symm f
    let B := (matrixToEuclideanCLM d).symm g
    have hAB : 0 < A.det * B.det := by
      simpa [A, B] using h
    have hm := (matrixInvertiblePath_iff_det_mul_pos A B).mpr hAB
    simpa [A, B] using matrixInvertiblePath_to_continuousLinearMap hm

/-- The fixed orientation-reversing continuous linear map used as the
representative of the negative component. -/
def euclideanAxisReflection (d : ℕ) (hd : 0 < d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  matrixToEuclideanCLM d
    (matrixAxisReflection (⟨0, hd⟩ : Fin d))

@[simp] theorem euclideanAxisReflection_det {d : ℕ} (hd : 0 < d) :
    (euclideanAxisReflection d hd).det = -1 := by
  simp [euclideanAxisReflection]

@[simp] theorem euclideanAxisReflection_apply
    {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    euclideanAxisReflection d hd x j =
      if j = (⟨0, hd⟩ : Fin d) then -x j else x j := by
  classical
  simp [euclideanAxisReflection, matrixToEuclideanCLM,
    matrixToEuclideanCLMLinearEquiv, euclideanSpaceBasis,
    matrixAxisReflection, matrixAxisScale, Matrix.toLin_apply,
    Matrix.mulVec, EuclideanSpace.basisFun_repr]
  rw [Finset.sum_eq_single j]
  · by_cases hj : j = (⟨0, hd⟩ : Fin d) <;>
      simp [hj]
  · intro b _ hbj
    by_cases hbi : b = (⟨0, hd⟩ : Fin d)
    · rw [ite_eq_left hbi, PiLp.neg_apply, PiLp.smul_apply, PiLp.single_apply]
      simp [hbj.symm]
    · rw [ite_eq_right hbi, PiLp.smul_apply, PiLp.single_apply]
      simp [hbj.symm]
  · simp

@[simp] theorem norm_euclideanAxisReflection
    {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖euclideanAxisReflection d hd x‖ = ‖x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [euclideanAxisReflection_apply]
  split_ifs <;> simp

/-- Positive-determinant Euclidean endomorphisms are path-connected to the
identity through invertible endomorphisms. -/
theorem continuousLinearMap_invertiblePath_one_of_det_pos
    {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hf : 0 < f.det) :
    ContinuousLinearMapInvertiblePath f 1 := by
  apply (continuousLinearMapInvertiblePath_iff_det_mul_pos f 1).mpr
  have hone : (1 : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d)).det = 1 := by
    simpa using matrixToEuclideanCLM_det
      (A := (1 : Matrix (Fin d) (Fin d) ℝ))
  rw [hone, mul_one]
  exact hf

/-- Negative-determinant Euclidean endomorphisms are path-connected to the
fixed coordinate reflection. -/
theorem continuousLinearMap_invertiblePath_reflection_of_det_neg
    {d : ℕ} (hd : 0 < d)
    (f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hf : f.det < 0) :
    ContinuousLinearMapInvertiblePath f (euclideanAxisReflection d hd) := by
  apply (continuousLinearMapInvertiblePath_iff_det_mul_pos
    f (euclideanAxisReflection d hd)).mpr
  simpa using hf

/-- An operator-norm continuous path of invertible endomorphisms of a
positive-dimensional Euclidean space has a uniform positive lower singular
value. -/
theorem exists_pos_mul_norm_le_of_continuousLinearMapInvertiblePath
    {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : ContinuousLinearMapInvertiblePath f g) :
    ∃ c > 0, ∀ (t : I) (x : EuclideanSpace ℝ (Fin d)),
      c * ‖x‖ ≤ ‖h.choose t x‖ := by
  let D := EuclideanSpace ℝ (Fin d)
  let S : Set (I × D) := Set.univ ×ˢ Metric.sphere (0 : D) 1
  have hcompact : IsCompact S :=
    isCompact_univ.prod (isCompact_sphere (0 : D) 1)
  have hcont : Continuous (fun z : I × D => ‖h.choose z.1 z.2‖) :=
    ((h.choose.continuous.comp continuous_fst).clm_apply continuous_snd).norm
  have hpos : ∀ z ∈ S, (0 : ℝ) < ‖h.choose z.1 z.2‖ := by
    intro z hz
    apply norm_pos_iff.mpr
    intro hzero
    have hz0 : z.2 = 0 := by
      let e := (h.choose z.1).toContinuousLinearEquivOfDetNeZero
        (h.choose_spec z.1)
      apply e.injective
      simpa [e] using hzero
    have hnorm : ‖z.2‖ = 1 := by
      simpa [S, mem_sphere_iff_norm] using hz.2
    simp [hz0] at hnorm
  obtain ⟨c, hc, hbound⟩ :=
    hcompact.exists_forall_le' hcont.continuousOn hpos
  refine ⟨c, hc, ?_⟩
  intro t x
  by_cases hx : x = 0
  · simp [hx]
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : D := ‖x‖⁻¹ • x
  have hunorm : ‖u‖ = 1 := by
    simp [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx),
      hnx.ne']
  have huS : (t, u) ∈ S := by
    simp [S, mem_sphere_iff_norm, hunorm]
  have hcu : c ≤ ‖h.choose t u‖ := hbound (t, u) huS
  have heq : ‖h.choose t u‖ = ‖x‖⁻¹ * ‖h.choose t x‖ := by
    simp [u, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnx)]
  rw [heq] at hcu
  calc
    c * ‖x‖ ≤ (‖x‖⁻¹ * ‖h.choose t x‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right hcu (norm_nonneg x)
    _ = ‖h.choose t x‖ := by
      field_simp [hnx.ne']

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
