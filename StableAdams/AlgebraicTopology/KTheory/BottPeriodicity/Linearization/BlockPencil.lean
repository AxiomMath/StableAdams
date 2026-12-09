module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# The finite block pencil of an arbitrary matrix polynomial

A block pencil linearizes a finite square matrix polynomial without any
invertibility assumption on its highest coefficient. The lower block rows
encode successive powers of the scalar variable; kernel equivalence proves
that the pencil is invertible exactly where the original polynomial is.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ℕ}

/-- A finite matrix polynomial evaluated at one complex point. -/
def finiteMatrixPolynomialEval
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  ∑ j : Fin (d + 1), z ^ j.val • a j

private def predBlock (r : Fin (d + 1)) (_hr : r.val ≠ 0) : Fin (d + 1) :=
  ⟨r.val - 1, by omega⟩

private theorem predBlock_ne (r : Fin (d + 1)) (hr : r.val ≠ 0) :
    predBlock r hr ≠ r := by
  intro h
  have hv := congrArg Fin.val h
  simp [predBlock] at hv
  omega

/-- The elementary block pencil whose top row consists of polynomial
coefficients and whose lower rows impose vᵢ = z vᵢ₋₁. -/
def finiteMatrixBlockPencil
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ) :
    Matrix (Fin (d + 1) × ι) (Fin (d + 1) × ι) ℂ :=
  fun r c =>
    if h : r.1.val = 0 then (a c.1) r.2 c.2
    else if r.1 = c.1 then if r.2 = c.2 then 1 else 0
    else if predBlock r.1 h = c.1 then if r.2 = c.2 then -z else 0
    else 0

private theorem finiteMatrixBlockPencil_mulVec_top
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ)
    (v : (Fin (d + 1) × ι) → ℂ) (u : ι) :
    (finiteMatrixBlockPencil a z).mulVec v ((0 : Fin (d + 1)), u) =
      ∑ j : Fin (d + 1), (a j).mulVec (fun w => v (j,w)) u := by
  simp [finiteMatrixBlockPencil, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type]

private theorem finiteMatrixBlockPencil_mulVec_lower
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ)
    (v : (Fin (d + 1) × ι) → ℂ) (r : Fin (d + 1))
    (hr : r.val ≠ 0) (u : ι) :
    (finiteMatrixBlockPencil a z).mulVec v (r, u) =
      v (r, u) - z * v (predBlock r hr, u) := by
  classical
  have hne : predBlock r hr ≠ r := predBlock_ne r hr
  simp [finiteMatrixBlockPencil, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, hr, eq_comm]
  symm
  calc
    (∑ x : Fin (d + 1),
      if r = x then v (x, u)
      else if x = predBlock r hr then -(z * v (x, u)) else 0) =
        ∑ x : Fin (d + 1),
          ((if r = x then v (x, u) else 0) +
          (if x = predBlock r hr then -(z * v (x, u)) else 0)) := by
            apply Finset.sum_congr rfl
            intro x hx
            by_cases hxr : r = x
            · subst x
              simp [hne.symm]
            · simp [hxr]
    _ = v (r, u) - z * v (predBlock r hr, u) := by
      simp [Finset.sum_add_distrib, sub_eq_add_neg]

private theorem finiteMatrixBlockPencil_kernel_recurrence
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ)
    (v : (Fin (d + 1) × ι) → ℂ)
    (hv : (finiteMatrixBlockPencil a z).mulVec v = 0) :
    ∀ r : Fin (d + 1), ∀ u : ι,
      v (r, u) = z ^ r.val * v ((0 : Fin (d + 1)), u) := by
  intro r
  induction r using Fin.induction with
  | zero =>
      intro u
      simp
  | succ r ih =>
      intro u
      have hr : (Fin.succ r).val ≠ 0 := by simp
      have hrow := congrFun hv (Fin.succ r, u)
      rw [finiteMatrixBlockPencil_mulVec_lower a z v (Fin.succ r) hr u] at hrow
      have hp : predBlock (Fin.succ r) hr = r.castSucc := by
        apply Fin.ext
        simp [predBlock]
      simp [hp] at hrow
      have heq : v (Fin.succ r, u) = z * v (r.castSucc, u) := sub_eq_zero.mp hrow
      rw [heq, ih u]
      simp [pow_succ, mul_assoc, mul_comm]

private theorem finiteMatrixBlockPencil_kernel_polynomial
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ)
    (v : (Fin (d + 1) × ι) → ℂ)
    (hv : (finiteMatrixBlockPencil a z).mulVec v = 0) :
    (finiteMatrixPolynomialEval a z).mulVec
      (fun u => v ((0 : Fin (d + 1)), u)) = 0 := by
  funext u
  have htop := congrFun hv ((0 : Fin (d + 1)), u)
  rw [finiteMatrixBlockPencil_mulVec_top a z v u] at htop
  simp only [Pi.zero_apply] at htop
  calc
    (finiteMatrixPolynomialEval a z).mulVec
        (fun w => v ((0 : Fin (d + 1)), w)) u =
      ∑ j : Fin (d + 1),
        z ^ j.val * (a j).mulVec
          (fun w => v ((0 : Fin (d + 1)), w)) u := by
            simp [finiteMatrixPolynomialEval, Matrix.sum_mulVec,
              Matrix.smul_mulVec, smul_eq_mul]
    _ = ∑ j : Fin (d + 1),
          (a j).mulVec (fun w => v (j, w)) u := by
            apply Finset.sum_congr rfl
            intro j hj
            have hvec : (fun w => v (j, w)) =
                z ^ j.val • (fun w => v ((0 : Fin (d + 1)), w)) := by
              funext w
              simp [finiteMatrixBlockPencil_kernel_recurrence a z v hv j w,
                Pi.smul_apply, smul_eq_mul]
            rw [hvec, Matrix.mulVec_smul]
            simp [smul_eq_mul]
    _ = 0 := htop

private theorem finiteMatrixBlockPencil_polynomial_kernel_lift
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ)
    (u : ι → ℂ)
    (hu : (finiteMatrixPolynomialEval a z).mulVec u = 0) :
    (finiteMatrixBlockPencil a z).mulVec
      (fun q => z ^ q.1.val * u q.2) = 0 := by
  funext q
  rcases q with ⟨r, w⟩
  by_cases hr : r.val = 0
  · have hr0 : r = 0 := Fin.eq_of_val_eq hr
    subst r
    rw [finiteMatrixBlockPencil_mulVec_top]
    calc
      (∑ j : Fin (d + 1),
        (a j).mulVec (fun k => z ^ j.val * u k) w) =
          ∑ j : Fin (d + 1),
            z ^ j.val * (a j).mulVec u w := by
              apply Finset.sum_congr rfl
              intro j hj
              calc
                (a j).mulVec (fun k => z ^ j.val * u k) w =
                    (a j).mulVec (z ^ j.val • u) w := by rfl
                _ = z ^ j.val * (a j).mulVec u w := by
                  rw [Matrix.mulVec_smul]
                  rfl
      _ = (finiteMatrixPolynomialEval a z).mulVec u w := by
            simp [finiteMatrixPolynomialEval, Matrix.sum_mulVec,
              Matrix.smul_mulVec, smul_eq_mul]
      _ = 0 := congrFun hu w
  · rw [finiteMatrixBlockPencil_mulVec_lower a z _ r hr w]
    have hp : r.val = (predBlock r hr).val + 1 := by
      simp [predBlock]
      omega
    simp only [Pi.zero_apply]
    change z ^ r.val * u w - z * (z ^ (predBlock r hr).val * u w) = 0
    rw [hp, pow_succ]
    ring

/-- The arbitrary-leading-coefficient block pencil is invertible exactly
when the original finite matrix polynomial is invertible at the same point. -/
theorem finiteMatrixBlockPencil_isUnit_iff
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ) :
    IsUnit (finiteMatrixBlockPencil a z) ↔
      IsUnit (finiteMatrixPolynomialEval a z) := by
  constructor
  · intro hL
    apply Matrix.mulVec_injective_iff_isUnit.mp
    have hLinj := Matrix.mulVec_injective_iff_isUnit.mpr hL
    intro u w huw
    have hPker : ∀ t : ι → ℂ,
        (finiteMatrixPolynomialEval a z).mulVec t = 0 → t = 0 := by
      intro t ht
      have hLift := finiteMatrixBlockPencil_polynomial_kernel_lift a z t ht
      have hzero : (fun q : Fin (d + 1) × ι => z ^ q.1.val * t q.2) = 0 :=
        hLinj (hLift.trans (Matrix.mulVec_zero _).symm)
      funext j
      have hj := congrFun hzero ((0 : Fin (d + 1)), j)
      simpa using hj
    apply (sub_eq_zero.mp ?_)
    have hdiff : (finiteMatrixPolynomialEval a z).mulVec (u - w) = 0 := by
      simpa [Matrix.mulVec_sub] using sub_eq_zero.mpr huw
    exact hPker (u - w) hdiff
  · intro hP
    apply Matrix.mulVec_injective_iff_isUnit.mp
    have hPinj := Matrix.mulVec_injective_iff_isUnit.mpr hP
    intro v w hvw
    have hLker : ∀ t : (Fin (d + 1) × ι) → ℂ,
        (finiteMatrixBlockPencil a z).mulVec t = 0 → t = 0 := by
      intro t ht
      have hPker := finiteMatrixBlockPencil_kernel_polynomial a z t ht
      have hzero0 : (fun j => t ((0 : Fin (d + 1)), j)) = 0 :=
        hPinj (hPker.trans (Matrix.mulVec_zero _).symm)
      funext q
      rcases q with ⟨r, j⟩
      rw [finiteMatrixBlockPencil_kernel_recurrence a z t ht r j]
      have hj : t ((0 : Fin (d + 1)), j) = 0 := by
        simpa using congrFun hzero0 j
      simp [hj]
    have hdiff : (finiteMatrixBlockPencil a z).mulVec (v - w) = 0 := by
      simpa [Matrix.mulVec_sub] using sub_eq_zero.mpr hvw
    exact sub_eq_zero.mp (hLker (v - w) hdiff)

/-- The coefficient of the complex variable in the block pencil. -/
def finiteMatrixBlockPencilLeading (d : ℕ) (ι : Type*) [DecidableEq ι] :
    Matrix (Fin (d + 1) × ι) (Fin (d + 1) × ι) ℂ :=
  fun r c =>
    if h : r.1.val = 0 then 0
    else if r.1 = c.1 then 0
    else if predBlock r.1 h = c.1 then if r.2 = c.2 then -1 else 0
    else 0

/-- The constant coefficient of the block pencil. -/
def finiteMatrixBlockPencilConstant
    (a : Fin (d + 1) → Matrix ι ι ℂ) :
    Matrix (Fin (d + 1) × ι) (Fin (d + 1) × ι) ℂ :=
  fun r c =>
    if r.1.val = 0 then (a c.1) r.2 c.2
    else if r.1 = c.1 then if r.2 = c.2 then 1 else 0
    else 0

omit [Fintype ι] in
/-- The linearization is affine in the complex variable. -/
theorem finiteMatrixBlockPencil_affine
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ) :
    finiteMatrixBlockPencil a z =
      z • finiteMatrixBlockPencilLeading d ι +
        finiteMatrixBlockPencilConstant a := by
  ext r c
  simp only [Matrix.smul_apply, Matrix.add_apply]
  unfold finiteMatrixBlockPencil finiteMatrixBlockPencilLeading
    finiteMatrixBlockPencilConstant
  split_ifs <;> simp_all [smul_eq_mul]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
