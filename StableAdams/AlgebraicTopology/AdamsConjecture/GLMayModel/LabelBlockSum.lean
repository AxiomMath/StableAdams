module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.RankArrowPoint
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.BlockRestriction
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.NAryFold
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLHigherLabels
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLLevelHomotopyEquiv
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.DiskGLCoordinate
import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.NormalizerFold
import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.SigmaFiberEq
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `(D, GL)` labels turn the block tensor into the matrix block sum

* `glPtMul_block`: on complex points, the block concatenation `glBlock` is the matrix block `blockGL`;
* `glTI_blockGL`: the transpose-inverse commutes with block sums; `blockUnits_eq_blockGL`;
* `castMU_sig`: rank transports in `Σ k, MatrixUnits k`;
* **`glG_tG`**: `glG (i + j) (g ⊗ h) = blockUnits i j (glG i g, glG j h)` for the tensor `tG` of `PDGL`,
  in every pair of ranks (rank zero included).
-/

open CategoryTheory CartesianMonoidalCategory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ConnectiveComplexKTheory
  StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.PolarDeformationRetraction

open scoped MonoidalCategory

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

variable {i j : ℕ}

theorem glPtMul_block (x : Pt (glStr SpecC i)) (y : Pt (glStr SpecC j)) :
    glPtMulEquiv (i + j) ((ptHomEquiv (GLn SpecC (i + j))).symm
        (lift (ptHomEquiv (GLn SpecC i) x) (ptHomEquiv (GLn SpecC j) y) ≫ glBlock)) =
      blockGL (glPtMulEquiv i x, glPtMulEquiv j y) := by
  change Units.map _ (glEquiv _ (ptHomEquiv _ ((ptHomEquiv _).symm _))) = _
  rw [Equiv.apply_symm_apply, glBlock_points]
  apply Units.ext
  exact blockMat_map _ _ _

theorem blockMat_transpose {R : Type*} [CommRing R] (M : Matrix (Fin i) (Fin i) R) (N : Matrix (Fin j) (Fin j) R) :
    (blockMat M N).transpose = blockMat M.transpose N.transpose := by
  rw [blockMat, blockMat, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose]
  simp

theorem glTI_blockGL (A : GL (Fin i) ℂ) (B : GL (Fin j) ℂ) :
    glTI (i + j) (blockGL (A, B)) = blockGL (glTI i A, glTI j B) := by
  apply Units.ext
  change (((blockGL (A, B))⁻¹ : GL (Fin (i + j)) ℂ) : Matrix (Fin (i + j)) (Fin (i + j)) ℂ).transpose =
    blockMat ((A⁻¹ : GL (Fin i) ℂ) : Matrix (Fin i) (Fin i) ℂ).transpose
      ((B⁻¹ : GL (Fin j) ℂ) : Matrix (Fin j) (Fin j) ℂ).transpose
  rw [← map_inv, ← blockMat_transpose]
  rfl

theorem blockUnits_eq_blockGL (A : MatrixUnits i) (B : MatrixUnits j) : blockUnits i j (A, B) = blockGL (A, B) :=
  Units.ext rfl

theorem castMU_sig {a b : ℕ} (e : a = b) (g : MatrixUnits a) :
    (⟨b, castMU e g⟩ : Σ k, MatrixUnits k) = ⟨a, g⟩ := by subst e; rfl

/-- **`glG` turns the `(D, GL)` block tensor into the block sum**, in every pair of ranks. -/
theorem glG_tG : ∀ (i j : ℕ) (x : PDGL.GP i) (y : PDGL.GP j),
    glG (i + j) ((ptE _).symm (lift (ptE _ x) (ptE _ y) ≫ PDGL.tG i j)) = blockUnits i j (glG i x, glG j y)
  | 0, j, x, y => by
    have h1 : glG (0 + j) ((ptE _).symm (lift (ptE _ x) (ptE _ y) ≫ PDGL.tG 0 j)) =
        castMU (Nat.zero_add j).symm (glG j y) := by
      have e := StableAdams.ArithmeticFractureSquare.FdCoord.glG_ptCast (Nat.zero_add j).symm y
      refine Eq.trans ?_ e
      congr 1
      apply (ptE _).injective
      simp only [StableAdams.ArithmeticFractureSquare.FdCoord.ptCast, Equiv.apply_symm_apply]
      change lift (ptE _ x) (ptE _ y) ≫ snd _ _ ≫ eqToHom _ = _
      rw [lift_snd_assoc]
    have hx : glG 0 x = 1 := Subsingleton.elim _ _
    rw [h1, hx]
    exact sigma_val_eq (castMU_sig _ _) (blockUnits_zero_left_sig j (glG j y))
  | i + 1, 0, x, y => by
    have hy : glG 0 y = 1 := Subsingleton.elim _ _
    rw [hy, blockUnits_zero_right]
    congr 1
    apply (ptE _).injective
    rw [Equiv.apply_symm_apply]
    exact lift_fst _ _
  | i + 1, j + 1, x, y => by
    change glTI (i + 1 + (j + 1)) (glPtMulEquiv (i + 1 + (j + 1)) ((ptHomEquiv (GLn SpecC (i + 1 + (j + 1)))).symm
      (lift (ptHomEquiv (GLn SpecC (i + 1)) x) (ptHomEquiv (GLn SpecC (j + 1)) y) ≫ glBlock))) = _
    exact (congrArg (glTI _) (glPtMul_block (i := i + 1) (j := j + 1) x y)).trans
      ((glTI_blockGL _ _).trans (blockUnits_eq_blockGL _ _).symm)

section List

variable {m : ℕ} (I : Fin m → ℕ)

/-- The ordered block sum of a family of matrix units along a list. -/
def blockL (h : ∀ u, MatrixUnits (I u)) : (L : List (Fin m)) → MatrixUnits (GradedPermCat.lr I L)
  | [] => 1
  | u :: L => blockUnits (I u) (GradedPermCat.lr I L) (h u, blockL h L)

/-- **`glG` of the ordered `(D, GL)` block product is the ordered block sum.** -/
theorem glG_rkG (x : ∀ u, PDGL.GP (I u)) : ∀ L : List (Fin m),
    glG (GradedPermCat.lr I L) ((ptE _).symm (rkG (P := PDGL) (T := 𝟙_ (Over SpecC)) (fun u => ptE _ (x u)) L)) =
      blockL I (fun u => glG (I u) (x u)) L
  | [] => Subsingleton.elim (α := MatrixUnits 0) _ _
  | u :: L => by
    have e := glG_tG (I u) (GradedPermCat.lr I L) (x u)
      ((ptE _).symm (rkG (P := PDGL) (T := 𝟙_ (Over SpecC)) (fun u => ptE _ (x u)) L))
    rw [Equiv.apply_symm_apply, glG_rkG x L] at e
    exact e

theorem blockUnits_sig_congr {a b b' : ℕ} (g : MatrixUnits a) {y : MatrixUnits b} {y' : MatrixUnits b'}
    (h : (⟨b, y⟩ : Σ k, MatrixUnits k) = ⟨b', y'⟩) :
    (⟨a + b, blockUnits a b (g, y)⟩ : Σ k, MatrixUnits k) = ⟨a + b', blockUnits a b' (g, y')⟩ := by
  obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.1 h
  cases eq_of_heq hy
  rfl

/-- **The iterated block sum over an enumeration is the ordered block sum along its list.** -/
theorem blockIt_ofFn (h : ∀ u, MatrixUnits (I u)) : ∀ (k : ℕ) (e : Fin k → Fin m),
    (⟨StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.rkSum k (fun t => I (e t)),
        StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.blockIt k (fun t => I (e t)) (fun t => h (e t))⟩ : Σ k, MatrixUnits k) =
      ⟨GradedPermCat.lr I (List.ofFn e), blockL I h (List.ofFn e)⟩
  | 0, e => by rw [List.ofFn_zero]; rfl
  | k + 1, e => by
    rw [List.ofFn_succ]
    exact blockUnits_sig_congr (h (e 0)) (blockIt_ofFn h k (fun t => e t.succ))

/-- **The ordered block sum over the sorted list of a block is the block sum `blockIt` over `blkE`.** -/
theorem blockIt_sl (h : ∀ u, MatrixUnits (I u)) (A : Finset (Fin m)) :
    (⟨StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.rkSum A.card (StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.blkI I A),
        StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.blockIt A.card (StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.blkI I A)
          (fun t => h (StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.blkE A t))⟩ : Σ k, MatrixUnits k) =
      ⟨GradedPermCat.lr I (sl A), blockL I h (sl A)⟩ := by
  refine (blockIt_ofFn I h A.card (StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.blkE A)).trans ?_
  have e : List.ofFn (StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.blkE A) = sl A := by
    rw [List.ofFn_eq_map]; exact Finset.listMap_orderEmbOfFin_finRange A rfl
  rw [e]

end List

end StableAdams.SectionedFibrationClassification.FracQ
