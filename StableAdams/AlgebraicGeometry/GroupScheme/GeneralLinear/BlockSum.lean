module

public import StableAdams.AlgebraicGeometry.GroupScheme.GeneralLinear.AffineSpaceAction
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Block concatenation of linear groups
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

section algebra

variable {R : Type*} [CommRing R] {i j : ℕ}

/-- The block-diagonal matrix `diag(M, N)` indexed by `Fin (i + j)`. -/
def blockMat (M : Matrix (Fin i) (Fin i) R) (N : Matrix (Fin j) (Fin j) R) :
    Matrix (Fin (i + j)) (Fin (i + j)) R :=
  (Matrix.fromBlocks M 0 0 N).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

lemma blockMat_mul (M M' : Matrix (Fin i) (Fin i) R) (N N' : Matrix (Fin j) (Fin j) R) :
    blockMat (M * M') (N * N') = blockMat M N * blockMat M' N' := by
  rw [blockMat, blockMat, blockMat, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

lemma blockMat_one : blockMat (1 : Matrix (Fin i) (Fin i) R) (1 : Matrix (Fin j) (Fin j) R) = 1 := by
  rw [blockMat, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- Block concatenation as a monoid morphism `GL_i × GL_j →* GL_{i+j}`. -/
def blockGL : GL (Fin i) R × GL (Fin j) R →* GL (Fin (i + j)) R where
  toFun p := ⟨blockMat p.1.1 p.2.1, blockMat p.1⁻¹.1 p.2⁻¹.1, by
      rw [← blockMat_mul, Units.mul_inv, Units.mul_inv, blockMat_one], by
      rw [← blockMat_mul, Units.inv_mul, Units.inv_mul, blockMat_one]⟩
  map_one' := Units.ext blockMat_one
  map_mul' p q := Units.ext (blockMat_mul _ _ _ _)

omit [CommRing R] in
lemma append_eq_sumElim (x : Fin i → R) (y : Fin j → R) :
    Fin.append x y = Sum.elim x y ∘ finSumFinEquiv.symm := by
  funext k
  refine Fin.addCases (fun r => ?_) (fun r => ?_) k <;> simp

lemma vecMul_blockMat (x : Fin i → R) (y : Fin j → R) (M : Matrix (Fin i) (Fin i) R)
    (N : Matrix (Fin j) (Fin j) R) :
    Matrix.vecMul (Fin.append x y) (blockMat M N) = Fin.append (Matrix.vecMul x M)
      (Matrix.vecMul y N) := by
  rw [append_eq_sumElim, append_eq_sumElim, blockMat, Matrix.submatrix_vecMul_equiv,
    Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, Matrix.vecMul_fromBlocks]
  simp

lemma blockMat_map {S : Type*} [CommRing S] (f : R →+* S) (M : Matrix (Fin i) (Fin i) R)
    (N : Matrix (Fin j) (Fin j) R) : (blockMat M N).map f = blockMat (M.map f) (N.map f) := by
  ext a b
  simp only [blockMat, Matrix.map_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b <;> simp

end algebra

variable {B : Scheme.{0}} {i j : ℕ}

/-- Block concatenation `G_i ×_B G_j ⟶ G_{i+j}`. -/
noncomputable def glBlock : GLn B i ⊗ GLn B j ⟶ GLn B (i + j) :=
  (glEquiv _).symm (blockGL (glEquiv _ (fst _ _), glEquiv _ (snd _ _)))

lemma glBlock_points {T : Over B} (g : T ⟶ GLn B i) (h : T ⟶ GLn B j) :
    glEquiv T (lift g h ≫ glBlock) = blockGL (glEquiv T g, glEquiv T h) := by
  rw [glBlock, glEquiv_comp, Equiv.apply_symm_apply]
  apply Units.ext
  change ((blockMat _ _).map _) = blockMat _ _
  rw [blockMat_map]
  have h1 : (glEquiv _ (fst (GLn B i) (GLn B j))).1.map (lift g h).left.appTop.hom =
      (glEquiv T g).1 := by
    conv_rhs => rw [← lift_fst g h, glEquiv_comp]
    rfl
  have h2 : (glEquiv _ (snd (GLn B i) (GLn B j))).1.map (lift g h).left.appTop.hom =
      (glEquiv T h).1 := by
    conv_rhs => rw [← lift_snd g h, glEquiv_comp]
    rfl
  exact congrArg₂ blockMat h1 h2

/-- Block concatenation is a group morphism on points: `(g, h)(g', h') ↦ diag(gg', hh')`. -/
lemma glBlock_mul {T : Over B} (g g' : T ⟶ GLn B i) (h h' : T ⟶ GLn B j) :
    lift (lift g g' ≫ μ) (lift h h' ≫ μ) ≫ glBlock =
      lift (lift g h ≫ glBlock) (lift g' h' ≫ glBlock) ≫ μ := by
  apply (glEquiv T).injective
  rw [glEquiv_mul (lift g h ≫ glBlock) (lift g' h' ≫ glBlock), glBlock_points, glBlock_points,
    glBlock_points, glEquiv_mul g g', glEquiv_mul h h']
  exact map_mul blockGL (glEquiv T g, glEquiv T h) (glEquiv T g', glEquiv T h')

lemma glBlock_one {T : Over B} :
    lift (toUnit T ≫ η) (toUnit T ≫ η) ≫ (glBlock : GLn B i ⊗ GLn B j ⟶ _) = toUnit T ≫ η := by
  apply (glEquiv T).injective
  rw [glBlock_points, glEquiv_one, glEquiv_one, glEquiv_one]
  exact map_one _

/-- Coordinate concatenation `A_i ×_B A_j ⟶ A_{i+j}` over `B`. -/
noncomputable def affConcat : AffOver B i ⊗ AffOver B j ⟶ AffOver B (i + j) :=
  (affEquiv _).symm (Fin.append (affEquiv _ (fst _ _)) (affEquiv _ (snd _ _)))

lemma affConcat_points {T : Over B} (x : T ⟶ AffOver B i) (y : T ⟶ AffOver B j) :
    affEquiv T (lift x y ≫ affConcat) = Fin.append (affEquiv T x) (affEquiv T y) := by
  rw [affConcat, affEquiv_comp, Equiv.apply_symm_apply]
  have h1 : (lift x y).left.appTop.hom ∘ affEquiv _ (fst (AffOver B i) (AffOver B j)) =
      affEquiv T x := by rw [← affEquiv_comp, lift_fst]
  have h2 : (lift x y).left.appTop.hom ∘ affEquiv _ (snd (AffOver B i) (AffOver B j)) =
      affEquiv T y := by rw [← affEquiv_comp, lift_snd]
  rw [← h1, ← h2]
  funext k
  refine Fin.addCases (fun r => ?_) (fun r => ?_) k <;> simp

/-- The right actions commute with coordinate concatenation:
`concat(x g, y h) = concat(x, y) · diag(g, h)`. -/
lemma glAct_concat {T : Over B} (x : T ⟶ AffOver B i) (y : T ⟶ AffOver B j) (g : T ⟶ GLn B i)
    (h : T ⟶ GLn B j) :
    lift (lift x g ≫ glAct) (lift y h ≫ glAct) ≫ affConcat =
      lift (lift x y ≫ affConcat) (lift g h ≫ glBlock) ≫ glAct := by
  apply (affEquiv T).injective
  rw [affConcat_points, glAct_points, glAct_points, glAct_points, affConcat_points,
    glBlock_points]
  exact (vecMul_blockMat _ _ _ _).symm

end StableAdams.AlgebraicPermutativeCategories
