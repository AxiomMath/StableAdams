module

public import StableAdams.AlgebraicGeometry.GroupScheme.GeneralLinear.Basic
public import StableAdams.AlgebraicGeometry.AffineSpace.CoordinateProduct
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The row-vector right action of `G_n` on `A_n`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

variable (B : Scheme.{0}) (n : ℕ)

/-- `A_n = 𝔸^n_B` as an object over `B`. -/
noncomputable abbrev AffOver : Over B := Over.mk (AffA B n ↘ B)

variable {B n}

/-- `B`-points of `A_n` are coordinate vectors. -/
noncomputable def affEquiv (T : Over B) : (T ⟶ AffOver B n) ≃ (Fin n → Γ(T.left, ⊤)) where
  toFun φ r := φ.left.appTop (AffineSpace.coord B r)
  invFun v := Over.homMk (AffineSpace.homOfVector T.hom v) (AffineSpace.homOfVector_over _ _)
  left_inv φ := by
    ext1
    apply AffineSpace.hom_ext
    · change AffineSpace.homOfVector T.hom _ ≫ _ = _
      rw [AffineSpace.homOfVector_over]
      exact (Over.w φ).symm
    · intro r
      change (AffineSpace.homOfVector T.hom _).appTop _ = _
      rw [AffineSpace.homOfVector_appTop_coord]
  right_inv v := by
    funext r
    exact AffineSpace.homOfVector_appTop_coord _ _ _

lemma affEquiv_comp {T T' : Over B} (f : T' ⟶ T) (φ : T ⟶ AffOver B n) :
    affEquiv T' (f ≫ φ) = f.left.appTop.hom ∘ affEquiv T φ := by
  funext r
  change ((f ≫ φ).left).appTop _ = _
  rw [Over.comp_left, Scheme.Hom.comp_appTop]
  rfl

/-- The row-vector action `A_n ×_B G_n ⟶ A_n`, `(x, g) ↦ x g`. -/
noncomputable def glAct : AffOver B n ⊗ GLn B n ⟶ AffOver B n :=
  (affEquiv _).symm (Matrix.vecMul (affEquiv _ (fst _ _)) (glEquiv _ (snd _ _)).1)

lemma glAct_points {T : Over B} (x : T ⟶ AffOver B n) (g : T ⟶ GLn B n) :
    affEquiv T (lift x g ≫ glAct) = Matrix.vecMul (affEquiv T x) (glEquiv T g).1 := by
  rw [glAct, affEquiv_comp, Equiv.apply_symm_apply]
  funext j
  rw [Function.comp_apply, RingHom.map_vecMul]
  have h1 : (lift x g).left.appTop.hom ∘ affEquiv _ (fst (AffOver B n) (GLn B n)) =
      affEquiv T x := by rw [← affEquiv_comp, lift_fst]
  have h2 : (glEquiv _ (snd (AffOver B n) (GLn B n))).1.map (lift x g).left.appTop.hom =
      (glEquiv T g).1 := by
    conv_rhs => rw [← lift_snd x g, glEquiv_comp]
    rfl
  rw [h1, h2]

/-- The action is unital. -/
lemma glAct_one {T : Over B} (x : T ⟶ AffOver B n) :
    lift x (toUnit T ≫ η) ≫ glAct = x := by
  apply (affEquiv T).injective
  rw [glAct_points, glEquiv_one, Units.val_one, Matrix.vecMul_one]

/-- The action is associative: `(x g) h = x (g h)`. -/
lemma glAct_mul {T : Over B} (x : T ⟶ AffOver B n) (g h : T ⟶ GLn B n) :
    lift (lift x g ≫ glAct) h ≫ glAct = lift x (lift g h ≫ μ) ≫ glAct := by
  apply (affEquiv T).injective
  rw [glAct_points, glAct_points, glAct_points, glEquiv_mul, Units.val_mul, Matrix.vecMul_vecMul]

/-- The action preserves the punctured affine space `U_n`. -/
lemma glAct_punctured {T : Over B} (x : T ⟶ AffOver B n) (g : T ⟶ GLn B n)
    (hx : ∃ y : T.left ⟶ AffU B n, y ≫ (puncturedOpens B n).ι = x.left) :
    ∃ y : T.left ⟶ AffU B n, y ≫ (puncturedOpens B n).ι = (lift x g ≫ glAct).left := by
  rw [factors_through_punctured_iff] at hx ⊢
  have := iSup_basicOpen_vecMul (affEquiv T x) (glEquiv T g) hx
  rwa [← glAct_points] at this

end StableAdams.AlgebraicPermutativeCategories
