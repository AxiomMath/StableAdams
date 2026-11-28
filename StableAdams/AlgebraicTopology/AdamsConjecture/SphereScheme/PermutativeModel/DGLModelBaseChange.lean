module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.BaseChange.PositiveRank
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.DGLModel
public import StableAdams.AlgebraicGeometry.GroupScheme.GeneralLinear.BaseChange
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.BaseChange.Composition
import StableAdams.CategoryTheory.Extensive.CoproductOfPullbacks
import StableAdams.AlgebraicGeometry.GroupScheme.Monomial.GroupLawBaseChange
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The integral base change of the `(D, GL)` system
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

variable {B B' B'' : Scheme.{0}}

/-- The permutation-matrix points commute with base change. -/
lemma permPt_bc (b : B' ⟶ B) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permPt (B := B') π).left ≫ bcGL b n = b ≫ (permPt (B := B) π).left := by
  have hw : ∀ {B₀ : Scheme.{0}}, (permPt (B := B₀) π).left ≫ glStr B₀ n = 𝟙 B₀ := fun {B₀} =>
    Over.w (permPt (B := B₀) π)
  have hm : ∀ {B₀ : Scheme.{0}}, matOf ((permPt (B := B₀) π).left ≫ (glOpens B₀ n).ι) =
      monoMat π fun _ => 1 := fun {B₀} => by
    have h := glEquiv_permPt (B := B₀) (T := 𝟙_ (Over B₀)) π
    rw [Subsingleton.elim (toUnit (𝟙_ (Over B₀))) (𝟙 _), Category.id_comp] at h
    exact h
  apply gl_ext
  · rw [Category.assoc, bcGL_str, ← Category.assoc, hw, Category.assoc, hw]
    exact (Category.id_comp b).trans (Category.comp_id b).symm
  · rw [Category.assoc, bcGL_ι, ← Category.assoc, matOf_bcMat, hm, Category.assoc, matOf_comp, hm]
    ext i j
    simp only [monoMat, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp

namespace DModel

variable (b : B' ⟶ B) {T : Over B'}

/-- The comparison map of `Dⁿ_s` over `b`. -/
noncomputable def bcX (n : ℕ) (s : SimplexCategoryᵒᵖ) :
    (Over.map b).obj ((X B' n).obj s) ⟶ (X B n).obj s :=
  Over.homMk (bcD b n s.unop) (bcD_isPullback b n s.unop).w

/-- The comparison map of `GL_n` over `b`. -/
noncomputable def bcG (n : ℕ) : (Over.map b).obj (GLn B' n) ⟶ GLn B n :=
  Over.homMk (bcGL b n) (bcGL_str b n)

@[simp] lemma bcX_left (n : ℕ) (s : SimplexCategoryᵒᵖ) : (bcX b n s).left = bcD b n s.unop := rfl

@[simp] lemma bcG_left (n : ℕ) : (bcG b n).left = bcGL b n := rfl

lemma map_comp_left {X Y : Over B'} {Z : Over B} (f : X ⟶ Y) (g : (Over.map b).obj Y ⟶ Z) :
    ((Over.map b).map f ≫ g).left = f.left ≫ g.left := rfl

lemma bcX_natural (n : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') :
    (Over.map b).map ((X B' n).map α) ≫ bcX b n s' = bcX b n s ≫ (X B n).map α := by
  ext1
  exact bcD_natural b n α.unop

lemma bcG_one (n : ℕ) : (Over.map b).map (1 : T ⟶ GLn B' n) ≫ bcG b n = 1 := by
  ext1
  rw [map_comp_left, one_left, one_left, bcG_left, Category.assoc, glE_bc]
  rfl

lemma bcG_mul (n : ℕ) (g h : T ⟶ GLn B' n) :
    (Over.map b).map (g * h) ≫ bcG b n = ((Over.map b).map g ≫ bcG b n) * ((Over.map b).map h ≫ bcG b n) := by
  ext1
  show (g * h).left ≫ bcGL b n = (((Over.map b).map g ≫ bcG b n) * ((Over.map b).map h ≫ bcG b n)).left
  rw [mul_left, mul_left, Category.assoc, glM_bc, ← Category.assoc]
  exact congrArg (· ≫ glM B n) (lift_pullbackMap _ _ _ _ _ _ _ _)

lemma bcX_pt (n : ℕ) (s : SimplexCategoryᵒᵖ) :
    (Over.map b).map (toUnit T ≫ pt B' n s) ≫ bcX b n s = toUnit _ ≫ pt B n s := by
  ext1
  rw [map_comp_left, Over.comp_left, Over.comp_left, Over.toUnit_left, Over.toUnit_left]
  exact bcD_inl b n T.hom

lemma bcX_act (n : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (X B' n).obj s) (g : T ⟶ GLn B' n) :
    (Over.map b).map (lift x g ≫ (act B' n s).act) ≫ bcX b n s =
      lift ((Over.map b).map x ≫ bcX b n s) ((Over.map b).map g ≫ bcG b n) ≫ (act B n s).act := by
  ext1
  show (lift x g ≫ (act B' n s).act).left ≫ bcD b n s.unop =
    (lift ((Over.map b).map x ≫ bcX b n s) ((Over.map b).map g ≫ bcG b n) ≫ (act B n s).act).left
  rw [act_left, act_left]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (pullback.lift _ _ _ ≫ ·) (actD_bc b n s.unop)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (· ≫ actD B n s.unop) (lift_pullbackMap _ _ _ _ _ _ _ _)

lemma bcX_tX (i j : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (X B' i).obj s) (y : T ⟶ (X B' j).obj s) :
    (Over.map b).map (lift x y ≫ tX B' i j s) ≫ bcX b (i + j) s =
      lift ((Over.map b).map x ≫ bcX b i s) ((Over.map b).map y ≫ bcX b j s) ≫ tX B i j s := by
  ext1
  show (lift x y ≫ tX B' i j s).left ≫ bcD b (i + j) s.unop =
    (lift ((Over.map b).map x ≫ bcX b i s) ((Over.map b).map y ≫ bcX b j s) ≫ tX B i j s).left
  rw [lift_tX_left, lift_tX_left]
  exact (coneProd_bc_pt b x.left y.left _ _).symm

lemma bcG_tG (i j : ℕ) (g : T ⟶ GLn B' i) (h : T ⟶ GLn B' j) :
    (Over.map b).map (lift g h ≫ tG B' i j) ≫ bcG b (i + j) =
      lift ((Over.map b).map g ≫ bcG b i) ((Over.map b).map h ≫ bcG b j) ≫ tG B i j := by
  ext1
  rw [map_comp_left, Over.comp_left, Over.comp_left, Over.lift_left, Over.lift_left, tG_left,
    tG_left, bcG_left, Category.assoc, glBlock_bc, ← Category.assoc]
  exact congrArg (· ≫ glBlockS B i j) (lift_pullbackMap _ _ _ _ _ _ _ _)

lemma bcG_sig (i j : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (X B' i).obj s) (y : T ⟶ (X B' j).obj s) :
    (Over.map b).map (lift x y ≫ sig B' i j s) ≫ bcG b (i + j) =
      lift ((Over.map b).map x ≫ bcX b i s) ((Over.map b).map y ≫ bcX b j s) ≫ sig B i j s := by
  rw [comp_sig, comp_sig]
  ext1
  rw [map_comp_left, Over.comp_left, Over.comp_left, Over.toUnit_left, Over.toUnit_left, bcG_left,
    Category.assoc, permPt_bc, Over.map_obj_hom, Category.assoc]

/-- The positive-rank data of the base change of `(D, GL)` along `b`. -/
noncomputable def posBC : PosPermData.PosBC b (posData B') (posData B) where
  φX i _ s := bcX b i s
  φX_nat i _ _ _ α := bcX_natural b i α
  φG i _ := bcG b i
  one i _ _ := bcG_one b i
  mul i _ _ g h := bcG_mul b i g h
  pt i _ s _ := bcX_pt b i s
  act i _ s _ x g := bcX_act b i s x g
  tX i j _ _ s _ x y := bcX_tX b i j s x y
  tG i j _ _ _ g h := bcG_tG b i j g h
  sig i j _ _ s _ x y := bcG_sig b i j s x y

end DModel

/-- The base change of the `(D, GL)` system along
`b : B' ⟶ B`, a map of graded permutative categories over `b` whose positive-rank factors are the
comparison maps `bcD`, `bcGL`. -/
noncomputable def bcDGL (b : B' ⟶ B) :
    GradedPermCat.BCHom b (sphereDGL B').toGradedPermCat (sphereDGL B).toGradedPermCat :=
  (DModel.posBC b).toBCHom

lemma bcDGL_φX_left (b : B' ⟶ B) (n : ℕ) (s : SimplexCategoryᵒᵖ) :
    ((bcDGL b).φX (n + 1) s).left = bcD b (n + 1) s.unop := rfl

lemma bcDGL_φG_left (b : B' ⟶ B) (n : ℕ) : ((bcDGL b).φG (n + 1)).left = bcGL b (n + 1) := rfl

lemma bcDGL_φX_zero_left (b : B' ⟶ B) (s : SimplexCategoryᵒᵖ) : ((bcDGL b).φX 0 s).left = b :=
  (DModel.posBC b).toBCHom_φX_zero_left s

lemma bcDGL_φG_zero_left (b : B' ⟶ B) : ((bcDGL b).φG 0).left = b :=
  (DModel.posBC b).toBCHom_φG_zero_left

/-- The object factors of `bcDGL b` are pullback
squares over `b`, in every rank (rank zero: both sides are the bases). -/
theorem bcDGL_isPullback_X (b : B' ⟶ B) (i : ℕ) (s : SimplexCategoryᵒᵖ) :
    IsPullback ((bcDGL b).φX i s).left (((sphereDGL B').X i).obj s).hom (((sphereDGL B).X i).obj s).hom b := by
  cases i with
  | zero => exact (DModel.posBC b).isPullback_φX_zero s
  | succ n => exact bcD_isPullback b (n + 1) s.unop

/-- The group factors of `bcDGL b` are pullback
squares over `b`, in every rank. -/
theorem bcDGL_isPullback_G (b : B' ⟶ B) (i : ℕ) :
    IsPullback ((bcDGL b).φG i).left ((sphereDGL B').G i).hom ((sphereDGL B).G i).hom b := by
  cases i with
  | zero => exact (DModel.posBC b).isPullback_φG_zero
  | succ n => exact bcGL_isPullback b (n + 1)

/-- `bcDGL` along the identity is the identity on
underlying schemes. -/
theorem bcDGL_id_X (b : B ⟶ B) (hb : b = 𝟙 B) (i : ℕ) (s : SimplexCategoryᵒᵖ) :
    ((bcDGL b).φX i s).left = 𝟙 _ := by
  subst hb
  cases i with
  | zero => exact bcDGL_φX_zero_left _ s
  | succ n => exact bcD_id (n + 1) s.unop

theorem bcDGL_id_G (b : B ⟶ B) (hb : b = 𝟙 B) (i : ℕ) : ((bcDGL b).φG i).left = 𝟙 _ := by
  subst hb
  cases i with
  | zero => exact bcDGL_φG_zero_left _
  | succ n => exact bcGL_id (n + 1)

/-- `bcDGL` is compatible with composites of changes
of base, on underlying schemes. -/
theorem bcDGL_comp_X (b₁ : B'' ⟶ B') (b₂ : B' ⟶ B) (b₃ : B'' ⟶ B) (h : b₃ = b₁ ≫ b₂) (i : ℕ)
    (s : SimplexCategoryᵒᵖ) :
    ((bcDGL b₃).φX i s).left = ((bcDGL b₁).φX i s).left ≫ ((bcDGL b₂).φX i s).left := by
  subst h
  cases i with
  | zero => rw [bcDGL_φX_zero_left, bcDGL_φX_zero_left, bcDGL_φX_zero_left]; rfl
  | succ n => exact bcD_comp b₂ b₁ (n + 1) s.unop

theorem bcDGL_comp_G (b₁ : B'' ⟶ B') (b₂ : B' ⟶ B) (b₃ : B'' ⟶ B) (h : b₃ = b₁ ≫ b₂) (i : ℕ) :
    ((bcDGL b₃).φG i).left = ((bcDGL b₁).φG i).left ≫ ((bcDGL b₂).φG i).left := by
  subst h
  cases i with
  | zero => rw [bcDGL_φG_zero_left, bcDGL_φG_zero_left, bcDGL_φG_zero_left]; rfl
  | succ n => exact bcGL_comp b₂ b₁ (n + 1)

end StableAdams.AlgebraicPermutativeCategories
