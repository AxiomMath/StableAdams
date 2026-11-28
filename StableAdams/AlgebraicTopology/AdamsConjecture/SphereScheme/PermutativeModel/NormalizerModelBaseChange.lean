module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.NormalizerModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.BaseChange.PositiveRank
public import StableAdams.AlgebraicGeometry.GroupScheme.Monomial.BaseChange
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.DGLModelBaseChange
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.BaseChange.Composition
import StableAdams.CategoryTheory.Extensive.CoproductOfPullbacks
import StableAdams.AlgebraicGeometry.GroupScheme.Monomial.GroupLawBaseChange
import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashPower.BaseChange
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The integral base change of the `(E, N)` and `(S, N)` systems
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

open SplitSimplicial

variable {B B' B'' : Scheme.{0}}

/-- The permutation points of `N_n` commute with base change. -/
lemma NPermPt_bc (b : B' ⟶ B) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    NPermPt (B := B') π ≫ bcN b n = b ≫ NPermPt (B := B) π := by
  have hm : ∀ {B₀ : Scheme.{0}}, NPermPt (B := B₀) π ≫ (monoInc (B := B₀) (n := n)).left =
      (permPt (B := B₀) π).left := fun {B₀} =>
    congrArg CommaMorphism.left (NModel.permPtN_monoInc (B := B₀) π)
  rw [← cancel_mono (monoInc (B := B) (n := n)).left, Category.assoc, monoInc_bc, ← Category.assoc,
    hm, permPt_bc, Category.assoc, hm]

namespace NModel

variable (b : B' ⟶ B) {K' : SplitSimplicial B'} {K : SplitSimplicial B}
  {A' : SplitAct K' (glE B' 1) (glM B' 1) glE_str glM_str}
  {A : SplitAct K (glE B 1) (glM B 1) glE_str glM_str} (F : BC K' K b) {T : Over B'}

/-- The comparison map of the smash power `K^{∧(m+1)}_s` over `b`. -/
noncomputable def bcXP (m : ℕ) (s : SimplexCategoryᵒᵖ) :
    (Over.map b).obj ((K'.smashPow m).toSO.obj s) ⟶ (K.smashPow m).toSO.obj s :=
  Over.homMk (coprod.map b ((F.pow m).φ s.unop)) (splitStr_bc b _ ((F.pow m).over s.unop))

/-- The comparison map of `N_n` over `b`. -/
noncomputable def bcNG (n : ℕ) : (Over.map b).obj (NOver B' n) ⟶ NOver B n :=
  Over.homMk (bcN b n) (bcN_str b n)

lemma bcXP_left (m : ℕ) (s : SimplexCategoryᵒᵖ) :
    (bcXP b F m s).left = coprod.map b ((F.pow m).φ s.unop) := rfl

lemma bcNG_left (n : ℕ) : (bcNG b n).left = bcN b n := rfl

lemma bcXP_natural (m : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') :
    (Over.map b).map ((K'.smashPow m).toSO.map α) ≫ bcXP b F m s' =
      bcXP b F m s ≫ (K.smashPow m).toSO.map α := by
  ext1
  exact (F.pow m).natural α.unop

lemma bcNG_one (n : ℕ) : (Over.map b).map (1 : T ⟶ NOver B' n) ≫ bcNG b n = 1 := by
  ext1
  show (1 : T ⟶ NOver B' n).left ≫ bcN b n = (1 : (Over.map b).obj T ⟶ NOver B n).left
  rw [one_left, one_left, Category.assoc, NOne_bc]
  rfl

lemma bcNG_mul (n : ℕ) (g h : T ⟶ NOver B' n) :
    (Over.map b).map (g * h) ≫ bcNG b n =
      ((Over.map b).map g ≫ bcNG b n) * ((Over.map b).map h ≫ bcNG b n) := by
  ext1
  show (g * h).left ≫ bcN b n = (((Over.map b).map g ≫ bcNG b n) * ((Over.map b).map h ≫ bcNG b n)).left
  rw [mul_left, mul_left, Category.assoc, NMul_bc, ← Category.assoc]
  exact congrArg (· ≫ NMulLeft) (lift_pullbackMap _ _ _ _ _ _ _ _)

lemma bcXP_pt (m : ℕ) (s : SimplexCategoryᵒᵖ) :
    (Over.map b).map (toUnit T ≫ ptPos K' m s) ≫ bcXP b F m s = toUnit _ ≫ ptPos K m s := by
  ext1
  show (toUnit T ≫ ptPos K' m s).left ≫ coprod.map b ((F.pow m).φ s.unop) =
    (toUnit ((Over.map b).obj T) ≫ ptPos K m s).left
  rw [toUnit_ptPos_left, toUnit_ptPos_left]
  exact (Category.assoc _ _ _).trans ((congrArg (T.hom ≫ ·) (coprod.inl_map _ _)).trans
    (Category.assoc _ _ _).symm)

include A A' in
lemma bcXP_act (hA : A.IsBC F A' (bcGL_str b 1)) (m : ℕ) (s : SimplexCategoryᵒᵖ)
    (x : T ⟶ (K'.smashPow m).toSO.obj s) (g : T ⟶ NOver B' (m + 1)) :
    (Over.map b).map (lift x g ≫ (actPos A' m s).act) ≫ bcXP b F m s =
      lift ((Over.map b).map x ≫ bcXP b F m s) ((Over.map b).map g ≫ bcNG b (m + 1)) ≫
        (actPos A m s).act := by
  ext1
  show (lift x g ≫ (actPos A' m s).act).left ≫ coprod.map b ((F.pow m).φ s.unop) =
    (lift ((Over.map b).map x ≫ bcXP b F m s) ((Over.map b).map g ≫ bcNG b (m + 1)) ≫
      (actPos A m s).act).left
  rw [actPos_left, actPos_left]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (pullback.lift _ _ _ ≫ ·) (NActPow_bc b hA m s.unop)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (· ≫ NActPow A m s.unop) (lift_pullbackMap _ _ _ _ _ _ _ _)

lemma bcXP_tXpos (a c : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (K'.smashPow a).toSO.obj s)
    (y : T ⟶ (K'.smashPow c).toSO.obj s) :
    (Over.map b).map (lift x y ≫ tXpos K' a c s) ≫ bcXP b F (a + 1 + c) s =
      lift ((Over.map b).map x ≫ bcXP b F a s) ((Over.map b).map y ≫ bcXP b F c s) ≫ tXpos K a c s := by
  ext1
  show ((lift x y ≫ PO K' a c s) ≫ castX K' (hab a c) s).left ≫ coprod.map b ((F.pow (a + 1 + c)).φ s.unop) =
    ((lift ((Over.map b).map x ≫ bcXP b F a s) ((Over.map b).map y ≫ bcXP b F c s) ≫ PO K a c s) ≫
      castX K (hab a c) s).left
  have e1 : ((lift x y ≫ PO K' a c s) ≫ castX K' (hab a c) s).left =
      (pullback.lift x.left y.left ((Over.w x).trans (Over.w y).symm) ≫ prodApp a c s.unop) ≫
        powRe K' s.unop (Fin.cast (congrArg (· + 1) (hab a c).symm)) :=
    (Over.comp_left _ _ _ _ _).trans (congrArg₂ (· ≫ ·) (lift_PO_left s x y) (castX_left (hab a c) s))
  have e2 : ((lift ((Over.map b).map x ≫ bcXP b F a s) ((Over.map b).map y ≫ bcXP b F c s) ≫ PO K a c s) ≫
      castX K (hab a c) s).left =
      (pullback.lift ((Over.map b).map x ≫ bcXP b F a s).left ((Over.map b).map y ≫ bcXP b F c s).left
        ((Over.w _).trans (Over.w _).symm) ≫ prodApp a c s.unop) ≫
        powRe K s.unop (Fin.cast (congrArg (· + 1) (hab a c).symm)) :=
    (Over.comp_left _ _ _ _ _).trans (congrArg₂ (· ≫ ·) (lift_PO_left s _ _) (castX_left (hab a c) s))
  rw [e1, e2]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (F.powRe_bc _ s.unop).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine congrArg (· ≫ powRe K s.unop _) ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (F.prodApp_bc a c s.unop).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (· ≫ prodApp (K := K) a c s.unop) (lift_pullbackMap _ _ _ _ _ _ _ _)

lemma bcNG_tGN (i j : ℕ) (g : T ⟶ NOver B' i) (h : T ⟶ NOver B' j) :
    (Over.map b).map (lift g h ≫ tGN B' i j) ≫ bcNG b (i + j) =
      lift ((Over.map b).map g ≫ bcNG b i) ((Over.map b).map h ≫ bcNG b j) ≫ tGN B i j := by
  ext1
  show (lift g h ≫ NBlock).left ≫ bcN b (i + j) =
    (lift ((Over.map b).map g ≫ bcNG b i) ((Over.map b).map h ≫ bcNG b j) ≫ NBlock).left
  rw [Over.comp_left, Over.comp_left, Over.lift_left, Over.lift_left, Category.assoc, NBlock_bc,
    ← Category.assoc]
  exact congrArg (· ≫ (NBlock (B := B) (i := i) (j := j)).left) (lift_pullbackMap _ _ _ _ _ _ _ _)

lemma bcNG_sigN (i j : ℕ) (s : SimplexCategoryᵒᵖ) (w : T ⟶ (X K' i).obj s ⊗ (X K' j).obj s)
    (w' : (Over.map b).obj T ⟶ (X K i).obj s ⊗ (X K j).obj s) :
    (Over.map b).map (w ≫ sigN B' (K := K') i j s) ≫ bcNG b (i + j) = w' ≫ sigN B (K := K) i j s := by
  rw [comp_sigN, comp_sigN]
  ext1
  show (toUnit T ≫ permPtN B' (blockSwap i j)).left ≫ bcN b (i + j) =
    (toUnit ((Over.map b).obj T) ≫ permPtN B (blockSwap i j)).left
  rw [Over.comp_left, Over.comp_left, Over.toUnit_left, Over.toUnit_left, permPtN_left, permPtN_left,
    Category.assoc, NPermPt_bc, Over.map_obj_hom, Category.assoc]

variable (A A')

/-- The positive-rank data of the base change of a wreath model along `b`. -/
noncomputable def posBC (hA : A.IsBC F A' (bcGL_str b 1)) :
    PosPermData.PosBC b (posData K' A') (posData K A) where
  φX i hi s := match i, hi with
    | m + 1, _ => bcXP b F m s
  φX_nat i hi _ _ α := match i, hi with
    | m + 1, _ => bcXP_natural b F m α
  φG i _ := bcNG b i
  one i _ _ := bcNG_one b i
  mul i _ _ g h := bcNG_mul b i g h
  pt i hi s _ := match i, hi with
    | m + 1, _ => bcXP_pt b F m s
  act i hi s _ x g := match i, hi with
    | m + 1, _ => bcXP_act b F hA m s x g
  tX i j hi hj s _ x y := match i, j, hi, hj with
    | a + 1, c + 1, _, _ => bcXP_tXpos b F a c s x y
  tG i j _ _ _ g h := bcNG_tGN b i j g h
  sig i j _ _ s _ _ _ := bcNG_sigN b i j s _ _

end NModel

/-- The base change of the `(E, N)` system along
`b : B' ⟶ B`, a map of graded permutative categories over `b` whose positive-rank factors are the
comparison maps `bcE`, `bcN`. -/
noncomputable def bcEN (b : B' ⟶ B) :
    GradedPermCat.BCHom b (sphereEN B').toGradedPermCat (sphereEN B).toGradedPermCat :=
  (NModel.posBC b (A' := DAct1 B') (A := DAct1 B) (F := bcDsplit b 1) (DAct1_isBC b)).toBCHom

/-- The base change of the `(S, N)` system along
`b : B' ⟶ B`, a map of graded permutative categories over `b` whose positive-rank factors are the
comparison maps `bcSn`, `bcN`. -/
noncomputable def bcSN (b : B' ⟶ B) :
    GradedPermCat.BCHom b (sphereSN B').toGradedPermCat (sphereSN B).toGradedPermCat :=
  (NModel.posBC b (A' := SAct B') (A := SAct B) (F := bcSsplit b) (SAct_isBC b)).toBCHom

section EN

variable (b : B' ⟶ B)

lemma bcEN_φX_left (m : ℕ) (s : SimplexCategoryᵒᵖ) :
    ((bcEN b).φX (m + 1) s).left = coprod.map b ((bcE b m).φ s.unop) := rfl

lemma bcEN_φG_left (n : ℕ) : ((bcEN b).φG (n + 1)).left = bcN b (n + 1) := rfl

/-- The object factors of `bcEN b` are pullback
squares over `b`, in every rank. -/
theorem bcEN_isPullback_X (i : ℕ) (s : SimplexCategoryᵒᵖ) :
    IsPullback ((bcEN b).φX i s).left (((sphereEN B').X i).obj s).hom (((sphereEN B).X i).obj s).hom b := by
  cases i with
  | zero => exact PosPermData.PosBC.isPullback_φX_zero _ s
  | succ m => exact (bcE b m).total_pb s.unop

/-- The group factors of `bcEN b` are pullback
squares over `b`, in every rank. -/
theorem bcEN_isPullback_G (i : ℕ) :
    IsPullback ((bcEN b).φG i).left ((sphereEN B').G i).hom ((sphereEN B).G i).hom b := by
  cases i with
  | zero => exact PosPermData.PosBC.isPullback_φG_zero _
  | succ n => exact bcN_isPullback b (n + 1)

end EN

section SN

variable (b : B' ⟶ B)

lemma bcSN_φX_left (m : ℕ) (s : SimplexCategoryᵒᵖ) :
    ((bcSN b).φX (m + 1) s).left = coprod.map b ((bcSn b m).φ s.unop) := rfl

lemma bcSN_φG_left (n : ℕ) : ((bcSN b).φG (n + 1)).left = bcN b (n + 1) := rfl

lemma bcSN_φX_zero_left (s : SimplexCategoryᵒᵖ) : ((bcSN b).φX 0 s).left = b :=
  PosPermData.PosBC.toBCHom_φX_zero_left _ s

lemma bcSN_φG_zero_left : ((bcSN b).φG 0).left = b := PosPermData.PosBC.toBCHom_φG_zero_left _

/-- The object factors of `bcSN b` are pullback
squares over `b`, in every rank. -/
theorem bcSN_isPullback_X (i : ℕ) (s : SimplexCategoryᵒᵖ) :
    IsPullback ((bcSN b).φX i s).left (((sphereSN B').X i).obj s).hom (((sphereSN B).X i).obj s).hom b := by
  cases i with
  | zero => exact PosPermData.PosBC.isPullback_φX_zero _ s
  | succ m => exact (bcSn b m).total_pb s.unop

/-- The group factors of `bcSN b` are pullback
squares over `b`, in every rank. -/
theorem bcSN_isPullback_G (i : ℕ) :
    IsPullback ((bcSN b).φG i).left ((sphereSN B').G i).hom ((sphereSN B).G i).hom b := by
  cases i with
  | zero => exact PosPermData.PosBC.isPullback_φG_zero _
  | succ n => exact bcN_isPullback b (n + 1)

end SN

/-! ### Identity and composition laws -/

/-- `bcSN` is compatible with composites of changes
of base, on underlying schemes. -/
theorem bcSN_comp_X (b₁ : B'' ⟶ B') (b₂ : B' ⟶ B) (b₃ : B'' ⟶ B) (h : b₃ = b₁ ≫ b₂) (i : ℕ)
    (s : SimplexCategoryᵒᵖ) :
    ((bcSN b₃).φX i s).left = ((bcSN b₁).φX i s).left ≫ ((bcSN b₂).φX i s).left := by
  subst h
  cases i with
  | zero => rw [bcSN_φX_zero_left, bcSN_φX_zero_left, bcSN_φX_zero_left]; rfl
  | succ m =>
    exact (congrArg (coprod.map (b₁ ≫ b₂)) (bcSn_comp b₂ b₁ m s.unop)).trans (coprod.map_map _ _ _ _).symm

theorem bcSN_comp_G (b₁ : B'' ⟶ B') (b₂ : B' ⟶ B) (b₃ : B'' ⟶ B) (h : b₃ = b₁ ≫ b₂) (i : ℕ) :
    ((bcSN b₃).φG i).left = ((bcSN b₁).φG i).left ≫ ((bcSN b₂).φG i).left := by
  subst h
  cases i with
  | zero => rw [bcSN_φG_zero_left, bcSN_φG_zero_left, bcSN_φG_zero_left]; rfl
  | succ n => exact bcN_comp b₂ b₁ (n + 1)

end StableAdams.AlgebraicPermutativeCategories
