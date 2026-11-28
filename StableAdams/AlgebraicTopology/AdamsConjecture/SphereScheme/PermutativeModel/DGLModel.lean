module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.PositiveRank
public import StableAdams.AlgebraicGeometry.GroupScheme.GeneralLinear.PermutationMatrix
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.Action.ConeAction
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.CoordinatePermutation
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.QuasiProjective.LocallyOfFiniteType
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.GradedD
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rank-action permutative model `(Dⁿ, GL_n)`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

namespace SplitSimplicial

variable {B : Scheme.{0}} (K : SplitSimplicial B)

/-- A split simplicial scheme as a simplicial object of schemes over `B`. -/
noncomputable def toSO : SimplicialObject (Over B) where
  obj s := Over.mk (splitStr (K.p s.unop))
  map α := Over.homMk (K.map α.unop).hom (SplitHom.comm _)
  map_id s := by ext1; exact K.map_id _
  map_comp α β := by ext1; exact K.map_comp β.unop α.unop

lemma toSO_map_left {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') :
    (K.toSO.map α).left = (K.map α.unop).hom := rfl

end SplitSimplicial

open SplitSimplicial

variable {B : Scheme.{0}}

namespace DModel

variable (B) in
/-- `Dⁿ` over `B`. -/
noncomputable abbrev X (n : ℕ) : SimplicialObject (Over B) := (sphereSplitD B n).toSO

variable {n : ℕ} {T : Over B}

lemma one_left : (1 : T ⟶ GLn B n).left = T.hom ≫ glE B n := by
  change (toUnit T ≫ η).left = _
  rw [Over.comp_left, Over.toUnit_left]

lemma mul_left (g h : T ⟶ GLn B n) :
    (g * h).left = pullback.lift g.left h.left ((Over.w g).trans (Over.w h).symm) ≫ glM B n := by
  change (lift g h ≫ μ).left = _
  rw [Over.comp_left, Over.lift_left]

variable (B n) in
/-- The coordinate action, typed on the fiber product over `B`. -/
noncomputable def actDO (s : SimplexCategoryᵒᵖ) :
    ((X B n).obj s ⊗ GLn B n).left ⟶ ((X B n).obj s).left :=
  actD B n s.unop

lemma actDO_w (s : SimplexCategoryᵒᵖ) :
    actDO B n s ≫ ((X B n).obj s).hom = ((X B n).obj s ⊗ GLn B n).hom :=
  actD_str B n s.unop

variable (B n) in
/-- The coordinate right action of `GL_n` on `Dⁿ_s`. -/
noncomputable def act (s : SimplexCategoryᵒᵖ) : InternalRightAct ((X B n).obj s) (GLn B n) where
  act := Over.homMk (actDO B n s) (actDO_w s)
  act_one x := by
    ext1
    have h := actD_unit B n s.unop x.left
    have e : (1 : _ ⟶ GLn B n).left = x.left ≫ splitStr (σD B n s.unop) ≫ glE B n :=
      one_left.trans ((congrArg (· ≫ glE B n) (Over.w x).symm).trans (Category.assoc _ _ _))
    exact (congrArg (· ≫ actDO B n s) (liftEq rfl e ((Over.w x).trans (Over.w _).symm))).trans h
  act_mul x g h := by
    ext1
    have hcg : x.left ≫ splitStr (σD B n s.unop) = g.left ≫ glStr B n :=
      (Over.w x).trans (Over.w g).symm
    have hgh : g.left ≫ glStr B n = h.left ≫ glStr B n := (Over.w g).trans (Over.w h).symm
    exact (actD_assoc B n s.unop x.left g.left h.left hcg hgh).trans
      (congrArg (· ≫ actDO B n s) (liftEq rfl (mul_left g h).symm (by
        rw [Category.assoc, glM_str]; exact hcg.trans (pullback.lift_fst_assoc _ _ _ _).symm)))

lemma act_left (s : SimplexCategoryᵒᵖ) {x : T ⟶ (X B n).obj s} {g : T ⟶ GLn B n} :
    (lift x g ≫ (act B n s).act).left =
      pullback.lift x.left g.left ((Over.w x).trans (Over.w g).symm) ≫ actDO B n s := by
  rw [Over.comp_left, Over.lift_left]; rfl

lemma actHom_natural (n : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') :
    ((X B n).map α ▷ GLn B n) ≫ (act B n s').act = (act B n s).act ≫ (X B n).map α := by
  ext1
  rw [Over.comp_left, Over.comp_left, Over.whiskerRight_left]
  exact actD_natural B n α.unop

lemma act_natural (n : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (x : T ⟶ (X B n).obj s)
    (g : T ⟶ GLn B n) :
    lift (x ≫ (X B n).map α) g ≫ (act B n s').act = (lift x g ≫ (act B n s).act) ≫ (X B n).map α := by
  rw [← lift_whiskerRight, Category.assoc, actHom_natural, Category.assoc]

variable (B) in
/-- The cone product, typed on the fiber product over `B`. -/
noncomputable def tXO (i j : ℕ) (s : SimplexCategoryᵒᵖ) :
    ((X B i).obj s ⊗ (X B j).obj s).left ⟶ ((X B (i + j)).obj s).left :=
  smashQ (σD B i s.unop) (σD B j s.unop) ≫ coneProdApp s.unop

variable (B) in
/-- The cone product `τ̃ : Dⁱ_s ×_B Dʲ_s ⟶ D^{i+j}_s` over `B`. -/
noncomputable def tX (i j : ℕ) (s : SimplexCategoryᵒᵖ) :
    (X B i).obj s ⊗ (X B j).obj s ⟶ (X B (i + j)).obj s :=
  Over.homMk (tXO B i j s) (cpQ_str i j s.unop)

lemma lift_tX_left {i j : ℕ} (s : SimplexCategoryᵒᵖ) (x : T ⟶ (X B i).obj s) (y : T ⟶ (X B j).obj s) :
    (lift x y ≫ tX B i j s).left =
      pullback.lift x.left y.left ((Over.w x).trans (Over.w y).symm) ≫ tXO B i j s := by
  rw [Over.comp_left, Over.lift_left]; rfl

lemma tXHom_natural (i j : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') :
    ((X B i).map α ⊗ₘ (X B j).map α) ≫ tX B i j s' = tX B i j s ≫ (X B (i + j)).map α := by
  ext1
  rw [Over.comp_left, Over.comp_left, Over.tensorHom_left]
  exact (coneProdFib (B := B) i j).naturality α

lemma tX_natural (i j : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (x : T ⟶ (X B i).obj s)
    (y : T ⟶ (X B j).obj s) :
    lift (x ≫ (X B i).map α) (y ≫ (X B j).map α) ≫ tX B i j s' =
      (lift x y ≫ tX B i j s) ≫ (X B (i + j)).map α := by
  rw [← lift_map, Category.assoc, tXHom_natural, Category.assoc]

variable (B) in
/-- Block matrices `GL_i × GL_j ⟶ GL_{i+j}` as a family indexed by the ranks. -/
noncomputable def tG (i j : ℕ) : GLn B i ⊗ GLn B j ⟶ GLn B (i + j) := glBlock

lemma tG_left (i j : ℕ) : (tG B i j).left = glBlockS B i j := rfl

lemma tX_act (i j : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (X B i).obj s) (y : T ⟶ (X B j).obj s)
    (g : T ⟶ GLn B i) (h : T ⟶ GLn B j) :
    lift (lift x g ≫ (act B i s).act) (lift y h ≫ (act B j s).act) ≫ tX B i j s =
      lift (lift x y ≫ tX B i j s) (lift g h ≫ tG B i j) ≫ (act B (i + j) s).act := by
  ext1
  exact coneProd_glEquivariant (s := s.unop) x.left y.left g.left h.left
    ((Over.w x).trans (Over.w g).symm) ((Over.w y).trans (Over.w h).symm)
    ((Over.w x).trans (Over.w y).symm)

variable (B) in
/-- The basepoint `∗ : B ⟶ Dⁿ_s`. -/
noncomputable def pt (n : ℕ) (s : SimplexCategoryᵒᵖ) : 𝟙_ (Over B) ⟶ (X B n).obj s :=
  Over.homMk coprod.inl (inl_splitStr _)

lemma pt_natural (n : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') :
    pt B n s ≫ (X B n).map α = pt B n s' := by
  ext1
  exact ((sphereSplitD B n).map α.unop).base

lemma collapse_left (i j : ℕ) (s : SimplexCategoryᵒᵖ) (y : T ⟶ (X B j).obj s) :
    lift (toUnit T ≫ pt B i s) y ≫ tX B i j s = toUnit T ≫ pt B (i + j) s := by
  ext1
  have e : (toUnit T ≫ pt B i s).left = T.hom ≫ coprod.inl := by
    rw [Over.comp_left, Over.toUnit_left]; rfl
  have e' : (toUnit T ≫ pt B (i + j) s).left = T.hom ≫ coprod.inl := by
    rw [Over.comp_left, Over.toUnit_left]; rfl
  rw [lift_tX_left, e']
  refine (congrArg (· ≫ tXO B i j s) (liftEq e rfl ((Over.w _).trans (Over.w y).symm))).trans ?_
  exact (lift_smashQ_of_left_assoc _ _ _ T.hom rfl (coneProdApp s.unop)).trans
    (congrArg (T.hom ≫ ·) (inl_coneProdApp _))

lemma collapse_right (i j : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (X B i).obj s) :
    lift x (toUnit T ≫ pt B j s) ≫ tX B i j s = toUnit T ≫ pt B (i + j) s := by
  ext1
  have e : (toUnit T ≫ pt B j s).left = T.hom ≫ coprod.inl := by
    rw [Over.comp_left, Over.toUnit_left]; rfl
  have e' : (toUnit T ≫ pt B (i + j) s).left = T.hom ≫ coprod.inl := by
    rw [Over.comp_left, Over.toUnit_left]; rfl
  rw [lift_tX_left, e']
  refine (congrArg (· ≫ tXO B i j s) (liftEq rfl e ((Over.w x).trans (Over.w _).symm))).trans ?_
  exact (lift_smashQ_of_right_assoc _ _ _ T.hom rfl (coneProdApp s.unop)).trans
    (congrArg (T.hom ≫ ·) (inl_coneProdApp _))

lemma eqToHom_X_left {a b : ℕ} (h : a = b) (s : SimplexCategoryᵒᵖ) :
    (eqToHom (congrArg (fun r => (X B r).obj s) h)).left = permApp (finCongr h.symm) s.unop := by
  subst h
  rw [eqToHom_refl, Over.id_left, finCongr_refl, permApp_refl]
  rfl

set_option maxHeartbeats 1000000 in
lemma tX_assoc (i j k : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (X B i).obj s) (y : T ⟶ (X B j).obj s)
    (z : T ⟶ (X B k).obj s) :
    lift (lift x y ≫ tX B i j s) z ≫ tX B (i + j) k s ≫
        eqToHom (congrArg (fun r => (X B r).obj s) (Nat.add_assoc i j k)) =
      lift x (lift y z ≫ tX B j k s) ≫ tX B i (j + k) s := by
  ext1
  have hxy : x.left ≫ splitStr (σD B i s.unop) = y.left ≫ splitStr (σD B j s.unop) :=
    (Over.w x).trans (Over.w y).symm
  have hyz : y.left ≫ splitStr (σD B j s.unop) = z.left ≫ splitStr (σD B k s.unop) :=
    (Over.w y).trans (Over.w z).symm
  have H := coneProd_assoc_pt (s := s.unop) x.left y.left z.left hxy hyz
    ((Over.w (lift x y ≫ tX B i j s)).trans (Over.w z).symm)
    ((Over.w x).trans (Over.w (lift y z ≫ tX B j k s)).symm)
  rw [← Category.assoc, Over.comp_left, eqToHom_X_left (Nat.add_assoc i j k)]
  refine (congrArg (· ≫ permApp (finCongr (Nat.add_assoc i j k).symm) s.unop) H).trans ?_
  simp only [Category.assoc, permApp_trans]
  rw [show (finCongr (Nat.add_assoc i j k).symm).trans (finCongr (Nat.add_assoc i j k)) = Equiv.refl _ by
    ext; simp, permApp_refl, Category.comp_id]
  rfl

/-! The group side: block matrices and the symmetry lift. -/

lemma glEquiv_mul' {n : ℕ} (g h : T ⟶ GLn B n) : glEquiv T (g * h) = glEquiv T g * glEquiv T h :=
  glEquiv_mul g h

lemma glEquiv_one' {n : ℕ} : glEquiv T (1 : T ⟶ GLn B n) = 1 := glEquiv_one

lemma glEquiv_block {i j : ℕ} (g : T ⟶ GLn B i) (h : T ⟶ GLn B j) :
    (glEquiv T (lift g h ≫ tG B i j)).1 = blockMat (glEquiv T g).1 (glEquiv T h).1 :=
  congrArg Units.val (glBlock_points g h)

lemma tG_assoc (i j k : ℕ) (g : T ⟶ GLn B i) (h : T ⟶ GLn B j) (l : T ⟶ GLn B k) :
    lift (lift g h ≫ tG B i j) l ≫ tG B (i + j) k ≫ eqToHom (congrArg (GLn B) (Nat.add_assoc i j k)) =
      lift g (lift h l ≫ tG B j k) ≫ tG B i (j + k) := by
  apply (glEquiv T).injective
  apply Units.ext
  rw [← Category.assoc, glEquiv_cast (Nat.add_assoc i j k), glEquiv_block, glEquiv_block, glEquiv_block,
    glEquiv_block, blockMat_assoc]

variable (B) in
/-- The symmetry lift `σ(x, y) = M_{π_{i,j}}`, the row-action block swap. -/
noncomputable def sig (i j : ℕ) (s : SimplexCategoryᵒᵖ) :
    (X B i).obj s ⊗ (X B j).obj s ⟶ GLn B (i + j) :=
  toUnit _ ≫ permPt (blockSwap i j)

lemma comp_sig {i j : ℕ} {s : SimplexCategoryᵒᵖ} (w : T ⟶ (X B i).obj s ⊗ (X B j).obj s) :
    w ≫ sig B i j s = toUnit T ≫ permPt (blockSwap i j) := by
  rw [sig, ← Category.assoc, toUnit_unique (w ≫ toUnit _) (toUnit T)]

lemma glEquiv_sig {i j : ℕ} {s : SimplexCategoryᵒᵖ} (w : T ⟶ (X B i).obj s ⊗ (X B j).obj s) :
    (glEquiv T (w ≫ sig B i j s)).1 = monoMat (blockSwap i j) fun _ => 1 := by
  rw [comp_sig, glEquiv_permPt]

lemma sig_natural_simp (i j : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (x : T ⟶ (X B i).obj s)
    (y : T ⟶ (X B j).obj s) :
    lift (x ≫ (X B i).map α) (y ≫ (X B j).map α) ≫ sig B i j s' = lift x y ≫ sig B i j s := by
  rw [comp_sig, comp_sig]

lemma sig_natural (i j : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (X B i).obj s) (y : T ⟶ (X B j).obj s)
    (g : T ⟶ GLn B i) (h : T ⟶ GLn B j) :
    (lift g h ≫ tG B i j) * (lift (lift x g ≫ (act B i s).act) (lift y h ≫ (act B j s).act) ≫ sig B i j s) =
      (lift x y ≫ sig B i j s) * (lift h g ≫ tG B j i ≫ eqToHom (congrArg (GLn B) (Nat.add_comm j i))) := by
  apply (glEquiv T).injective
  apply Units.ext
  rw [glEquiv_mul', glEquiv_mul', Units.val_mul, Units.val_mul, glEquiv_sig, glEquiv_sig,
    glEquiv_block, ← Category.assoc, glEquiv_cast (Nat.add_comm j i), glEquiv_block, blockMat_mul_swap]

lemma sig_sig (i j : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (X B i).obj s) (y : T ⟶ (X B j).obj s) :
    (lift x y ≫ sig B i j s) * (lift y x ≫ sig B j i s ≫ eqToHom (congrArg (GLn B) (Nat.add_comm j i))) = 1 := by
  apply (glEquiv T).injective
  apply Units.ext
  rw [glEquiv_mul', glEquiv_one', Units.val_mul, Units.val_one, glEquiv_sig, ← Category.assoc,
    glEquiv_cast (Nat.add_comm j i), glEquiv_sig, swap_mul_swap]

lemma hexagon (i j k : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (X B i).obj s) (y : T ⟶ (X B j).obj s)
    (z : T ⟶ (X B k).obj s) :
    lift (lift x y ≫ tX B i j s) z ≫ sig B (i + j) k s ≫ eqToHom (congrArg (GLn B) (Nat.add_assoc i j k)) =
      (lift 1 (lift y z ≫ sig B j k s) ≫ tG B i (j + k)) *
        (lift (lift x z ≫ sig B i k s) 1 ≫ tG B (i + k) j ≫
          eqToHom (congrArg (GLn B) (rankHex i j k))) := by
  apply (glEquiv T).injective
  apply Units.ext
  rw [glEquiv_mul', Units.val_mul, ← Category.assoc, glEquiv_cast (Nat.add_assoc i j k), glEquiv_sig,
    glEquiv_block, glEquiv_one', Units.val_one, ← Category.assoc,
    glEquiv_cast (rankHex i j k), glEquiv_block,
    glEquiv_one', Units.val_one, glEquiv_sig, glEquiv_sig, swap_hexagon]

lemma sig_tgt (i j : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (X B i).obj s) (y : T ⟶ (X B j).obj s) :
    lift (lift x y ≫ tX B i j s) (lift x y ≫ sig B i j s) ≫ (act B (i + j) s).act =
      lift y x ≫ tX B j i s ≫ eqToHom (congrArg (fun r => (X B r).obj s) (Nat.add_comm j i)) := by
  ext1
  have hxy : x.left ≫ splitStr (σD B i s.unop) = y.left ≫ splitStr (σD B j s.unop) :=
    (Over.w x).trans (Over.w y).symm
  have e1 : (lift (lift x y ≫ tX B i j s) (lift x y ≫ sig B i j s) ≫ (act B (i + j) s).act).left =
      actPermF s.unop (blockSwap i j) (lift x y ≫ tX B i j s).left := by
    rw [act_left]
    refine congrArg (· ≫ actDO B (i + j) s) (liftEq rfl ?_ _)
    rw [comp_sig, Over.comp_left, Over.toUnit_left]
    exact congrArg (· ≫ (permPt (blockSwap i j)).left) (Over.w (lift x y ≫ tX B i j s)).symm
  rw [e1]
  refine (actD_permPt (blockSwap i j) (lift x y ≫ tX B i j s).left).trans ?_
  conv_rhs => rw [← Category.assoc, Over.comp_left, eqToHom_X_left (Nat.add_comm j i), lift_tX_left]
  refine Eq.trans (congrArg (· ≫ permApp (blockSwap i j) s.unop) (lift_tX_left s x y)) ?_
  have H := coneProd_braid_pt (s := s.unop) x.left y.left hxy
  refine Eq.trans ?_ (congrArg (· ≫ permApp (finCongr (Nat.add_comm j i).symm) s.unop) H.symm)
  simp only [tXO, Category.assoc, permApp_trans]
  rfl

lemma lft_X (n : ℕ) (s : SimplexCategoryᵒᵖ) : LocallyOfFiniteType ((X B (n + 1)).obj s).hom :=
  lft_splitStr B _ (lft_sphereSplitD_p B (n + 1) s.unop)

variable (B) in
/-- The positive-rank data of the `(D, GL)` system. -/
noncomputable def posData : PosPermData (Over B) where
  X := X B
  G := GLn B
  pt := pt B
  pt_natural i _ _ α := pt_natural i α
  act := act B
  act_natural i _ _ α _ x g := act_natural i α x g
  tX := tX B
  tX_natural i j _ _ _ _ α _ x y := tX_natural i j α x y
  tG := tG B
  tG_one _ _ _ _ _ := glBlock_one
  tG_mul _ _ _ _ _ g g' h h' := glBlock_mul g g' h h'
  tX_act i j _ _ s _ x y g h := tX_act i j s x y g h
  collapse_left i j s _ _ _ y := collapse_left i j s y
  collapse_right i j s _ _ _ x := collapse_right i j s x
  tX_assoc i j k _ _ _ s _ x y z := tX_assoc i j k s x y z
  tG_assoc i j k _ _ _ _ g h l := tG_assoc i j k g h l
  sig := sig B
  sig_natural_simp i j _ _ _ _ α _ x y := sig_natural_simp i j α x y
  sig_tgt i j _ _ s _ x y := sig_tgt i j s x y
  sig_natural i j _ _ s _ x y g h := sig_natural i j s x y g h
  sig_sig i j _ _ s _ x y := sig_sig i j s x y
  hexagon i j k _ _ _ s _ x y z := hexagon i j k s x y z

end DModel

variable (B) in
/-- The `(D, GL)` system: the cone models `Dⁿ`
with the coordinate actions of `GL_n`, the cone product, block matrices and the block-swap symmetry
lift form a graded algebraic permutative category over `B`, with `D⁰ = GL_0 = B`. -/
noncomputable def sphereDGL : GradedAlgPermCat B :=
  (DModel.posData B).toAlg DModel.lft_X

end StableAdams.AlgebraicPermutativeCategories
