module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.DGLModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.Action.BlockPermutation
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.Action.BlockEquivariance
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashPower.BlockPermutation
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.QuasiProjective.LocallyOfFiniteType
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rank-action permutative models `(Sⁿ, N_n)` and `(Eⁿ, N_n)`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

open SplitSimplicial

variable {B : Scheme.{0}}

section raw

variable {K : SplitSimplicial B} {A : SplitAct K (glE B 1) (glM B 1) glE_str glM_str} {m : ℕ}
  {s : SimplexCategory} {T : Scheme.{0}}

lemma NActPow_one_pt (c : T ⟶ B ⨿ (K.smashPow m).obj' s) :
    pullback.lift c (c ≫ splitStr ((K.smashPow m).p s) ≫ (NOne (B := B) (n := m + 1)).left)
      (by rw [Category.assoc, Category.assoc, NOne_str, Category.comp_id]) ≫ NActPow A m s = c := by
  have e : pullback.lift c (c ≫ splitStr ((K.smashPow m).p s) ≫ (NOne (B := B) (n := m + 1)).left)
      (by rw [Category.assoc, Category.assoc, NOne_str, Category.comp_id]) =
      c ≫ pullback.lift (𝟙 _) (splitStr ((K.smashPow m).p s) ≫ (NOne (B := B) (n := m + 1)).left)
        (by rw [Category.id_comp, Category.assoc, NOne_str, Category.comp_id]) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, Category.comp_id]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
  rw [e, Category.assoc, NActPow_unit, Category.comp_id]

end raw

namespace NModel

variable (K : SplitSimplicial B) (A : SplitAct K (glE B 1) (glM B 1) glE_str glM_str)

/-- The graded objects: `X^{m+1} = K^{∧ (m+1)}` (the value at `0` is not used). -/
noncomputable def X : ℕ → SimplicialObject (Over B)
  | 0 => K.toSO
  | m + 1 => (K.smashPow m).toSO

variable {K} {A} {T : Over B}

lemma one_left {n : ℕ} : (1 : T ⟶ NOver B n).left = T.hom ≫ (NOne (B := B) (n := n)).left := by
  change (toUnit T ≫ η).left = _
  rw [Over.comp_left, Over.toUnit_left, NGrpObj_one]

lemma mul_left {n : ℕ} (g h : T ⟶ NOver B n) :
    (g * h).left = pullback.lift g.left h.left ((Over.w g).trans (Over.w h).symm) ≫ NMulLeft := by
  change (lift g h ≫ μ).left = _
  rw [Over.comp_left, Over.lift_left, NGrpObj_mul]
  rfl

variable (A) in
/-- The `N_{m+1}` action, typed on the fiber product over `B`. -/
noncomputable def actO (m : ℕ) (s : SimplexCategoryᵒᵖ) :
    ((K.smashPow m).toSO.obj s ⊗ NOver B (m + 1)).left ⟶ ((K.smashPow m).toSO.obj s).left :=
  NActPow A m s.unop

lemma actO_w (m : ℕ) (s : SimplexCategoryᵒᵖ) :
    actO A m s ≫ ((K.smashPow m).toSO.obj s).hom = ((K.smashPow m).toSO.obj s ⊗ NOver B (m + 1)).hom :=
  NActPow_str

variable (A) in
/-- The wreath right action of `N_{m+1}` on `(K^{∧(m+1)})_s`. -/
noncomputable def actPos (m : ℕ) (s : SimplexCategoryᵒᵖ) :
    InternalRightAct ((K.smashPow m).toSO.obj s) (NOver B (m + 1)) where
  act := Over.homMk (actO A m s) (actO_w (A := A) m s)
  act_one x := by
    ext1
    have e : (1 : _ ⟶ NOver B (m + 1)).left =
        x.left ≫ splitStr ((K.smashPow m).p s.unop) ≫ (NOne (B := B) (n := m + 1)).left :=
      one_left.trans ((congrArg (· ≫ (NOne (B := B) (n := m + 1)).left) (Over.w x).symm).trans
        (Category.assoc _ _ _))
    exact (congrArg (· ≫ actO A m s) (liftEq rfl e ((Over.w x).trans (Over.w _).symm))).trans
      (NActPow_one_pt x.left)
  act_mul x g h := by
    ext1
    have hcg : x.left ≫ splitStr ((K.smashPow m).p s.unop) = g.left ≫ NStr B (m + 1) :=
      (Over.w x).trans (Over.w g).symm
    have hgh : g.left ≫ NStr B (m + 1) = h.left ≫ NStr B (m + 1) := (Over.w g).trans (Over.w h).symm
    exact (NActPow_assoc (A := A) x.left g.left h.left hcg hgh).trans
      (congrArg (· ≫ actO A m s) (liftEq rfl (mul_left g h).symm (by
        rw [Category.assoc, NMulLeft_str]; exact hcg.trans (pullback.lift_fst_assoc _ _ _ _).symm)))

lemma actPos_left (m : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (K.smashPow m).toSO.obj s)
    (g : T ⟶ NOver B (m + 1)) :
    (lift x g ≫ (actPos A m s).act).left =
      pullback.lift x.left g.left ((Over.w x).trans (Over.w g).symm) ≫ actO A m s := by
  rw [Over.comp_left, Over.lift_left]; rfl

/-- The trivial action (used only in rank zero, where it is not part of the structure). -/
noncomputable def trivAct (Y G : Over B) [GrpObj G] : InternalRightAct Y G where
  act := fst _ _
  act_one _ := lift_fst _ _
  act_mul _ _ _ := by simp

variable (A) in
/-- The graded actions. -/
noncomputable def act : ∀ n (s : SimplexCategoryᵒᵖ), InternalRightAct ((X K n).obj s) (NOver B n)
  | 0, _ => trivAct _ _
  | m + 1, s => actPos A m s

lemma actHom_natural (m : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') :
    ((K.smashPow m).toSO.map α ▷ NOver B (m + 1)) ≫ (actPos A m s').act =
      (actPos A m s).act ≫ (K.smashPow m).toSO.map α := by
  ext1
  rw [Over.comp_left, Over.comp_left, Over.whiskerRight_left]
  exact NActPow_natural α.unop

lemma act_natural (n : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (x : T ⟶ (X K n).obj s)
    (g : T ⟶ NOver B n) :
    lift (x ≫ (X K n).map α) g ≫ (act A n s').act = (lift x g ≫ (act A n s).act) ≫ (X K n).map α := by
  cases n with
  | zero => simp [act, trivAct]
  | succ m =>
    change lift (x ≫ (K.smashPow m).toSO.map α) g ≫ (actPos A m s').act =
      (lift x g ≫ (actPos A m s).act) ≫ (K.smashPow m).toSO.map α
    rw [← lift_whiskerRight x g ((K.smashPow m).toSO.map α), Category.assoc]
    erw [actHom_natural]
    exact (Category.assoc _ _ _).symm

section tensor

variable (K) in
/-- Equality transport between smash powers. -/
noncomputable def castX {m m' : ℕ} (h : m = m') (s : SimplexCategoryᵒᵖ) :
    (K.smashPow m).toSO.obj s ⟶ (K.smashPow m').toSO.obj s :=
  eqToHom (congrArg (fun r => (K.smashPow r).toSO.obj s) h)

lemma castX_refl {m : ℕ} (s : SimplexCategoryᵒᵖ) : castX K (rfl : m = m) s = 𝟙 _ := rfl

@[reassoc] lemma castX_trans {m m' m'' : ℕ} (h : m = m') (h' : m' = m'') (s : SimplexCategoryᵒᵖ) :
    castX K h s ≫ castX K h' s = castX K (h.trans h') s := by
  subst h h'; rfl

lemma castX_natural {m m' : ℕ} (h : m = m') {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') :
    castX K h s ≫ (K.smashPow m').toSO.map α = (K.smashPow m).toSO.map α ≫ castX K h s' := by
  subst h; simp [castX_refl]

lemma castX_left {m m' : ℕ} (h : m = m') (s : SimplexCategoryᵒᵖ) :
    (castX K h s).left = powRe K s.unop (Fin.cast (congrArg (· + 1) h.symm)) := by
  subst h
  rw [castX_refl, Over.id_left]
  exact (powRe_id K s.unop).symm

variable (K) in
/-- The smash-power product `K^{∧(a+1)} ×_B K^{∧(b+1)} ⟶ K^{∧(a+b+2)}` over `B`. -/
noncomputable def PO (a b : ℕ) (s : SimplexCategoryᵒᵖ) :
    (K.smashPow a).toSO.obj s ⊗ (K.smashPow b).toSO.obj s ⟶ (K.smashPow (a + b + 1)).toSO.obj s :=
  Over.homMk (prodApp a b s.unop) (powProduct_str K a b s)

lemma lift_PO_left {a b : ℕ} (s : SimplexCategoryᵒᵖ) (x : T ⟶ (K.smashPow a).toSO.obj s)
    (y : T ⟶ (K.smashPow b).toSO.obj s) :
    (lift x y ≫ PO K a b s).left =
      pullback.lift x.left y.left ((Over.w x).trans (Over.w y).symm) ≫ prodApp a b s.unop := by
  rw [Over.comp_left, Over.lift_left]; rfl

lemma POHom_natural (a b : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') :
    ((K.smashPow a).toSO.map α ⊗ₘ (K.smashPow b).toSO.map α) ≫ PO K a b s' =
      PO K a b s ≫ (K.smashPow (a + b + 1)).toSO.map α := by
  ext1
  rw [Over.comp_left, Over.comp_left, Over.tensorHom_left]
  exact (powProduct K a b).naturality α

lemma PO_natural (a b : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (x : T ⟶ (K.smashPow a).toSO.obj s)
    (y : T ⟶ (K.smashPow b).toSO.obj s) :
    lift (x ≫ (K.smashPow a).toSO.map α) (y ≫ (K.smashPow b).toSO.map α) ≫ PO K a b s' =
      (lift x y ≫ PO K a b s) ≫ (K.smashPow (a + b + 1)).toSO.map α := by
  rw [← lift_map, Category.assoc, POHom_natural, Category.assoc]

/-- Products commute with equality transport in the first factor. -/
lemma PO_castL {a a' : ℕ} (h : a = a') (b : ℕ) (s : SimplexCategoryᵒᵖ)
    (x : T ⟶ (K.smashPow a).toSO.obj s) (y : T ⟶ (K.smashPow b).toSO.obj s) :
    lift (x ≫ castX K h s) y ≫ PO K a' b s =
      (lift x y ≫ PO K a b s) ≫ castX K (by rw [h] : a + b + 1 = a' + b + 1) s := by
  subst h; simp [castX_refl]

/-- Products commute with equality transport in the second factor. -/
lemma PO_castR (a : ℕ) {b b' : ℕ} (h : b = b') (s : SimplexCategoryᵒᵖ)
    (x : T ⟶ (K.smashPow a).toSO.obj s) (y : T ⟶ (K.smashPow b).toSO.obj s) :
    lift x (y ≫ castX K h s) ≫ PO K a b' s =
      (lift x y ≫ PO K a b s) ≫ castX K (by rw [h] : a + b + 1 = a + b' + 1) s := by
  subst h; simp [castX_refl]

lemma hab (a b : ℕ) : a + b + 1 = a + 1 + b := by omega

variable (K) in
/-- The product with the target in the flat rank `(a+1) + (b+1)`. -/
noncomputable def tXpos (a b : ℕ) (s : SimplexCategoryᵒᵖ) :
    (K.smashPow a).toSO.obj s ⊗ (K.smashPow b).toSO.obj s ⟶ (K.smashPow (a + 1 + b)).toSO.obj s :=
  PO K a b s ≫ castX K (hab a b) s

variable (K) in
/-- The graded tensor on objects (rank-zero entries are not used). -/
noncomputable def tX : ∀ i j (s : SimplexCategoryᵒᵖ), (X K i).obj s ⊗ (X K j).obj s ⟶ (X K (i + j)).obj s
  | a + 1, b + 1, s => tXpos K a b s
  | 0, j, s => snd _ _ ≫ eqToHom (congrArg (fun r => (X K r).obj s) (Nat.zero_add j).symm)
  | _ + 1, 0, _ => fst _ _

lemma tX_succ (a b : ℕ) (s : SimplexCategoryᵒᵖ) : tX K (a + 1) (b + 1) s = tXpos K a b s := rfl

lemma tXpos_natural (a b : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (x : T ⟶ (K.smashPow a).toSO.obj s)
    (y : T ⟶ (K.smashPow b).toSO.obj s) :
    lift (x ≫ (K.smashPow a).toSO.map α) (y ≫ (K.smashPow b).toSO.map α) ≫ tXpos K a b s' =
      (lift x y ≫ tXpos K a b s) ≫ (K.smashPow (a + 1 + b)).toSO.map α := by
  rw [tXpos, ← Category.assoc, PO_natural, Category.assoc, ← castX_natural, tXpos]
  simp only [Category.assoc]

end tensor

section laws

lemma castX_proof {m m' : ℕ} (h h' : m = m') (s : SimplexCategoryᵒᵖ) : castX K h s = castX K h' s := rfl

lemma PO_assoc (a b c : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (K.smashPow a).toSO.obj s)
    (y : T ⟶ (K.smashPow b).toSO.obj s) (z : T ⟶ (K.smashPow c).toSO.obj s) :
    lift (lift x y ≫ PO K a b s) z ≫ PO K (a + b + 1) c s ≫
        castX K (by omega : a + b + 1 + c + 1 = a + (b + c + 1) + 1) s =
      lift x (lift y z ≫ PO K b c s) ≫ PO K a (b + c + 1) s := by
  ext1
  have hxy : x.left ≫ splitStr ((K.smashPow a).p s.unop) = y.left ≫ splitStr ((K.smashPow b).p s.unop) :=
    (Over.w x).trans (Over.w y).symm
  have hyz : y.left ≫ splitStr ((K.smashPow b).p s.unop) = z.left ≫ splitStr ((K.smashPow c).p s.unop) :=
    (Over.w y).trans (Over.w z).symm
  have H := prodApp_assoc (K := K) (s := s.unop) x.left y.left z.left hxy hyz
  simp only [Over.comp_left, Over.lift_left, PO, castX_left]
  exact H

lemma tXpos_assoc (a b c : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (K.smashPow a).toSO.obj s)
    (y : T ⟶ (K.smashPow b).toSO.obj s) (z : T ⟶ (K.smashPow c).toSO.obj s) :
    lift (lift x y ≫ tXpos K a b s) z ≫ tXpos K (a + 1 + b) c s ≫
        castX K (by omega : a + 1 + b + 1 + c = a + 1 + (b + 1 + c)) s =
      lift x (lift y z ≫ tXpos K b c s) ≫ tXpos K a (b + 1 + c) s := by
  have base := PO_assoc a b c s x y z
  have e1 : lift (lift x y ≫ tXpos K a b s) z ≫ tXpos K (a + 1 + b) c s ≫
      castX K (by omega : a + 1 + b + 1 + c = a + 1 + (b + 1 + c)) s =
      (lift ((lift x y ≫ PO K a b s) ≫ castX K (hab a b) s) z ≫ PO K (a + 1 + b) c s) ≫
        castX K (hab (a + 1 + b) c) s ≫
          castX K (by omega : a + 1 + b + 1 + c = a + 1 + (b + 1 + c)) s := by
    simp only [tXpos, Category.assoc]
  have e2 : lift x (lift y z ≫ tXpos K b c s) ≫ tXpos K a (b + 1 + c) s =
      (lift x ((lift y z ≫ PO K b c s) ≫ castX K (hab b c) s) ≫ PO K a (b + 1 + c) s) ≫
        castX K (hab a (b + 1 + c)) s := by
    simp only [tXpos, Category.assoc]
  rw [e1, e2, PO_castL, PO_castR, ← base]
  simp only [Category.assoc, castX_trans]

variable (K) in
/-- The basepoint of `K^{∧ (m+1)}`. -/
noncomputable def ptPos (m : ℕ) (s : SimplexCategoryᵒᵖ) : 𝟙_ (Over B) ⟶ (K.smashPow m).toSO.obj s :=
  Over.homMk coprod.inl (inl_splitStr _)

variable (K) in
/-- The graded basepoints. -/
noncomputable def pt : ∀ n (s : SimplexCategoryᵒᵖ), 𝟙_ (Over B) ⟶ (X K n).obj s
  | 0, _ => Over.homMk coprod.inl (inl_splitStr _)
  | m + 1, s => ptPos K m s

lemma pt_natural (n : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') :
    pt K n s ≫ (X K n).map α = pt K n s' := by
  cases n with
  | zero => ext1; exact (K.map α.unop).base
  | succ m => ext1; exact ((K.smashPow m).map α.unop).base

lemma toUnit_ptPos_left (m : ℕ) (s : SimplexCategoryᵒᵖ) :
    (toUnit T ≫ ptPos K m s).left = T.hom ≫ coprod.inl := by
  rw [Over.comp_left, Over.toUnit_left]; rfl

lemma tXpos_collapse_left (a b : ℕ) (s : SimplexCategoryᵒᵖ) (y : T ⟶ (K.smashPow b).toSO.obj s) :
    lift (toUnit T ≫ ptPos K a s) y ≫ tXpos K a b s = toUnit T ≫ ptPos K (a + 1 + b) s := by
  ext1
  have h := prodApp_left_assoc (K := K) (s := s.unop) (toUnit T ≫ ptPos K a s).left y.left
    ((Over.w _).trans (Over.w y).symm) T.hom (toUnit_ptPos_left a s)
    (powRe K s.unop (Fin.cast (congrArg (· + 1) (hab a b).symm)))
  rw [inl_powRe] at h
  simp only [tXpos, Over.comp_left, Over.lift_left, PO, castX_left]
  exact h

lemma tXpos_collapse_right (a b : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (K.smashPow a).toSO.obj s) :
    lift x (toUnit T ≫ ptPos K b s) ≫ tXpos K a b s = toUnit T ≫ ptPos K (a + 1 + b) s := by
  ext1
  have h := prodApp_right_assoc (K := K) (s := s.unop) x.left (toUnit T ≫ ptPos K b s).left
    ((Over.w x).trans (Over.w _).symm) T.hom (toUnit_ptPos_left b s)
    (powRe K s.unop (Fin.cast (congrArg (· + 1) (hab a b).symm)))
  rw [inl_powRe] at h
  simp only [tXpos, Over.comp_left, Over.lift_left, PO, castX_left]
  exact h

end laws

section group

/-! GL-level identities for permutation points (reused through `N_n ⟶ G_n`). -/

lemma gl_comp_permPt {n : ℕ} (π : Equiv.Perm (Fin n)) (w : T ⟶ 𝟙_ (Over B)) :
    w ≫ permPt π = toUnit T ≫ permPt π := by
  rw [toUnit_unique w (toUnit T)]

lemma gl_swap_natural (i j : ℕ) (g : T ⟶ GLn B i) (h : T ⟶ GLn B j) :
    (lift g h ≫ DModel.tG B i j) * (toUnit T ≫ permPt (blockSwap i j)) =
      (toUnit T ≫ permPt (blockSwap i j)) *
        (lift h g ≫ DModel.tG B j i ≫ eqToHom (congrArg (GLn B) (Nat.add_comm j i))) := by
  apply (glEquiv T).injective
  apply Units.ext
  rw [DModel.glEquiv_mul', DModel.glEquiv_mul', Units.val_mul, Units.val_mul, glEquiv_permPt,
    DModel.glEquiv_block, ← Category.assoc, glEquiv_cast (Nat.add_comm j i), DModel.glEquiv_block,
    blockMat_mul_swap]

lemma gl_swap_swap (i j : ℕ) :
    (toUnit T ≫ permPt (B := B) (blockSwap i j)) *
      ((toUnit T ≫ permPt (blockSwap j i)) ≫ eqToHom (congrArg (GLn B) (Nat.add_comm j i))) = 1 := by
  apply (glEquiv T).injective
  apply Units.ext
  rw [DModel.glEquiv_mul', DModel.glEquiv_one', Units.val_mul, Units.val_one, glEquiv_permPt,
    glEquiv_cast (Nat.add_comm j i), glEquiv_permPt, swap_mul_swap]

lemma gl_swap_hexagon (i j k : ℕ) :
    (toUnit T ≫ permPt (B := B) (blockSwap (i + j) k)) ≫ eqToHom (congrArg (GLn B) (Nat.add_assoc i j k)) =
      (lift 1 (toUnit T ≫ permPt (blockSwap j k)) ≫ DModel.tG B i (j + k)) *
        (lift (toUnit T ≫ permPt (blockSwap i k)) 1 ≫ DModel.tG B (i + k) j ≫
          eqToHom (congrArg (GLn B) (rankHex i j k))) := by
  apply (glEquiv T).injective
  apply Units.ext
  rw [DModel.glEquiv_mul', Units.val_mul, glEquiv_cast (Nat.add_assoc i j k), glEquiv_permPt,
    DModel.glEquiv_block, DModel.glEquiv_one', Units.val_one, ← Category.assoc,
    glEquiv_cast (rankHex i j k),
    DModel.glEquiv_block, DModel.glEquiv_one', Units.val_one, glEquiv_permPt, glEquiv_permPt,
    swap_hexagon]

/-! The monomial groups. -/

variable (B) in
/-- Block maps `N_i × N_j ⟶ N_{i+j}` as a family indexed by the ranks. -/
noncomputable def tGN (i j : ℕ) : NOver B i ⊗ NOver B j ⟶ NOver B (i + j) := NBlock

lemma tGN_monoInc {i j : ℕ} (g : T ⟶ NOver B i) (h : T ⟶ NOver B j) :
    (lift g h ≫ tGN B i j) ≫ monoInc = lift (g ≫ monoInc) (h ≫ monoInc) ≫ DModel.tG B i j := by
  rw [Category.assoc, tGN, NBlock_monoInc, ← Category.assoc, lift_map]; rfl

lemma comp_eqToHom_monoInc {a b : ℕ} (h : a = b) (g : T ⟶ NOver B a) :
    (g ≫ eqToHom (congrArg (NOver B) h)) ≫ monoInc = (g ≫ monoInc) ≫ eqToHom (congrArg (GLn B) h) := by
  subst h; simp

lemma one_monoInc {n : ℕ} : (1 : T ⟶ NOver B n) ≫ monoInc = 1 := one_comp_monoInc

lemma tGN_one (i j : ℕ) : lift (1 : T ⟶ NOver B i) (1 : T ⟶ NOver B j) ≫ tGN B i j = 1 := by
  apply (cancel_mono monoInc).mp
  rw [tGN_monoInc, one_monoInc, one_monoInc, one_monoInc]
  exact glBlock_one

lemma tGN_mul (i j : ℕ) (g g' : T ⟶ NOver B i) (h h' : T ⟶ NOver B j) :
    lift (g * g') (h * h') ≫ tGN B i j = (lift g h ≫ tGN B i j) * (lift g' h' ≫ tGN B i j) :=
  NBlock_mul g g' h h'

lemma tGN_assoc (i j k : ℕ) (g : T ⟶ NOver B i) (h : T ⟶ NOver B j) (l : T ⟶ NOver B k) :
    lift (lift g h ≫ tGN B i j) l ≫ tGN B (i + j) k ≫ eqToHom (congrArg (NOver B) (Nat.add_assoc i j k)) =
      lift g (lift h l ≫ tGN B j k) ≫ tGN B i (j + k) := by
  apply (cancel_mono monoInc).mp
  rw [← Category.assoc, comp_eqToHom_monoInc (Nat.add_assoc i j k), tGN_monoInc, tGN_monoInc,
    tGN_monoInc, tGN_monoInc, Category.assoc]
  exact DModel.tG_assoc i j k _ _ _

variable (B) in
/-- The permutation point `(π, 1)` of `N_n`. -/
noncomputable def permPtN {n : ℕ} (π : Equiv.Perm (Fin n)) : 𝟙_ (Over B) ⟶ NOver B n :=
  torOne ≫ NιOver π

lemma permPtN_monoInc {n : ℕ} (π : Equiv.Perm (Fin n)) : permPtN B π ≫ monoInc = permPt π := by
  rw [permPtN, Category.assoc, NιOver_monoInc]
  apply (glEquiv _).injective
  rw [permPt, Equiv.apply_symm_apply, monoComp_points, torOne, Equiv.apply_symm_apply]

lemma permPtN_left {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permPtN B π).left = NPermPt π := rfl

lemma comp_permPtN_monoInc {n : ℕ} (π : Equiv.Perm (Fin n)) (w : T ⟶ 𝟙_ (Over B)) :
    (w ≫ permPtN B π) ≫ monoInc = toUnit T ≫ permPt π := by
  rw [Category.assoc, permPtN_monoInc, gl_comp_permPt]

lemma mul_monoInc {n : ℕ} (a b : T ⟶ NOver B n) : (a * b) ≫ monoInc = (a ≫ monoInc) * (b ≫ monoInc) :=
  mul_comp_monoInc a b

lemma N_swap_natural (i j : ℕ) (g : T ⟶ NOver B i) (h : T ⟶ NOver B j) (w w' : T ⟶ 𝟙_ (Over B)) :
    (lift g h ≫ tGN B i j) * (w ≫ permPtN B (blockSwap i j)) =
      (w' ≫ permPtN B (blockSwap i j)) * (lift h g ≫ tGN B j i ≫ eqToHom (congrArg (NOver B) (Nat.add_comm j i))) := by
  apply (cancel_mono monoInc).mp
  rw [mul_monoInc, mul_monoInc, tGN_monoInc, comp_permPtN_monoInc, comp_permPtN_monoInc,
    ← Category.assoc (lift h g), comp_eqToHom_monoInc (Nat.add_comm j i), tGN_monoInc, Category.assoc]
  exact gl_swap_natural i j _ _

lemma N_swap_swap (i j : ℕ) (w w' : T ⟶ 𝟙_ (Over B)) :
    (w ≫ permPtN B (blockSwap i j)) *
      ((w' ≫ permPtN B (blockSwap j i)) ≫ eqToHom (congrArg (NOver B) (Nat.add_comm j i))) = 1 := by
  apply (cancel_mono monoInc).mp
  rw [mul_monoInc, comp_permPtN_monoInc, comp_eqToHom_monoInc (Nat.add_comm j i),
    comp_permPtN_monoInc, one_monoInc]
  exact gl_swap_swap i j

lemma N_swap_hexagon (i j k : ℕ) (w w₁ w₂ : T ⟶ 𝟙_ (Over B)) :
    (w ≫ permPtN B (blockSwap (i + j) k)) ≫ eqToHom (congrArg (NOver B) (Nat.add_assoc i j k)) =
      (lift 1 (w₁ ≫ permPtN B (blockSwap j k)) ≫ tGN B i (j + k)) *
        (lift (w₂ ≫ permPtN B (blockSwap i k)) 1 ≫ tGN B (i + k) j ≫
          eqToHom (congrArg (NOver B) (rankHex i j k))) := by
  apply (cancel_mono monoInc).mp
  have e1 : ((w ≫ permPtN B (blockSwap (i + j) k)) ≫ eqToHom (congrArg (NOver B) (Nat.add_assoc i j k))) ≫
      monoInc = (toUnit T ≫ permPt (blockSwap (i + j) k)) ≫
        eqToHom (congrArg (GLn B) (Nat.add_assoc i j k)) := by
    rw [comp_eqToHom_monoInc (Nat.add_assoc i j k), comp_permPtN_monoInc]
  have e2 : (lift 1 (w₁ ≫ permPtN B (blockSwap j k)) ≫ tGN B i (j + k)) ≫ monoInc =
      lift 1 (toUnit T ≫ permPt (blockSwap j k)) ≫ DModel.tG B i (j + k) := by
    rw [tGN_monoInc, one_monoInc, comp_permPtN_monoInc]
  have e3 : (lift (w₂ ≫ permPtN B (blockSwap i k)) 1 ≫ tGN B (i + k) j ≫
      eqToHom (congrArg (NOver B) (rankHex i j k))) ≫
        monoInc = lift (toUnit T ≫ permPt (blockSwap i k)) 1 ≫ DModel.tG B (i + k) j ≫
          eqToHom (congrArg (GLn B) (rankHex i j k)) := by
    have s1 : (lift (w₂ ≫ permPtN B (blockSwap i k)) 1 ≫ tGN B (i + k) j ≫
        eqToHom (congrArg (NOver B) (rankHex i j k))) ≫ monoInc =
        ((lift (w₂ ≫ permPtN B (blockSwap i k)) 1 ≫ tGN B (i + k) j) ≫ monoInc) ≫
          eqToHom (congrArg (GLn B) (rankHex i j k)) :=
      (congrArg (· ≫ monoInc) (Category.assoc _ _ _).symm).trans
        (comp_eqToHom_monoInc (rankHex i j k) _)
    have s2 : (lift (w₂ ≫ permPtN B (blockSwap i k)) 1 ≫ tGN B (i + k) j) ≫ monoInc =
        lift (toUnit T ≫ permPt (blockSwap i k)) 1 ≫ DModel.tG B (i + k) j := by
      rw [tGN_monoInc, one_monoInc, comp_permPtN_monoInc]
    exact s1.trans ((congrArg (· ≫ eqToHom (congrArg (GLn B) (rankHex i j k))) s2).trans
      (Category.assoc _ _ _))
  rw [e1, mul_monoInc, e2, e3]
  exact gl_swap_hexagon i j k

end group

section symm

variable (K) in
/-- The reindexing map of `K^{∧(n+1)} ⟶ K^{∧(m+1)}` along `e`, over `B`. -/
noncomputable def PR {m n : ℕ} (e : Fin (m + 1) → Fin (n + 1)) (s : SimplexCategoryᵒᵖ) :
    (K.smashPow n).toSO.obj s ⟶ (K.smashPow m).toSO.obj s :=
  Over.homMk (powRe K s.unop e) (powRe_splitStr _)

lemma PR_comp {l m n : ℕ} (e : Fin (m + 1) → Fin (n + 1)) (e' : Fin (l + 1) → Fin (m + 1))
    (s : SimplexCategoryᵒᵖ) : PR K e s ≫ PR K e' s = PR K (e ∘ e') s := by
  ext1; exact powRe_comp (K := K) (s := s.unop) e e'

lemma castX_eq_PR {m m' : ℕ} (h : m = m') (s : SimplexCategoryᵒᵖ) :
    castX K h s = PR K (Fin.cast (congrArg (· + 1) h.symm)) s := by
  ext1; exact castX_left h s

lemma lift_PO_swap (a b : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (K.smashPow a).toSO.obj s)
    (y : T ⟶ (K.smashPow b).toSO.obj s) :
    lift y x ≫ PO K b a s = lift x y ≫ PO K a b s ≫ PR K (swapIdx a b) s := by
  ext1
  have H := prodApp_comm (K := K) (s := s.unop) x.left y.left ((Over.w x).trans (Over.w y).symm)
  simp only [Over.comp_left, Over.lift_left, PO, PR]
  exact H

lemma NActPow_permPt_raw {m : ℕ} {s : SimplexCategory} {P : Scheme.{0}} (π : Equiv.Perm (Fin (m + 1)))
    (c : P ⟶ B ⨿ (K.smashPow m).obj' s) :
    pullback.lift c (c ≫ splitStr ((K.smashPow m).p s) ≫ NPermPt π)
        (by rw [Category.assoc, Category.assoc, NPermPt_str, Category.comp_id]) ≫ NActPow A m s =
      c ≫ powRe K s π := by
  have e : pullback.lift c (c ≫ splitStr ((K.smashPow m).p s) ≫ NPermPt π)
      (by rw [Category.assoc, Category.assoc, NPermPt_str, Category.comp_id]) =
      c ≫ pullback.lift (𝟙 _) (splitStr ((K.smashPow m).p s) ≫ NPermPt π)
        (by rw [Category.id_comp, Category.assoc, NPermPt_str, Category.comp_id]) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, Category.comp_id]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
  rw [e, Category.assoc]
  exact congrArg (c ≫ ·) (NActPerm_eq A π)

/-- The action of a permutation point is the coordinate reindexing. -/
lemma act_permPtN {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (s : SimplexCategoryᵒᵖ)
    (w : T ⟶ (K.smashPow m).toSO.obj s) (u : T ⟶ 𝟙_ (Over B)) :
    lift w (u ≫ permPtN B π) ≫ (actPos A m s).act = w ≫ PR K π s := by
  ext1
  rw [actPos_left]
  have e : (u ≫ permPtN B π).left = w.left ≫ splitStr ((K.smashPow m).p s.unop) ≫ NPermPt π := by
    rw [Over.comp_left, permPtN_left]
    exact (congrArg (· ≫ NPermPt π) ((Over.w u).trans (Over.w w).symm)).trans
      (Category.assoc _ _ _)
  exact (congrArg (· ≫ actO A m s) (liftEq rfl e ((Over.w w).trans (Over.w _).symm))).trans
    (NActPow_permPt_raw π w.left)

variable (B) in
/-- The symmetry lift of the `N`-systems: the block-swap permutation point. -/
noncomputable def sigN (i j : ℕ) (s : SimplexCategoryᵒᵖ) :
    (X K i).obj s ⊗ (X K j).obj s ⟶ NOver B (i + j) :=
  toUnit _ ≫ permPtN B (blockSwap i j)

lemma comp_sigN {i j : ℕ} {s : SimplexCategoryᵒᵖ} (w : T ⟶ (X K i).obj s ⊗ (X K j).obj s) :
    w ≫ sigN B (K := K) i j s = toUnit T ≫ permPtN B (blockSwap i j) := by
  rw [sigN, ← Category.assoc, toUnit_unique (w ≫ toUnit _) (toUnit T)]

lemma swap_index (a b : ℕ) :
    (Fin.cast (congrArg (· + 1) (hab a b).symm) ∘ (blockSwap (a + 1) (b + 1) : Fin (a + 1 + b + 1) → _)) =
      swapIdx a b ∘ Fin.cast (congrArg (· + 1) (hab b a).symm) ∘
        Fin.cast (congrArg (· + 1) (by omega : b + 1 + a = a + 1 + b).symm) := by
  funext k
  apply Fin.ext
  simp only [Function.comp_apply, Fin.val_cast, blockSwap_val, swapIdx]
  split_ifs <;> omega

lemma sigN_tgt (a b : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (K.smashPow a).toSO.obj s)
    (y : T ⟶ (K.smashPow b).toSO.obj s) (u : T ⟶ 𝟙_ (Over B)) :
    lift (lift x y ≫ tXpos K a b s) (u ≫ permPtN B (blockSwap (a + 1) (b + 1))) ≫
        (actPos A (a + 1 + b) s).act =
      lift y x ≫ tXpos K b a s ≫ castX K (by omega : b + 1 + a = a + 1 + b) s := by
  rw [act_permPtN, tXpos, tXpos]
  simp only [Category.assoc]
  rw [← Category.assoc (lift y x) (PO K b a s), lift_PO_swap]
  simp only [Category.assoc, castX_eq_PR, PR_comp]
  rw [swap_index]

end symm

section block

/-- Two maps out of `T` agree if they agree on every component of a map `T ⟶ N_n`. -/
lemma N_over_ext {n : ℕ} {W : Over B} (g : T ⟶ NOver B n) {u w : T ⟶ W}
    (h : ∀ (σ : Equiv.Perm (Fin n)) {P : Over B} (q : P ⟶ T) (t : P ⟶ TorOver B n),
      q ≫ g = t ≫ NιOver σ → q ≫ u = q ≫ w) : u = w := by
  ext1
  refine hom_ext_sigma g.left fun σ P p x hx => ?_
  have hxt : x ≫ torStr B n = p ≫ T.hom := by
    have h1 := congrArg (· ≫ NStr B n) hx
    simp only [Category.assoc, ι_NStr] at h1
    exact h1.symm.trans (congrArg (p ≫ ·) (Over.w g))
  have := h σ (Over.homMk p rfl : Over.mk (p ≫ T.hom) ⟶ T) (Over.homMk x hxt) (by ext1; exact hx)
  exact congrArg CommaMorphism.left this

/-- The action of a component point `(σ, t)`. -/
lemma act_comp {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (s : SimplexCategoryᵒᵖ)
    (x : T ⟶ (K.smashPow m).toSO.obj s) (t : T ⟶ TorOver B (m + 1)) :
    (lift x (t ≫ NιOver σ) ≫ (actPos A m s).act).left =
      pullback.lift (f := splitStr ((K.smashPow m).p s.unop)) (g := torStr B (m + 1)) x.left t.left
        ((Over.w x).trans (Over.w t).symm) ≫ A.powAct s.unop σ (torTuple B m) := by
  rw [actPos_left]
  exact (congrArg (· ≫ actO A m s) (liftEq rfl (Over.comp_left _ _ _ t (NιOver σ))
    ((Over.w x).trans (Over.w _).symm))).trans
    (NActPow_pt σ x.left t.left ((Over.w x).trans (Over.w t).symm))

/-- Equality transport of tori. -/
noncomputable def torCastO {m m' : ℕ} (h : m = m') : TorOver B (m + 1) ⟶ TorOver B (m' + 1) :=
  eqToHom (congrArg (fun r => TorOver B (r + 1)) h)

lemma torEquiv_torCastO {m m' : ℕ} (h : m = m') (φ : T ⟶ TorOver B (m + 1)) :
    torEquiv T (φ ≫ torCastO h) = torEquiv T φ ∘ Fin.cast (congrArg (· + 1) h.symm) := by
  subst h
  funext k
  simp [torCastO]

lemma torCatPt_cast (a b : ℕ) (t : T ⟶ TorOver B (a + 1)) (u : T ⟶ TorOver B (b + 1)) :
    torCatPt t u ≫ torCastO (hab a b) = lift t u ≫ torConcat := by
  apply (torEquiv T).injective
  rw [torEquiv_torCastO, torCatPt_eq_torConcat]
  funext k
  simp only [Function.comp_apply]
  congr 1

lemma powAct_cast {m m' : ℕ} (h : m = m') (π : Equiv.Perm (Fin (m + 1))) {s : SimplexCategory}
    {P : Scheme.{0}} (c : P ⟶ B ⨿ (K.smashPow m).obj' s) (w : P ⟶ (torOpens B (m + 1) : Scheme.{0}))
    (hc : c ≫ splitStr ((K.smashPow m).p s) = w ≫ torStr B (m + 1)) :
    (pullback.lift c w hc ≫ A.powAct s π (torTuple B m)) ≫ powRe K s (Fin.cast (congrArg (· + 1) h.symm)) =
      pullback.lift (c ≫ powRe K s (Fin.cast (congrArg (· + 1) h.symm))) (w ≫ (torCastO (B := B) h).left)
          (by rw [Category.assoc, powRe_splitStr, hc, Category.assoc]
              exact congrArg (w ≫ ·) (Over.w (torCastO (B := B) h)).symm) ≫
        A.powAct s ((finCongr (congrArg (· + 1) h)).permCongr π) (torTuple B m') := by
  subst h
  have e1 : (Fin.cast (congrArg (· + 1) (rfl : m = m).symm) : Fin (m + 1) → Fin (m + 1)) = id := by
    funext k; exact Fin.ext rfl
  have e2 : (finCongr (congrArg (· + 1) (rfl : m = m))).permCongr π = π := by
    ext k; simp
  have e3 : (torCastO (B := B) (rfl : m = m)).left = 𝟙 _ := rfl
  simp only [e1, e2, e3, powRe_id, Category.comp_id]
  exact congrArg (· ≫ A.powAct s π (torTuple B m)) (liftEq rfl (Category.comp_id w).symm _)

/-- Block permutations, typed in the flat rank `a + 1 + b + 1`. -/
def bp (a b : ℕ) (σ : Equiv.Perm (Fin (a + 1))) (τ : Equiv.Perm (Fin (b + 1))) :
    Equiv.Perm (Fin (a + 1 + b + 1)) :=
  (Equiv.Perm.blockSum₂ σ τ : Equiv.Perm (Fin ((a + 1) + (b + 1))))

end block

section blockAct

lemma tGN_comp (a b : ℕ) (σ : Equiv.Perm (Fin (a + 1))) (τ : Equiv.Perm (Fin (b + 1)))
    (t : T ⟶ TorOver B (a + 1)) (u : T ⟶ TorOver B (b + 1)) :
    lift (t ≫ NιOver σ) (u ≫ NιOver τ) ≫ tGN B (a + 1) (b + 1) =
      (lift t u ≫ torConcat) ≫ NιOver (bp a b σ τ) := by
  change lift (t ≫ NιOver σ) (u ≫ NιOver τ) ≫ NBlock =
    (lift t u ≫ torConcat) ≫ NιOver (Equiv.Perm.blockSum₂ σ τ)
  rw [← lift_map, Category.assoc, Category.assoc, tensor_NBlock]

lemma tXpos_act_comp (a b : ℕ) (s : SimplexCategoryᵒᵖ) (σ : Equiv.Perm (Fin (a + 1)))
    (τ : Equiv.Perm (Fin (b + 1))) (x : T ⟶ (K.smashPow a).toSO.obj s)
    (y : T ⟶ (K.smashPow b).toSO.obj s) (t : T ⟶ TorOver B (a + 1)) (u : T ⟶ TorOver B (b + 1)) :
    lift (lift x (t ≫ NιOver σ) ≫ (actPos A a s).act) (lift y (u ≫ NιOver τ) ≫ (actPos A b s).act) ≫
        tXpos K a b s =
      lift (lift x y ≫ tXpos K a b s) (lift (t ≫ NιOver σ) (u ≫ NιOver τ) ≫ tGN B (a + 1) (b + 1)) ≫
        (actPos A (a + 1 + b) s).act := by
  rw [tGN_comp]
  ext1
  have hxt : x.left ≫ splitStr ((K.smashPow a).p s.unop) = t.left ≫ torStr B (a + 1) :=
    (Over.w x).trans (Over.w t).symm
  have hyu : y.left ≫ splitStr ((K.smashPow b).p s.unop) = u.left ≫ torStr B (b + 1) :=
    (Over.w y).trans (Over.w u).symm
  have hxy : x.left ≫ splitStr ((K.smashPow a).p s.unop) = y.left ≫ splitStr ((K.smashPow b).p s.unop) :=
    (Over.w x).trans (Over.w y).symm
  have L2 := A.prodApp_equivariant (Γ₁ := torTuple B a) (Γ₂ := torTuple B b)
    (Γ₃ := torTuple B (a + b + 1)) σ τ x.left y.left t.left u.left (torCatPt t u).left hxt hyu hxy
    (Over.w (torCatPt t u) |>.trans (Over.w t).symm)
    (fun k => congrArg CommaMorphism.left (torCatPt_torGL t u k) |>.trans (by
      by_cases hk : k.val < a + 1
      · rw [catFun_lt _ _ _ hk, catFun_lt _ _ _ hk]; rfl
      · rw [catFun_ge _ _ _ hk, catFun_ge _ _ _ hk]; rfl))
  have L3 := powAct_cast (A := A) (hab a b) (catPerm σ τ)
    (pullback.lift x.left y.left hxy ≫ prodApp a b s.unop) (torCatPt t u).left
    ((prodApp_str _ _ hxy).trans (hxt.trans ((Over.w t).trans (Over.w (torCatPt t u)).symm)))
  -- the right side
  have R1 := act_comp (A := A) (bp a b σ τ) s (lift x y ≫ tXpos K a b s) (lift t u ≫ torConcat)
  have e1 : (lift x y ≫ tXpos K a b s).left =
      (pullback.lift x.left y.left hxy ≫ prodApp a b s.unop) ≫
        powRe K s.unop (Fin.cast (congrArg (· + 1) (hab a b).symm)) :=
    (congrArg CommaMorphism.left (Category.assoc _ _ (castX K (hab a b) s)).symm).trans
      ((Over.comp_left _ _ _ _ _).trans (congrArg₂ (· ≫ ·) (lift_PO_left s x y) (castX_left (hab a b) s)))
  have e2 : (torCatPt t u).left ≫ (torCastO (B := B) (hab a b)).left = (lift t u ≫ torConcat).left :=
    (Over.comp_left _ _ _ _ _).symm.trans (congrArg CommaMorphism.left (torCatPt_cast a b t u))
  refine Eq.trans ?_ R1.symm
  refine (congrArg CommaMorphism.left (Category.assoc _ _ (castX K (hab a b) s)).symm).trans ?_
  refine (Over.comp_left _ _ _ _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) (lift_PO_left s _ _) (castX_left (hab a b) s)).trans ?_
  refine (congrArg (fun z => (z ≫ prodApp a b s.unop) ≫
    powRe K s.unop (Fin.cast (congrArg (· + 1) (hab a b).symm)))
    (liftEq (act_comp σ s x t) (act_comp τ s y u) _)).trans ?_
  refine (congrArg (· ≫ powRe K s.unop (Fin.cast (congrArg (· + 1) (hab a b).symm))) L2).trans ?_
  refine L3.trans ?_
  congr 1
  exact liftEq e1.symm e2 _

lemma tXpos_act (a b : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (K.smashPow a).toSO.obj s)
    (y : T ⟶ (K.smashPow b).toSO.obj s) (g : T ⟶ NOver B (a + 1)) (h : T ⟶ NOver B (b + 1)) :
    lift (lift x g ≫ (actPos A a s).act) (lift y h ≫ (actPos A b s).act) ≫ tXpos K a b s =
      lift (lift x y ≫ tXpos K a b s) (lift g h ≫ tGN B (a + 1) (b + 1)) ≫
        (actPos A (a + 1 + b) s).act := by
  refine N_over_ext g fun σ P q t hq => ?_
  refine N_over_ext (q ≫ h) fun τ P' q' u hu => ?_
  have L : ∀ {Q : Over B} (r : Q ⟶ T), r ≫ lift (lift x g ≫ (actPos A a s).act)
      (lift y h ≫ (actPos A b s).act) ≫ tXpos K a b s =
      lift (lift (r ≫ x) (r ≫ g) ≫ (actPos A a s).act) (lift (r ≫ y) (r ≫ h) ≫ (actPos A b s).act) ≫
        tXpos K a b s := fun r => by simp only [comp_lift_assoc]
  have R : ∀ {Q : Over B} (r : Q ⟶ T), r ≫ lift (lift x y ≫ tXpos K a b s) (lift g h ≫ tGN B (a + 1) (b + 1)) ≫
      (actPos A (a + 1 + b) s).act =
      lift (lift (r ≫ x) (r ≫ y) ≫ tXpos K a b s) (lift (r ≫ g) (r ≫ h) ≫ tGN B (a + 1) (b + 1)) ≫
        (actPos A (a + 1 + b) s).act := fun r => by simp only [comp_lift_assoc]
  have hg : (q' ≫ q) ≫ g = (q' ≫ t) ≫ NιOver σ := by rw [Category.assoc, hq, Category.assoc]
  have hh : (q' ≫ q) ≫ h = u ≫ NιOver τ := by rw [Category.assoc, hu]
  have key : (q' ≫ q) ≫ lift (lift x g ≫ (actPos A a s).act) (lift y h ≫ (actPos A b s).act) ≫
      tXpos K a b s = (q' ≫ q) ≫ lift (lift x y ≫ tXpos K a b s) (lift g h ≫ tGN B (a + 1) (b + 1)) ≫
        (actPos A (a + 1 + b) s).act := by
    rw [L, R, hg, hh]
    exact tXpos_act_comp a b s σ τ _ _ _ _
  simpa only [Category.assoc] using key

end blockAct

section assemble

lemma f_tX_natural (i j : ℕ) (hi : 0 < i) (hj : 0 < j) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s')
    (x : T ⟶ (X K i).obj s) (y : T ⟶ (X K j).obj s) :
    lift (x ≫ (X K i).map α) (y ≫ (X K j).map α) ≫ tX K i j s' =
      (lift x y ≫ tX K i j s) ≫ (X K (i + j)).map α := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
  exact tXpos_natural a b α x y

lemma f_tX_act (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (X K i).obj s)
    (y : T ⟶ (X K j).obj s) (g : T ⟶ NOver B i) (h : T ⟶ NOver B j) :
    lift (lift x g ≫ (act A i s).act) (lift y h ≫ (act A j s).act) ≫ tX K i j s =
      lift (lift x y ≫ tX K i j s) (lift g h ≫ tGN B i j) ≫ (act A (i + j) s).act := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
  exact tXpos_act a b s x y g h

lemma f_collapse_left (i j : ℕ) (s : SimplexCategoryᵒᵖ) (hi : 0 < i) (hj : 0 < j)
    (y : T ⟶ (X K j).obj s) :
    lift (toUnit T ≫ pt K i s) y ≫ tX K i j s = toUnit T ≫ pt K (i + j) s := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
  exact tXpos_collapse_left a b s y

lemma f_collapse_right (i j : ℕ) (s : SimplexCategoryᵒᵖ) (hi : 0 < i) (hj : 0 < j)
    (x : T ⟶ (X K i).obj s) :
    lift x (toUnit T ≫ pt K j s) ≫ tX K i j s = toUnit T ≫ pt K (i + j) s := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
  exact tXpos_collapse_right a b s x

lemma f_tX_assoc (i j k : ℕ) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (s : SimplexCategoryᵒᵖ)
    (x : T ⟶ (X K i).obj s) (y : T ⟶ (X K j).obj s) (z : T ⟶ (X K k).obj s) :
    lift (lift x y ≫ tX K i j s) z ≫ tX K (i + j) k s ≫
        eqToHom (congrArg (fun r => (X K r).obj s) (Nat.add_assoc i j k)) =
      lift x (lift y z ≫ tX K j k s) ≫ tX K i (j + k) s := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
  exact tXpos_assoc a b c s x y z

lemma f_sig_tgt (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (X K i).obj s)
    (y : T ⟶ (X K j).obj s) :
    lift (lift x y ≫ tX K i j s) (lift x y ≫ sigN B (K := K) i j s) ≫ (act A (i + j) s).act =
      lift y x ≫ tX K j i s ≫ eqToHom (congrArg (fun r => (X K r).obj s) (Nat.add_comm j i)) := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
  rw [comp_sigN]
  exact sigN_tgt a b s x y (toUnit T)

lemma f_sig_natural (i j : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (X K i).obj s) (y : T ⟶ (X K j).obj s)
    (g : T ⟶ NOver B i) (h : T ⟶ NOver B j) :
    (lift g h ≫ tGN B i j) *
        (lift (lift x g ≫ (act A i s).act) (lift y h ≫ (act A j s).act) ≫ sigN B (K := K) i j s) =
      (lift x y ≫ sigN B (K := K) i j s) *
        (lift h g ≫ tGN B j i ≫ eqToHom (congrArg (NOver B) (Nat.add_comm j i))) := by
  rw [comp_sigN, comp_sigN]
  exact N_swap_natural i j g h _ _

lemma f_sig_sig (i j : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (X K i).obj s) (y : T ⟶ (X K j).obj s) :
    (lift x y ≫ sigN B (K := K) i j s) *
      (lift y x ≫ sigN B (K := K) j i s ≫ eqToHom (congrArg (NOver B) (Nat.add_comm j i))) = 1 := by
  rw [comp_sigN, ← Category.assoc, comp_sigN]
  exact N_swap_swap i j _ _

lemma f_hexagon (i j k : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (X K i).obj s) (y : T ⟶ (X K j).obj s)
    (z : T ⟶ (X K k).obj s) :
    lift (lift x y ≫ tX K i j s) z ≫ sigN B (K := K) (i + j) k s ≫
        eqToHom (congrArg (NOver B) (Nat.add_assoc i j k)) =
      (lift 1 (lift y z ≫ sigN B (K := K) j k s) ≫ tGN B i (j + k)) *
        (lift (lift x z ≫ sigN B (K := K) i k s) 1 ≫ tGN B (i + k) j ≫
          eqToHom (congrArg (NOver B) (rankHex i j k))) := by
  rw [← Category.assoc, comp_sigN, comp_sigN, comp_sigN]
  exact N_swap_hexagon i j k _ _ _

variable (K A) in
/-- The positive-rank data of the `(K^{∧•}, N_•)` system. -/
noncomputable def posData : PosPermData (Over B) where
  X := X K
  G := NOver B
  pt := pt K
  pt_natural i _ _ α := pt_natural i α
  act := act A
  act_natural i _ _ α _ x g := act_natural i α x g
  tX := tX K
  tX_natural i j hi hj _ _ α _ x y := f_tX_natural i j hi hj α x y
  tG := tGN B
  tG_one i j _ _ _ := tGN_one i j
  tG_mul i j _ _ _ g g' h h' := tGN_mul i j g g' h h'
  tX_act i j hi hj s _ x y g h := f_tX_act i j hi hj s x y g h
  collapse_left i j s hi hj _ y := f_collapse_left i j s hi hj y
  collapse_right i j s hi hj _ x := f_collapse_right i j s hi hj x
  tX_assoc i j k hi hj hk s _ x y z := f_tX_assoc i j k hi hj hk s x y z
  tG_assoc i j k _ _ _ _ g h l := tGN_assoc i j k g h l
  sig := sigN B (K := K)
  sig_natural_simp i j _ _ _ _ α _ x y := by rw [comp_sigN, comp_sigN]
  sig_tgt i j hi hj s _ x y := f_sig_tgt i j hi hj s x y
  sig_natural i j _ _ s _ x y g h := f_sig_natural i j s x y g h
  sig_sig i j _ _ s _ x y := f_sig_sig i j s x y
  hexagon i j k _ _ _ s _ x y z := f_hexagon i j k s x y z

end assemble

end NModel

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

open SplitSimplicial

variable (B : Scheme.{0})

lemma NModel.lft_X (K : SplitSimplicial B) (hK : ∀ s, LocallyOfFiniteType (K.p s)) (n : ℕ)
    (s : SimplexCategoryᵒᵖ) : LocallyOfFiniteType ((NModel.X K (n + 1)).obj s).hom :=
  lft_splitStr B _ (lft_smashPow_p B K hK n s.unop)

/-- The `(S, N)` system: the smash powers
`Sⁿ = S^{∧ n}` with the wreath actions of `N_n`, the products `τ`, the block maps and the block
swaps form a graded algebraic permutative category over `B`, with `S⁰ = N_0 = B`. -/
noncomputable def sphereSN : GradedAlgPermCat B :=
  (NModel.posData (sphereSplitS B) (SAct B)).toAlg
    (NModel.lft_X B (sphereSplitS B) (lft_sphereSplitS_p B))

/-- The `(E, N)` system: `Eⁿ = (D¹)^{∧ n}` with
the wreath actions of `N_n`, the products `ε`, the block maps and the block swaps form a graded
algebraic permutative category over `B`, with `E⁰ = N_0 = B`. -/
noncomputable def sphereEN : GradedAlgPermCat B :=
  (NModel.posData (sphereSplitD B 1) (DAct1 B)).toAlg
    (NModel.lft_X B (sphereSplitD B 1) (lft_sphereSplitD_p B 1))

lemma sphereSN_X (n : ℕ) : (sphereSN B).X (n + 1) = ((sphereSplitS B).smashPow n).toSO := rfl

lemma sphereEN_X (n : ℕ) : (sphereEN B).X (n + 1) = ((sphereSplitD B 1).smashPow n).toSO := rfl

lemma sphereSN_G (n : ℕ) : (sphereSN B).G (n + 1) = NOver B (n + 1) := rfl

lemma sphereEN_G (n : ℕ) : (sphereEN B).G (n + 1) = NOver B (n + 1) := rfl

lemma sphereDGL_X' (n : ℕ) : (sphereDGL B).X (n + 1) = (sphereSplitD B (n + 1)).toSO := rfl

end StableAdams.AlgebraicPermutativeCategories
