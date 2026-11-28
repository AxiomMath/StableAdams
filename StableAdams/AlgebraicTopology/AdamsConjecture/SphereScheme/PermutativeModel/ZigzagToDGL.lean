module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.NormalizerModelFunctor
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ConeProduct.IteratedMultiplicativity
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ConeProduct.IteratedEquivariance
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The zigzag functor `(E, N) ⟶ (D, GL)`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  Opposite

namespace StableAdams.AlgebraicPermutativeCategories

open SplitSimplicial

variable (B : Scheme.{0})

namespace ZigzagD

variable {B} {T : Over B}

lemma PO_iterTau (a b : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ ((sphereSplitD B 1).smashPow a).toSO.obj s)
    (y : T ⟶ ((sphereSplitD B 1).smashPow b).toSO.obj s) :
    (lift x y ≫ NModel.PO (sphereSplitD B 1) a b s).left ≫ ((iterTau B (a + b + 1)).app s.unop).hom =
      (lift (x ≫ (iterTau B a).toSO.app s) (y ≫ (iterTau B b).toSO.app s) ≫ DModel.tX B (a + 1) (b + 1) s).left ≫
        permApp (catEquiv a b) s.unop := by
  have hcd : x.left ≫ splitStr (((sphereSplitD B 1).smashPow a).p s.unop) =
      y.left ≫ splitStr (((sphereSplitD B 1).smashPow b).p s.unop) := (Over.w x).trans (Over.w y).symm
  have key := iterTau_mult_pt (B := B) (s := s.unop) x.left y.left hcd
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((iterTau B a).app s.unop).comm).trans
      (hcd.trans (congrArg (_ ≫ ·) ((iterTau B b).app s.unop).comm.symm)) |>.trans (Category.assoc _ _ _).symm))
  rw [NModel.lift_PO_left, DModel.lift_tX_left]
  simp only [Over.comp_left, Hom.toSO_app_left, DModel.tXO]
  exact (Category.assoc _ _ _).trans (key.symm.trans
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm))

lemma PO_cast_iterTau (a b m : ℕ) (h : a + b + 1 = m) (s : SimplexCategoryᵒᵖ)
    (x : T ⟶ ((sphereSplitD B 1).smashPow a).toSO.obj s) (y : T ⟶ ((sphereSplitD B 1).smashPow b).toSO.obj s) :
    (lift x y ≫ NModel.PO (sphereSplitD B 1) a b s ≫ NModel.castX (sphereSplitD B 1) h s) ≫ (iterTau B m).toSO.app s =
      (lift (x ≫ (iterTau B a).toSO.app s) (y ≫ (iterTau B b).toSO.app s) ≫ DModel.tX B (a + 1) (b + 1) s) ≫
        eqToHom (congrArg (fun r => (DModel.X B r).obj s) (by omega : a + 1 + (b + 1) = m + 1)) := by
  subst h
  rw [NModel.castX_refl, Category.comp_id]
  ext1
  rw [Over.comp_left, Hom.toSO_app_left]
  exact (PO_iterTau a b s x y).trans ((Over.comp_left _ _ ((DModel.X B (a + b + 1 + 1)).obj s) _ _).trans
    (congrArg (_ ≫ ·) (DModel.eqToHom_X_left (B := B) (by omega : a + 1 + (b + 1) = a + b + 1 + 1) s))).symm

lemma tXpos_iterTau (a b : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ ((sphereSplitD B 1).smashPow a).toSO.obj s)
    (y : T ⟶ ((sphereSplitD B 1).smashPow b).toSO.obj s) :
    (lift x y ≫ NModel.tXpos (sphereSplitD B 1) a b s) ≫ (iterTau B (a + 1 + b)).toSO.app s =
      lift (x ≫ (iterTau B a).toSO.app s) (y ≫ (iterTau B b).toSO.app s) ≫ DModel.tX B (a + 1) (b + 1) s := by
  have := PO_cast_iterTau a b (a + 1 + b) (NModel.hab a b) s x y
  rw [eqToHom_refl, Category.comp_id] at this
  exact this

lemma act_iterTau (m : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ ((sphereSplitD B 1).smashPow m).toSO.obj s)
    (g : T ⟶ NOver B (m + 1)) :
    (lift x g ≫ (NModel.actPos (DAct1 B) m s).act) ≫ (iterTau B m).toSO.app s =
      lift (x ≫ (iterTau B m).toSO.app s) (g ≫ monoInc) ≫ (DModel.act B (m + 1) s).act := by
  ext1
  rw [Over.comp_left, NModel.actPos_left, DModel.act_left, Category.assoc, Hom.toSO_app_left]
  show _ ≫ NActPow (DAct1 B) m s.unop ≫ _ = _
  erw [iterTau_equivariant, ← Category.assoc, lift_pbMap_gen]
  erw [NActD, ← Category.assoc, lift_pbMap_gen]
  rfl

lemma sig_iterTau (i j : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (NModel.X (sphereSplitD B 1) i).obj s)
    (y : T ⟶ (NModel.X (sphereSplitD B 1) j).obj s) (x' : T ⟶ (DModel.X B i).obj s) (y' : T ⟶ (DModel.X B j).obj s) :
    (lift x y ≫ NModel.sigN B (K := sphereSplitD B 1) i j s) ≫ monoInc = lift x' y' ≫ DModel.sig B i j s := by
  rw [NModel.comp_sigN, NModel.comp_permPtN_monoInc, DModel.comp_sig]

end ZigzagD

/-- The positive-rank data of the zigzag leg `E ⟶ D`. -/
noncomputable def zigzagDPosHom :
    PosPermData.PosHom (NModel.posData (sphereSplitD B 1) (DAct1 B)) (DModel.posData B) where
  fX i hi := match i, hi with
    | m + 1, _ => (iterTau B m).toSO
  fG i hi := match i, hi with
    | m + 1, _ => monoInc
  fG_one i hi _ := match i, hi with
    | _ + 1, _ => one_comp_monoInc
  fG_mul i hi _ g h := match i, hi with
    | _ + 1, _ => NModel.mul_monoInc g h
  pt i hi s := by
    match i, hi with
    | m + 1, _ =>
      ext1
      show coprod.inl ≫ ((iterTau B m).app s.unop).hom = coprod.inl
      exact SplitHom.base _
  act i hi s _ x g := by
    match i, hi with
    | m + 1, _ => exact ZigzagD.act_iterTau m s x g
  tX i j hi hj s _ x y := by
    match i, j, hi, hj with
    | a + 1, b + 1, _, _ => exact ZigzagD.tXpos_iterTau a b s x y
  tG i j hi hj _ g h := by
    match i, j, hi, hj with
    | a + 1, b + 1, _, _ => exact NModel.tGN_monoInc g h
  sig i j hi hj s _ x y := by
    match i, j, hi, hj with
    | a + 1, b + 1, _, _ => exact ZigzagD.sig_iterTau (a + 1) (b + 1) s x y _ _

/-- The zigzag leg `τ̃ : Eⁿ ⟶ Dⁿ` with `N_n ⟶ GL_n` as a functor of graded permutative categories
`(Eʲ, Nⱼ) ⟶ (Dʲ, GLⱼ)`, compatible with the strict tensors and symmetries. -/
noncomputable def sphereTauHom :
    GradedPermCat.Hom (sphereEN B).toGradedPermCat (sphereDGL B).toGradedPermCat :=
  (zigzagDPosHom B).toHom

end StableAdams.AlgebraicPermutativeCategories
