module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.PositiveRankHom
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.NormalizerModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.Action.ComparisonMapEquivariant
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functoriality of the wreath models; the zigzag functor `E ⟶ S`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  Opposite

namespace StableAdams.AlgebraicPermutativeCategories

open SplitSimplicial

variable {B : Scheme.{0}}

namespace SplitSimplicial

/-- A map of split simplicial schemes as a map of simplicial objects over `B`. -/
noncomputable def Hom.toSO {K L : SplitSimplicial B} (φ : Hom K L) : K.toSO ⟶ L.toSO where
  app s := Over.homMk (φ.app s.unop).hom (SplitHom.comm _)
  naturality _ _ α := by
    ext1
    exact φ.naturality α.unop

@[simp] lemma Hom.toSO_app_left {K L : SplitSimplicial B} (φ : Hom K L) (s : SimplexCategoryᵒᵖ) :
    (φ.toSO.app s).left = (φ.app s.unop).hom := rfl

end SplitSimplicial

namespace NModel

variable {K K' : SplitSimplicial B} {A : SplitAct K (glE B 1) (glM B 1) glE_str glM_str}
  {A' : SplitAct K' (glE B 1) (glM B 1) glE_str glM_str} (φ : SplitSimplicial.Hom K K')

lemma castX_powHom {m m' : ℕ} (h : m = m') (s : SimplexCategoryᵒᵖ) :
    castX K h s ≫ (smashPowHom φ m').toSO.app s = (smashPowHom φ m).toSO.app s ≫ castX K' h s := by
  subst h; simp [castX_refl]

lemma PO_powHom (a b : ℕ) (s : SimplexCategoryᵒᵖ) {T : Over B} (x : T ⟶ (K.smashPow a).toSO.obj s)
    (y : T ⟶ (K.smashPow b).toSO.obj s) :
    (lift x y ≫ PO K a b s) ≫ (smashPowHom φ (a + b + 1)).toSO.app s =
      lift (x ≫ (smashPowHom φ a).toSO.app s) (y ≫ (smashPowHom φ b).toSO.app s) ≫ PO K' a b s := by
  ext1
  rw [Over.comp_left, lift_PO_left, lift_PO_left, Hom.toSO_app_left]
  have h := congrArg (fun f => f.app (op s.unop)) (powProduct_natural φ a b)
  simp only [NatTrans.comp_app] at h
  have e : pullback.lift (x ≫ (smashPowHom φ a).toSO.app s).left (y ≫ (smashPowHom φ b).toSO.app s).left
      ((Over.w _).trans (Over.w _).symm) =
      pullback.lift x.left y.left ((Over.w x).trans (Over.w y).symm) ≫
        splitProdMap ((smashPowHom φ a).app s.unop) ((smashPowHom φ b).app s.unop) := by
    exact (lift_pbMap_gen ((smashPowHom φ a).app s.unop).hom ((smashPowHom φ b).app s.unop).hom (𝟙 B)
      ((Category.comp_id _).trans (SplitHom.comm _).symm) ((Category.comp_id _).trans (SplitHom.comm _).symm) x.left y.left
      ((Over.w x).trans (Over.w y).symm)).symm
  rw [e]
  exact (Category.assoc _ _ _).trans ((congrArg (pullback.lift x.left y.left _ ≫ ·) h.symm).trans
    (Category.assoc _ _ _).symm)


variable (A A') in
lemma act_powHom
    (hφ : ∀ m (s : SimplexCategory), NActPow A m s ≫ ((smashPowHom φ m).app s).hom =
      pullback.map _ _ _ _ ((smashPowHom φ m).app s).hom (𝟙 _) (𝟙 B)
        (by rw [Category.comp_id, SplitHom.comm]) (by rw [Category.comp_id, Category.id_comp]) ≫ NActPow A' m s)
    (m : ℕ) (s : SimplexCategoryᵒᵖ) {T : Over B} (x : T ⟶ (K.smashPow m).toSO.obj s) (g : T ⟶ NOver B (m + 1)) :
    (lift x g ≫ (actPos A m s).act) ≫ (smashPowHom φ m).toSO.app s =
      lift (x ≫ (smashPowHom φ m).toSO.app s) (g ≫ 𝟙 _) ≫ (actPos A' m s).act := by
  ext1
  rw [Over.comp_left, actPos_left, actPos_left, Category.assoc, Hom.toSO_app_left]
  show _ ≫ NActPow A m s.unop ≫ _ = _
  erw [hφ, ← Category.assoc, lift_pbMap_gen]
  rfl

lemma tXpos_powHom (a b : ℕ) (s : SimplexCategoryᵒᵖ) {T : Over B} (x : T ⟶ (K.smashPow a).toSO.obj s)
    (y : T ⟶ (K.smashPow b).toSO.obj s) :
    (lift x y ≫ tXpos K a b s) ≫ (smashPowHom φ (a + 1 + b)).toSO.app s =
      lift (x ≫ (smashPowHom φ a).toSO.app s) (y ≫ (smashPowHom φ b).toSO.app s) ≫ tXpos K' a b s := by
  rw [tXpos, tXpos, Category.assoc, Category.assoc, castX_powHom, ← Category.assoc, ← Category.assoc,
    PO_powHom, Category.assoc]

omit φ in
lemma sigN_powHom (i j : ℕ) (s : SimplexCategoryᵒᵖ) {T : Over B} (x : T ⟶ (X K i).obj s) (y : T ⟶ (X K j).obj s)
    (x' : T ⟶ (X K' i).obj s) (y' : T ⟶ (X K' j).obj s) :
    (lift x y ≫ sigN B (K := K) i j s) ≫ 𝟙 _ = lift x' y' ≫ sigN B (K := K') i j s := by
  rw [Category.comp_id, comp_sigN, comp_sigN]

variable (A A')

/-- The positive-rank map of wreath models induced by `φ`. -/
noncomputable def posHom
    (hφ : ∀ m (s : SimplexCategory), NActPow A m s ≫ ((smashPowHom φ m).app s).hom =
      pullback.map _ _ _ _ ((smashPowHom φ m).app s).hom (𝟙 _) (𝟙 B)
        (by rw [Category.comp_id, SplitHom.comm]) (by rw [Category.comp_id, Category.id_comp]) ≫ NActPow A' m s) :
    PosPermData.PosHom (posData K A) (posData K' A') where
  fX i hi := match i, hi with
    | m + 1, _ => (smashPowHom φ m).toSO
  fG _ _ := 𝟙 _
  fG_one _ _ _ := Category.comp_id _
  fG_mul _ _ _ g h := by
    show (g * h) ≫ 𝟙 (NOver B _) = (g ≫ 𝟙 _) * (h ≫ 𝟙 _)
    erw [Category.comp_id, Category.comp_id, Category.comp_id]
  pt i hi s := by
    match i, hi with
    | m + 1, _ =>
      ext1
      show coprod.inl ≫ ((smashPowHom φ m).app s.unop).hom = coprod.inl
      exact SplitHom.base _
  act i hi s _ x g := by
    match i, hi with
    | m + 1, _ => exact act_powHom A A' φ hφ m s x g
  tX i j hi hj s _ x y := by
    match i, j, hi, hj with
    | a + 1, b + 1, _, _ => exact tXpos_powHom φ a b s x y
  tG i j _ _ _ g h := by
    show (lift g h ≫ tGN B i j) ≫ 𝟙 _ = lift (g ≫ 𝟙 _) (h ≫ 𝟙 _) ≫ tGN B i j
    simp only [Category.comp_id]
  sig i j _ _ s _ x y := sigN_powHom i j s x y _ _

end NModel

/-- The zigzag leg `z^n : E^n ⟶ S^n` as a functor of graded permutative categories
`(Eʲ, Nⱼ) ⟶ (Sʲ, Nⱼ)`, compatible with the strict tensors and symmetries. -/
noncomputable def sphereZHom (B : Scheme.{0}) :
    GradedPermCat.Hom (sphereEN B).toGradedPermCat (sphereSN B).toGradedPermCat :=
  (NModel.posHom (DAct1 B) (SAct B) (zHom B) fun m s => zPow_equivariant B m s).toHom

end StableAdams.AlgebraicPermutativeCategories
