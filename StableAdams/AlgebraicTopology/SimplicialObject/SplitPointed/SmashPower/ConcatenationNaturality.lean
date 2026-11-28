module

public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashHom
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of smash-power concatenation
-/

universe v u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C]

lemma smashAssocInv_natural {B X' Y' Z' X₂ Y₂ Z₂ : C} {pX : X' ⟶ B} {pY : Y' ⟶ B} {pZ : Z' ⟶ B}
    {pX₂ : X₂ ⟶ B} {pY₂ : Y₂ ⟶ B} {pZ₂ : Z₂ ⟶ B} (f : SplitHom pX pX₂) (g : SplitHom pY pY₂)
    (h : SplitHom pZ pZ₂) :
    smashMap f (smashSplitHom g h) ≫ (smashAssocIso pX₂ pY₂ pZ₂).inv =
      (smashAssocIso pX pY pZ).inv ≫ smashMap (smashSplitHom f g) h := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (smashAssoc_natural f g h).symm

namespace SplitSimplicial

variable {B : C}

/-- The smash powers of a morphism. -/
noncomputable def smashPowHom {K L : SplitSimplicial B} (φ : Hom K L) (n : ℕ) :
    Hom (K.smashPow n) (L.smashPow n) :=
  Nat.rec φ (fun _ ψ => smashHom ψ φ) n

lemma smashPowHom_zero {K L : SplitSimplicial B} (φ : Hom K L) : smashPowHom φ 0 = φ := rfl

lemma smashPowHom_succ {K L : SplitSimplicial B} (φ : Hom K L) (n : ℕ) :
    smashPowHom φ (n + 1) = smashHom (smashPowHom φ n) φ := rfl

/-- Concatenation of smash powers is natural. -/
theorem powHom_natural {K L : SplitSimplicial B} (φ : Hom K L) (i j : ℕ) (s : SimplexCategory) :
    smashMap ((smashPowHom φ i).app s) ((smashPowHom φ j).app s) ≫
        ((powHom L i j).app s).hom =
      ((powHom K i j).app s).hom ≫ ((smashPowHom φ (i + j + 1)).app s).hom := by
  induction j with
  | zero =>
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id]
    exact (Category.id_comp _).symm
  | succ j ih =>
    change smashMap ((smashPowHom φ i).app s) (smashSplitHom ((smashPowHom φ j).app s) (φ.app s)) ≫
        coprod.map (𝟙 B) (assocCInv _ _ _) ≫
          smashMap ((powHom L i j).app s) (SplitHom.id (L.p s)) =
      (coprod.map (𝟙 B) (assocCInv _ _ _) ≫ smashMap ((powHom K i j).app s) (SplitHom.id (K.p s))) ≫
        smashMap ((smashPowHom φ (i + j + 1)).app s) (φ.app s)
    rw [← smashAssocIso_inv_eq, ← smashAssocIso_inv_eq, ← Category.assoc,
      smashAssocInv_natural, Category.assoc, Category.assoc]
    erw [← smashMap_comp, ← smashMap_comp]
    congr 2
    · exact SplitHom.ext ih
    · exact SplitHom.ext (by change (φ.app s).hom ≫ 𝟙 _ = 𝟙 _ ≫ (φ.app s).hom; simp)

/-- The degreewise product of morphisms. -/
noncomputable def prodHom {K L K' L' : SplitSimplicial B} (φ : Hom K K') (ψ : Hom L L') :
    prodSimplicial K L ⟶ prodSimplicial K' L' where
  app s := splitProdMap (φ.app s.unop) (ψ.app s.unop)
  naturality r s α := by
    change splitProdMap (K.map α.unop) (L.map α.unop) ≫ splitProdMap (φ.app _) (ψ.app _) =
      splitProdMap (φ.app _) (ψ.app _) ≫ splitProdMap (K'.map α.unop) (L'.map α.unop)
    apply pullback.hom_ext
    · rw [Category.assoc, splitProdMap_fst, splitProdMap_fst_assoc, Category.assoc,
        splitProdMap_fst, splitProdMap_fst_assoc, φ.naturality]
    · rw [Category.assoc, splitProdMap_snd, splitProdMap_snd_assoc, Category.assoc,
        splitProdMap_snd, splitProdMap_snd_assoc, ψ.naturality]

/-- Multiplicativity: smash powers of a morphism commute with the power products. -/
theorem powProduct_natural {K L : SplitSimplicial B} (φ : Hom K L) (i j : ℕ) :
    prodHom (smashPowHom φ i) (smashPowHom φ j) ≫ powProduct L i j =
      powProduct K i j ≫ (smashPowHom φ (i + j + 1)).toSimplicial := by
  ext s : 2
  change splitProdMap _ _ ≫ smashQ _ _ ≫ ((powHom L i j).app s.unop).hom =
    (smashQ _ _ ≫ ((powHom K i j).app s.unop).hom) ≫ ((smashPowHom φ (i + j + 1)).app s.unop).hom
  refine (Category.assoc _ _ _).symm.trans ?_
  erw [← smashQ_smashMap]
  refine (Category.assoc _ _ _).trans ?_
  erw [powHom_natural φ i j s.unop]
  exact (Category.assoc _ _ _).symm

end SplitSimplicial

end StableAdams.AlgebraicPermutativeCategories
