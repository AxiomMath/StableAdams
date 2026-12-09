module

public import StableAdams.CategoryTheory.Extensive.SplitPointed.SmashAssociator
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplicial smash products, associators and smash powers
-/

universe v u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C]

namespace SplitSimplicial

variable {B : C}

/-- Morphisms of split simplicial objects: degreewise pointed `B`-maps commuting with operators. -/
@[ext]
structure Hom (K L : SplitSimplicial B) where
  /-- The degreewise pointed maps. -/
  app : ∀ s, SplitHom (K.p s) (L.p s)
  naturality : ∀ {r s : SimplexCategory} (α : r ⟶ s),
    (K.map α).hom ≫ (app r).hom = (app s).hom ≫ (L.map α).hom

/-- The underlying map of simplicial objects. -/
noncomputable def Hom.toSimplicial {K L : SplitSimplicial B} (φ : Hom K L) :
    K.toSimplicial ⟶ L.toSimplicial where
  app s := (φ.app s.unop).hom
  naturality _ _ α := (φ.naturality α.unop)

/-- The degreewise fiber product `K ×_B L`. -/
noncomputable def prodSimplicial (K L : SplitSimplicial B) : SimplicialObject C where
  obj s := splitProd (K.p s.unop) (L.p s.unop)
  map α := splitProdMap (K.map α.unop) (L.map α.unop)
  map_id s := by
    apply pullback.hom_ext
    · rw [splitProdMap_fst, unop_id, K.map_id, Category.comp_id, Category.id_comp]
    · rw [splitProdMap_snd, unop_id, L.map_id, Category.comp_id, Category.id_comp]
  map_comp α β := by
    apply pullback.hom_ext
    · rw [splitProdMap_fst, Category.assoc, splitProdMap_fst, splitProdMap_fst_assoc, unop_comp,
        K.map_comp]
    · rw [splitProdMap_snd, Category.assoc, splitProdMap_snd, splitProdMap_snd_assoc, unop_comp,
        L.map_comp]

/-- The degreewise smash quotient `K ×_B L ⟶ K ∧_B L`, a simplicial morphism. -/
noncomputable def smashQuot (K L : SplitSimplicial B) :
    prodSimplicial K L ⟶ (K.smash L).toSimplicial where
  app s := smashQ (K.p s.unop) (L.p s.unop)
  naturality _ _ α := (smashQ_smashMap (K.map α.unop) (L.map α.unop)).symm

/-- The smash of morphisms of split simplicial objects. -/
noncomputable def smashHom {K L K' L' : SplitSimplicial B} (φ : Hom K K') (ψ : Hom L L') :
    Hom (K.smash L) (K'.smash L') where
  app s := smashSplitHom (φ.app s) (ψ.app s)
  naturality α := by
    change smashMap (K.map α) (L.map α) ≫ smashMap (φ.app _) (ψ.app _) =
      smashMap (φ.app _) (ψ.app _) ≫ smashMap (K'.map α) (L'.map α)
    rw [← smashMap_comp, ← smashMap_comp]
    congr 1
    · exact SplitHom.ext (φ.naturality α)
    · exact SplitHom.ext (ψ.naturality α)

/-- The identity morphism. -/
noncomputable def Hom.id (K : SplitSimplicial B) : Hom K K where
  app s := SplitHom.id (K.p s)
  naturality α := by
    change (K.map α).hom ≫ 𝟙 _ = 𝟙 _ ≫ (K.map α).hom
    rw [Category.comp_id, Category.id_comp]

/-- Composition of morphisms. -/
noncomputable def Hom.comp {K L M : SplitSimplicial B} (φ : Hom K L) (ψ : Hom L M) : Hom K M where
  app s := (φ.app s).comp (ψ.app s)
  naturality α := by
    change (K.map α).hom ≫ (φ.app _).hom ≫ (ψ.app _).hom = ((φ.app _).hom ≫ (ψ.app _).hom) ≫ _
    rw [← Category.assoc, φ.naturality, Category.assoc, ψ.naturality, Category.assoc]

lemma smashAssocIso_inv_eq {X' Y' Z' : C} (pX : X' ⟶ B) (pY : Y' ⟶ B) (pZ : Z' ⟶ B) :
    (smashAssocIso pX pY pZ).inv = coprod.map (𝟙 B) (assocCInv pX pY pZ) := by
  apply coprod.hom_ext
  · change coprod.inl ≫ coprod.desc _ _ = _
    rw [coprod.inl_desc, coprod.inl_map, Category.id_comp]
  · change coprod.inr ≫ coprod.desc _ _ = _
    rw [coprod.inr_desc, coprod.inr_map]

/-- The inverse associator. -/
noncomputable def assocInvHom (K L M : SplitSimplicial B) :
    Hom (K.smash (L.smash M)) ((K.smash L).smash M) where
  app s := complHom (assocCInv (K.p s) (L.p s) (M.p s)) (by
    change assocCInv _ _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ K.p s =
      pullback.fst _ _ ≫ K.p s
    rw [assocCInv, pullback.lift_fst_assoc, pullback.lift_fst_assoc])
  naturality α := by
    change smashMap (K.map α) (smashSplitHom (L.map α) (M.map α)) ≫
        coprod.map (𝟙 B) (assocCInv _ _ _) =
      coprod.map (𝟙 B) (assocCInv _ _ _) ≫ smashMap (smashSplitHom (K.map α) (L.map α)) (M.map α)
    have h := smashAssoc_natural (K.map α) (L.map α) (M.map α)
    rw [← smashAssocIso_inv_eq, ← smashAssocIso_inv_eq, Iso.comp_inv_eq, Category.assoc,
      Iso.eq_inv_comp]
    exact h.symm

/-- The concatenation `K^{∧(i+1)} ∧ K^{∧(j+1)} ⟶ K^{∧(i+j+2)}` of smash powers. -/
noncomputable def powHom (K : SplitSimplicial B) (i : ℕ) (j : ℕ) :
    Hom ((K.smashPow i).smash (K.smashPow j)) (K.smashPow (i + j + 1)) :=
  match j with
  | 0 => Hom.id ((K.smashPow i).smash K)
  | j + 1 => (assocInvHom (K.smashPow i) (K.smashPow j) K).comp
      (smashHom (powHom K i j) (Hom.id K))

/-- The product of smash powers `K^{∧(i+1)} ×_B K^{∧(j+1)} ⟶ K^{∧(i+j+2)}`: the smash quotient
followed by factor concatenation. -/
noncomputable def powProduct (K : SplitSimplicial B) (i j : ℕ) :
    prodSimplicial (K.smashPow i) (K.smashPow j) ⟶ (K.smashPow (i + j + 1)).toSimplicial :=
  smashQuot (K.smashPow i) (K.smashPow j) ≫ (powHom K i j).toSimplicial

end SplitSimplicial

end StableAdams.AlgebraicPermutativeCategories
