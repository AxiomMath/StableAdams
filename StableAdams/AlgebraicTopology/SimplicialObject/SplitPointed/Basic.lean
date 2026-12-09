module

public import StableAdams.CategoryTheory.Extensive.SplitPointed.SmashMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.IntervalCone
public import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Split pointed simplicial objects and their degreewise smash
-/

universe v u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C]

lemma smashQ_str {B X' Y' : C} (pX : X' ⟶ B) (pY : Y' ⟶ B) :
    smashQ pX pY ≫ splitStr (pullback.fst pX pY ≫ pX) = prodToBase pX pY := by
  apply BinaryCofan.IsColimit.hom_ext (pbLIsColimit (splitStr pX) (splitStr pY))
  · change pbL₁ _ _ ≫ _ = pbL₁ _ _ ≫ _
    rw [← Category.assoc, pbL₁_smashQ]
    simp only [Category.assoc, inl_splitStr, Category.comp_id]
  · change pbL₂ _ _ ≫ _ = pbL₂ _ _ ≫ _
    rw [← Category.assoc, pbL₂_smashQ]
    apply BinaryCofan.IsColimit.hom_ext (pbRIsColimit (splitStr pY) (coprod.inr ≫ splitStr pX))
    · change pbR₁ _ _ ≫ _ = pbR₁ _ _ ≫ _
      rw [← Category.assoc, pbR₁_smashQInner]
      simp only [Category.assoc, inl_splitStr, Category.comp_id]
    · change pbR₂ _ _ ≫ _ = pbR₂ _ _ ≫ _
      rw [← Category.assoc, pbR₂_smashQInner]
      simp [pieceMap, prodToBase]

lemma smashMap_str {B X₁ Y₁ X₂ Y₂ : C} {p₁ : X₁ ⟶ B} {q₁ : Y₁ ⟶ B} {p₂ : X₂ ⟶ B}
    {q₂ : Y₂ ⟶ B} (f : SplitHom p₁ p₂) (g : SplitHom q₁ q₂) :
    smashMap f g ≫ splitStr (pullback.fst p₂ q₂ ≫ p₂) = splitStr (pullback.fst p₁ q₁ ≫ p₁) := by
  apply coprod.hom_ext
  · rw [← Category.assoc, smashMap_inl, inl_splitStr, inl_splitStr]
  · rw [smashMap, coprod.inr_desc_assoc, Category.assoc, Category.assoc, smashQ_str, inr_splitStr]
    simp [prodToBase, smashSec]

/-- A simplicial object whose degree-`s` term is split as `B ⨿ K'_s`, with pointed `B`-maps as
simplicial operators. Operators may send parts of the complements to the basepoint. -/
structure SplitSimplicial (B : C) where
  /-- The degreewise complementary summand. -/
  obj' : SimplexCategory → C
  /-- Its structure map. -/
  p : ∀ s, obj' s ⟶ B
  /-- The simplicial operators. -/
  map : ∀ {r s : SimplexCategory} (_ : r ⟶ s), SplitHom (p s) (p r)
  map_id : ∀ s, (map (𝟙 s)).hom = 𝟙 _
  map_comp : ∀ {q r s : SimplexCategory} (α : q ⟶ r) (β : r ⟶ s),
    (map (α ≫ β)).hom = (map β).hom ≫ (map α).hom

namespace SplitSimplicial

variable {B : C} (K L : SplitSimplicial B)

/-- The underlying simplicial object `s ↦ B ⨿ K'_s`. -/
noncomputable def toSimplicial : SimplicialObject C where
  obj s := B ⨿ K.obj' s.unop
  map α := (K.map α.unop).hom
  map_id _ := K.map_id _
  map_comp α β := K.map_comp β.unop α.unop

/-- The basepoint section `B ⟶ K`. -/
noncomputable def base : (Functor.const SimplexCategoryᵒᵖ).obj B ⟶ K.toSimplicial where
  app _ := coprod.inl
  naturality _ _ α := by
    change 𝟙 B ≫ coprod.inl = coprod.inl ≫ (K.map α.unop).hom
    rw [Category.id_comp, SplitHom.base]

/-- The structure map `K ⟶ B`. -/
noncomputable def str : K.toSimplicial ⟶ (Functor.const SimplexCategoryᵒᵖ).obj B where
  app s := splitStr (K.p s.unop)
  naturality s t α := by
    change (K.map α.unop).hom ≫ splitStr (K.p t.unop) = splitStr (K.p s.unop) ≫ 𝟙 B
    rw [Category.comp_id, SplitHom.comm]

omit [HasPullbacks C] in
lemma map_eq_id (s : SimplexCategory) : K.map (𝟙 s) = SplitHom.id (K.p s) :=
  SplitHom.ext (K.map_id s)

omit [HasPullbacks C] in
lemma map_eq_comp {q r s : SimplexCategory} (α : q ⟶ r) (β : r ⟶ s) :
    K.map (α ≫ β) = (K.map β).comp (K.map α) :=
  SplitHom.ext (K.map_comp α β)

/-- The degreewise represented smash `K ∧_B L`, with `(K ∧ L)'_s = K'_s ×_B L'_s`. -/
noncomputable def smash : SplitSimplicial B where
  obj' s := pullback (K.p s) (L.p s)
  p s := pullback.fst _ _ ≫ K.p s
  map α := { hom := smashMap (K.map α) (L.map α)
             base := smashMap_inl _ _
             comm := smashMap_str _ _ }
  map_id s := by
    change smashMap (K.map (𝟙 s)) (L.map (𝟙 s)) = 𝟙 _
    rw [map_eq_id, map_eq_id, smashMap_id]
  map_comp α β := by
    change smashMap (K.map (α ≫ β)) (L.map (α ≫ β)) =
      smashMap (K.map β) (L.map β) ≫ smashMap (K.map α) (L.map α)
    rw [map_eq_comp, map_eq_comp, smashMap_comp]

lemma smash_obj (s : SimplexCategoryᵒᵖ) :
    (K.smash L).toSimplicial.obj s = (B ⨿ pullback (K.p s.unop) (L.p s.unop)) := rfl

/-- The `(n+1)`-fold smash power, left-nested: `K^{∧ (n+1)} = K^{∧ n} ∧ K`. -/
noncomputable def smashPow (n : ℕ) : SplitSimplicial B :=
  Nat.rec K (fun _ P => P.smash K) n

@[simp] lemma smashPow_zero : K.smashPow 0 = K := rfl

lemma smashPow_succ (n : ℕ) : K.smashPow (n + 1) = (K.smashPow n).smash K := rfl

end SplitSimplicial

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {B U V : AlgebraicGeometry.Scheme.{u}} (pU : U ⟶ B) (pV : V ⟶ B) (f : U ⟶ V)
  (hf : f ≫ pV = pU)

open AlgebraicGeometry

lemma coneStrApp_eq_splitStr (s : SimplexCategory) :
    coneStrApp pU pV s = splitStr (coprod.desc pV (Sigma.desc fun _ : Mixed s => pU)) := rfl

include hf in
lemma coneMap_coneStrApp {r s : SimplexCategory} (α : r ⟶ s) :
    coneMap pU f α ≫ coneStrApp pU pV r = coneStrApp pU pV s :=
  ((coneStr pU pV f hf).naturality α.op).trans (Category.comp_id _)

include hf in
/-- The interval cone `C(f)` as a split pointed simplicial `B`-scheme with complements
`C(f)'_s = V ⨿ ∐_{mixed a} U`. -/
noncomputable def coneSplit : SplitSimplicial B where
  obj' s := V ⨿ ∐ fun _ : Mixed s => U
  p s := coprod.desc pV (Sigma.desc fun _ : Mixed s => pU)
  map α := { hom := coneMap pU f α
             base := inl_coneMap pU f α
             comm := coneMap_coneStrApp pU pV f hf α }
  map_id s := (intervalCone pU pV f hf).map_id (op s)
  map_comp α β := (intervalCone pU pV f hf).map_comp β.op α.op

lemma coneSplit_toSimplicial : (coneSplit pU pV f hf).toSimplicial = intervalCone pU pV f hf :=
  rfl

end StableAdams.AlgebraicPermutativeCategories
