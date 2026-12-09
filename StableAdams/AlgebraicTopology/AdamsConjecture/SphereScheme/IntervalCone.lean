module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Explicit simplicial interval cones of scheme maps

In simplicial degree `s` the cone is the coproduct over all monotone `a : [s] → [1]`, with
summand `B` for the constant-zero label, `V` for the constant-one label and `U` for every
mixed label.  We present it as `B ⨿ (V ⨿ ∐_{a mixed} U)`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

/-- `a` is the constant-zero label. -/
def IsConst0 {s : SimplexCategory} (a : s ⟶ ⦋1⦌) : Prop := ∀ i, a.toOrderHom i = 0
/-- `a` is the constant-one label. -/
def IsConst1 {s : SimplexCategory} (a : s ⟶ ⦋1⦌) : Prop := ∀ i, a.toOrderHom i = 1

/-- The mixed (nonconstant) labels `[s] ↠ [1]`. -/
abbrev Mixed (s : SimplexCategory) : Type := {a : s ⟶ ⦋1⦌ // ¬ IsConst0 a ∧ ¬ IsConst1 a}

lemma IsConst0.comp {r s : SimplexCategory} (α : r ⟶ s) {a : s ⟶ ⦋1⦌} (h : IsConst0 a) :
    IsConst0 (α ≫ a) := fun i => by
  rw [SimplexCategory.comp_toOrderHom]; exact h _

lemma IsConst1.comp {r s : SimplexCategory} (α : r ⟶ s) {a : s ⟶ ⦋1⦌} (h : IsConst1 a) :
    IsConst1 (α ≫ a) := fun i => by
  rw [SimplexCategory.comp_toOrderHom]; exact h _

lemma not_isConst0_of_isConst1 {s : SimplexCategory} {a : s ⟶ ⦋1⦌} (h : IsConst1 a) :
    ¬ IsConst0 a := fun h0 => by
  have := (h0 0).symm.trans (h 0); exact absurd this (by decide)

variable {B U V : Scheme.{u}} (pU : U ⟶ B) (pV : V ⟶ B) (f : U ⟶ V)

/-- The degree-`s` cone scheme `B ⨿ (V ⨿ ∐_{mixed a} U)`. -/
noncomputable abbrev coneObj (B U V : Scheme.{u}) (s : SimplexCategory) : Scheme.{u} :=
  B ⨿ (V ⨿ ∐ fun _ : Mixed s => U)

open Classical in
/-- The component map on a `U`-summand whose restricted label is `b`. -/
noncomputable def coneLabelMap {r : SimplexCategory} (b : r ⟶ ⦋1⦌) : U ⟶ coneObj B U V r :=
  if h0 : IsConst0 b then pU ≫ coprod.inl
  else if h1 : IsConst1 b then f ≫ coprod.inl ≫ coprod.inr
  else Sigma.ι (fun _ : Mixed r => U) ⟨b, h0, h1⟩ ≫ coprod.inr ≫ coprod.inr

/-- The simplicial operator `C(f)(α) : C(f)_s ⟶ C(f)_r`. -/
noncomputable def coneMap {r s : SimplexCategory} (α : r ⟶ s) :
    coneObj B U V s ⟶ coneObj B U V r :=
  coprod.desc coprod.inl (coprod.desc (coprod.inl ≫ coprod.inr)
    (Sigma.desc fun a => coneLabelMap pU f (α ≫ a.1)))

@[reassoc (attr := simp)]
lemma inl_coneMap {r s : SimplexCategory} (α : r ⟶ s) :
    coprod.inl ≫ coneMap pU f α = (coprod.inl : B ⟶ coneObj B U V r) :=
  coprod.inl_desc _ _

@[reassoc (attr := simp)]
lemma inr_inl_coneMap {r s : SimplexCategory} (α : r ⟶ s) :
    coprod.inl ≫ coprod.inr ≫ coneMap pU f α =
      (coprod.inl ≫ coprod.inr : V ⟶ coneObj B U V r) := by
  rw [coneMap, coprod.inr_desc, coprod.inl_desc]

@[reassoc (attr := simp)]
lemma ι_inr_inr_coneMap {r s : SimplexCategory} (α : r ⟶ s) (a : Mixed s) :
    Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr ≫ coprod.inr ≫ coneMap pU f α =
      coneLabelMap pU f (α ≫ a.1) := by
  rw [coneMap, coprod.inr_desc, coprod.inr_desc, Sigma.ι_desc]

variable (hf : f ≫ pV = pU)

include hf in
lemma coneLabelMap_comp {q r : SimplexCategory} (β : q ⟶ r) (b : r ⟶ ⦋1⦌) :
    coneLabelMap pU f (β ≫ b) = coneLabelMap pU f b ≫ coneMap pU f β := by
  classical
  unfold coneLabelMap
  by_cases h0 : IsConst0 b
  · rw [dite_eq_left (h0.comp β), dite_eq_left h0, Category.assoc, inl_coneMap]
  by_cases h1 : IsConst1 b
  · rw [dite_eq_right (not_isConst0_of_isConst1 (h1.comp β)), dite_eq_left (h1.comp β), dite_eq_right h0,
      dite_eq_left h1, Category.assoc, Category.assoc, inr_inl_coneMap]
  rw [dite_eq_right h0, dite_eq_right h1, Category.assoc, Category.assoc, ι_inr_inr_coneMap]
  rfl

omit hf in
lemma coneLabelMap_id_of_mixed {s : SimplexCategory} (a : Mixed s) :
    coneLabelMap pU f a.1 = Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr ≫ coprod.inr := by
  classical
  unfold coneLabelMap
  rw [dite_eq_right a.2.1, dite_eq_right a.2.2]

/-- The simplicial interval cone `C(f)`. -/
noncomputable def intervalCone : SimplicialObject Scheme.{u} where
  obj s := coneObj B U V s.unop
  map α := coneMap pU f α.unop
  map_id s := by
    apply coprod.hom_ext
    · rw [inl_coneMap, Category.comp_id]
    apply coprod.hom_ext
    · rw [inr_inl_coneMap, Category.comp_id]
    refine Sigma.hom_ext _ _ fun a => ?_
    rw [unop_id, ι_inr_inr_coneMap, Category.id_comp, coneLabelMap_id_of_mixed, Category.comp_id]
  map_comp α β := by
    apply coprod.hom_ext
    · rw [inl_coneMap, inl_coneMap_assoc, inl_coneMap]
    apply coprod.hom_ext
    · rw [inr_inl_coneMap, inr_inl_coneMap_assoc, inr_inl_coneMap]
    refine Sigma.hom_ext _ _ fun a => ?_
    rw [unop_comp, ι_inr_inr_coneMap, ι_inr_inr_coneMap_assoc, Category.assoc]
    exact coneLabelMap_comp pU pV f hf β.unop _

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {B U V : Scheme.{u}} (pU : U ⟶ B) (pV : V ⟶ B) (f : U ⟶ V) (hf : f ≫ pV = pU)

/-- The structure map `C(f) ⟶ B`. -/
noncomputable def coneStrApp (s : SimplexCategory) : coneObj B U V s ⟶ B :=
  coprod.desc (𝟙 B) (coprod.desc pV (Sigma.desc fun _ => pU))

include hf in
lemma coneLabelMap_str {r : SimplexCategory} (b : r ⟶ ⦋1⦌) :
    coneLabelMap pU f b ≫ coneStrApp pU pV r = pU := by
  classical
  unfold coneLabelMap coneStrApp
  split_ifs
  · rw [Category.assoc, coprod.inl_desc, Category.comp_id]
  · rw [Category.assoc, Category.assoc, coprod.inr_desc, coprod.inl_desc, hf]
  · rw [Category.assoc, Category.assoc, coprod.inr_desc, coprod.inr_desc, Sigma.ι_desc]

/-- The structure map of the pointed simplicial `B`-scheme `C(f)`. -/
noncomputable def coneStr : intervalCone pU pV f hf ⟶ (Functor.const SimplexCategoryᵒᵖ).obj B where
  app s := coneStrApp pU pV s.unop
  naturality s t α := by
    change coneMap pU f α.unop ≫ coneStrApp pU pV t.unop = coneStrApp pU pV s.unop ≫ 𝟙 B
    rw [Category.comp_id]
    apply coprod.hom_ext
    · rw [inl_coneMap_assoc, coneStrApp, coneStrApp, coprod.inl_desc, coprod.inl_desc]
    apply coprod.hom_ext
    · rw [inr_inl_coneMap_assoc, coneStrApp, coneStrApp, coprod.inr_desc, coprod.inr_desc,
        coprod.inl_desc, coprod.inl_desc]
    refine Sigma.hom_ext _ _ fun a => ?_
    rw [ι_inr_inr_coneMap_assoc, coneLabelMap_str pU pV f hf, coneStrApp, coprod.inr_desc,
      coprod.inr_desc, Sigma.ι_desc]

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {B U V U' V' : Scheme.{u}} (pU : U ⟶ B) (pV : V ⟶ B) (f : U ⟶ V) (hf : f ≫ pV = pU)
  (pU' : U' ⟶ B) (pV' : V' ⟶ B) (f' : U' ⟶ V') (hf' : f' ≫ pV' = pU')
  (g : U ⟶ U') (h : V ⟶ V')

/-- The degreewise map induced by a square: identity on `B`, `h` on `V`, `g` on `U`. -/
noncomputable def coneHomApp (s : SimplexCategory) : coneObj B U V s ⟶ coneObj B U' V' s :=
  coprod.desc coprod.inl (coprod.desc (h ≫ coprod.inl ≫ coprod.inr)
    (Sigma.desc fun a => g ≫ Sigma.ι (fun _ : Mixed s => U') a ≫ coprod.inr ≫ coprod.inr))

lemma coneLabelMap_coneHomApp (hsq : f ≫ h = g ≫ f') (hg : g ≫ pU' = pU) {r : SimplexCategory}
    (b : r ⟶ ⦋1⦌) :
    coneLabelMap pU f b ≫ coneHomApp g h r = g ≫ coneLabelMap pU' f' b := by
  classical
  unfold coneLabelMap coneHomApp
  split_ifs
  · rw [Category.assoc, coprod.inl_desc, ← Category.assoc, hg]
  · rw [Category.assoc, Category.assoc, coprod.inr_desc, coprod.inl_desc, ← Category.assoc, hsq,
      Category.assoc]
  · rw [Category.assoc, Category.assoc, coprod.inr_desc, coprod.inr_desc, Sigma.ι_desc]

/-- Functoriality: a commutative square of
`B`-morphisms induces a pointed simplicial map of cones. -/
noncomputable def coneHom (hsq : f ≫ h = g ≫ f') (hg : g ≫ pU' = pU) :
    intervalCone pU pV f hf ⟶ intervalCone pU' pV' f' hf' where
  app s := coneHomApp g h s.unop
  naturality s t α := by
    change coneMap pU f α.unop ≫ coneHomApp g h t.unop = coneHomApp g h s.unop ≫ coneMap pU' f' α.unop
    apply coprod.hom_ext
    · rw [inl_coneMap_assoc, coneHomApp, coneHomApp, coprod.inl_desc, coprod.inl_desc_assoc,
        inl_coneMap]
    apply coprod.hom_ext
    · rw [inr_inl_coneMap_assoc, coneHomApp, coneHomApp, coprod.inr_desc, coprod.inl_desc,
        coprod.inr_desc_assoc, coprod.inl_desc_assoc, Category.assoc, Category.assoc,
        inr_inl_coneMap]
    refine Sigma.hom_ext _ _ fun a => ?_
    rw [ι_inr_inr_coneMap_assoc, coneLabelMap_coneHomApp pU f pU' f' g h hsq hg]
    rw [coneHomApp, coprod.inr_desc_assoc, coprod.inr_desc_assoc, Sigma.ι_desc_assoc,
      Category.assoc, Category.assoc, Category.assoc, ι_inr_inr_coneMap]

end StableAdams.AlgebraicPermutativeCategories
